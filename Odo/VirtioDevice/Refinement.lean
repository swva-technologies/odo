-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Odo.Decode.Refinement
import Odo.VirtioDevice.Impl
import Odo.VirtioDevice.Spec
import Odo.VirtioGpu.Spec

/-!
# Virtio device formats: the core meets its specification
-/

namespace Odo.Spec.VirtioDevice

/-- An encoded number has as many bytes as asked for. -/
theorem encode_length : ∀ (count v : Nat), (encode count v).length = count
  | 0, _ => rfl
  | count + 1, v => by simp only [encode, List.length_cons, encode_length count]

end Odo.Spec.VirtioDevice

namespace Odo.Refinement.VirtioDevice

open Odo.Refinement.Decode (word_eq_iff)
open Odo.Spec.Decode (Width)
open Odo.Spec.VirtioDevice

/-! ## Numbers in bytes -/

/-- What follows a list does not change a number that lies in it. -/
theorem number_left (before after : List UInt8) : ∀ (count start : Nat),
    start + count ≤ before.length → number (before ++ after) start count = number before start count
  | 0, _, _ => rfl
  | count + 1, start, h => by
    simp only [number, number_left before after count (start + 1) (by omega),
      List.getElem?_append_left (show start < before.length by omega)]

/-- What comes before a list only moves its numbers. -/
theorem number_right (before after : List UInt8) : ∀ (count start : Nat),
    number (before ++ after) (before.length + start) count = number after start count
  | 0, _ => rfl
  | count + 1, start => by
    have ih := number_right before after count (start + 1)
    rw [← Nat.add_assoc] at ih
    simp only [number, ih, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]

/-- The bytes from `start` of an encoded number. -/
theorem number_of_encode : ∀ (start count size v : Nat), start + count ≤ size →
    number (encode size v) start count = v / 256 ^ start % 256 ^ count
  | _, 0, _, _, _ => by simp only [number, Nat.pow_zero, Nat.mod_one]
  | 0, count + 1, size + 1, v, h => by
    have ih := number_of_encode 0 count size (v / 256) (by omega)
    have hr := number_right [UInt8.ofNat v] (encode size (v / 256)) count 0
    simp only [List.length_singleton, List.singleton_append, Nat.add_zero] at hr
    simp only [number, encode, List.getElem?_cons_zero, Option.getD_some, UInt8.toNat_ofNat',
      Nat.zero_add, hr, ih, Nat.pow_zero, Nat.div_one]
    rw [Nat.pow_succ (n := 256), Nat.mul_comm (256 ^ count), Nat.mod_mul (a := 256) (x := v)]
  | start + 1, count + 1, size + 1, v, h => by
    have ih := number_of_encode start (count + 1) size (v / 256) (by omega)
    have hr := number_right [UInt8.ofNat v] (encode size (v / 256)) (count + 1) start
    simp only [List.length_singleton, List.singleton_append, Nat.add_comm 1] at hr
    rw [encode, hr, ih, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

/-- The first bytes of a number are its remainder. -/
theorem number_prefix (bytes : List UInt8) : ∀ (count more start : Nat),
    number bytes start (count + more) % 256 ^ count = number bytes start count
  | 0, _, _ => by simp only [number, Nat.pow_zero, Nat.mod_one]
  | count + 1, more, start => by
    have ih := number_prefix bytes count more (start + 1)
    have hb := (bytes[start]?.getD 0).toNat_lt
    rw [show count + 1 + more = count + more + 1 by omega]
    simp only [number]
    generalize number bytes (start + 1) (count + more) = rest at ih ⊢
    generalize (bytes[start]?.getD 0).toNat = byte at hb ⊢
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ count), Nat.mod_mul,
      show (byte + 256 * rest) % 256 = byte by omega,
      show (byte + 256 * rest) / 256 = rest by omega, ih]

/-! ## Configuration spaces -/

/-- A configuration space as the words it is kept in. -/
noncomputable def space (words : List UInt64) : List UInt8 :=
  words.flatMap fun word => encode 8 word.toNat

/-- A field that does not cross from one word to the next. -/
theorem number_space (words : List UInt64) (i r count : Nat) (h : r + count ≤ 8) :
    number (space words) (8 * i + r) count =
      (words[i]?.getD 0).toNat / 256 ^ r % 256 ^ count := by
  induction words generalizing i with
  | nil =>
    have zero : ∀ count start, number [] start count = 0 := by
      intro count
      induction count with
      | zero => intro _; rfl
      | succ n ih => intro start; simp [number, ih]
    simp [space, zero]
  | cons word rest ih =>
    simp only [space, List.flatMap_cons]
    cases i with
    | zero =>
      rw [number_left _ _ _ _ (by rw [encode_length]; omega), Nat.mul_zero, Nat.zero_add,
        number_of_encode _ _ _ _ h]
      rfl
    | succ i =>
      have := number_right (encode 8 word.toNat) (space rest) count (8 * i + r)
      rw [encode_length] at this
      rw [show 8 * (i + 1) + r = 8 + (8 * i + r) by omega]
      exact this.trans (ih i)

/-- A mask of the lowest bits is a remainder. -/
theorem and_ones (w m : UInt64) (n : Nat) (h : m.toNat = 2 ^ n - 1) :
    (w &&& m).toNat = w.toNat % 2 ^ n := by
  rw [UInt64.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

/-- **Refinement**, for a read of the configuration, at every aligned offset. -/
theorem configuration_eq_spec (words : List UInt64) (offset : UInt64) (width : Width)
    (aligned : offset.toNat % width.bytes = 0) :
    (Core.VirtioDevice.configuration offset (.ofNat width.bytes)
      (words[offset.toNat / 8]?.getD 0)).toNat =
      readConfiguration (space words) offset.toNat width := by
  have hr : (offset &&& 7).toNat = offset.toNat % 8 := and_ones offset 7 3 rfl
  have hs : ((offset &&& 7) * 8).toNat % 64 = 8 * (offset.toNat % 8) := by
    rw [UInt64.toNat_mul, hr, show (8 : UInt64).toNat = 8 from rfl]
    omega
  have hw : offset.toNat % 8 + width.bytes ≤ 8 := by
    cases width <;> simp only [Width.bytes] at aligned ⊢ <;> omega
  have hn := number_space words (offset.toNat / 8) (offset.toNat % 8) width.bytes hw
  rw [Nat.div_add_mod] at hn
  unfold readConfiguration
  rw [hn, show 256 ^ (offset.toNat % 8) = 2 ^ (8 * (offset.toNat % 8)) by
    rw [Nat.pow_mul]]
  generalize words[offset.toNat / 8]?.getD 0 = word
  have hf : (word >>> ((offset &&& 7) * 8)).toNat = word.toNat / 2 ^ (8 * (offset.toNat % 8)) := by
    rw [UInt64.toNat_shiftRight, hs, Nat.shiftRight_eq_div_pow]
  unfold Core.VirtioDevice.configuration
  cases width
  · exact (and_ones _ _ 8 rfl).trans (by rw [hf]; rfl)
  · exact (and_ones _ _ 16 rfl).trans (by rw [hf]; rfl)
  · exact (and_ones _ _ 32 rfl).trans (by rw [hf]; rfl)
  · refine hf.trans (Nat.mod_eq_of_lt ?_).symm
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) word.toNat_lt

/-- The words that hold a block device's configuration. -/
noncomputable def blockWords (capacity : UInt64) (bufferLimit bufferCount blockSize : UInt32) :
    List UInt64 :=
  [capacity, bufferLimit.toUInt64 ||| bufferCount.toUInt64 <<< 32, blockSize.toUInt64 <<< 32]

/-- Two numbers one after the other are one number. -/
theorem encode_append : ∀ (count more low high : Nat), low < 256 ^ count →
    encode count low ++ encode more high = encode (count + more) (low + 256 ^ count * high)
  | 0, more, low, high, h => by
    rw [Nat.lt_one_iff.mp h, Nat.zero_add]; simp [encode]
  | count + 1, more, low, high, h => by
    have ih := encode_append count more (low / 256) high
      (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact h))
    have hp : 256 ^ (count + 1) * high = 256 * (256 ^ count * high) := by
      rw [Nat.pow_succ, Nat.mul_comm (256 ^ count), Nat.mul_assoc]
    rw [show count + 1 + more = count + more + 1 by omega]
    simp only [encode, List.cons_append, ih, hp]
    refine List.cons_eq_cons.mpr ⟨?_, ?_⟩
    · apply UInt8.toNat_inj.mp
      simp only [UInt8.toNat_ofNat']
      omega
    · congr 1
      omega

/-- Two 32-bit numbers in one word. -/
theorem pair_toNat (low high : UInt32) :
    (low.toUInt64 ||| high.toUInt64 <<< 32).toNat = low.toNat + 256 ^ 4 * high.toNat := by
  have hl := low.toNat_lt
  have hh := high.toNat_lt
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

/-- Those words are the configuration that the specification gives. -/
theorem space_blockWords (capacity : UInt64) (bufferLimit bufferCount blockSize : UInt32) :
    space (blockWords capacity bufferLimit bufferCount blockSize) = blockConfiguration
      ⟨capacity.toNat, bufferLimit.toNat, bufferCount.toNat, blockSize.toNat⟩ := by
  have last := pair_toNat 0 blockSize
  rw [show ((0 : UInt32).toUInt64 ||| blockSize.toUInt64 <<< 32) = blockSize.toUInt64 <<< 32
    from UInt64.zero_or] at last
  simp only [space, blockWords, blockConfiguration, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, pair_toNat, last, List.append_assoc]
  rw [← encode_append 4 4 _ _ bufferLimit.toNat_lt, ← encode_append 4 4 _ _ (by decide)]
  simp only [List.append_assoc]
  rfl

/-- The words that the monitor keeps for a guest's screen device: it has one screen, whose size
does not change. -/
noncomputable def screenWords : List UInt64 := [0, 1]

/-- Those words are the configuration that the specification gives. -/
theorem space_screenWords : space screenWords = Odo.Spec.VirtioGpu.configuration false := by
  decide +kernel

/-- The words that hold a network device's configuration: its address, that the link is up, one
pair of queues, and the longest packet. -/
noncomputable def networkWords (address : UInt64) (mtu : UInt16) : List UInt64 :=
  [address ||| (0x1000000000000 : UInt64), (1 : UInt64) ||| mtu.toUInt64 <<< 16]

/-- Those words are the configuration that the specification gives. -/
theorem space_networkWords (address : UInt64) (mtu : UInt16) (h : address.toNat < 2 ^ 48) :
    space (networkWords address mtu) =
      networkConfiguration (encode 6 address.toNat) true mtu.toNat ++ encode 4 0 := by
  have hm := mtu.toNat_lt
  have h1 : (address ||| (0x1000000000000 : UInt64)).toNat = address.toNat + 256 ^ 6 * 1 := by
    rw [UInt64.toNat_or, show (0x1000000000000 : UInt64).toNat = 2 ^ 48 * 1 from rfl, Nat.or_comm,
      ← Nat.two_pow_add_eq_or_of_lt h]
    omega
  have h2 : ((1 : UInt64) ||| mtu.toUInt64 <<< 16).toNat =
      1 + 256 ^ 2 * (mtu.toNat + 256 ^ 2 * 0) := by
    rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt16.toNat_toUInt64,
      show (16 : UInt64).toNat % 64 = 16 from rfl, show (1 : UInt64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  have hl : (encode 6 address.toNat).length = 6 := encode_length _ _
  simp only [space, networkWords, networkConfiguration, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, h1, h2]
  rw [← encode_append 6 2 _ _ h, ← encode_append 2 6 _ _ (by decide),
    ← encode_append 2 4 _ _ hm, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]
  simp only [List.append_assoc]
  rfl

/-- The words that hold a console's configuration: its size, and one port. -/
noncomputable def consoleWords (columns rows : UInt16) : List UInt64 :=
  [columns.toUInt64 ||| rows.toUInt64 <<< 16 ||| 0x100000000, 0]

/-- Those words are the configuration that the specification gives. -/
theorem space_consoleWords (columns rows : UInt16) :
    space (consoleWords columns rows) =
      consoleConfiguration columns.toNat rows.toNat ++ encode 4 0 := by
  have hc := columns.toNat_lt
  have hr := rows.toNat_lt
  have h1 : (columns.toUInt64 ||| rows.toUInt64 <<< 16 ||| 0x100000000).toNat =
      columns.toNat + 256 ^ 2 * (rows.toNat + 256 ^ 2 * 1) := by
    rw [UInt64.toNat_or, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt16.toNat_toUInt64,
      UInt16.toNat_toUInt64, show (16 : UInt64).toNat % 64 = 16 from rfl,
      show (0x100000000 : UInt64).toNat = 2 ^ 32 * 1 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), Nat.or_comm columns.toNat, Nat.mul_comm rows.toNat,
      ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.or_comm,
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  simp only [space, consoleWords, consoleConfiguration, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, h1]
  rw [← encode_append 2 6 _ _ (by omega), ← encode_append 2 4 _ _ (by omega)]
  simp only [List.append_assoc]
  rfl

/-- The words that hold a socket device's configuration: the number of its guest. -/
noncomputable def socketWords (guest : UInt64) : List UInt64 := [guest, 0]

/-- Those words are the configuration that the specification gives. -/
theorem space_socketWords (guest : UInt64) :
    space (socketWords guest) = socketConfiguration guest.toNat ++ encode 8 0 := by
  simp only [space, socketWords, socketConfiguration, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  rfl

/-! ## Block requests -/

/-- Reads the word the core answers a request with. -/
noncomputable def action (sector readable writable : Nat) (answer : UInt64) : BlockAction :=
  match answer.toNat with
  | 0 => .refuse
  | 1 => .read sector (writable - 1)
  | 2 => .write sector (readable - blockHeader)
  | 3 => .flush
  | 4 => .name
  | 5 => .answer .failed
  | _ => .answer .unsupported

/-- The core's check of a transfer is the specification's. -/
theorem fits_eq (capacity sector length : UInt64) :
    Core.VirtioDevice.fits capacity sector length =
      transferOk capacity.toNat sector.toNat length.toNat := by
  have hm : (length &&& 511).toNat = length.toNat % 512 := and_ones length 511 9 rfl
  have hd : (length >>> 9).toNat = length.toNat / 512 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hl : (length ≤ 4063232) ↔ length.toNat ≤ longestTransfer := UInt64.le_iff_toNat_le
  unfold Core.VirtioDevice.fits transferOk
  rw [word_eq_iff, hm, show (0 : UInt64).toNat = 0 from rfl,
    show decide (length ≤ 4063232) = decide (length.toNat ≤ longestTransfer) from
      decide_eq_decide.mpr hl]
  by_cases h : length.toNat / 512 ≤ capacity.toNat
  · have h' : length >>> 9 ≤ capacity := UInt64.le_iff_toNat_le.mpr (hd ▸ h)
    rw [Bool.eq_iff_iff]
    simp only [h', decide_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h', hd]
    omega
  · have h' : ¬length >>> 9 ≤ capacity := fun hl => h (hd ▸ UInt64.le_iff_toNat_le.mp hl)
    rw [Bool.eq_iff_iff]
    simp only [h', decide_false, Bool.and_false, Bool.false_and, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    exact ⟨fun hf => (Bool.false_ne_true hf).elim, fun hl => by omega⟩

/-- **Refinement**, for a request.  `bytes` is the device's copy of the header: 16 bytes, or
all there are if there are fewer.  The core gets them as two words. -/
theorem block_eq_spec (capacity kind sector readable writable : UInt64) (bytes : List UInt8)
    (length : bytes.length = min blockHeader readable.toNat)
    (first : kind.toNat = number bytes 0 8) (second : sector.toNat = number bytes 8 8) :
    action sector.toNat readable.toNat writable.toNat
      (Core.VirtioDevice.block capacity kind sector readable writable) =
      blockAction capacity.toNat bytes readable.toNat writable.toNat := by
  have hk : (kind &&& 0xffffffff).toNat = number bytes 0 4 := by
    rw [and_ones _ _ 32 rfl, first]; exact number_prefix bytes 4 4 0
  unfold Core.VirtioDevice.block blockAction
  by_cases hw : writable.toNat = 0
  · have : (writable == 0) = true := by rw [word_eq_iff]; simpa using hw
    rw [this, Bool.true_or, ite_eq_left hw]; rfl
  have hw' : (writable == 0) = false := by rw [word_eq_iff]; simpa using hw
  rw [hw', Bool.false_or, ite_eq_right hw]
  unfold parseBlock
  by_cases hr : readable.toNat < 16
  · have : readable < 16 := UInt64.lt_iff_toNat_lt.mpr hr
    rw [ite_eq_left (by simpa using this),
      ite_eq_left (show bytes.length < blockHeader by unfold blockHeader at *; omega)]
    rfl
  have hr' : ¬readable < 16 := fun h => hr (UInt64.lt_iff_toNat_lt.mp h)
  rw [ite_eq_right (by simpa using hr'),
    ite_eq_right (show ¬bytes.length < blockHeader by unfold blockHeader at *; omega)]
  have one : (writable - 1).toNat = writable.toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.pos_of_ne_zero hw))
  have header : (readable - 16).toNat = readable.toNat - blockHeader :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt hr))
  simp only [word_eq_iff, hk, fits_eq, one, header, decide_eq_true_eq, second,
    show (0 : UInt64).toNat = 0 from rfl, show (1 : UInt64).toNat = 1 from rfl,
    show (4 : UInt64).toNat = 4 from rfl, show (8 : UInt64).toNat = 8 from rfl,
    show (21 : UInt64).toNat = 21 from rfl]
  generalize number bytes 0 4 = k
  match k with
  | 0 =>
    by_cases ht : transferOk capacity.toNat (number bytes 8 8) (writable.toNat - 1) <;>
      simp [ht, action]
  | 1 =>
    by_cases ht : transferOk capacity.toNat (number bytes 8 8) (readable.toNat - blockHeader) <;>
      simp [ht, action]
  | 4 => rfl
  | 8 =>
    have : writable.toNat = 21 ↔ writable.toNat - 1 = blockName := by unfold blockName; omega
    by_cases h : writable.toNat = 21
    · simp [h, blockName, action]
    · have hb : ¬writable.toNat - 1 = blockName := fun e => h (this.mpr e)
      simp [h, hb, action]
  | 2 | 3 | 5 | 6 | 7 | n + 9 => simp [action]

/-! ## Packets -/

/-- Reads the word the core answers a chain with. -/
noncomputable def networkAnswer (answer : UInt64) : NetworkAction :=
  match answer.toNat with
  | 0 => .refuse
  | 1 => .drop
  | length => .send length

/-- **Refinement**, for a chain that the driver sends.  `bytes` is the device's copy of the
header, and the core gets its first 8 bytes. -/
theorem network_eq_spec (header readable writable : UInt64) (bytes : List UInt8)
    (length : bytes.length = min networkHeader readable.toNat)
    (first : header.toNat = number bytes 0 8) :
    networkAnswer (Core.VirtioDevice.networkSend header readable writable) =
      networkAction bytes readable.toNat writable.toNat := by
  have hh : (header &&& 0xffff == 0) = decide (number bytes 0 1 = 0 ∧ number bytes 1 1 = 0) := by
    have h2 : number bytes 0 8 % 2 ^ 16 = number bytes 0 2 := number_prefix bytes 2 6 0
    have h3 : number bytes 0 2 = number bytes 0 1 + 256 * number bytes 1 1 := by simp [number]
    rw [word_eq_iff, and_ones _ _ 16 rfl, first, h2, h3, decide_eq_decide,
      show (0 : UInt64).toNat = 0 from rfl]
    omega
  have hw : (writable != 0) = decide (writable.toNat ≠ 0) := by
    rw [bne, word_eq_iff, ← decide_not]; rfl
  unfold Core.VirtioDevice.networkSend networkAction parseNetwork
  rw [length]
  simp only [bne, hh, UInt64.lt_iff_toNat_lt]
  by_cases hr : readable.toNat < 12
  · rw [ite_eq_left (show min networkHeader readable.toNat < networkHeader by
      unfold networkHeader; omega)]
    simp [hr, networkAnswer]
  rw [ite_eq_right (show ¬min networkHeader readable.toNat < networkHeader by
    unfold networkHeader; omega)]
  have header : (readable - 12).toNat = readable.toNat - networkHeader :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt hr))
  by_cases hz : number bytes 0 1 = 0 ∧ number bytes 1 1 = 0
  · rw [ite_eq_left hz]
    by_cases h0 : writable.toNat = 0
    · have h0' : (writable == 0) = true := by rw [word_eq_iff]; simpa using h0
      simp only [UInt64.le_iff_toNat_le, header, h0', h0, hz, UInt64.reduceToNat, shortestFrame,
        longestFrame]
      split
      · rename_i hx; simp [hr] at hx
      · by_cases hs : 14 ≤ readable.toNat - networkHeader ∧ readable.toNat - networkHeader ≤ 1518
        · simp only [hs, and_self, decide_true, Bool.and_self, ite_true, networkAnswer, header]
          generalize readable.toNat - networkHeader = l at hs
          match l, hs with
          | l + 2, _ => rfl
        · have : ¬((decide (14 ≤ readable.toNat - networkHeader) &&
              decide (readable.toNat - networkHeader ≤ 1518)) = true) := by simpa using hs
          rw [ite_eq_right this, ite_eq_right (by simp)]
          exact (ite_eq_right hs).symm
    · have h0' : (writable == 0) = false := by rw [word_eq_iff]; simpa using h0
      simp [h0', h0, networkAnswer]
  · rw [ite_eq_right hz]
    simp [hz, networkAnswer]

/-- **Refinement**, for a frame that a guest receives. -/
theorem networkFits_eq_spec (writable length : UInt64) :
    Core.VirtioDevice.networkFits writable length =
      if networkFits writable.toNat length.toNat then 1 else 0 := by
  unfold Core.VirtioDevice.networkFits networkFits networkHeader
  by_cases h : 12 ≤ writable.toNat
  · have h' : (12 : UInt64) ≤ writable := UInt64.le_iff_toNat_le.mpr h
    simp only [h', decide_true, Bool.true_and, UInt64.le_iff_toNat_le,
      UInt64.toNat_sub_of_le _ _ h', UInt64.reduceToNat]
    congr 1
    simp only [decide_eq_true_eq, eq_iff_iff]
    omega
  · have h' : ¬(12 : UInt64) ≤ writable := fun e => h (UInt64.le_iff_toNat_le.mp e)
    have : ¬12 + length.toNat ≤ writable.toNat := by omega
    simp [h', this]

end Odo.Refinement.VirtioDevice
