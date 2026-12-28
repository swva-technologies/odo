-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

/-!
# Flattened device trees

The binary form in which a guest is told what its machine has: version 17 of the
flattened format, chapter 5 of the Devicetree Specification v0.4.

Everything in it can be laid out in 32-bit big-endian words, so a tree is written
as a list of them:

| Words | Content |
|---|---|
| 0 to 9 | the header |
| from 10 | the memory reservation block: four words for each reservation, and four zeros |
| after it | the structure block: the tree as a sequence of tokens |
| after it | the strings block: names, among them those of the properties |

`write` gives the words, for the reservations and a strings block that holds the names it is
given, and `read` is a reader of the format.  `read_write` states that the reader finds in what
was written the reservations and the tree that were meant, for every tree that is `Valid`: that
is what it is for the output to be well formed.

Choices the format leaves open: names in the strings block are padded to whole words,
some may be of properties that this tree does not have, and nothing follows the block.
-/

namespace Odo.Spec.DeviceTree

/-- A property: its name, and its value's bytes. -/
structure Property where
  /-- The name. -/
  name : List UInt8
  /-- The value. -/
  value : List UInt8
  deriving DecidableEq, Repr

/-- A step through a tree, in the order of the structure block. -/
inductive Token where
  /-- A node begins; its name follows. -/
  | beginNode (name : List UInt8)
  /-- A property of the node that began last. -/
  | property (p : Property)
  /-- The node ends. -/
  | endNode
  deriving DecidableEq, Repr

/-- A node: its name, its properties and the nodes in it. -/
inductive Node where
  /-- The three. -/
  | mk (name : List UInt8) (properties : List Property) (children : List Node)
  deriving Repr

/-! ## Bytes in words -/

/-- Four bytes as a word, the first the highest. -/
def word (a b c d : UInt8) : UInt32 :=
  a.toUInt32 <<< 24 ||| b.toUInt32 <<< 16 ||| c.toUInt32 <<< 8 ||| d.toUInt32

/-- A word's bytes, the highest first. -/
def bytes (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

/-- Bytes in words, with zeros after the last. -/
def pad : List UInt8 → List UInt32
  | [] => []
  | [a] => [word a 0 0 0]
  | [a, b] => [word a b 0 0]
  | [a, b, c] => [word a b c 0]
  | a :: b :: c :: d :: rest => word a b c d :: pad rest

/-- How many words hold `n` bytes. -/
def wordsFor (n : Nat) : Nat := (n + 3) / 4

/-- A name as the format has it: ended by a zero. -/
def padName (name : List UInt8) : List UInt32 := pad (name ++ [0])

/-- The bytes before the first zero, and the words after the one that holds it. -/
def readName : List UInt32 → Option (List UInt8 × List UInt32)
  | [] => none
  | w :: rest =>
    let front := (bytes w).takeWhile (· != 0)
    if front.length < 4 then some (front, rest)
    else (readName rest).map fun (more, after) => (front ++ more, after)

/-! ## The strings block -/

/-- The strings block that holds these names. -/
def strings (names : List (List UInt8)) : List UInt32 := names.flatMap padName

/-- Where a name begins in the strings block, in words. -/
def place : List (List UInt8) → List UInt8 → Nat
  | [], _ => 0
  | m :: rest, name => if m = name then 0 else (padName m).length + place rest name

/-- The name that begins at a byte offset of a strings block. -/
def nameAt (block : List UInt32) (offset : Nat) : Option (List UInt8) :=
  if offset % 4 = 0 then (readName (block.drop (offset / 4))).map Prod.fst else none

/-! ## The structure block -/

/-- A token's words, where the strings block holds `names`. -/
def Token.words (names : List (List UInt8)) : Token → List UInt32
  | .beginNode name => 1 :: padName name
  | .endNode => [2]
  | .property p =>
    3 :: .ofNat p.value.length :: .ofNat (4 * place names p.name) :: pad p.value

/-- Reads one token, and gives the words after it. -/
def readToken (block : List UInt32) : List UInt32 → Option (Token × List UInt32)
  | [] => none
  | kind :: rest =>
    if kind = 1 then (readName rest).map fun (name, after) => (.beginNode name, after)
    else if kind = 2 then some (.endNode, rest)
    else if kind = 3 then
      match rest with
      | length :: offset :: value =>
        let n := wordsFor length.toNat
        if n ≤ value.length then
          (nameAt block offset.toNat).map fun name =>
            (.property ⟨name, ((value.take n).flatMap bytes).take length.toNat⟩, value.drop n)
        else none
      | _ => none
    else none

/-- Reads tokens up to the one that ends the block, which must be last.  Each
takes a word at least, so `fuel` is enough if it is the number of words. -/
def readTokens (block : List UInt32) : Nat → List UInt32 → Option (List Token)
  | 0, _ => none
  | fuel + 1, ws =>
    if ws = [9] then some []
    else
      match readToken block ws with
      | none => none
      | some (t, rest) => (readTokens block fuel rest).map (t :: ·)

/-- What a token must be for the format to hold it. -/
def Token.Fits (names : List (List UInt8)) : Token → Prop
  | .beginNode name => (0 : UInt8) ∉ name
  | .endNode => True
  | .property p => p.name ∈ names ∧ p.value.length < 2 ^ 32

/-! ## The tree -/

mutual
/-- A node's tokens. -/
def Node.tokens : Node → List Token
  | .mk name properties children =>
    .beginNode name :: properties.map .property ++ (tokensOf children ++ [.endNode])
/-- The tokens of nodes side by side. -/
def tokensOf : List Node → List Token
  | [] => []
  | n :: rest => n.tokens ++ tokensOf rest
end

/-- Reads the inside of a node up to its end: its properties, which come first,
its children, and the tokens after it. -/
def readInside : Nat → List Token → Option (List Property × List Node × List Token)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, .endNode :: rest => some ([], [], rest)
  | fuel + 1, .property p :: rest =>
    (readInside fuel rest).map fun (ps, cs, after) => (p :: ps, cs, after)
  | fuel + 1, .beginNode name :: rest =>
    match readInside fuel rest with
    | none => none
    | some (ps, cs, after) =>
      match readInside fuel after with
      | some ([], more, last) => some ([], .mk name ps cs :: more, last)
      | _ => none

/-- Reads the one node that all the tokens are. -/
def readNode : List Token → Option Node
  | .beginNode name :: rest =>
    match readInside rest.length rest with
    | some (ps, cs, []) => some (.mk name ps cs)
    | _ => none
  | _ => none

/-! ## The memory reservation block -/

/-- Memory that the guest is to leave alone. -/
structure Reservation where
  /-- Its first address. -/
  start : UInt64
  /-- Its size in bytes. -/
  size : UInt64
  deriving DecidableEq, Repr

/-- A 64-bit number as two 32-bit ones, the high half first. -/
def halves (x : UInt64) : List UInt32 := [(x >>> 32).toUInt32, x.toUInt32]

/-- Two 32-bit numbers as one, the first the high half. -/
def joined (high low : UInt32) : UInt64 := high.toUInt64 <<< 32 ||| low.toUInt64

/-- The memory reservation block with these. -/
def reservationBlock (reservations : List Reservation) : List UInt32 :=
  reservations.flatMap (fun r => halves r.start ++ halves r.size) ++ [0, 0, 0, 0]

/-- Reads reservations up to the zeros that end them. -/
def readReservations : List UInt32 → Option (List Reservation)
  | a :: b :: c :: d :: rest =>
    if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then some []
    else (readReservations rest).map (⟨joined a b, joined c d⟩ :: ·)
  | _ => none

/-! ## The whole -/

/-- The structure block, where the strings block holds `names`. -/
def Node.structureBlock (names : List (List UInt8)) (n : Node) : List UInt32 :=
  n.tokens.flatMap (Token.words names) ++ [9]

/-- The header, for blocks of these sizes in words.  The first begins after it. -/
def header (reservedWords structureWords stringsWords : Nat) : List UInt32 :=
  [0xd00dfeed, .ofNat (4 * (10 + reservedWords + structureWords + stringsWords)),
    .ofNat (4 * (10 + reservedWords)), .ofNat (4 * (10 + reservedWords + structureWords)),
    40, 17, 16, 0, .ofNat (4 * stringsWords), .ofNat (4 * structureWords)]

/-- A tree in the flattened format, with these reservations, and these names in its strings
block. -/
def write (reservations : List Reservation) (names : List (List UInt8)) (n : Node) :
    List UInt32 :=
  header (reservationBlock reservations).length (n.structureBlock names).length
      (strings names).length ++
    reservationBlock reservations ++ n.structureBlock names ++ strings names

/-- The words of a block, by the byte offset and size the header gives. -/
def block (ws : List UInt32) (offset size : UInt32) : Option (List UInt32) :=
  if offset.toNat % 4 = 0 ∧ size.toNat % 4 = 0 ∧ offset.toNat + size.toNat ≤ 4 * ws.length then
    some ((ws.drop (offset.toNat / 4)).take (size.toNat / 4))
  else none

/-- A reader of the format, for a tree laid out in whole words: the reservations, and the
tree. -/
def read (ws : List UInt32) : Option (List Reservation × Node) :=
  match ws with
  | magic :: total :: structureAt :: stringsAt :: reservedAt :: version :: compatible :: _ ::
      stringsSize :: structureSize :: _ =>
    if magic = 0xd00dfeed ∧ total.toNat = 4 * ws.length ∧ version = 17 ∧ compatible = 16 ∧
        reservedAt.toNat % 8 = 0 then do
      let reservations ← readReservations (ws.drop (reservedAt.toNat / 4))
      let structure_ ← block ws structureAt structureSize
      let names ← block ws stringsAt stringsSize
      let tokens ← readTokens names (structure_.length + 1) structure_
      return (reservations, ← readNode tokens)
    else none
  | _ => none

/-- What a tree must be for the format to hold it with these names: no name has a zero in
it, every property's is there, no reservation looks like the end of them, and the whole is
shorter than 4 GiB. -/
structure Node.Valid (reservations : List Reservation) (names : List (List UInt8)) (n : Node) :
    Prop where
  /-- No reservation is all zeros. -/
  unended : ⟨0, 0⟩ ∉ reservations
  /-- No node's name has a zero. -/
  nodes : ∀ name, Token.beginNode name ∈ n.tokens → (0 : UInt8) ∉ name
  /-- None of the names has a zero. -/
  nonzero : ∀ m ∈ names, (0 : UInt8) ∉ m
  /-- They are the names of all the properties. -/
  properties : ∀ p, Token.property p ∈ n.tokens → p.name ∈ names
  /-- The length fits its field. -/
  size : 4 * (write reservations names n).length < 2 ^ 32

end Odo.Spec.DeviceTree
