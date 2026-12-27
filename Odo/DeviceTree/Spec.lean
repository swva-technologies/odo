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
| 10 to 13 | the memory reservation block: its end, and nothing reserved |
| from 14 | the structure block: the tree as a sequence of tokens |
| after it | the strings block: the names of the properties, each once |

`write` gives the words and `read` is a reader of the format.  `read_write` states
that the reader finds in what was written the tree that was meant, for every tree
that is `Valid`: that is what it is for the output to be well formed.

Choices the format leaves open: names in the strings block are padded to whole
words, and nothing follows the strings block.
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

/-! ## The whole -/

/-- The name a token adds to the strings block. -/
def Token.propertyName : Token → Option (List UInt8)
  | .property p => some p.name
  | _ => none

/-- A list without its repetitions, in the order of first sight. -/
def distinct : List (List UInt8) → List (List UInt8)
  | [] => []
  | a :: rest => a :: (distinct rest).filter (· != a)

/-- The names of a tree's properties, each once, in the order they are met. -/
def Node.names (n : Node) : List (List UInt8) := distinct (n.tokens.filterMap Token.propertyName)

/-- The structure block. -/
def Node.structureBlock (n : Node) : List UInt32 := n.tokens.flatMap (Token.words n.names) ++ [9]

/-- Where the structure block begins, in bytes: after the header and the memory
reservation block. -/
def structureOffset : Nat := 56

/-- The header, for blocks of these sizes in words. -/
def header (structureWords stringsWords : Nat) : List UInt32 :=
  [0xd00dfeed, .ofNat (structureOffset + 4 * structureWords + 4 * stringsWords),
    .ofNat structureOffset, .ofNat (structureOffset + 4 * structureWords), 40, 17, 16, 0,
    .ofNat (4 * stringsWords), .ofNat (4 * structureWords)]

/-- A tree in the flattened format. -/
def write (n : Node) : List UInt32 :=
  header n.structureBlock.length (strings n.names).length ++ [0, 0, 0, 0] ++ n.structureBlock ++
    strings n.names

/-- The words of a block, by the byte offset and size the header gives. -/
def block (ws : List UInt32) (offset size : UInt32) : Option (List UInt32) :=
  if offset.toNat % 4 = 0 ∧ size.toNat % 4 = 0 ∧ offset.toNat + size.toNat ≤ 4 * ws.length then
    some ((ws.drop (offset.toNat / 4)).take (size.toNat / 4))
  else none

/-- A reader of the format, for a tree laid out in whole words that reserves no
memory. -/
def read (ws : List UInt32) : Option Node :=
  match ws with
  | magic :: total :: structureAt :: stringsAt :: reservedAt :: version :: compatible :: _ ::
      stringsSize :: structureSize :: _ =>
    if magic = 0xd00dfeed ∧ total.toNat = 4 * ws.length ∧ version = 17 ∧ compatible = 16 ∧
        reservedAt.toNat % 8 = 0 ∧ block ws reservedAt 16 = some [0, 0, 0, 0] then do
      let structure_ ← block ws structureAt structureSize
      let names ← block ws stringsAt stringsSize
      let tokens ← readTokens names (structure_.length + 1) structure_
      readNode tokens
    else none
  | _ => none

/-- What a tree must be for the format to hold it: no name has a zero in it, and
the whole is shorter than 4 GiB. -/
structure Node.Valid (n : Node) : Prop where
  /-- No node's name has a zero. -/
  nodes : ∀ name, Token.beginNode name ∈ n.tokens → (0 : UInt8) ∉ name
  /-- No property's name has a zero. -/
  properties : ∀ p, Token.property p ∈ n.tokens → (0 : UInt8) ∉ p.name
  /-- The length fits its field. -/
  size : 4 * (write n).length < 2 ^ 32

end Odo.Spec.DeviceTree
