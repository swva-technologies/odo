-- SPDX-License-Identifier: MIT
/-
  Odo - a verified virtual machine monitor for the seLe4n microkernel.
  Copyright (C) 2026  Adam Hall
  This program comes with ABSOLUTELY NO WARRANTY.
  This is free software, and you are welcome to redistribute it
  under certain conditions. See: https://github.com/swva-technologies/odo/blob/main/LICENSE
-/

import Lean
import Cada
import LeanGz
import LeanSha256
import Odo
import Odo.System
import tests.Layout

/-!
# Where compiled code stands

Building this module reads the form Lean's compiler turns into C, for every module of
Odo, and fails unless:

* every function with an `@[export]` name stands in an `Impl` file;
* every function of Odo that such a function reaches, by any chain of calls, stands in
  an `Impl` file too, so what is linked into a component is `Impl` and nothing else;
* no definition in a `Refinement` or `Theorems` file is compiled.

A `Spec` file may hold compiled definitions, because the vector generators run the
specification; the second rule keeps them out of what is linked.  What Lean generates
for a type or for a `match`, and what a `deriving` clause or a `macro` makes, is not
counted by the third rule: Lean compiles most of it whatever the source says.  Nothing
that ships can reach it, by the second.

It also fails if other code runs in the place of a definition that proofs are about.
`implemented_by` has Lean compile a second function there, and `extern` a symbol or a text
of C, and Lean asks for no proof that they agree.  Odo has neither.  In the three libraries
whose cores Odo links, no definition has the first, and only the modules that load and
store memory, and the one for Cada's `guess`, have the second.
-/

open Lean Elab Command IR Layout

/-- The functions a body calls, or makes a closure of. -/
partial def callees : FnBody → List Name
  | .vdecl _ _ e b =>
    (match e with
      | .fap f _ | .pap f _ => [f]
      | _ => []) ++ callees b
  | .jdecl _ _ v b => callees v ++ callees b
  | .case _ _ _ alts => alts.toList.flatMap fun
    | .ctor _ b | .default b => callees b
  | .set _ _ _ b | .setTag _ _ b | .uset _ _ _ b | .sset _ _ _ _ _ b
  | .inc _ _ _ _ b | .dec _ _ _ _ b | .del _ b => callees b
  | .ret _ | .jmp .. | .unreachable => []

/-- The compiled functions of a module. -/
def compiledDecls (env : Environment) (idx : Nat) : Array Decl :=
  let ir := declMapExt.getModuleIREntries env idx
  if ir.isEmpty then declMapExt.getModuleEntries env idx else ir

/-- Whether a definition is the syntax that a `macro` declares. -/
def isSyntax (env : Environment) (name : Name) : Bool :=
  (env.find? name).any fun c =>
    c.type.isConstOf ``Lean.ParserDescr || c.type.isConstOf ``Lean.TrailingParserDescr

/-- Whether somebody wrote this definition: it has a place of its own in the source, and
is neither inside a type's declaration nor what a macro made. -/
def isWritten (env : Environment) (types : Array DeclarationRange) (name : Name) : Bool :=
  match declRangeExt.find? env name with
  | none => false
  | some r => !(privateToUserName name).isInternalDetail && !isSyntax env name && !types.any fun t =>
      t.pos.line ≤ r.range.pos.line && r.range.endPos.line ≤ t.endPos.line

run_cmd do
  let env ← getEnv
  let mut violations : Array String := #[]
  let mut placeOf : NameMap Name := {}
  let mut bodies : NameMap (List Name) := {}
  let mut exported : Array Name := #[]
  let mut proofFiles : Nat := 0
  for h : i in [0:env.header.moduleNames.size] do
    let module := env.header.moduleNames[i]
    unless module.getRoot == `Odo do continue
    let decls := compiledDecls env i
    for d in decls do
      placeOf := placeOf.insert d.name module
      if let .fdecl (body := b) .. := d then bodies := bodies.insert d.name (callees b)
      if isExport env d.name then exported := exported.push d.name
    let isProof := match place? module with
      | some (.unit .refinement _) | some (.unit .theorems _) => true
      | _ => false
    unless isProof do continue
    proofFiles := proofFiles + 1
    let constants := env.header.moduleData[i]!.constants
    let types := constants.filterMap fun c => match c with
      | .inductInfo _ => (declRangeExt.find? env c.name).map (·.range)
      | _ => none
    for d in decls do
      if env.contains d.name && isWritten env types d.name then
        violations := violations.push s!"{d.name}: compiled in {module}, which holds proofs"
  -- Everything the exported functions reach.
  let mut reached : NameSet := {}
  let mut waiting := exported.toList
  while !waiting.isEmpty do
    let f :: rest := waiting | break
    waiting := rest
    if reached.contains f then continue
    let some module := placeOf.find? f | continue
    reached := reached.insert f
    unless place? module matches some (.unit .impl _) do
      violations := violations.push s!"{f}: ships from {module}, which is not an Impl file"
    waiting := (bodies.find? f).getD [] ++ waiting
  if exported.isEmpty then
    violations := violations.push "no exported function found: the audit read nothing"
  if proofFiles = 0 then
    violations := violations.push "no proof file found: the audit read nothing"
  unless violations.isEmpty do
    throwError m!"compiled-code audit failed:\n{"\n".intercalate violations.toList}"
  logInfo m!"compiled-code audit: {exported.size} exported functions reach {reached.size}, \
    all in Impl files; {proofFiles} proof files compile nothing"

/-- The libraries whose compiled code Odo links. -/
def linkedLibraries : List Name := [`Odo, `Cada, `LeanGz, `LeanSha256]

/-- The modules that may give a definition a text of C: those that load and store memory,
and the one for Cada's `guess`.  None is Odo's. -/
def modulesWithC : List Name := [`Cada.Word.Impl, `Cada.Memory.Impl, `LeanGz.Memory.Impl]

/-- Whether this is the faster form that Lean itself gives to the function that says which
constructor a value has. -/
def isConstructorIndex (env : Environment) (f other : Name) : Bool :=
  match f with
  | .str type "ctorIdx" => (env.find? type).any (·.isInductive) && other == f ++ `_impl
  | _ => false

/-- Why other code runs in the place of a definition, if it does. -/
def replaced? (env : Environment) (module f : Name) : Option String :=
  match Compiler.getImplementedBy? env f with
  | some other =>
    if isConstructorIndex env f other then none
    else some s!"{f}: {other} runs in its place (`implemented_by`)"
  | none =>
    if (getExternAttrData? env f).isSome && !modulesWithC.contains module then
      some s!"{f}: C runs in its place (`extern`)"
    else none

run_cmd do
  let env ← getEnv
  let mut violations : Array String := #[]
  let mut read : NameMap Nat := {}
  let mut withC : NameSet := {}
  for h : i in [0:env.header.moduleNames.size] do
    let module := env.header.moduleNames[i]
    let library := module.getRoot
    unless linkedLibraries.contains library do continue
    for f in env.header.moduleData[i]!.constNames do
      read := read.insert library (read.getD library 0 + 1)
      if (getExternAttrData? env f).isSome then withC := withC.insert module
      if let some reason := replaced? env module f then violations := violations.push reason
  for library in linkedLibraries do
    unless read.contains library do
      violations := violations.push s!"no {library} declaration found: the audit read nothing"
  for module in modulesWithC do
    unless withC.contains module do
      violations := violations.push s!"{module} is listed, and has no C"
  unless violations.isEmpty do
    throwError m!"compiled-code audit failed:\n{"\n".intercalate violations.toList}"
  let count := linkedLibraries.foldl (fun n library => n + read.getD library 0) 0
  logInfo m!"compiled-code audit: nothing runs in the place of {count} declarations, but C in \
    {modulesWithC.length} modules of the libraries"
