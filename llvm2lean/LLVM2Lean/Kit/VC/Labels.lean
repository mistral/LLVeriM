import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.ProofKit.VC.Tags

/-!
# Block labels and registers by their source names

`ll_def M "…"` numbers each function's blocks in reverse post-order (`M.labels_f<i>` lists their
source labels), and a cut map or a block lemma is keyed on those numbers. This module gives a
prover the source names instead:

* `llvm_labels M` declares, for each block of each defined function `M.f<i>`, the constant
  `M.f<i>.L.<block>` equal to its label, usable in a `match` pattern (`@[match_pattern]`): after
  `open M.f0`, a cut map writes `| (L.while_body, ρ), … => …` instead of `| (1, ρ), … => …`
  (`llvm_lvcs` reads the block under proof at such a constant as at its numeral, `blockOf?`);
* `labelIdent` and `valueIdent`, the identifier of a block label and of a register
  (`%while.body` → `while_body`, `%5` → `bb5`; `%cmp.not` → `cmp_not`, `%5` → `v5`);
* `blockSrcs?`, what `llvm_lvcs` (`LLVM2Lean/Kit/VC/OwnNamed.lean`) reads from the `.ll` text of a
  function: per label, the register a conditional branch tests (`BlockSrc` also records the
  registers of its calls, loads, stores and environment slots). The text is the `ll_def`
  command's own, found through the declaration range of `M`.
-/

namespace LLVMKit.VC

open Lean Meta Elab Command ProofKit.VC

/-- The identifier of a block label: `%while.body` → `while_body`, `%5` → `bb5`
(`identComponent`, with the sigil and quotes dropped). -/
def labelIdent (env : Environment) (s : String) : String :=
  identComponent env (String.join ((s.toList.filter (fun c => c != '%' && c != '"')).map
    toString)) "bb"

/-- The identifier of a register: `%cmp.not` → `cmp_not`, `%5` → `v5`. -/
def valueIdent (env : Environment) (s : String) : String :=
  identComponent env (String.join ((s.toList.filter (fun c => c != '%' && c != '"')).map
    toString)) "v"

/-- `M.f<i>` as `(M, i)`: the module constant and the function's index, for a function literal
declared by `ll_def`. -/
def fnParts? (c : Name) : Option (Name × Nat) :=
  match c with
  | .str p s => (s.dropPrefix? "f" >>= String.Slice.toNat?).map (p, ·)
  | _ => none

/-- The strings of a list literal `[s₀, s₁, …]` (a `List.cons` chain of string literals). -/
partial def strList? (e : Expr) : Option (List String) :=
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then
    match e.getArg! 1 with
    | .lit (.strVal s) => (strList? (e.getArg! 2)).map (s :: ·)
    | _ => none
  else none

/-- The source labels of function `i` of module `m`, by label: the value of `m.labels_f<i>`. -/
def labelsOf? (env : Environment) (m : Name) (i : Nat) : Option (List String) := do
  let c ← env.find? (m ++ Name.mkSimple s!"labels_f{i}")
  strList? (← c.value?)

/-- What the named-VC wrapper reads from the source of one block. -/
structure BlockSrc where
  /-- The source label, `%while.body`. -/
  label : String
  /-- The register a conditional `br` or a `switch` tests, `%cmp.not`. -/
  cond : Option String := none
  /-- The result registers of the block's `call`s in order (`%call.<k>` for a void call). -/
  calls : Array String := #[]
  /-- The register of each slot of the environment at the block's terminator (`Env` order: the
  inherited prefix, the block's parameters, its instructions); `none` for a void instruction, or
  for every slot of a block whose source and IR disagree on the counts. -/
  scope : Array (Option String) := #[]
  /-- The result registers of the block's `load`s in order (`%load.<k>` for an unnamed one). -/
  loads : Array String := #[]
  /-- The pointer registers of the block's `store`s in order (`%store.<k>` for a pointer that is
  not a register). -/
  stores : Array String := #[]
  /-- The kinds of the block's memory accesses in order: `true` for a load, `false` for a store. -/
  memKinds : Array Bool := #[]
  /-- Whether the block ends in `ret`. -/
  isRet : Bool := false
  deriving Inhabited, Repr

open LLVM2Lean.Frontend in
/-- The register a terminator tests, if it is a conditional branch or a `switch` on a register. -/
def condOf : Raw.Term → Option String
  | .condBr (.local n) _ _ => some (Elab.showName "%" n)
  | .switch tv _ _ => match tv.val with
    | .local n => some (Elab.showName "%" n)
    | _ => none
  | _ => none

open LLVM2Lean.Frontend in
/-- The result registers of the calls among a block's instructions, in order. -/
def callsOf (is : List (Raw.Stmt Raw.Inst)) : Array String := Id.run do
  let mut out : Array String := #[]
  for s in is do
    if let .call .. := s.op then
      out := out.push ((s.result.map (Elab.showName "%")).getD s!"%call.{out.size}")
  return out

open LLVM2Lean.Frontend in
/-- The result registers of the `load`s, the pointer registers of the `store`s, and the kinds of all
the block's memory accesses (`true`: a load), in order. -/
def memOpsOf (is : List (Raw.Stmt Raw.Inst)) : Array String × Array String × Array Bool :=
    Id.run do
  let mut ls : Array String := #[]
  let mut ss : Array String := #[]
  let mut ks : Array Bool := #[]
  for s in is do
    match s.op with
    | .load .. =>
      ls := ls.push ((s.result.map (Elab.showName "%")).getD s!"%load.{ls.size}")
      ks := ks.push true
    | .store _ _ ptr _ _ =>
      ss := ss.push (match ptr.val with
        | .local n => Elab.showName "%" n
        | _ => s!"%store.{ss.size}")
      ks := ks.push false
    | _ => pure ()
  return (ls, ss, ks)

open LLVM2Lean.Frontend in
/-- The registers in scope at each block's terminator, by label: the idom's scope cut to the
block's `inherit`, then the block's parameters (the function's for the entry, else the landing
pad's payload and the phis), then its instructions, as the elaborator lays out `Env` (docs: reading
a module, "Dominator-scoped environments"). A block whose source counts differ from the IR's gets
`none` slots. -/
def scopesOf (fn : Raw.Function) (body : List Raw.Block) (order : List Nat) (ir : LLVM2Lean.IR.Func) :
    Array (Array (Option String)) := Id.run do
  let arr := body.toArray
  let name (s : Raw.Stmt Raw.Inst) : Option String := s.result.map (Elab.showName "%")
  let mut out : Array (Array (Option String)) := #[]
  for (raw, l) in order.zipIdx do
    let some rb := arr[raw]? | out := out.push #[]
    let some b := ir.blocks[l]? | out := out.push #[]
    let isPhi (s : Raw.Stmt Raw.Inst) : Bool := match s.op with
      | .phi .. => true
      | _ => false
    let isLand (s : Raw.Stmt Raw.Inst) : Bool := match s.op with
      | .landingpad .. => true
      | _ => false
    let base : Array (Option String) := match b.idom with
      | none => #[]
      | some d => (out[d]?.getD #[]).extract 0 b.inherit
    let params : List (Option String) := match b.idom with
      | none => fn.params.map fun p => p.name.map (Elab.showName "%")
      | some _ => (if b.landing.isSome then (rb.insts.filter isLand).take 1 |>.map name else []) ++
          (rb.insts.filter isPhi).map name
    let insts := (rb.insts.filter fun s => !isPhi s && !isLand s).map name
    let params := if params.length == b.params.length then params else b.params.map fun _ => none
    let insts := if insts.length == b.insts.length then insts else b.insts.map fun _ => none
    out := out.push (base ++ params.toArray ++ insts.toArray)
  return out

open LLVM2Lean.Frontend in
/-- The blocks of defined function `i` of the `.ll` text `src`, by `IR.Label` (reverse post-order,
as `ll_def` numbers them: `blockLabels`), with the registers in scope from the IR of the same text
(`elabLL`). -/
def blockSrcsOfText (src : String) (i : Nat) : Except String (Array BlockSrc) := do
  let rm ← parseModule src
  let ir ← LLVM2Lean.IR.elabLL src
  let fns := rm.functions.filter (·.body.isSome)
  let some fn := fns[i]? | throw s!"no defined function {i}"
  let some body := fn.body | throw s!"no body for function {i}"
  let some irf := ir.funcs[i]? | throw s!"no IR function {i}"
  let g ← Elab.bodyCfg body
  let order := g.order.toList
  let scopes := scopesOf fn body order irf
  let arr := body.toArray
  return (order.zipIdx.map fun (raw, l) => match arr[raw]? with
    | none => { label := "?" }
    | some b => { label := Elab.showName "%" b.label, cond := condOf b.term.op,
                  calls := callsOf b.insts, scope := scopes[l]?.getD #[],
                  loads := (memOpsOf b.insts).1, stores := (memOpsOf b.insts).2.1,
                  memKinds := (memOpsOf b.insts).2.2,
                  isRet := match b.term.op with
                    | .ret _ => true
                    | _ => false }).toArray

/-- The source file of module `mod` of the package, found without the working directory: Lean's
search path gives its `.olean` (`findOLean`), under `<root>/.lake/build/lib/lean/`, and the source
is `<root>/<module path>.lean` (the libraries' `srcDir` is the package root). `none` when the
`.olean` is not under such a build directory or the source does not exist; never an error. -/
def sourceFile? (mod : Name) : MetaM (Option System.FilePath) := do
  try
    let olean ← findOLean mod
    let rel := modToFilePath "." mod "olean"
    let depth := rel.components.length - 1
    let mut libDir := olean
    for _ in [0:depth] do
      libDir := libDir.parent.getD libDir
    let parts := libDir.components.reverse.take 4
    unless parts == ["lean", "lib", "build", ".lake"] do return none
    let root := (((libDir.parent.bind (·.parent)).bind (·.parent)).bind (·.parent)).getD "."
    let src := modToFilePath root mod "lean"
    if ← src.pathExists then return some src else return none
  catch _ => return none

/-- Decode the first Lean string literal in `s`, respecting backslash escapes so that a trailing
`(digest := "…")` option does not extend past the literal's closing quote. -/
private def firstStrLit? (s : String) : Option String :=
  match s.toList.dropWhile (· != '"') with
  | [] => none
  | '"' :: rest => go rest ['"'] false
  | _ => none
where
  go : List Char → List Char → Bool → Option String
    | [], _, _ => none
    | c :: cs, acc, true => go cs (c :: acc) false
    | '\\' :: cs, acc, false => go cs ('\\' :: acc) true
    | '"' :: _, acc, false => Syntax.decodeStrLit (String.ofList ('"' :: acc).reverse)
    | c :: cs, acc, false => go cs (c :: acc) false

/-- The `.ll` text of the `ll_def` or `ll_def_file` that declared `m`: the string literal of the
command at `m`'s declaration range, read from the current file or from the source file of the module
that declared it (`sourceFile?`); for `ll_def_file`, whose literal is a path relative to that file's
directory (`LLVM2Lean/Frontend/LLDef.lean`), the text of the file it names. `none` when the range,
a file or the literal is not found; never an error. -/
def llSource? (m : Name) : MetaM (Option String) := do
  try
    let some r ← findDeclarationRanges? m | return none
    let env ← getEnv
    let (src, file) ← match env.getModuleIdxFor? m with
      | none => pure ((← getFileMap).source, System.FilePath.mk (← getFileName))
      | some idx =>
        let some p ← sourceFile? env.header.moduleNames[idx.toNat]! | return none
        pure (← IO.FS.readFile p, p)
    let seg := "\n".intercalate (((src.splitOn "\n").drop (r.range.pos.line - 1)).take
      (r.range.endPos.line - r.range.pos.line + 1))
    let some lit := firstStrLit? seg | return none
    unless "ll_def_file".toList.isPrefixOf (seg.toList.dropWhile Char.isWhitespace) do
      return some lit
    let some dir := file.parent | return none
    return some (← IO.FS.readFile (dir / lit))
  catch _ => return none

/-- The source blocks of function literal `fn` (`M.f<i>`), by label, or `none` when its `ll_def`
text cannot be found or parsed (the wrapper then names goals without the source's registers). -/
def blockSrcs? (fn : Name) : MetaM (Option (Array BlockSrc)) := do
  let some (m, i) := fnParts? fn | return none
  let some src ← llSource? m | return none
  return (blockSrcsOfText src i).toOption

/-- `llvm_labels M`: for each defined function `M.f<i>` of an `ll_def` module and each of its
blocks, the constant `M.f<i>.L.<block>` (`labelIdent`) equal to the block's `IR.Label`, reducible
and `@[match_pattern]`, so that a cut map keys its cases on source labels. -/
syntax (name := llvmLabels) "llvm_labels " ident : command

/-- Elaborate `llvm_labels M` (`llvmLabels`). -/
@[command_elab llvmLabels] def elabLlvmLabels : CommandElab := fun stx => do
  let m ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let env ← getEnv
  let mut i := 0
  while true do
    let some labels := labelsOf? env m i | break
    let mut used : Std.HashSet String := {}
    for h : l in [0:labels.length] do
      let src := labels[l]
      let mut id := labelIdent env src
      if used.contains id then id := s!"{id}_{l}"
      used := used.insert id
      let n := `_root_ ++ m ++ Name.mkSimple s!"f{i}" ++ `L ++ Name.mkSimple id
      let doc := mkNode ``Lean.Parser.Command.docComment
        #[mkAtom "/--", mkAtom s!"The label of block `{src}` of `{m}.f{i}`. -/"]
      elabCommand (← `(command| $(⟨doc⟩):docComment @[match_pattern, reducible]
        def $(mkIdent n) : LLVM2Lean.IR.Label := $(quote l)))
    i := i + 1

end LLVMKit.VC
