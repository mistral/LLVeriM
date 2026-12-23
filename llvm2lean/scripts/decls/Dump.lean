import Lean

/-!
# Declaration dump

Writes one TSV line per declaration of the chosen modules, so that two trees can be compared with
`diff.sh`:

    lake env lean --run scripts/decls/Dump.lean -- <out.tsv> [--pp] [--all] [library…]

Columns: name, module, kind, visibility, type hash, value hash.
- **name** is the user-facing name (a private name without its module mangling).
- **kind** is one of `theorem`, `def`, `abbrev`, `opaque`, `axiom`, `instance`, `class`,
  `structure`, `inductive`, `ctor`, `projection`, `recursor`, `quot`, or `aux` (with `--all`).
- **visibility** is `public`, `private` or `protected`.
- **type hash** is a structural hash of the type and universe parameters. It takes binder names
  and binder kinds into account, ignores metadata, and reads private names without their module
  mangling and hygienic names without their macro scopes (both name the module), so moving a
  declaration to another module keeps it.
- **value hash** is the same hash of the body, for definitions and instances only (`-` otherwise):
  a proof changing is not a statement change, a definition's body changing is.

The libraries default to the package's own, every module under `LLVM2Lean`: the code, the kits,
the tests, the validations, the bench proofs and the case studies (the core and the side libraries
are FVM's, in the package `fvm`). A library is every module whose file is `<lib>.lean` or under
`<lib>/` (`LLVM2Lean.Kit` for `LLVM2Lean/Kit/`), loaded
whether or not the library's root imports it, in import groups when two modules cannot share one
environment. Every one of them must be built: a module with no `.olean`, or one an import fails to
load, stops the dump with an error.

Declarations Lean generates (recursors, equation lemmas, matchers, `injEq`, `_proof_n`, …) follow
their parent and are left out, unless `--all` is given, which lists them with kind `aux`. A
declaration counts as generated when Lean marks it so, or when the source does not spell its name
at its range (it has none, or a macro's or a `deriving` clause's) and its name has a generated
shape; a hand-written declaration is always listed, whatever its name.

`--pp` also writes `<out.tsv>.pp`: the name, the module and the pretty-printed type, one line
each, which `diff.sh` shows next to a changed statement.
-/

open Lean Meta

namespace DeclDump

-- shared:begin (the same in `Dump.lean` and `Closure.lean`; `selftest.sh` checks it)

/-! ### Generated declarations -/

/-- Last name components Lean gives the declarations it generates, by the kind of the parent: a
constructor, an inductive type, or any declaration. -/
def ctorAuxSuffixes : List String := ["injEq", "inj", "sizeOf_spec"]
def inductAuxSuffixes : List String :=
  ["below", "ibelow", "brecOn", "binductionOn", "casesOn", "recOn", "noConfusionType", "ctorIdx",
   "toCtorIdx", "ctorElim", "ctorElimType"]
def declAuxSuffixes : List String :=
  ["eq_def", "eq_unfold", "induct", "mutual_induct", "induct_unfolding", "fun_cases",
   "fixpoint_induct", "partial_correctness", "congr_simp", "splitter", "casesOn", "recOn"]

/-- Whether `n` or one of its prefixes satisfies `p`. -/
def anyPrefix (p : Name → Bool) : Name → Bool
  | .anonymous => false
  | n@(.str q _) | n@(.num q _) => p n || anyPrefix p q

/-- `beq_1`, `repr_12`: a word, an underscore, digits. -/
def isNumbered (s : String) : Bool :=
  match s.splitOn "_" with
  | [w, d] => !w.isEmpty && !d.isEmpty && d.all Char.isDigit
  | _ => false

/-- Whether the source spells `n`'s last name component at its selection range. True of a
hand-written declaration; false of one a macro, a `deriving` clause or a tactic generated, whose
range, when it has one, is the call site's. -/
def spelledAt (lines : Array String) (r : DeclarationRanges) (n : Name) : Bool :=
  match privateToUserName n with
  | .str _ s =>
    let p := r.selectionRange.pos
    let q := r.selectionRange.endPos
    if p.line != q.line then false else
    match lines[p.line - 1]? with
    | some t =>
      let w := ((t.toList.drop p.column).take (q.column - p.column)).filter (· ∉ ['«', '»'])
      s.toList.reverse.isPrefixOf w.reverse
    | none => false
  | _ => false

/-- The constants of the modules `mods` whose source spells their name at their selection range
(`spelledAt`), the source being `<Module path>.lean` below the current directory. -/
def handWritten (env : Environment) (mods : Std.HashSet Name) : IO (Std.HashSet Name) := do
  let names := env.header.moduleNames
  let mut cache : Std.HashMap Name (Array String) := {}
  let mut out : Std.HashSet Name := {}
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let some m := names[idx.toNat]? | continue
    unless mods.contains m do continue
    let some r := declRangeExt.find? (level := .exported) env n
        <|> declRangeExt.find? (level := .server) env n | continue
    let lines ← match cache[m]? with
      | some ls => pure ls
      | none =>
        let path := (System.mkFilePath (m.components.map toString)).addExtension "lean"
        let ls ← try IO.FS.lines path catch _ => pure #[]
        cache := cache.insert m ls
        pure ls
    if spelledAt lines r n then out := out.insert n
  return out

/-- Whether `n`'s name has the shape Lean gives generated declarations: an internal component
(`_proof_1`, `match_1`, `_aux_…`, `_native`), a suffix of the lists above under a parent of the
right kind, a numbered helper of a derived instance (`instBEqFoo.beq_1`), or a `partial`
definition's `_unsafe_rec`. -/
def generatedShape (env : Environment) (n : Name) : Bool :=
  -- a private name is mangled with its module; judge the name the user would have written
  anyPrefix Name.isInternalDetail (privateToUserName n) ||
  (match privateToUserName n, env.find? n.getPrefix with
   | .str _ s, some (.ctorInfo _) => ctorAuxSuffixes.contains s || declAuxSuffixes.contains s
   | .str _ s, some (.inductInfo _) =>
     -- nested inductives number them: `brecOn_1`, `below_2`
     let base := match s.splitOn "_" with
       | [w, d] => if !d.isEmpty && d.all Char.isDigit then w else s
       | _ => s
     inductAuxSuffixes.contains base || declAuxSuffixes.contains s
   | .str _ s, some _ => declAuxSuffixes.contains s
   | _, _ => false) ||
  match n with
  | .str p s => (isInstanceCore env p && isNumbered s) || s == "_unsafe_rec"
  | _ => false

/-- Declarations Lean generates for a parent declaration:
- those Lean marks: auxiliary recursors (`casesOn`, `below`, `brecOn`…), `noConfusion`,
  recursors, matchers, reserved names (equation lemmas, `induct`, `injEq`, `congr_simp`…), names
  with macro scopes;
- those not hand-written (`hw`, from `handWritten`) whose name has a generated shape
  (`generatedShape`) or whose parent is generated (`Foo.below.cons`, `Foo.brecOn.go`).
A hand-written declaration is never one of them, whatever its name (`def Root.below`). -/
partial def isAux (env : Environment) (hw : Name → Bool) (n : Name) : Bool :=
  isAuxRecursor env n || isNoConfusion env n || isRecCore env n || isMatcherCore env n ||
  isReservedName env n || n.hasMacroScopes ||
  (!hw n && (generatedShape env n ||
    match n with
    | .str p _ => env.contains p && isAux env hw p
    | _ => false))

def kindOf (env : Environment) (n : Name) (ci : ConstantInfo) : String :=
  if isInstanceCore env n then "instance" else
  match ci with
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .recInfo _ => "recursor"
  | .ctorInfo _ => "ctor"
  | .inductInfo _ =>
    if isClass env n then "class" else if isStructure env n then "structure" else "inductive"
  | .defnInfo _ =>
    if isClass env n then "class"
    else if env.isProjectionFn n then "projection"
    else if getReducibilityStatusCore env n matches .reducible then "abbrev"
    else "def"

/-! ### Every module, in import groups

As `scripts/axioms.sh` does: every file `Lib.lean` and `Lib/**/*.lean` is loaded, not only the
import closure of the library's root. Modules that cannot share one environment go to separate
import groups: two modules clash when they define one name with constants that an import does
not merge, and each module goes to the first group in which no module of its import closure
clashes with one of the group's. The package's modules form one group: the axiom gate loads them
into one environment and fails on a name that two of them define (except an equation lemma
realized again), and the programs' `main`s other than `Interp`'s are in root modules outside the
libraries. -/

/-- The modules of the files `<lib>.lean` and `<lib>/**/*.lean` below the package root (the
current directory). -/
def modulesOf (lib : Name) : IO (Array Name) := do
  let base := System.mkFilePath (lib.components.map toString)
  let mut out := #[]
  if ← (base.addExtension "lean").pathExists then out := out.push lib
  if ← base.isDir then
    for p in ← base.walkDir do
      if p.extension == some "lean" then
        out := out.push ((p.withExtension "").components.foldl (fun n c => n.str c) .anonymous)
  return out.qsort (·.toString < ·.toString)

/-- A module's direct imports and its constants, read from its `.olean`. -/
structure ModInfo where
  imports : Array Name
  names : Array Name
  consts : Array ConstantInfo

/-- Every module of the import closure of `roots`. The files stay mapped until the process ends. -/
def readClosure (roots : Array Name) : IO (Std.HashMap Name ModInfo) := do
  let mut infos : Std.HashMap Name ModInfo := {}
  let mut todo := roots
  repeat
    let some m := todo.back? | break
    todo := todo.pop
    unless infos.contains m do
      let (d, _) ← readModuleData (← findOLean m)
      let imps := d.imports.map (·.module)
      infos := infos.insert m { imports := imps, names := d.constNames, consts := d.constants }
      todo := todo ++ imps
  return infos

/-- Whether `ty` is a proposition, cheaply: `∀ ..., p xs...` with `p : ∀ args..., Prop`. -/
def propCheap (find? : Name → Option ConstantInfo) (ty : Expr) : Bool := Id.run do
  let mut ty := ty
  while ty.isForall do
    let .forallE (body := body) .. := ty | return false
    ty := body
  let .const n .. := ty.getAppFn | return false
  let some decl := find? n | return false
  let mut p := decl.type
  for _ in [0:ty.getAppNumArgs] do
    let .forallE (body := body) .. := p | return false
    p := body
  p.isProp

/-- Whether an import accepts `c₁` where another module defined `c₂` of the same name (Lean's
`subsumesInfo`: the same theorem realized in two modules, for instance). -/
def subsumes (find? : Name → Option ConstantInfo) (c₁ c₂ : ConstantInfo) : Bool :=
  c₁.name == c₂.name && c₁.type == c₂.type && c₁.levelParams == c₂.levelParams &&
    match c₁, c₂ with
    | .thmInfo t₁, .thmInfo t₂ => t₁.all == t₂.all
    | .thmInfo t₁, .axiomInfo a₂ => t₁.all == [a₂.name] && !a₂.isUnsafe
    | .axiomInfo a₁, .axiomInfo a₂ =>
      a₁.isUnsafe == a₂.isUnsafe && propCheap find? a₁.type
    | _, _ => false

/-- The modules among `clashing` in the import closure of `m` (`m` included), memoized. -/
partial def reach (infos : Std.HashMap Name ModInfo) (clashing : Std.HashSet Name) (m : Name) :
    StateM (Std.HashMap Name (Array Name)) (Array Name) := do
  if let some r := (← get)[m]? then return r
  let mut r : Array Name := if clashing.contains m then #[m] else #[]
  for i in (infos.getD m ⟨#[], #[], #[]⟩).imports do
    for x in ← reach infos clashing i do
      unless r.contains x do r := r.push x
  modify (·.insert m r)
  return r

/-- `want` split into import groups. Throws when a module has no `.olean`. -/
def importGroups (want : Array Name) : IO (Array (Array Name)) := do
  let mut missing : Array Name := #[]
  for m in want do
    let ok ← try (← findOLean m).pathExists catch _ => pure false
    unless ok do missing := missing.push m
  unless missing.isEmpty do
    throw <| IO.userError s!"no .olean for {missing.size} modules, build them first: {missing.toList}"
  let infos ← readClosure want
  let mut owner : Std.HashMap Name (Name × ConstantInfo) := {}
  let mut dups : Std.HashMap Name (Array (Name × ConstantInfo)) := {}
  for (m, info) in infos do
    for c in info.names, ci in info.consts do
      match owner[c]? with
      | none => owner := owner.insert c (m, ci)
      | some first => dups := dups.insert c ((dups.getD c #[first]).push (m, ci))
  let find? (n : Name) : Option ConstantInfo := owner[n]?.map (·.2)
  let mut clash : Std.HashSet (Name × Name) := {}
  for (_, ds) in dups do
    for (m, ci) in ds, i in [0:ds.size] do
      for (m', ci') in ds[:i] do
        if m' != m && !subsumes find? ci ci' && !subsumes find? ci' ci then
          clash := (clash.insert (m, m')).insert (m', m)
  let clashing : Std.HashSet Name := clash.fold (fun s (a, _) => s.insert a) {}
  let reaches := (want.mapM (reach infos clashing)).run' {}
  let mut groups : Array (Array Name × Array Name) := #[]
  for (w, k) in want.zip reaches do
    let fits (g : Array Name × Array Name) : Bool :=
      k.all fun a => g.2.all fun b => !clash.contains (a, b)
    match groups.findIdx? fits with
    | some i => groups := groups.modify i fun (ms, s) => (ms.push w, s ++ k.filter (!s.contains ·))
    | none => groups := groups.push (#[w], k)
  return groups.map (·.1)

/-- The environment of one import group. Throws when the import does not load one of `mods`. -/
unsafe def importGroup (mods : Array Name) : IO Environment := do
  -- each import turns initializer execution off when it ends
  enableInitializersExecution
  let env ← importModules (mods.map fun m => ({ module := m } : Import)) {} (loadExts := true)
  let lost := mods.filter (!env.header.moduleNames.contains ·)
  unless lost.isEmpty do
    throw <| IO.userError s!"import did not load {lost.toList}"
  return env

-- shared:end

/-! ## Dump -/

def visibilityOf (env : Environment) (n : Name) : String :=
  if isPrivateName n then "private" else if isProtected env n then "protected" else "public"

/-! ## A structural hash, stable across runs and modules -/

/-- An expression compared strictly (binder names included), as a cache key. -/
structure Key where
  e : Expr

instance : BEq Key := ⟨fun a b => a.e.equal b.e⟩
instance : Hashable Key := ⟨fun k => k.e.hash⟩

/-- A name as the hash sees it: without a private name's module mangling, and without the macro
scopes of a hygienic name (`x._@.<module>._hyg.<n>`), both of which name the module. -/
def hashName (n : Name) : UInt64 := hash (privateToUserName n).eraseMacroScopes.toString

partial def hashLevel : Level → UInt64
  | .zero => 11
  | .succ l => mixHash 12 (hashLevel l)
  | .max a b => mixHash 13 (mixHash (hashLevel a) (hashLevel b))
  | .imax a b => mixHash 14 (mixHash (hashLevel a) (hashLevel b))
  | .param n => mixHash 15 (hashName n)
  | .mvar _ => 16

def hashBi : BinderInfo → UInt64
  | .default => 21 | .implicit => 22 | .strictImplicit => 23 | .instImplicit => 24

partial def hashExpr (e : Expr) : StateM (Std.HashMap Key UInt64) UInt64 := do
  if let some h := (← get)[Key.mk e]? then return h
  let h ← match e with
    | .bvar i => pure (mixHash 1 (hash i))
    | .fvar id => pure (mixHash 2 (hashName id.name))
    | .mvar _ => pure 3
    | .sort l => pure (mixHash 4 (hashLevel l))
    | .const n ls => pure (mixHash 5 (ls.foldl (fun h l => mixHash h (hashLevel l)) (hashName n)))
    | .app f a => return mixHash 6 (mixHash (← hashExpr f) (← hashExpr a))
    | .lam n t b bi =>
      return mixHash 7 (mixHash (mixHash (hashName n) (hashBi bi))
        (mixHash (← hashExpr t) (← hashExpr b)))
    | .forallE n t b bi =>
      return mixHash 8 (mixHash (mixHash (hashName n) (hashBi bi))
        (mixHash (← hashExpr t) (← hashExpr b)))
    | .letE n t v b nondep =>
      return mixHash 9 (mixHash (mixHash (hashName n) (if nondep then 1 else 0))
        (mixHash (← hashExpr t) (mixHash (← hashExpr v) (← hashExpr b))))
    | .lit (.natVal v) => pure (mixHash 10 (hash v))
    | .lit (.strVal s) => pure (mixHash 17 (hash s))
    | .mdata _ e => hashExpr e
    | .proj s i e => return mixHash 18 (mixHash (hashName s) (mixHash (hash i) (← hashExpr e)))
  modify (·.insert (Key.mk e) h)
  return h

def hashOf (lps : List Name) (e : Expr) : UInt64 :=
  let h := (hashExpr e).run' {}
  lps.foldl (fun h n => mixHash h (hashName n)) (mixHash 31 h)

def hex (h : UInt64) : String :=
  let s := String.ofList (Nat.toDigits 16 h.toNat)
  "".pushn '0' (16 - s.length) ++ s

/-! ## Command line -/

structure Args where
  out : String := ""
  pp : Bool := false
  all : Bool := false
  /-- The libraries to dump. -/
  prefixes : Array Name := #[]

def parseArgs : List String → Args → Except String Args
  | [], a => if a.out.isEmpty then .error "missing <out.tsv>" else .ok a
  | "--" :: r, a => parseArgs r a
  | "--pp" :: r, a => parseArgs r { a with pp := true }
  | "--all" :: r, a => parseArgs r { a with all := true }
  | s :: r, a =>
    if s.startsWith "--" then .error s!"unknown option {s}"
    else if a.out.isEmpty then parseArgs r { a with out := s }
    else parseArgs r { a with prefixes := a.prefixes.push s.toName }

def usage : String :=
  "usage: lake env lean --run scripts/decls/Dump.lean -- <out.tsv> [--pp] [--all] [library…]"

/-- One line of the dump. -/
structure Row where
  /-- The declaration's name in the environment (mangled when private). -/
  decl : Name
  name : Name
  module : Name
  kind : String
  vis : String
  typeHash : String
  valueHash : String
  /-- The pretty-printed type, with `--pp`. -/
  pp : String := ""

def oneLine (s : String) : String :=
  " ".intercalate (s.splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty))

unsafe def run (args : List String) : IO UInt32 := do
  let a ← match parseArgs args {} with
    | .ok a => pure a
    | .error e => IO.eprintln s!"{e}\n{usage}"; return 2
  let libs := if a.prefixes.isEmpty then #[`LLVM2Lean] else a.prefixes
  initSearchPath (← findSysroot)
  -- One copy of each module: a library may sit in another's folder (`LLVM2Lean.Tests`).
  let want ← libs.foldlM (init := #[]) fun acc l => do
    return (← modulesOf l).foldl (fun acc m => if acc.contains m then acc else acc.push m) acc
  if want.isEmpty then IO.eprintln s!"no module file under {libs.toList}"; return 1
  let groups ← try importGroups want catch e => IO.eprintln s!"error: {e}"; return 1
  let opts : Options := ({} : Options).set `format.width (100000 : Nat)
  let ctx : Core.Context := {
    fileName := "<decls>"
    fileMap := default
    maxHeartbeats := 0
    options := opts }
  let mut rows : Array Row := #[]
  let mut kept : Array Name := #[]
  for mods in groups do
    let env ← try importGroup mods catch e => IO.eprintln s!"error: {e}"; return 1
    let names := env.header.moduleNames
    let mine : Std.HashSet Name := mods.foldl (·.insert ·) {}
    let written ← handWritten env mine
    let hw (n : Name) : Bool := written.contains n
    let mut grp : Array Row := #[]
    for (n, ci) in env.constants.map₁.toList do
      let some idx := env.getModuleIdxFor? n | continue
      let some m := names[idx.toNat]? | continue
      unless mine.contains m do continue
      let aux := isAux env hw n
      -- kept although the name has a generated shape: the source spells it
      if !aux && generatedShape env n then kept := kept.push (privateToUserName n)
      if aux && !a.all then continue
      let kind := if aux then "aux" else kindOf env n ci
      let valueHash := match ci with
        | .defnInfo d => if kind == "theorem" then "-" else hex (hashOf [] d.value)
        | _ => "-"
      grp := grp.push {
        decl := n, name := privateToUserName n, module := m, kind, vis := visibilityOf env n,
        typeHash := hex (hashOf ci.levelParams ci.type), valueHash }
    if a.pp then
      let act : MetaM (Array Row) := grp.mapM fun r => do
        let some ci := (← getEnv).find? r.decl | return r
        let f ← try PrettyPrinter.ppExpr ci.type catch _ => pure (format "<pp failed>")
        return { r with pp := oneLine (toString f) }
      grp := (← act.toIO ctx { env }).1
    rows := rows ++ grp
  rows := rows.qsort fun r s =>
    r.module.toString < s.module.toString ||
      (r.module == s.module && r.name.toString < s.name.toString)
  let h ← IO.FS.Handle.mk a.out .write
  h.putStrLn "#name\tmodule\tkind\tvisibility\ttype_hash\tvalue_hash"
  for r in rows do
    h.putStrLn s!"{r.name}\t{r.module}\t{r.kind}\t{r.vis}\t{r.typeHash}\t{r.valueHash}"
  h.flush
  IO.println (s!"{rows.size} declarations of {want.size} modules of {libs.toList} " ++
    s!"({groups.size} import group{if groups.size == 1 then "" else "s"}) written to {a.out}")
  unless kept.isEmpty do
    IO.println (s!"{kept.size} hand-written declarations with a generated-looking name kept: " ++
      s!"{kept.toList.take 10}")
  if a.pp then
    let ppOut ← IO.FS.Handle.mk (a.out ++ ".pp") .write
    for r in rows do ppOut.putStrLn s!"{r.name}\t{r.module}\t{r.pp}"
    ppOut.flush
    IO.println s!"pretty-printed types written to {a.out}.pp"
  return 0

end DeclDump

unsafe def main (args : List String) : IO UInt32 := DeclDump.run args
