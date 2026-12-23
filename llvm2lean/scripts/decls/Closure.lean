import Lean

/-!
# Dead-code closure

Computes the constants reachable from a set of roots, through the constants used in types and
values, and classifies every declaration of the library (`LLVM2Lean` by default):

    lake env lean --run scripts/decls/Closure.lean -- <roots-file> <out.tsv> [options]

- **dead**: no root reaches it;
- **tests-only**: only `tests` roots reach it (the test suite keeps it looking used);
- **live**: some other root reaches it.

`<out.tsv>` has one line per declaration of the library: name, module, area, kind, status, and
`via`, the root directives whose closure contains it (`tests` excluded). `<out.tsv>.md` holds the
summary tables, also printed.

## Edges

From a constant to:
- every constant in its type and value (definitions, theorems, opaque constants), structures
  read by a projection included;
- every constant whose full name a definition's body builds as a `Name` literal (a quoted name,
  or an identifier in a syntax quotation, which keeps its resolved name): this is how a
  `macro_rules` or an elaborator names a lemma;
- for an inductive type: its constructors, recursors and projections, and back;
- the other members of a mutual block;
- the implementation of a `partial` or `implemented_by` definition, and back;
- every constant its source names, read from the `.ilean` files (the reference's parent
  declaration): a lemma `simp only` uses by `rfl`, or a definition `unfold` or `decide` goes
  through, leaves no constant in the proof term. `--no-refs` drops these edges.

Auxiliary declarations Lean generates (equation lemmas, matchers, `_proof_n`, recursors…) are
nodes of the graph but are not listed.

The modules are every file of the library and of the module prefixes the directives name
(`Lib.lean`, `Lib/**/*.lean`), loaded as `scripts/axioms.sh` loads them, in one environment for the
package (modules that cannot share one would go to separate import groups); a module with no
`.olean` or `.ilean` stops the run. A constant name that several groups define is one node.

## Roots file

One directive per line; `#` starts a comment. Each directive kind can be switched off from the
command line with `--no-<kind>`.

- `tests <module-prefix>`: every declaration of the modules under the prefix, and every constant
  their `.ilean` files reference (so `example`, `#eval` and `#guard` count). The closure of these
  roots alone is what "tests-only" means.
- `module <module-prefix>`: the same, for a real consumer (benchmark proofs, the interpreter).
- `instances`: every instance of the library.
- `attrs [except a b …]`: every declaration of the library carrying an attribute, read from the
  declaration's header (`@[…]`), from `attribute […] x` commands, and from the simp sets, the
  `spec` sets and the label attributes of the environment. The listed attributes do not make a
  root.
- `meta`: every macro, elaborator, parser and unexpander of the library (by type).
- `family <glob>`: declarations whose last name component matches the glob (one `*`), for lemma
  families a tactic looks up by a computed name.
- `cites <path> [max <n>]`: declarations the manual cites, in the file at `<path>` or in every
  `.lean` file under the directory (`<path>` relative to the package root): the names in its code
  spans (backquotes, fenced blocks included) and the full name of each `{name X}` role. A cited
  name matches every declaration whose name ends with it (`Graph.co_of_rf_sc` matches
  `X.Graph.co_of_rf_sc` for every namespace `X`). One-character names are skipped, and so is a
  bare name (no dot) that matches more than `n` declarations (default 5: `step`, `run`, `mk`).
- `name <Full.Name>` (or `name Prefix.*`): one declaration, or a namespace.

## Options

- `--no-<kind>`: ignore every directive of that kind (`--no-tests`, `--no-attrs`, …);
- `--no-refs`: follow only the constants of terms, not the names the sources write;
- `--scope <prefix>`: the library to classify (default `LLVM2Lean`, without the modules of the
  directives' libraries inside it, such as `LLVM2Lean.Tests` and `LLVM2Lean.Kit`);
- `--cites <path>`: read this file or directory for the `cites` directives instead of the one they
  name (`--no-cites` drops them);
- `--quiet`: print only the summary.
-/

open Lean Meta

namespace DeclClosure

/-! ## Shared with `Dump.lean` -/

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

/-! ## Text helpers -/

def isPrefixStr (p s : String) : Bool := p.toList.isPrefixOf s.toList
def isSuffixStr (p s : String) : Bool := p.toList.reverse.isPrefixOf s.toList.reverse

/-- Glob with at most one `*`. -/
def globMatch (g s : String) : Bool :=
  match g.splitOn "*" with
  | [a] => a == s
  | [a, b] => isPrefixStr a s && isSuffixStr b s && a.length + b.length ≤ s.length
  | _ => false

/-- Identifier tokens (dotted) of a string. -/
def identTokens (s : String) : Array String := Id.run do
  let mut out := #[]
  let mut cur : List Char := []
  for c in s.toList ++ [' '] do
    if isIdRest c || c == '.' || c == '«' || c == '»' then cur := c :: cur
    else
      if !cur.isEmpty then
        let t := String.ofList (cur.reverse.dropWhile (· == '.') |>.reverse.dropWhile (· == '.')).reverse
        if !t.isEmpty then out := out.push t
        cur := []
  return out

/-- The code spans of a markdown or Verso text, as markdown reads them: a run of `k` backquotes
opens a span that the next run of exactly `k` closes, so a fenced block is one span, and so is
``a `b` c``; a run that nothing closes is text. -/
def backquoted (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  -- the runs of backquotes: start and length
  let mut runs : Array (Nat × Nat) := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '`' then
      let mut j := i
      while j < cs.size && cs[j]! == '`' do j := j + 1
      runs := runs.push (i, j - i)
      i := j
    else i := i + 1
  let mut out := #[]
  let mut r := 0
  while r < runs.size do
    let (st, k) := runs[r]!
    let mut m := r + 1
    while m < runs.size && runs[m]!.2 != k do m := m + 1
    if h : m < runs.size then
      out := out.push (String.ofList (cs.extract (st + k) runs[m].1).toList)
      r := m + 1
    else r := r + 1
  return out

/-- The arguments of the `{name X}` roles of a Verso text: the full names it cites. -/
def nameRoleArgs (s : String) : Array String :=
  ((s.splitOn "{name ").drop 1).toArray.map fun p => (p.splitOn "}").headD ""

/-- Attribute names of the `@[…]` lists in a text. -/
def attrNamesIn (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let mut out := #[]
  let mut i := 0
  while i + 1 < cs.size do
    if cs[i]! == '@' && cs[i+1]! == '[' then
      -- read to the matching `]`, splitting at depth-0 commas
      let mut depth := 0
      let mut j := i + 2
      let mut entry : List Char := []
      let mut entries : Array String := #[]
      while j < cs.size do
        let c := cs[j]!
        if (c == ']' || c == ')') && depth == 0 then break
        if c == '(' || c == '[' then depth := depth + 1
        if (c == ')' || c == ']') && depth > 0 then depth := depth - 1
        if c == ',' && depth == 0 then entries := entries.push (String.ofList entry.reverse); entry := []
        else entry := c :: entry
        j := j + 1
      entries := entries.push (String.ofList entry.reverse)
      for e in entries do
        let toks := identTokens e |>.filter (· ∉ ["local", "scoped"])
        if let some t := toks[0]? then out := out.push t
      i := j
    else i := i + 1
  return out

/-! ## Name literals in definitions' bodies -/

partial def nameLit? (e : Expr) : Option Name :=
  let str? : Expr → Option String := fun e => match e.consumeMData with
    | .lit (.strVal s) => some s
    | _ => none
  let args := e.getAppArgs
  match e.getAppFn.consumeMData with
  | .const ``Name.anonymous _ => if args.isEmpty then some .anonymous else none
  | .const ``Name.str _ | .const ``Name.mkStr _ =>
    if h : args.size = 2 then do return (← nameLit? args[0]).str (← str? args[1]) else none
  | .const c _ =>
    match c with
    | ``Name.mkStr1 | ``Name.mkStr2 | ``Name.mkStr3 | ``Name.mkStr4 | ``Name.mkStr5
    | ``Name.mkStr6 | ``Name.mkStr7 | ``Name.mkStr8 =>
      args.foldlM (init := Name.anonymous) fun n a => return n.str (← str? a)
    | _ => none
  | _ => none

/-- The functions a `Name` literal is built with. -/
def nameCtors : List Name :=
  [``Name.str, ``Name.mkStr, ``Name.mkStr1, ``Name.mkStr2, ``Name.mkStr3, ``Name.mkStr4,
   ``Name.mkStr5, ``Name.mkStr6, ``Name.mkStr7, ``Name.mkStr8]

/-- An expression compared strictly, as a visited-set key. -/
structure Key where
  e : Expr
instance : BEq Key := ⟨fun a b => a.e.equal b.e⟩
instance : Hashable Key := ⟨fun k => k.e.hash⟩

/-- The full names built as `Name` literals in `e`. -/
partial def nameLits (e : Expr) : Array Name :=
  let rec go (e : Expr) : StateM (Std.HashSet Key × Array Name) Unit := do
    if (← get).1.contains ⟨e⟩ then return
    modify fun (v, ns) => (v.insert ⟨e⟩, ns)
    if e.isApp || e.isConst then
      if let some n := nameLit? e then
        if !n.isAnonymous then modify fun (v, ns) => (v, ns.push n)
        return
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b => go b
    | .proj _ _ b => go b
    | _ => pure ()
  ((go e).run ({}, #[])).2.2

/-- Constants used by `e`; with `withProj`, structures read through a projection too
(`foldConsts` does not report `Expr.proj`). Proofs are scanned without it: the walk is slow on
large proof terms, and a structure a proof projects out of is in the type of something it uses. -/
def usedConsts (e : Expr) (withProj := true) : Array Name :=
  let consts := (e.foldConsts #[] fun n acc => acc.push n)
  if !withProj then consts else
  let structs := Id.run do
    let mut out : Array Name := #[]
    let mut todo : List Expr := [e]
    let mut seen : Std.HashSet Key := {}
    while !todo.isEmpty do
      match todo with
      | [] => break
      | x :: rest =>
        todo := rest
        if seen.contains ⟨x⟩ then continue
        seen := seen.insert ⟨x⟩
        match x with
        | .proj s _ b => out := out.push s; todo := b :: todo
        | .app f a => todo := f :: a :: todo
        | .lam _ t b _ | .forallE _ t b _ => todo := t :: b :: todo
        | .letE _ t v b _ => todo := t :: v :: b :: todo
        | .mdata _ b => todo := b :: todo
        | _ => pure ()
    return out
  consts ++ structs

/-! ## Roots file -/

structure Directive where
  kind : String
  arg : String
  /-- The label of the directive in the `via` column. -/
  label : String

def parseRoots (text : String) : Except String (Array Directive) := do
  let mut out := #[]
  for (raw, i) in text.splitOn "\n" |>.zipIdx do
    let line := (raw.splitOn "#").head!.trimAscii.toString
    if line.isEmpty then continue
    let ws := line.splitOn " " |>.filter (!·.isEmpty)
    let kind := ws.head!
    let arg := " ".intercalate ws.tail
    unless ["tests", "module", "instances", "attrs", "meta", "family", "cites", "name"].contains kind do
      throw s!"roots file line {i+1}: unknown directive `{kind}`"
    let label := match kind with
      | "tests" | "module" | "name" | "family" => s!"{kind}:{arg}"
      | _ => kind
    out := out.push { kind, arg, label }
  return out

/-! ## Main -/

structure Args where
  roots : String := ""
  out : String := ""
  off : Array String := #[]
  scope : Name := `LLVM2Lean
  quiet : Bool := false
  /-- Overrides the path of every `cites` directive. -/
  cites : Option String := none

def parseArgs : List String → Args → Except String Args
  | [], a => if a.out.isEmpty then .error "missing <roots-file> <out.tsv>" else .ok a
  | "--" :: r, a => parseArgs r a
  | "--quiet" :: r, a => parseArgs r { a with quiet := true }
  | "--scope" :: p :: r, a => parseArgs r { a with scope := p.toName }
  | "--cites" :: f :: r, a => parseArgs r { a with cites := some f }
  | s :: r, a =>
    if isPrefixStr "--no-" s then parseArgs r { a with off := a.off.push (s.drop 5).toString }
    else if isPrefixStr "--" s then .error s!"unknown option {s}"
    else if a.roots.isEmpty then parseArgs r { a with roots := s }
    else if a.out.isEmpty then parseArgs r { a with out := s }
    else .error s!"unexpected argument {s}"

def usage : String :=
  "usage: lake env lean --run scripts/decls/Closure.lean -- <roots-file> <out.tsv> " ++
  "[--no-<kind>…] [--scope <prefix>] [--cites <path>] [--quiet]"

/-- Area of a library module: its first two components below the library. -/
def areaOf (scope m : Name) : String :=
  let cs := m.components.drop scope.components.length
  "/".intercalate (cs.take 2 |>.map toString)

/-- Meta-level entry points, by the head of their type. -/
def metaTypes : List Name :=
  [``Lean.Macro, ``Lean.Elab.Tactic.Tactic, ``Lean.Elab.Term.TermElab,
   ``Lean.Elab.Command.CommandElab, ``Lean.ParserDescr, ``Lean.TrailingParserDescr,
   ``Lean.Parser.Parser, ``Lean.Parser.TrailingParser, ``Lean.PrettyPrinter.Unexpander,
   ``Lean.PrettyPrinter.Delaborator.Delab, ``Lean.Meta.Simp.Simproc, ``Lean.Meta.Simp.DSimproc]

/-- Attributes that do not make a root by default: they change how a declaration unfolds or
compiles, not whether a tactic or the elaborator uses it implicitly. -/
def defaultAttrExcept : List String :=
  ["reducible", "irreducible", "semireducible", "instance", "inline", "noinline", "macro_inline",
   "always_inline", "specialize", "nospecialize", "inherit_doc", "deprecated", "expose",
   "implemented_by", "export", "extern", "match_pattern", "nolint", "suppress_compilation",
   "local", "scoped", "computed_field", "induction_eliminator", "cases_eliminator"]

/-- A constant of a scanned module: what the closure needs of it, read in its group's
environment. -/
structure Node where
  module : Name
  aux : Bool
  kind : String
  edges : Array Name

/-- The edges of a constant read from the terms (the `.ilean` edges come later). -/
def termEdges (env : Environment) (n : Name) (ci : ConstantInfo) : Array Name := Id.run do
  let mut out := usedConsts ci.type
  match ci with
  | .defnInfo d =>
    let cs := usedConsts d.value
    -- `all`: the other definitions of a mutual block, which the kernel term may not mention
    out := out ++ cs ++ d.all.toArray
    if cs.any nameCtors.contains then
      for l in nameLits d.value do
        if env.contains l then out := out.push l
  | .thmInfo t => out := out ++ usedConsts t.value (withProj := false) ++ t.all.toArray
  | .opaqueInfo o => out := out ++ usedConsts o.value ++ o.all.toArray
  | .inductInfo i =>
    out := out ++ i.ctors.toArray ++ i.all.toArray
    out := out.push (mkRecName n) |>.push (n ++ `casesOn) |>.push (n ++ `recOn)
    if let some si := getStructureInfo? env n then
      out := out ++ si.fieldInfo.map (·.projFn)
  | .ctorInfo c => out := out.push c.induct
  | .recInfo r => out := out ++ r.all.toArray
  | _ => pure ()
  if let some impl := Compiler.getImplementedBy? env n then out := out.push impl
  let unsafeRec := Compiler.mkUnsafeRecName n
  if env.contains unsafeRec then out := out.push unsafeRec
  -- the implementation of a `partial` definition calls the others' implementations
  if let some p := Compiler.isUnsafeRecName? n then out := out.push p
  return out.filter (· != n)

/-- The attribute names in the source header of `n` (its doc comment left out). -/
def headerAttrs (lines : Array String) (r : DeclarationRanges) : Array String := Id.run do
  let l0 := r.range.pos.line; let l1 := r.selectionRange.pos.line
  let mut hdr := ""
  for l in [l0:l1+1] do
    let some t := lines[l-1]? | continue
    let t := if l == l1 then String.ofList (t.toList.take r.selectionRange.pos.column) else t
    let t := if l == l0 then String.ofList (t.toList.drop r.range.pos.column) else t
    hdr := hdr ++ t ++ "\n"
  return attrNamesIn (hdr.splitOn "-/").getLast!

unsafe def run (args : List String) : IO UInt32 := do
  let a ← match parseArgs args {} with
    | .ok a => pure a
    | .error e => IO.eprintln s!"{e}\n{usage}"; return 2
  let dirs ← match parseRoots (← IO.FS.readFile a.roots) with
    | .ok d => pure (d.filter fun d => !a.off.contains d.kind)
    | .error e => IO.eprintln e; return 2
  let say (s : String) : IO Unit := unless a.quiet do IO.println s
  let has (k : String) : Bool := dirs.any (·.kind == k)
  let excepts : List String := defaultAttrExcept ++ match dirs.find? (·.kind == "attrs") with
    | some d => match d.arg.splitOn " " |>.filter (!·.isEmpty) with
      | "except" :: xs => xs
      | _ => []
    | none => []
  /- Every module of the library and of the modules the directives name, in import groups. -/
  let libs := (#[a.scope] ++ (dirs.filter (fun d => d.kind == "tests" || d.kind == "module")
    |>.map (·.arg.toName))).foldl (fun acc l => if acc.contains l then acc else acc.push l) #[]
  initSearchPath (← findSysroot)
  let mut want : Array Name := #[]
  for l in libs do
    let ms ← modulesOf l
    if ms.isEmpty then IO.eprintln s!"error: no module file for {l}"; return 1
    for m in ms do unless want.contains m do want := want.push m
  let groups ← try importGroups want catch e => IO.eprintln s!"error: {e}"; return 1
  /- A module of the scope, but not of a directive's library inside it: the scope `LLVM2Lean`
  holds the folders of the kits, the tests and the validations. -/
  let inner := libs.filter fun l => l != a.scope && a.scope.isPrefixOf l
  let inScopeMod (m : Name) : Bool := a.scope.isPrefixOf m && !inner.any (·.isPrefixOf m)
  /- What needs an environment, group by group: the nodes and their term edges, and the roots
  read from the environment (instances, macros, attributes). -/
  let pkgDir ← IO.currentDir
  let mut nodes : Std.HashMap Name Node := {}
  let mut envRoots : Std.HashMap String (Array Name) := {}
  let mut counts : Std.HashMap String Nat := {}
  let mut srcCache : Std.HashMap Name (Array String) := {}
  let addRoot (k : String) (n : Name) (m : Std.HashMap String (Array Name)) :=
    m.insert k ((m.getD k #[]).push n)
  for mods in groups do
    let env ← try importGroup mods catch e => IO.eprintln s!"error: {e}"; return 1
    let names := env.header.moduleNames
    let mine : Std.HashSet Name := mods.foldl (·.insert ·) {}
    let written ← handWritten env mine
    let hw (n : Name) : Bool := written.contains n
    let modOf (n : Name) : Option Name := do names[(← env.getModuleIdxFor? n).toNat]?
    -- a library declaration of this group's own modules
    let ownLib (n : Name) : Bool := match modOf n with
      | some m => mine.contains m && inScopeMod m && !isAux env hw n
      | none => false
    for (n, ci) in env.constants.map₁.toList do
      let some m := modOf n | continue
      unless mine.contains m do continue
      let aux := isAux env hw n
      let nd : Node := {
        module := m
        aux
        kind := kindOf env n ci
        edges := termEdges env n ci }
      nodes := nodes.insert n nd
      unless inScopeMod m do continue
      if has "instances" && !aux && isInstanceCore env n then
        envRoots := addRoot "instances" n envRoots
      if has "meta" then
        if let .const c _ := ci.type.getAppFn then
          if metaTypes.contains c then envRoots := addRoot "meta" n envRoots
      if has "attrs" then
        let some r := declRangeExt.find? (level := .exported) env n
            <|> declRangeExt.find? (level := .server) env n | continue
        let lines ← match srcCache[m]? with
          | some ls => pure ls
          | none =>
            let path := pkgDir / (System.mkFilePath (m.components.map toString)).addExtension "lean"
            let ls ← (try IO.FS.lines path catch _ => pure #[])
            srcCache := srcCache.insert m ls
            pure ls
        for att in headerAttrs lines r do
          unless excepts.contains att do
            envRoots := addRoot "attrs" n envRoots; counts := counts.insert att (counts.getD att 0 + 1)
    if has "attrs" then
      -- simp sets, `spec` sets and label attributes of the environment
      for (attr, ext) in (← simpExtensionMapRef.get).toList do
        if excepts.contains attr.toString then continue
        let st := ext.getState env
        -- generated simp lemmas (`injEq`, equation lemmas) follow their parent
        for o in st.lemmaNames.toList do
          if let .decl n .. := o then
            if ownLib n then
              envRoots := addRoot "attrs" n envRoots
              counts := counts.insert s!"{attr}*" (counts.getD s!"{attr}*" 0 + 1)
        for n in st.toUnfold.toList do
          if ownLib n then envRoots := addRoot "attrs" n envRoots
      -- `@[spec]`, stored by the two verification-condition generators of the core library; a
      -- command can attach it to the declarations it generates, out of the header scan's sight.
      unless excepts.contains "spec" do
        let legacy := (Elab.Tactic.Do.SpecAttr.specAttr.getState env).specs.values.filterMap
          fun t => match t.proof with | .global n => some n | _ => none
        let current := (Elab.Tactic.VCGen.SpecAttr.specAttr.getState env).specs.values.filterMap
          fun t => match t.proof with | .global n => some n | _ => none
        for n in legacy ++ current do
          if ownLib n then
            envRoots := addRoot "attrs" n envRoots
            counts := counts.insert "spec*" (counts.getD "spec*" 0 + 1)
      for (attr, ext) in (← labelExtensionMapRef.get).toList do
        if excepts.contains attr.toString then continue
        for n in ext.getState env do
          if ownLib n then
            envRoots := addRoot "attrs" n envRoots
            counts := counts.insert s!"{attr}*" (counts.getD s!"{attr}*" 0 + 1)
  /- Indexes over every node. -/
  let mut byStr : Std.HashMap String Name := {}
  let mut byLast : Std.HashMap String (Array Name) := {}
  for (n, nd) in nodes do
    byStr := byStr.insert n.toString n
    if inScopeMod nd.module && !nd.aux then
      if let .str _ s := privateToUserName n then
        byLast := byLast.insert s ((byLast.getD s #[]).push n)
  let library := nodes.fold (init := #[]) fun acc n nd =>
    if inScopeMod nd.module && !nd.aux then acc.push n else acc
  say (s!"{nodes.size} constants of {want.size} modules ({groups.size} import " ++
    s!"group{if groups.size == 1 then "" else "s"}), {library.size} declarations in {a.scope}")
  /- The `.ilean` files: every constant each module names, and who names it. -/
  let mut refsOfModule : Std.HashMap Name (Array Name) := {}
  let mut srcEdges : Std.HashMap Name (Array Name) := {}
  let mut missing : Array Name := #[]
  let mut nSrc := 0
  for m in want do
    let olean ← try findOLean m catch _ => missing := missing.push m; continue
    let il ← try Server.Ilean.load (olean.withExtension "ilean")
      catch _ => missing := missing.push m; continue
    let mut refs := #[]
    for (ident, info) in il.references do
      let .const _ s := ident | continue
      let some target := byStr[s]? | continue
      refs := refs.push target
      unless a.off.contains "refs" do
        for loc in info.usages do
          let some ps := loc.parentDecl? | continue
          let some parent := byStr[ps]? | continue
          if parent != target then
            srcEdges := srcEdges.insert parent ((srcEdges.getD parent #[]).push target)
            nSrc := nSrc + 1
    refsOfModule := refsOfModule.insert m refs
  unless missing.isEmpty do
    IO.eprintln s!"error: no readable .ilean for {missing.size} modules: {missing.toList}"
    return 1
  say s!"{refsOfModule.size} .ilean files read, {nSrc} source references between declarations"
  /- Reachability. -/
  let edgesOf (n : Name) : Array Name := match nodes[n]? with
    | some nd => (nd.edges ++ srcEdges.getD n #[]).filter fun m => m != n && nodes.contains m
    | none => #[]
  let closure (roots : Array Name) : Std.HashSet Name := Id.run do
    let mut seen : Std.HashSet Name := {}
    let mut todo := roots.toList
    while true do
      match todo with
      | [] => break
      | n :: rest =>
        todo := rest
        if seen.contains n then continue
        seen := seen.insert n
        for m in edgesOf n do
          unless seen.contains m do todo := m :: todo
    return seen
  /- Roots, per directive. -/
  let mut rootsOf : Array (Directive × Array Name) := #[]
  for d in dirs do
    let mut rs : Array Name := #[]
    let mut note := ""
    match d.kind with
    | "tests" | "module" =>
      let p := d.arg.toName
      let ms := want.filter (p.isPrefixOf ·)
      rs := nodes.fold (init := #[]) fun acc n nd => if p.isPrefixOf nd.module then acc.push n else acc
      let mut refs := 0
      for m in ms do
        let r := refsOfModule.getD m #[]
        rs := rs ++ r; refs := refs + r.size
      note := s!"{ms.size} modules, {refs} references from .ilean"
    | "instances" | "meta" => rs := envRoots.getD d.kind #[]
    | "attrs" =>
      rs := envRoots.getD "attrs" #[]
      -- `attribute […] x y` commands: a cited name matches the library declarations ending with it.
      for (_, lines) in srcCache.toList do
        for line in lines do
          let t := line.trimAscii.toString
          let t := if isPrefixStr "local " t then (t.drop 6).toString else t
          let t := if isPrefixStr "scoped " t then (t.drop 7).toString else t
          unless isPrefixStr "attribute [" t do continue
          let body := (t.drop "attribute [".length).toString
          let parts := body.splitOn "]"
          let ats := attrNamesIn ("@[" ++ parts.head! ++ "]")
            |>.filter (!excepts.contains ·)
          if ats.isEmpty then continue
          let names := identTokens ("]".intercalate parts.tail)
          for tok in names do
            let cs := tok.toName.components
            let some (.str _ last) := cs.getLast? | continue
            for n in byLast.getD last #[] do
              if (privateToUserName n).components.reverse.take cs.length == cs.reverse then
                rs := rs.push n
                for att in ats do counts := counts.insert att (counts.getD att 0 + 1)
      let cs := counts.toList.toArray.qsort (fun x y => x.2 > y.2)
      note := s!"by attribute (* = from the environment): {cs.toList.map fun (k, v) => s!"{k} {v}"}"
    | "family" =>
      rs := library.filter fun n => match privateToUserName n with
        | .str _ s => globMatch d.arg s
        | _ => false
    | "cites" =>
      let ws := d.arg.splitOn " " |>.filter (!·.isEmpty)
      let path : System.FilePath := a.cites.getD (ws.headD "")
      -- a bare name matching more declarations than this is ambiguous, and skipped
      let maxBare := match ws.drop 1 with
        | ["max", k] => k.toNat?.getD 5
        | _ => 5
      let files ← if (← path.isDir) then
          pure ((← path.walkDir).filter (·.extension == some "lean"))
        else pure #[path]
      let mut toks : Std.HashSet String := {}
      for f in files do
        let text ← try IO.FS.readFile f catch _ =>
          IO.eprintln s!"cannot read {f} (pass --cites <path>, or --no-cites)"; return 2
        for span in backquoted text ++ nameRoleArgs text do
          for t in identTokens span do toks := toks.insert t
      let mut hit := 0
      let mut skipped : Array (String × Nat) := #[]
      for tok in toks do
        let cs := tok.toName.components
        let some (.str _ last) := cs.getLast? | continue
        if last.length ≤ 1 then continue
        let ms := (byLast.getD last #[]).filter fun n =>
          (privateToUserName n).components.reverse.take cs.length == cs.reverse
        if cs.length == 1 && ms.size > maxBare then skipped := skipped.push (tok, ms.size); continue
        rs := rs ++ ms
        if ms.size > 0 then hit := hit + 1
      let widest := skipped.qsort (fun x y => x.2 > y.2) |>.toList.take 12
      note := s!"{files.size} files, {toks.size} cited tokens, {hit} matching; " ++
        s!"{skipped.size} bare names skipped " ++
        s!"as ambiguous (more than {maxBare} matches), e.g. " ++
        ", ".intercalate (widest.map fun (t, k) => s!"{t} {k}")
    | "name" =>
      if isSuffixStr ".*" d.arg then
        let p := (d.arg.dropEnd 2).toString.toName
        rs := nodes.fold (init := #[]) fun acc n _ => if p.isPrefixOf n then acc.push n else acc
      else
        let n := d.arg.toName
        if nodes.contains n then rs := #[n] else IO.eprintln s!"name not found: {d.arg}"
    | _ => pure ()
    say s!"roots {d.label}: {rs.size}{if note.isEmpty then "" else s!" ({note})"}"
    rootsOf := rootsOf.push (d, rs)
  /- Closures. -/
  let allRoots := rootsOf.foldl (fun acc (_, rs) => acc ++ rs) #[]
  let nonTestRoots := rootsOf.foldl (fun acc (d, rs) => if d.kind == "tests" then acc else acc ++ rs) #[]
  let reachAll := closure allRoots
  let reachNonTest := closure nonTestRoots
  let mut via : Std.HashMap Name (Array String) := {}
  for (d, rs) in rootsOf do
    if d.kind == "tests" then continue
    let r := closure rs
    for n in library do
      if r.contains n then via := via.insert n ((via.getD n #[]).push d.label)
  /- Classify and write. -/
  let mut rows : Array (String × String × String × String × String × String) := #[]
  let mut stats : Std.HashMap (String × String) (Nat × Nat × Nat) := {}
  for n in library do
    let some nd := nodes[n]? | continue
    let status := if reachNonTest.contains n then "live"
      else if reachAll.contains n then "tests-only" else "dead"
    let area := areaOf a.scope nd.module
    let v := ",".intercalate (via.getD n #[]).toList
    rows := rows.push ((privateToUserName n).toString, nd.module.toString, area, nd.kind, status,
      if v.isEmpty then "-" else v)
    let group := match nd.kind with
      | "theorem" => "theorem"
      | "def" | "abbrev" | "opaque" => "def"
      | "inductive" | "structure" | "class" => "type"
      | _ => "other"
    let (d, t, l) := stats.getD (area, group) (0, 0, 0)
    stats := stats.insert (area, group) <| match status with
      | "dead" => (d + 1, t, l) | "tests-only" => (d, t + 1, l) | _ => (d, t, l + 1)
  rows := rows.qsort fun x y => x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.1 < y.1)
  let h ← IO.FS.Handle.mk a.out .write
  h.putStrLn "#name\tmodule\tarea\tkind\tstatus\tvia"
  for (n, m, ar, k, s, v) in rows do h.putStrLn s!"{n}\t{m}\t{ar}\t{k}\t{s}\t{v}"
  h.flush
  -- Summary: per area, dead / tests-only / live by group.
  let areas := (stats.toList.map (·.1.1)).eraseDups.toArray.qsort (· < ·)
  let groups := ["theorem", "def", "type", "other"]
  let mut md := s!"Roots: {", ".intercalate (rootsOf.toList.map fun (d, rs) => s!"{d.label} ({rs.size})")}" ++
    s!"{if a.off.isEmpty then "" else s!"; switched off: {a.off.toList}"}\n\n"
  md := md ++ "Each cell is dead / tests-only / live.\n\n| area | " ++
    " | ".intercalate groups ++ " | total |\n|---|" ++ String.join (groups.map fun _ => "---|") ++ "---|\n"
  let mut tot : Std.HashMap String (Nat × Nat × Nat) := {}
  for ar in areas do
    let mut line := s!"| {if ar.isEmpty then "(root)" else ar} |"
    let mut sum := (0, 0, 0)
    for g in groups do
      let (d, t, l) := stats.getD (ar, g) (0, 0, 0)
      line := line ++ s!" {d} / {t} / {l} |"
      sum := (sum.1 + d, sum.2.1 + t, sum.2.2 + l)
      let (d', t', l') := tot.getD g (0, 0, 0)
      tot := tot.insert g (d' + d, t' + t, l' + l)
    md := md ++ line ++ s!" {sum.1} / {sum.2.1} / {sum.2.2} |\n"
  let mut line := "| **total** |"
  let mut sum := (0, 0, 0)
  for g in groups do
    let (d, t, l) := tot.getD g (0, 0, 0)
    line := line ++ s!" {d} / {t} / {l} |"
    sum := (sum.1 + d, sum.2.1 + t, sum.2.2 + l)
  md := md ++ line ++ s!" {sum.1} / {sum.2.1} / {sum.2.2} |\n"
  IO.FS.writeFile (a.out ++ ".md") md
  IO.println md
  IO.println s!"written: {a.out} ({rows.size} declarations), {a.out}.md"
  return 0

end DeclClosure

unsafe def main (args : List String) : IO UInt32 := DeclClosure.run args
