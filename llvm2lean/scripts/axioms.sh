#!/bin/sh
# Axiom gate (docs: limits, "Compiler-trusting tactics and the axiom gate"): every constant defined
# in the modules of the requested libraries may depend only on Lean's standard axioms (propext,
# Classical.choice, Quot.sound). "Every constant" means theorems, definitions, opaques, instances,
# inductives and their constructors and recursors, axioms, including private and internal
# (auxiliary) names. The modules of a library are its root module (its `roots` in lakefile.toml,
# else its name) and the modules below it (`LLVM2Lean.Kit`, `LLVM2Lean.Kit.*`), but those of a
# library whose root is below it (`LLVM2Lean`'s are not `LLVM2Lean.Tests.*`, the tests'); a constant
# belongs to them by its module, whatever its name. The gate loads every module whose file is the
# root's or under its folder, not only the root's import closure, so a module that only
# Tests import is checked too. `sorryAx` and any other axiom are offenders:
# a declared `axiom`, and the auxiliary axioms that `native_decide` and `bv_decide` add in Lean
# v4.35.0 (`<decl>._native.native_decide.ax_1_1`, `<decl>._native.bv_decide.ax_1_5`). A
# `native_decide` inside an `example` leaves no constant, so the gate cannot see it.
#
# One environment. Every module of the file list, with its import closure, is one environment:
# a name that two modules define fails the gate, unless both are the package's and define the
# same theorem with the same proof, or unless the name is an equation lemma that Lean generates
# for a definition (`f.eq_def`, `f.eq_<n>`, also of a toolchain definition), which each module
# unfolding `f` may realize again, with the same statement. So each name is one constant, and
# two programs' `main`s cannot both be in the libraries: an executable's root module outside
# them only calls a library function (below).
# The gate imports the toolchain's modules of the closure and replays the first copy of every
# constant of the package through the kernel over them (`Kernel.Environment.replay`), so a
# declaration added without the kernel's check (`debug.skipKernelTC`) fails it; each other copy
# of an equation lemma goes through the kernel on its own. It collects the axioms of the
# package's constants, those copies included, by walking the replayed constants; only the
# toolchain's are read from its .olean files, and a constant found in neither fails.
#
# One exception (lakefile.toml, docs: limits, "Compiler-trusting tactics and the axiom gate"): a
# constant of the libraries of BV_DECIDE_LIBS (BenchProofs and CaseStudies, the user-level proofs of
# bench/ and of the validation campaign, LLVM2Lean.Tests.Bench and LLVM2Lean.Tests.CaseStudies) may
# also use the `bv_decide` certificates of BV_DECIDE_CERTIFICATES, a reviewed list (below). The kits
# ProofKit and LLVMKit, with their tests, are libraries, not user proofs: they are not in
# BV_DECIDE_LIBS, so a `bv_decide` proof there fails the gate (no kit tactic emits `bv_decide`).
# Each axiom of those libraries is judged on its own, as a certificate: listed,
# and what `bv_decide` builds, whatever its name: an axiom
# `@Eq Bool (Std.Tactic.BVDecide.Reflect.verifyBVExpr E C) true` with no universe parameter, where
# `E : BVLogicalExpr` and `C : String` are definitions of its module whose values name toolchain
# constants only, and `verifyBVExpr E C`, compiled and run again by the gate over the toolchain
# alone, gives `true`. Nothing else is allowed there: a `sorry`, a `native_decide`, a declared axiom
# or an unlisted certificate still fails it, and so does a listed certificate that is not an
# accepted one of the libraries.
#
# Executable roots: the root module of each `lean_exe` of lakefile.toml outside the requested
# libraries (read with Python's `tomllib`; Lake's default root is the executable's name) is
# checked in an environment of its own: the modules of its closure that the gate replayed and the
# toolchain's are imported, its constants are replayed through the kernel, and each may use only
# the standard axioms. As a style rule, a root stays a few lines that call a library function: at
# most ROOT_LINES non-empty lines.
#
# Prints the offenders and exits 1 if any, if a name is defined twice, if the kernel rejects a
# replayed constant, if a module of the file list was not loaded, if an executable root fails its
# check or its style rule, or if no constant was checked; else prints the counts per kind and
# exits 0.
#
#   sh scripts/axioms.sh [Lib ...]   (default: the side libraries and their tests, ProofKit
#                                    ProofKitTests FrameWrap FrameWrapTests, then LLVM2Lean Tests Validations BenchProofs LLVMKit
#                                    LLVMKitTests CaseStudies Interp, in dependency order;
#                                    builds the libraries and every module of each first)
#   sh scripts/axioms.sh --self-test   gate temporary modules (no build) and executable roots;
#                                      every case but the controls must fail for its planted
#                                      reason (the cases are listed in self_test)
set -u
cd "$(dirname "$0")/.." || exit 2
ROOT_LINES=8

# modules DIR ROOT...: the module of each file DIR/ROOT.lean and DIR/ROOT/**/*.lean, one per line.
# (sh has no local variables: the helpers' variables start with an underscore.)
modules() {
  _mdir=$1; shift
  for _r in "$@"; do
    [ -f "$_mdir/$_r.lean" ] && echo "$_r"
    [ -d "$_mdir/$_r" ] && (cd "$_mdir" && find "$_r" -name '*.lean' | sort \
      | sed -e 's/\.lean$//' -e 's|/|.|g')
  done
}

# lake_py DIR WHAT LIB...: read DIR/lakefile.toml with Python's `tomllib`, one name per line. A
# library's root is its `roots` (one root; Lake's default is the library's name), and a library not
# in the file has its name as its root. WHAT is
#   roots    the root module of each library LIB;
#   modules  the modules of each library LIB: the root's file DIR/R.lean and the files under DIR/R/,
#            but those under the root of another library of the file whose root is below R;
#   exes     the root module of each `lean_exe` (Lake's default root is the executable's name) that
#            is not a module of one of the libraries LIB.
lake_py() {
  python3 -I - "$@" <<'PY'
import os
import sys
import tomllib

d, what, libs = sys.argv[1], sys.argv[2], sys.argv[3:]
with open(f"{d}/lakefile.toml", "rb") as fh:
    lake = tomllib.load(fh)
declared = {}
for lib in lake.get("lean_lib", []):
    roots = lib.get("roots", [lib["name"]])
    if len(roots) != 1:
        sys.exit(f"axioms.sh: library {lib['name']} has {len(roots)} roots, not one")
    declared[lib["name"]] = roots[0]


def root_of(lib):
    return declared.get(lib, lib)


def under(m, r):
    return m == r or m.startswith(r + ".")


def owner(m):
    """The longest root of the file's libraries (and of `libs`) that `m` is under."""
    roots = [r for r in list(declared.values()) + [root_of(x) for x in libs] if under(m, r)]
    return max(roots, key=len) if roots else None


if what == "roots":
    for lib in libs:
        print(root_of(lib))
elif what == "modules":
    for lib in libs:
        r = root_of(lib)
        base = os.path.join(d, *r.split("."))
        mods = [r] if os.path.isfile(base + ".lean") else []
        for dp, dns, fns in os.walk(base):
            dns.sort()
            for f in sorted(fns):
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(dp, f), d)[: -len(".lean")]
                    mods.append(rel.replace(os.sep, "."))
        for m in mods:
            if owner(m) == r:
                print(m)
elif what == "exes":
    roots = [root_of(x) for x in libs]
    for exe in lake.get("lean_exe", []):
        root = exe.get("root", exe["name"])
        if not any(under(root, r) for r in roots):
            print(root)
PY
}

# exe_roots DIR LIB...: the root module of each `lean_exe` of DIR/lakefile.toml that is not in one
# of the libraries LIB, one per line.
exe_roots() { _xd=$1; shift; lake_py "$_xd" exes "$@"; }

# style_roots DIR ROOT...: each root's file has at most ROOT_LINES non-empty lines; one line per
# breach; status 1 if any.
style_roots() {
  _sdir=$1; shift
  _sbad=0
  for _root in "$@"; do
    _f="$_sdir/$(echo "$_root" | tr . /).lean"
    _n=$(grep -c '[^[:space:]]' "$_f" 2>/dev/null) || _n=0
    if [ ! -f "$_f" ]; then
      echo "error: executable root $_root: no file $_f"; _sbad=1
    elif [ "$_n" -gt "$ROOT_LINES" ]; then
      echo "error: executable root $_root has $_n lines (at most $ROOT_LINES: imports and a main" \
        "that calls a library function)"; _sbad=1
    fi
  done
  return "$_sbad"
}

# gate_source: the gate, a Lean program run as
# `lean --run Gate.lean [--bv-decide LIB]... [--certificate AXIOM]... [--exe-root MODULE]... ROOT...
#   -- MODULE...` with
# the modules' .olean files on LEAN_PATH.
gate_source() {
  cat <<'LEAN'
import Lean
open Lean

abbrev GateM := ReaderT Environment IO

instance : MonadEnv GateM where
  getEnv := read
  modifyEnv _ := pure ()

/-- A module's direct imports and its constants, read from its `.olean`; `toolchain` when the file
is under the toolchain's `lib/lean`. -/
structure ModInfo where
  imports : Array Name
  names : Array Name
  consts : Array ConstantInfo
  toolchain : Bool
deriving Inhabited

/-- Every module of the import closure of `roots` that has an `.olean`, and the modules of `roots`
that have none. The files stay mapped until the process ends. -/
def readClosure (roots : Array Name) : IO (Std.HashMap Name ModInfo × Array Name) := do
  let lib := toString ((← findSysroot) / "lib" / "lean") ++ "/"
  let mut infos : Std.HashMap Name ModInfo := {}
  let mut missing : Array Name := #[]
  let mut todo := roots
  repeat
    let some m := todo.back? | break
    todo := todo.pop
    unless infos.contains m || missing.contains m do
      let file? ← try some <$> findOLean m catch _ => pure none
      let some file := file? | missing := missing.push m; continue
      unless ← file.pathExists do
        missing := missing.push m
        continue
      let (d, _) ← readModuleData file
      let imps := d.imports.map (·.module)
      infos := infos.insert m { imports := imps, names := d.constNames, consts := d.constants,
                                toolchain := (toString file).startsWith lib }
      todo := todo ++ imps
  return (infos, missing)

/-- Post-order of the import graph from `m`: imports before importers. -/
partial def postOrder (infos : Std.HashMap Name ModInfo) (m : Name) :
    StateM (Std.HashSet Name × Array Name) Unit := do
  if (← get).1.contains m then return
  modify fun (s, o) => (s.insert m, o)
  for i in (infos.getD m default).imports do postOrder infos i
  modify fun (s, o) => (s, o.push m)

/-- Whether `a` is named as an auxiliary axiom of `bv_decide`
(`<decl>._native.bv_decide.ax_<i>_<j>`). -/
def isBvDecideAxiom : Name → Bool
  | .str (.str (.str _ "_native") "bv_decide") s => s.startsWith "ax_"
  | _ => false

/-- Whether two constants are theorems of one statement (name, universe parameters, type), with
the same proof when `proof`. -/
def sameTheorem (proof : Bool) : ConstantInfo → ConstantInfo → Bool
  | .thmInfo a, .thmInfo b =>
    a.name == b.name && a.levelParams == b.levelParams && a.type == b.type && a.all == b.all &&
      (!proof || a.value == b.value)
  | _, _ => false

/-- Whether `c` is named as an equation lemma that Lean generates for a definition `f`
(`f.eq_def`, `f.eq_<n>`): each module that unfolds `f` may realize it again, with another proof
of the same statement. -/
def isEqnLemma : Name → Bool
  | .str _ "eq_def" => true
  | .str _ s => s.length > 3 && s.startsWith "eq_" && (s.toList.drop 3).all Char.isDigit
  | _ => false

/-- The axioms that a constant depends on. A constant of the package is walked in the constants
that the kernel replayed (`find?`); a toolchain constant's axioms are those its `.olean` records
(`collectAxioms` over `base`). A constant found in neither counts as an axiom of its own, so it
fails the gate. The traversal is `Lean.collectAxioms`'s; in the one environment a name is one
constant, so the results are memoized by name. -/
partial def axiomsOf (find? : Name → Option ConstantInfo) (isPkg : Name → Bool)
    (base : Environment) (c : Name) : StateT (Std.HashMap Name NameSet) IO NameSet := do
  if let some r := (← get)[c]? then return r
  unless isPkg c do
    let r ← if base.contains c then
        pure <| ((← (collectAxioms c : GateM (Array Name)).run base).foldl (·.insert ·) {})
      else pure (({} : NameSet).insert c)
    modify (·.insert c r)
    return r
  modify (·.insert c {})  -- against cycles (an inductive type and its constructors)
  let mut r : NameSet := {}
  let mut deps : Array Name := #[]
  match find? c with
  | some (.axiomInfo v) => r := r.insert c; deps := v.type.getUsedConstants
  | some (.defnInfo v) => deps := v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => deps := v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => deps := v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => deps := v.type.getUsedConstants
  | some (.recInfo v) => deps := v.type.getUsedConstants
  | some (.inductInfo v) => deps := v.type.getUsedConstants ++ v.ctors.toArray
  | none => r := r.insert c
  for d in deps do
    for a in ← axiomsOf find? isPkg base d do r := r.insert a
  modify (·.insert c r)
  return r

/-- `verifyBVExpr e c`, compiled and run over `base`, the toolchain's modules only, as `bv_decide`
itself does (`Lean.Meta.nativeEqTrue`). -/
def recheck (base : Environment) (e c : Expr) : IO (Except String Bool) := do
  let n := `_axiomGate.recheck
  let decl := Declaration.defnDecl {
    name := n, levelParams := [], type := mkConst ``Bool, hints := .abbrev, safety := .safe
    value := mkApp2 (mkConst ``Std.Tactic.BVDecide.Reflect.verifyBVExpr) e c }
  let opts : Options := ({} : Options) |>.setBool `Elab.async false
    |>.setBool `compiler.postponeCompile false |>.setBool `compiler.relaxedMetaCheck true
  let act : CoreM Bool := do
    modifyEnv (markMeta · n)
    addAndCompile decl
    unsafe evalConst Bool n
  try
    let (b, _) ← act.toIO { fileName := "<axiom gate>", fileMap := default, options := opts }
      { env := base }
    return .ok b
  catch ex => return .error (toString ex)

/-- Why the axiom `a` of module `mod` is not a `bv_decide` certificate, if it is not one. A
certificate is an axiom `@Eq Bool (verifyBVExpr E C) true` with no universe parameter, where
`E : BVLogicalExpr` and `C : String` are definitions of `mod` whose values name toolchain
constants only, and `verifyBVExpr E C`, evaluated again, gives `true`. -/
def certificateError (find? : Name → Option ConstantInfo) (modOf : Name → Option Name)
    (isPkg : Name → Bool) (base : Environment) (mod a : Name) : IO (Option String) := do
  let shape := "its type is not `verifyBVExpr E C = true`"
  unless isBvDecideAxiom a do return some "not named as a bv_decide certificate"
  let some (.axiomInfo v) := find? a | return some "not an axiom"
  unless v.levelParams.isEmpty && !v.isUnsafe do return some "universe parameters or unsafe"
  let .app (.app (.app (.const ``Eq [u]) (.const ``Bool [])) lhs) (.const ``Bool.true []) := v.type
    | return some shape
  let .app (.app (.const ``Std.Tactic.BVDecide.Reflect.verifyBVExpr []) (.const e [])) (.const c [])
    := lhs | return some shape
  unless u == Level.one do return some shape
  let mut values : Array Expr := #[]
  for (n, ty) in [(e, mkConst ``Std.Tactic.BVDecide.BVLogicalExpr), (c, mkConst ``String)] do
    let some (.defnInfo d) := find? n | return some s!"{n} is not a definition"
    unless d.levelParams.isEmpty && d.type == ty do return some s!"{n} has the wrong type"
    unless modOf n == some mod do return some s!"{n} is not a definition of {mod}"
    if let some k := d.value.getUsedConstants.find? isPkg then
      return some s!"{n}'s value names {k}, a constant of the package"
    values := values.push d.value
  match ← recheck base values[0]! values[1]! with
  | .ok true => return none
  | .ok false => return some "the certificate does not check: verifyBVExpr gives false"
  | .error err => return some s!"the certificate could not be rechecked: {err}"

/-- The errors of an executable's root module `r`, outside the libraries, checked in an
environment of its own: the modules of its closure that the gate replayed (`replayed`) and the
toolchain's are imported; its own constants, and those of any other package module of its
closure, are replayed through the kernel; every constant of those modules may use only the
standard axioms. -/
def checkRoot (r : Name) (replayed : Std.HashSet Name) : IO (Array String) := do
  let ok : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let (infos, missing) ← readClosure #[r]
  unless missing.isEmpty do
    return #[s!"executable root {r}: no .olean for {missing.toList}"]
  let order := ((postOrder infos r).run ({}, #[])).2.2
  let info (m : Name) : ModInfo := infos.getD m default
  let fresh := order.filter fun m => !(info m).toolchain && !replayed.contains m
  let base := order.filter fun m => (info m).toolchain || replayed.contains m
  (unsafe enableInitializersExecution : BaseIO Unit)
  let env ← importModules (base.map fun m => ({ module := m } : Import)) {} (loadExts := true)
  let mut modOf : Std.HashMap Name Name := {}
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  for m in order do
    for c in (info m).names, ci in (info m).consts do
      unless modOf.contains c do modOf := modOf.insert c m
      if fresh.contains m && !newConsts.contains c then newConsts := newConsts.insert c ci
  let replay? ← try
      pure (Except.ok (← env.toKernelEnv.replay newConsts))
    catch e => pure (Except.error e.toString)
  let kenv ← match replay? with
    | .ok k => pure k
    | .error e =>
      return #[s!"executable root {r}: the kernel rejects a replayed constant: {e.replace "\n" " "}"]
  let isPkg (n : Name) : Bool := match modOf[n]? with
    | some m => !(info m).toolchain
    | none => false
  let find? (n : Name) : Option ConstantInfo := (kenv.find? n).orElse fun _ => newConsts[n]?
  let mut memo : Std.HashMap Name NameSet := {}
  let mut errors : Array String := #[]
  for m in fresh do
    for ci in (info m).consts do
      let (axs, memo') ← (axiomsOf find? isPkg env ci.name).run memo
      memo := memo'
      let extra := axs.toArray.filter (fun a => !ok.contains a)
      unless extra.isEmpty do
        errors := errors.push s!"executable root {r}: {ci.name} uses {extra.toList}"
  return errors

def main (args : List String) : IO UInt32 := do
  let rec opts : List String → List Name × List Name × List Name × List String
    | "--bv-decide" :: lib :: rest =>
      let (b, c, x, r) := opts rest; (lib.toName :: b, c, x, r)
    | "--certificate" :: n :: rest => let (b, c, x, r) := opts rest; (b, n.toName :: c, x, r)
    | "--exe-root" :: n :: rest => let (b, c, x, r) := opts rest; (b, c, n.toName :: x, r)
    | rest => ([], [], [], rest)
  let (bvRoots, listed, exeRoots, args) := opts args
  let (roots, mods) := args.span (· != "--")
  let roots := roots.toArray.map String.toName
  let want := (mods.drop 1).toArray.map String.toName
  let start ← IO.monoMsNow
  initSearchPath (← findSysroot)
  let (infos, missing) ← readClosure want
  let want := want.filter infos.contains
  let order := ((want.forM (postOrder infos)).run ({}, #[])).2.2
  let info (m : Name) : ModInfo := infos.getD m default
  -- One module per name. A name that two modules define, one of them the package's, fails the
  -- gate unless both are package modules with the same theorem: one environment then holds every
  -- module of the file list, and the kernel replays each constant of the package once.
  let mut modOf : Std.HashMap Name Name := {}
  let mut first : Std.HashMap Name ConstantInfo := {}
  let mut dupErrors : Array String := #[]
  let mut nDup := 0
  let mut copies : Array (Name × ConstantInfo) := #[]
  for m in order do
    for c in (info m).names, ci in (info m).consts do
      match modOf[c]? with
      | none => modOf := modOf.insert c m; first := first.insert c ci
      | some m' =>
        let (tc, tc') := ((info m).toolchain, (info m').toolchain)
        if tc && tc' then pure ()  -- the toolchain's own, merged by its import
        else if !tc && !tc' && sameTheorem true first[c]! ci then nDup := nDup + 1
        else if isEqnLemma c && sameTheorem false first[c]! ci then
          -- Another copy of an equation lemma, checked on its own. A toolchain module's copy, as
          -- the one its .olean records, is the reference.
          nDup := nDup + 1
          if tc then
            copies := copies.push (m', first[c]!)
            modOf := modOf.insert c m
            first := first.insert c ci
          else copies := copies.push (m, ci)
        else dupErrors := dupErrors.push s!"{c} is defined twice, by {m'} and by {m}"
  let isPkg (n : Name) : Bool := match modOf[n]? with
    | some m => !(info m).toolchain
    | none => false
  let mut rc : UInt32 := 0
  for m in missing do
    IO.println s!"error: axiom gate: module {m} of the file list is not loaded"
    rc := 1
  for e in dupErrors do
    IO.println s!"error: axiom gate: {e}"
    rc := 1
  -- The toolchain's modules of the closure, imported; the package's constants, replayed.
  let toolchain := order.filter fun m => (info m).toolchain
  let pkgMods := order.filter fun m => !(info m).toolchain
  (unsafe enableInitializersExecution : BaseIO Unit)
  let base ← importModules (toolchain.map fun m => ({ module := m } : Import)) {} (loadExts := true)
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  -- The first copy of a name, as `modOf` and `first` have it; the others are `copies`.
  for m in pkgMods do
    for ci in (info m).consts do
      unless newConsts.contains ci.name do newConsts := newConsts.insert ci.name ci
  let t0 ← IO.monoMsNow
  let kenv ← try
      pure (some (← base.toKernelEnv.replay newConsts))
    catch e =>
      IO.println s!"error: axiom gate: the kernel rejects a replayed constant: {e.toString.replace "\n" " "}"
      pure none
  let replayS := ((← IO.monoMsNow) - t0) / 1000
  let some kenv := kenv | return 1
  let find? (n : Name) : Option ConstantInfo := (kenv.find? n).orElse fun _ => newConsts[n]?
  -- The copies of an equation lemma that the replay dropped: each proof through the kernel (under
  -- a fresh name), and its axioms below.
  for (m, ci) in copies do
    let .thmInfo v := ci | continue
    match kenv.addDeclCore 0 0 (.thmDecl { v with name := `_axiomGate.copy }) none with
    | .ok _ => pure ()
    | .error _ =>
      IO.println s!"error: axiom gate: the kernel rejects the proof of {v.name} in {m}"
      rc := 1
  let inBv (m : Name) := bvRoots.any (·.isPrefixOf m)
  -- Each axiom of a library allowed `bv_decide`, judged as a certificate on its own.
  let mut verdicts : Std.HashMap Name (Option String) := {}
  for m in pkgMods do
    unless inBv m do continue
    for ci in (info m).consts do
      let .axiomInfo _ := ci | continue
      unless listed.contains ci.name || isBvDecideAxiom ci.name do continue
      let err ← if !listed.contains ci.name then
          pure (some "not in the reviewed list of certificates")
        else certificateError find? modOf.get? isPkg base m ci.name
      verdicts := verdicts.insert ci.name err
  -- Every constant of the file list's modules, imports before importers.
  let ok : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let wanted : Std.HashSet Name := want.foldl (·.insert ·) {}
  let mut memo : Std.HashMap Name NameSet := {}
  let mut n := 0
  let mut kinds : Std.HashMap String Nat := {}
  let mut nPrivate := 0
  let mut nInternal := 0
  let mut nBv := 0
  let mut bad : Array (Name × Array Name) := #[]
  for m in order do
    unless wanted.contains m do continue
    for ci in (info m).consts do
      let name := ci.name
      let kind := match ci with
        | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque"
        | .axiomInfo _ => "axiom" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor" | .quotInfo _ => "quot"
      n := n + 1
      kinds := kinds.insert kind (kinds.getD kind 0 + 1)
      if isPrivateName name then nPrivate := nPrivate + 1
      if name.isInternal then nInternal := nInternal + 1
      let (axs, memo') ← (axiomsOf find? isPkg base name).run memo
      memo := memo'
      let extra := axs.toArray.filter (fun a => !ok.contains a)
      let accepted (a : Name) : Bool :=
        inBv m && isPkg a && inBv (modOf.getD a .anonymous) && verdicts[a]? == some none
      let offending := extra.filter (!accepted ·)
      if !offending.isEmpty then bad := bad.push (name, offending)
      else if !extra.isEmpty then nBv := nBv + 1
  for (m, ci) in copies do
    let .thmInfo v := ci | continue
    let mut axs : NameSet := {}
    for d in v.type.getUsedConstants ++ v.value.getUsedConstants do
      let (r, memo') ← (axiomsOf find? isPkg base d).run memo
      memo := memo'
      for a in r do axs := axs.insert a
    let extra := axs.toArray.filter (fun a => !ok.contains a)
    unless extra.isEmpty do bad := bad.push (v.name ++ `_copy_in ++ m, extra)
  for (a, err) in verdicts.toArray.qsort (fun x y => x.1.lt y.1) do
    if let some e := err then IO.println s!"error: certificate {a}: {e}"
  for a in listed do
    unless verdicts[a]? matches some none do
      IO.println s!"error: listed certificate {a} is not an accepted certificate of the libraries"
      rc := 1
  let replayed : Std.HashSet Name := pkgMods.foldl (·.insert ·) {}
  for r in exeRoots do
    for e in ← checkRoot r replayed do
      IO.println s!"error: axiom gate: {e}"
      rc := 1
  let counts := ", ".intercalate <| (kinds.toList.mergeSort (fun a b => a.1 ≤ b.1)).map
    fun (k, c) => s!"{c} {k}"
  let accepted := (verdicts.toList.filter (·.2.isNone)).length
  let summary := s!"{n} constants in {want.size} modules of {roots.toList} ({counts}; " ++
    s!"{nPrivate} private, {nInternal} internal; {nDup} theorems defined again by another " ++
    s!"module, {copies.size} of them equation lemmas with another proof, checked; " ++
    s!"{newConsts.size} constants replayed through " ++
    s!"the kernel in {replayS} s; {exeRoots.length} executable roots checked on their own; " ++
    s!"{((← IO.monoMsNow) - start) / 1000} s in all)" ++
    (if bvRoots.isEmpty then "" else
      s!"; {nBv} use bv_decide certificates ({accepted} rechecked), allowed in {bvRoots}")
  if n == 0 then
    IO.println s!"error: axiom gate: no constant checked: {summary}"
    return 1
  if bad.isEmpty then
    IO.println s!"axiom gate: {summary}, {if rc == 0 then "standard axioms only" else "FAILED"}"
    return rc
  for (nm, axs) in bad.qsort (fun a b => a.1.lt b.1) do
    let what := if axs.contains ``sorryAx then "sorry: " else ""
    IO.println s!"error: {what}{nm} uses {axs.toList}"
  IO.println s!"error: axiom gate: {bad.size} offenders among {summary}"
  return 1
LEAN
}

# self_test: temporary modules, gated without the package (plain `lean`, LEAN_PATH=tmp), and
# executable roots. Each failing case must fail for its planted reason (an extended regex over the
# gate's output). The cases:
#   AxSorry       a private def using `sorry`
#   AxDecl        a private theorem using a declared axiom
#   AxOrphan      a `sorry` in a module under the root's directory that the root does not import
#   AxMemo        one name, a def in one module and a `sorry` theorem in another
#   AxMainSorry   two modules defining `main`, one of them `sorry`
#   AxDupSame     one theorem name in two modules, proved by `sorry` in one and `rfl` in the other
#   AxBvOff       a `bv_decide` proof outside BV_DECIDE_LIBS
#   AxBvUnlisted  a `bv_decide` certificate that is not listed
#   AxBvNative    a `native_decide` proof in BV_DECIDE_LIBS
#   AxForgedKw    an axiom of `False` named and listed as a certificate, by the `axiom` keyword
#   AxForgedAdd   the same, added with `addDecl`
#   AxForgedShape a listed axiom of the certificate's shape whose certificate does not check
#   AxCertZz      a listed real certificate, and an axiom of `False` of the same name in another
#                 module
#   AxCertFar     an axiom of `False` named as a listed certificate of another module, which does
#                 not exist
#   AxStale       a listed certificate that does not exist
#   AxEqForged    an equation lemma realized in one module, and its statement proved by `sorry`
#                 and added in another
#   AxKtc         a theorem of `False` added with `debug.skipKernelTC`
#   Root*         an executable root module outside the libraries, checked in its own
#                 environment: `sorry` (RootSorry), `admit`, `sorryAx`, a `sorry` macro from a
#                 library (RootMacro), with no `root` line in lakefile.toml (RootNoRoot), with an
#                 indented `root` line, with a single-quoted one, a theorem of `False` added with
#                 `debug.skipKernelTC` (RootKtc); and the style rule (RootLong)
#   controls, which must pass: AxClean, AxBv (a listed `bv_decide` proof in BV_DECIDE_LIBS),
#   AxEqDup (an equation lemma that two modules realize), RootOk (an executable root that only
#   calls a library function)
self_test() {
  tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
  printf 'private def planted : Nat := sorry\ntheorem fine : True := trivial\n' \
    > "$tmp/AxSorry.lean"
  printf 'axiom planted : False\nprivate theorem bad : 1 = 2 := planted.elim\n' \
    > "$tmp/AxDecl.lean"
  printf 'def clean (n : Nat) : Nat := n + 1\ninstance : Inhabited (Fin 1) := ⟨0⟩\n' \
    > "$tmp/AxClean.lean"
  # AxOrphan imports AxOrphan.A only; AxOrphan/B.lean (a `sorry`) is imported
  # by nothing in the library, as a module that only Tests import.
  mkdir -p "$tmp/AxOrphan" "$tmp/AxMemo" "$tmp/AxMainSorry" "$tmp/AxDupSame" "$tmp/AxCertZz" \
    "$tmp/AxCertFar" "$tmp/AxEqDup"
  printf 'theorem AxOrphan.A.fine : True := trivial\n' > "$tmp/AxOrphan/A.lean"
  printf 'theorem AxOrphan.B.cheat : 1 = 2 := sorry\n' > "$tmp/AxOrphan/B.lean"
  printf 'import AxOrphan.A\n' > "$tmp/AxOrphan.lean"
  printf 'def AxMemo.dup : Nat := 1\n' > "$tmp/AxMemo/A.lean"
  { echo 'theorem AxMemo.dup : 1 = 2 := sorry'
    echo 'theorem AxMemo.B.boom : False := absurd AxMemo.dup (by decide)'; } > "$tmp/AxMemo/B.lean"
  printf 'def main : IO Unit := pure ()\n' > "$tmp/AxMainSorry/A.lean"
  printf 'def main : IO Unit := sorry\n' > "$tmp/AxMainSorry/B.lean"
  printf 'theorem AxDupSame.t : 1 = 1 := sorry\n' > "$tmp/AxDupSame/A.lean"
  printf 'theorem AxDupSame.t : 1 = 1 := rfl\n' > "$tmp/AxDupSame/B.lean"
  printf 'import AxDupSame.A\nimport AxDupSame.B\n' > "$tmp/AxDupSame.lean"
  # bv_decide certificates.
  for m in AxBv AxBvOff AxBvUnlisted AxCertZz.Real; do
    { echo 'import Std.Tactic.BVDecide'
      echo "theorem $m.ok (x y : BitVec 8) (h : x < y) : x ≠ 255 := by bv_decide"
    } > "$tmp/$(echo "$m" | tr . /).lean"
  done
  { echo 'axiom AxCertZz.Real.ok._native.bv_decide.ax_1_5 : False'
    echo 'theorem AxCertZz.Zz.cheat : 1 = 2 := AxCertZz.Real.ok._native.bv_decide.ax_1_5.elim'
  } > "$tmp/AxCertZz/Zz.lean"
  { echo 'axiom AxCertFar.Real.ok._native.bv_decide.ax_1_5 : False'
    echo 'theorem AxCertFar.Fake.cheat : 1 = 2 := AxCertFar.Real.ok._native.bv_decide.ax_1_5.elim'
  } > "$tmp/AxCertFar/Fake.lean"
  printf 'theorem AxBvNative.cheat : 2 + 2 = 4 := by native_decide\n' > "$tmp/AxBvNative.lean"
  { echo 'axiom AxForgedKw.cheat._native.bv_decide.ax_1_1 : False'
    echo 'theorem AxForgedKw.cheat : 1 = 2 := AxForgedKw.cheat._native.bv_decide.ax_1_1.elim'
  } > "$tmp/AxForgedKw.lean"
  { echo 'import Lean'
    echo 'open Lean Elab Command'
    echo 'def AxForgedAdd.decl : Declaration := .axiomDecl {'
    echo '  name := `AxForgedAdd.cheat._native.bv_decide.ax_1_1,'
    echo '  levelParams := [], type := mkConst ``False, isUnsafe := false }'
    echo 'run_cmd liftCoreM <| addDecl AxForgedAdd.decl'
    echo 'theorem AxForgedAdd.cheat : 1 = 2 := (AxForgedAdd.cheat._native.bv_decide.ax_1_1).elim'
  } > "$tmp/AxForgedAdd.lean"
  { echo 'import Std.Tactic.BVDecide'
    echo 'open Std.Tactic.BVDecide'
    echo 'def AxForgedShape.e : BVLogicalExpr := .const true'
    echo 'def AxForgedShape.c : String := ""'
    echo 'axiom AxForgedShape.cheat._native.bv_decide.ax_1_1 :'
    echo '  Reflect.verifyBVExpr AxForgedShape.e AxForgedShape.c = true'
    echo 'theorem AxForgedShape.cheat : Reflect.verifyBVExpr AxForgedShape.e AxForgedShape.c = true :='
    echo '  AxForgedShape.cheat._native.bv_decide.ax_1_1'
  } > "$tmp/AxForgedShape.lean"
  printf 'theorem AxStale.fine : True := trivial\n' > "$tmp/AxStale.lean"
  { echo 'import Lean'
    echo 'open Lean Elab Command'
    echo 'def AxKtc.decl : Declaration := .thmDecl {'
    echo '  name := `AxKtc.boom, levelParams := [],'
    echo '  type := mkConst ``False, value := mkConst ``True.intro, all := [`AxKtc.boom] }'
    echo 'set_option debug.skipKernelTC true in'
    echo 'run_cmd liftCoreM <| addDecl AxKtc.decl'
    echo 'theorem AxKtc.cheat : 1 = 2 := AxKtc.boom.elim'
  } > "$tmp/AxKtc.lean"
  # Both modules unfold `AxEqDup.f` with `simp`, which realizes its equation lemma in each.
  # AxEqForged.A realizes it so; AxEqForged.B adds its statement, proved by `sorry`, without the
  # elaborator's check, and comes second: the replay keeps A's copy, and B's is the copy checked
  # on its own.
  mkdir -p "$tmp/AxEqForged"
  for m in AxEqDup AxEqForged; do
    printf 'def %s.f (n : Nat) : Nat := n + 1\n' "$m" > "$tmp/$m/F.lean"
    printf 'import %s.F\ntheorem %s.A.t : %s.f 0 = 1 := by simp [%s.f]\n' "$m" "$m" "$m" "$m" \
      > "$tmp/$m/A.lean"
  done
  printf 'import AxEqDup.F\ntheorem AxEqDup.B.t : AxEqDup.f 0 = 1 := by simp [AxEqDup.f]\n' \
    > "$tmp/AxEqDup/B.lean"
  { echo 'import Lean'
    echo 'import AxEqForged.F'
    echo 'open Lean Elab Command Term Meta'
    echo 'run_cmd liftTermElabM do'
    echo '  let ty ← instantiateMVars (← elabTerm (← `(∀ n, AxEqForged.f n = n + 1)) none)'
    echo '  addDecl (.thmDecl { name := `AxEqForged.f.eq_1, levelParams := [], type := ty,'
    echo '                      value := ← mkSorry ty false })'
  } > "$tmp/AxEqForged/B.lean"
  gate_source > "$tmp/Gate.lean"
  errors=0; cases=0
  # check NAME WANT REASON: record one case's verdict, from its status $rc and output $tmp/NAME.out;
# a REASON, given, must show in the output (for a passing control, the property it exercises).
  check() {
    cases=$((cases + 1))
    got=pass; [ "$rc" -ne 0 ] && got=fail
    if [ "$got" != "$2" ]; then
      echo "FAIL $1: gate ${got}ed, expected $2:"; cat "$tmp/$1.out"; errors=$((errors + 1))
    elif [ -n "$3" ] && ! grep -q -E "$3" "$tmp/$1.out"; then
      echo "FAIL $1: ${got}ed, but its output lacks the planted reason ($3):"; cat "$tmp/$1.out"
      errors=$((errors + 1))
    else
      echo "ok   $1: ${got}ed$([ -n "$3" ] && echo " ($(grep -m1 -o -E "$3" "$tmp/$1.out"))")"
    fi
  }
  for case in \
    'AxSorry:fail:sorry: _private.*planted uses \[sorryAx\]' \
    'AxDecl:fail:_private.*bad uses \[planted\]' \
    'AxOrphan:fail:sorry: AxOrphan.B.cheat uses \[sorryAx\]' \
    'AxMemo:fail:AxMemo.dup is defined twice' \
    'AxMainSorry:fail:main is defined twice' \
    'AxDupSame:fail:AxDupSame.t is defined twice' \
    'AxBvOff:fail:AxBvOff.ok uses \[AxBvOff.ok._native.bv_decide' \
    'AxBvUnlisted:fail:certificate AxBvUnlisted.ok._native.bv_decide.ax_[0-9_]*: not in the reviewed list' \
    'AxBvNative:fail:AxBvNative.cheat uses \[AxBvNative.cheat._native.native_decide' \
    'AxForgedKw:fail:certificate AxForgedKw.cheat._native.bv_decide.ax_1_1: its type is not' \
    'AxForgedAdd:fail:certificate AxForgedAdd.cheat._native.bv_decide.ax_1_1: its type is not' \
    'AxForgedShape:fail:certificate AxForgedShape.cheat._native.bv_decide.ax_1_1: the certificate (does not check|could not be rechecked)' \
    'AxCertZz:fail:AxCertZz.Real.ok._native.bv_decide.ax_1_5 is defined twice' \
    'AxCertFar:fail:certificate AxCertFar.Real.ok._native.bv_decide.ax_1_5: its type is not' \
    'AxStale:fail:listed certificate AxStale.gone._native.bv_decide.ax_1_1 is not an accepted' \
    'AxKtc:fail:the kernel rejects a replayed constant: .*AxKtc.boom' \
    'AxBv:pass:' \
    'AxEqForged:fail:AxEqForged.f.eq_1._copy_in.AxEqForged.B uses \[sorryAx\]' \
    'AxEqDup:pass:[1-9][0-9]* theorems defined again by another module' \
    'AxClean:pass:'; do
    m=${case%%:*}; rest=${case#*:}; want=${rest%%:*}; reason=${rest#*:}
    for f in $(modules "$tmp" "$m" | sort -r); do  # AxOrphan.B, AxOrphan.A, then AxOrphan
      src="$tmp/$(echo "$f" | tr . /).lean"
      if ! LEAN_PATH="$tmp" lean -R "$tmp" -o "${src%.lean}.olean" "$src" > "$tmp/$m.build" 2>&1; then
        echo "FAIL $m: $f does not compile"; cat "$tmp/$m.build"; errors=$((errors + 1))
        cases=$((cases + 1)); continue 2
      fi
    done
    case $m in
      AxBv) bv="--bv-decide $m --certificate $m.ok._native.bv_decide.ax_1_5" ;;
      AxCertZz|AxCertFar) bv="--bv-decide $m --certificate $m.Real.ok._native.bv_decide.ax_1_5" ;;
      AxBvUnlisted|AxBvNative) bv="--bv-decide $m" ;;
      AxForged*) bv="--bv-decide $m --certificate $m.cheat._native.bv_decide.ax_1_1" ;;
      AxStale) bv="--bv-decide $m --certificate $m.gone._native.bv_decide.ax_1_1" ;;
      *) bv="" ;;
    esac
    # shellcheck disable=SC2046,SC2086  # module names, no whitespace
    LEAN_PATH="$tmp" lean --run "$tmp/Gate.lean" $bv "$m" -- $(modules "$tmp" "$m") \
      > "$tmp/$m.out" 2>&1
    rc=$?
    check "$m" "$want" "$reason"
  done
  # Executable roots outside the libraries: a package with lakefile.toml, a library Lib (with a
  # macro `oops` for `sorry`) and one root module, gated as the real run does.
  for case in \
    'RootSorry:fail:executable root RootSorry: main uses \[sorryAx\]' \
    'RootAdmit:fail:executable root RootAdmit: bad uses \[sorryAx\]' \
    'RootSorryAx:fail:executable root RootSorryAx: bad uses \[sorryAx\]' \
    'RootMacro:fail:executable root RootMacro: bad uses \[sorryAx\]' \
    'RootNoRoot:fail:executable root RootNoRoot: main uses \[sorryAx\]' \
    'RootIndented:fail:executable root RootIndented: main uses \[sorryAx\]' \
    'RootQuoted:fail:executable root RootQuoted: main uses \[sorryAx\]' \
    'RootKtc:fail:executable root RootKtc: the kernel rejects a replayed constant: .*RootKtc.boom' \
    'RootLong:fail:executable root RootLong has [0-9]+ lines' \
    'RootOk:pass:1 executable roots checked on their own'; do
    m=${case%%:*}; rest=${case#*:}; want=${rest%%:*}; reason=${rest#*:}
    d="$tmp/pkg-$m"; mkdir -p "$d"
    { printf '[[lean_lib]]\nname = "Lib"\n\n[[lean_exe]]\nname = "x"\nroot = "Lib.Main"\n\n'
      case $m in
        RootNoRoot) printf '[[lean_exe]]\nname = "%s"\n' "$m" ;;
        RootIndented) printf '[[lean_exe]]\nname = "y"\n  root = "%s"\n' "$m" ;;
        RootQuoted) printf "[[lean_exe]]\nname = \"y\"\nroot = '%s'\n" "$m" ;;
        *) printf '[[lean_exe]]\nname = "y"\nroot = "%s"\n' "$m" ;;
      esac
    } > "$d/lakefile.toml"
    printf 'def Lib.run : IO Unit := pure ()\nmacro "oops" : term => `(sorry)\n' > "$d/Lib.lean"
    case $m in
      RootSorry|RootNoRoot|RootIndented|RootQuoted) printf 'def main : IO Unit := sorry\n' ;;
      RootAdmit) printf 'theorem bad : False := by admit\ndef main : IO Unit := pure ()\n' ;;
      RootSorryAx) printf 'theorem bad : False := sorryAx False false\ndef main : IO Unit := pure ()\n' ;;
      RootMacro) printf 'import Lib\ntheorem bad : False := oops\ndef main : IO Unit := Lib.run\n' ;;
      RootKtc)
        echo 'import Lean'
        echo 'open Lean Elab Command'
        echo 'def RootKtc.decl : Declaration := .thmDecl {'
        echo '  name := `RootKtc.boom, levelParams := [],'
        echo '  type := mkConst ``False, value := mkConst ``True.intro, all := [`RootKtc.boom] }'
        echo 'set_option debug.skipKernelTC true in'
        echo 'run_cmd liftCoreM <| addDecl RootKtc.decl'
        echo 'def main : IO Unit := pure ()' ;;
      RootLong) printf 'import Lib\n'; for i in 1 2 3 4 5 6 7 8; do printf 'def f%s := %s\n' "$i" "$i"; done
                printf 'def main : IO Unit := Lib.run\n' ;;
      RootOk) printf 'import Lib\n\n/-! Root of `y`. -/\n\ndef main : IO Unit := Lib.run\n' ;;
    esac > "$d/$m.lean"
    for f in Lib "$m"; do
      if ! LEAN_PATH="$d" lean -R "$d" -o "$d/$f.olean" "$d/$f.lean" > "$tmp/$m.build" 2>&1; then
        echo "FAIL $m: $f does not compile"; cat "$tmp/$m.build"; errors=$((errors + 1))
        cases=$((cases + 1)); continue 2
      fi
    done
    {
      roots=$(exe_roots "$d" Lib)
      [ "$roots" = "$m" ] || echo "error: the executable roots read are '$roots', not $m"
      # shellcheck disable=SC2086  # module names, no whitespace
      style_roots "$d" $roots; style=$?
      rootargs=""; for r in $roots; do rootargs="$rootargs --exe-root $r"; done
      # shellcheck disable=SC2086  # module names, no whitespace
      LEAN_PATH="$d" lean --run "$tmp/Gate.lean" $rootargs Lib -- Lib
      [ $? -eq 0 ] && [ "$style" -eq 0 ] && [ "$roots" = "$m" ]
    } > "$tmp/$m.out" 2>&1
    rc=$?
    check "$m" "$want" "$reason"
  done
  echo "axioms self-test: $([ "$errors" -eq 0 ] && echo ok || echo FAILED) ($errors errors, $cases cases)"
  [ "$errors" -eq 0 ]
}

if [ "${1:-}" = --self-test ]; then self_test; exit $?; fi

# The default libraries, in dependency order: the side libraries with their tests (over FVM: the
# proof kit, then the staged libraries, which LLVM2Lean imports; FVM's core and libraries are
# gated in FVM), LLVM2Lean, its tests and validations, the bench proofs, the top
# library LLVMKit (over LLVM2Lean and ProofKit) with its tests, the case studies (over LLVMKit) and
# the interpreter.
sides="ProofKit ProofKitTests FrameWrap FrameWrapTests"
libs="${*:-$sides LLVM2Lean Tests Validations BenchProofs LLVMKit LLVMKitTests CaseStudies Interp}"
# A library of BV_DECIDE_LIBS may use the bv_decide certificates of BV_DECIDE_CERTIFICATES, and no
# other: a reviewed list, one certificate axiom per line (the certificate of the proof named before
# `._native`). The gate accepts a listed one only if it has the shape bv_decide builds and its
# certificate checks again; it fails on an unlisted certificate and on a listed one that is not an
# accepted certificate of the libraries. Only the user proofs are listed: the kits (ProofKit,
# LLVMKit and their tests) are libraries and accept no certificate. layers.toml holds the same two
# lists (`bv_decide`, by the libraries' roots, and `bv_decide_certificates`) for FVM's axiom gate
# (`axioms.sh --language .`): change both together.
BV_DECIDE_LIBS="BenchProofs CaseStudies"
BV_DECIDE_CERTIFICATES='
BenchProofs.B1.Libfixmath20.fixed_property._native.bv_decide.ax_1_8
BenchProofs.B1.Libfixmath20.noOv_f0._native.bv_decide.ax_1_8
BenchProofs.B1.Libfixmath20.ov_mul_a._native.bv_decide.ax_1_5
BenchProofs.B1.Libfixmath20.ov_mul_b._native.bv_decide.ax_1_5
BenchProofs.B1.Sgdk295RoundedInt.cond_false._native.bv_decide.ax_1_7
BenchProofs.B1.Sgdk295RoundedInt.no_overflow._native.bv_decide.ax_1_5
BenchProofs.B1.Sgdk295RoundedInt.no_overflow_mul._native.bv_decide.ax_1_5
CaseStudies.Ported.F1.Midpoint.mid_eq._native.bv_decide.ax_1_5
CaseStudies.Ported.F1.Midpoint.mid_noOverflow._native.bv_decide.ax_1_5
CaseStudies.Second.Midpoint.mid_eq._native.bv_decide.ax_1_5
CaseStudies.Second.Midpoint.mid_eq._native.bv_decide.ax_1_10
CaseStudies.Second.Midpoint.mid_no_overflow._native.bv_decide.ax_1_5
'
# The certificates are named after their proofs, whose namespaces are the libraries' names
# (`BenchProofs`, `CaseStudies`), not their roots.
bv=""
for l in $BV_DECIDE_LIBS; do
  case " $libs " in *" $l "*) ;; *) continue ;; esac
  # shellcheck disable=SC2046  # a module name, no whitespace
  bv="$bv --bv-decide $(lake_py . roots "$l")" || exit 2
  for c in $BV_DECIDE_CERTIFICATES; do
    case $c in "$l".*) bv="$bv --certificate $c" ;; esac
  done
done
# shellcheck disable=SC2086  # library names, no whitespace
roots=$(exe_roots . $libs) || { echo "axioms.sh: cannot read the executables of lakefile.toml"; exit 2; }
# shellcheck disable=SC2086  # module names, no whitespace
style_roots . $roots; style=$?
# Every module of the libraries, built as a module target (`+M`): `lake build Lib` builds only the
# root's import closure. The executables' roots too.
# shellcheck disable=SC2086  # library names, no whitespace
mods=$(lake_py . modules $libs) || { echo "axioms.sh: cannot read the libraries of lakefile.toml"; exit 2; }
# shellcheck disable=SC2086  # library names, no whitespace
libroots=$(lake_py . roots $libs) || exit 2
# shellcheck disable=SC2086  # library and module names, no whitespace
targets="$libs $( (echo "$mods"; echo "$roots") | sed '/^$/d; s/^/+/' | tr '\n' ' ')"
# shellcheck disable=SC2086
out=$(lake build $targets 2>&1) || { echo "$out"; echo "axioms.sh: lake build $libs (and every module under it) failed"; exit 1; }
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
gate_source > "$tmp/Gate.lean"
rootargs=""; for r in $roots; do rootargs="$rootargs --exe-root $r"; done
# shellcheck disable=SC2086  # module names, no whitespace
lake env lean --run "$tmp/Gate.lean" $bv $rootargs $libroots -- $mods; rc=$?
[ "$rc" -eq 0 ] && [ "$style" -eq 0 ]
