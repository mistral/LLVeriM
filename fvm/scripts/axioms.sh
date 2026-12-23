#!/bin/sh
# Axiom gate (CONTRIBUTING.md, "No `sorry`, no axioms"; docs: working on FVM, "Checking a
# contribution"): every constant defined in the modules of the requested libraries may depend only
# on Lean's standard axioms (propext, Classical.choice, Quot.sound). The libraries are the core's
# (FVM.Core, FVM.Tests.Core) and those beside it with their tests and validation, as
# `scripts/layers.py --roots` lists them; with `--language`, a language package's (below). "Every
# constant" means theorems, definitions, opaques, instances, inductives and their constructors and
# recursors, axioms, including private and internal (auxiliary) names. The modules of a library are
# its root module and its submodules (`FVM.Core`, `FVM.Core.*`): every module whose file is
# `Lib.lean` or under `Lib/` (dots as slashes: `FVM/Libraries/Memory/WeakModels.lean` and
# `FVM/Libraries/Memory/WeakModels/` for `FVM.Libraries.Memory.WeakModels`), not only the root's
# import closure, so a module that only the tests import is checked too. `sorryAx` and any other
# axiom are offenders: a declared `axiom`, and the auxiliary axioms that `native_decide` and
# `bv_decide` add on Lean v4.35.0 (`<decl>._native.native_decide.ax_1_1`,
# `<decl>._native.decide.ax_1_1` for `decide +native`, `<decl>._native.bv_decide.ax_1_5`). A
# `native_decide`, or a `sorry` whose warning a `#guard_msgs` consumes, inside an `example` leaves no
# constant, so this gate cannot see it: `scripts/hygiene.py` finds it in the text, and `--language`
# runs that check too.
#
# One environment. Every module of the file list, with its import closure, is one environment: a
# name that two modules define fails the gate, unless both are the package's and define the same
# theorem with the same proof, or unless the name is one that Lean reserves for a lemma it realizes
# on demand, in each module that needs it, about a constant `f` of the closure (also of a toolchain
# definition): an equation lemma (`f.eq_def`, `f.eq_<n>`) or a congruence lemma (`f.congr_simp`,
# `f.hcongr_<n>`), and both copies are theorems of the same statement. So each name is one
# constant, and two programs' `main`s cannot both be in the libraries: an executable's root module
# outside them only calls a library function (below).
#
# Lean's module system. A module that starts with `module` (Mathlib's and Batteries' do) keeps in
# its `.olean` only what it exports: no private declaration, and each theorem, and each definition
# whose body it does not expose, as an axiom. Its full data, every constant its file added to the
# kernel's environment, is in `.olean.private`, read after `.olean` and `.olean.server`, which it
# shares objects with. The gate reads that part, as an import does, so the constants it replays and
# walks are the ones the kernel checked when the module was built, private ones and proofs included;
# a module whose `.olean` says it is one and whose other parts cannot be read fails the gate, and
# the other parts of a module that is not one are not read.
#
# Kernel replay. The gate imports the toolchain's modules of the closure and replays the first copy
# of every other constant of the closure (the package's, and with `--language` FVM's) through the
# kernel over them (`Kernel.Environment.replay`), so a declaration added without the kernel's check
# (`set_option debug.skipKernelTC true`) fails it; each other copy of a realized lemma goes
# through the kernel on its own. The replay runs module by module, in parallel workers
# (LEAN_NUM_THREADS of them if set, else one per CPU): a module's constants go through the kernel
# over the toolchain's and those of its import closure, which their own modules replay, so every
# constant is checked once, over what its module could use. It collects the axioms of the package's
# constants, those copies included, by walking the replayed constants; only the toolchain's are
# read from its .olean files, and a constant found in neither fails.
#
# Trusted without proof. The gate lists, without failing on them, the constants a build trusts
# without proof: an `opaque` (declared so, a `partial def`, or a value set by `initialize`), whose
# value no proof can unfold, so a theorem about it holds of any value of its type; and an
# `@[extern]` or `@[implemented_by]` constant, whose compiled code (what `#eval` and `#guard` run)
# is not the definition the proofs see. They use no axiom, so the check above passes them, yet a
# reader of a theorem or a test should know them: one line each, with its module and how it is
# trusted, before the summary, which counts them.
#
# `bv_decide` (CONTRIBUTING.md, "No `sorry`, no axioms"): FVM allows it nowhere. A language package
# may allow it in libraries of user proofs: its layers.toml lists their root modules in `bv_decide`
# and a reviewed list of certificates in `bv_decide_certificates`, one certificate axiom per entry
# (the certificate of the proof named before `._native`). A constant of those libraries may also use
# a listed certificate, judged on its own: an axiom `@Eq Bool
# (Std.Tactic.BVDecide.Reflect.verifyBVExpr E C) true` with no universe parameter, where `E :
# BVLogicalExpr` and `C : String` are definitions of its module whose values name toolchain
# constants only, and `verifyBVExpr E C`, compiled and run again by the gate over the toolchain
# alone, gives `true`. Nothing else is allowed there: a `sorry`, a `native_decide`, a declared axiom
# or an unlisted certificate still fails it, and so does a listed certificate that is not an
# accepted one of the libraries.
#
# Executable roots: the root module of each `lean_exe` of the package's lakefile.toml that is no
# module of one of its `lean_lib`s (Lake's default root is the executable's name) is checked in an
# environment of its own: the modules of its closure that the gate replayed and the toolchain's are
# imported, its constants are replayed through the kernel, and each may use only the standard
# axioms. As a style rule, a root stays a few lines that call a library function: at most
# ROOT_LINES non-empty lines.
#
# Prints the offenders and exits 1 if any, if a name is defined twice, if the kernel rejects a
# replayed constant, if a module of the file list was not loaded, if an executable root fails its
# check or its style rule, or if no constant was checked; else prints the counts per kind and exits
# 0. Exits 2 if the package's lakefile.toml or layers.toml cannot be read.
#
#   sh scripts/axioms.sh [Lib ...]   (FVM: root modules, default: FVM.Core; builds every module of
#                                    the file list first)
#   sh scripts/axioms.sh --language DIR
#                                    a language package in folder DIR, from its row in
#                                    DIR/layers.toml, the one that `layers.py --language` reads:
#                                    the modules of its `roots` and `tests` (each root's file and
#                                    every file under its folder) but the executable roots, which
#                                    are checked on their own; its `bv_decide` roots and
#                                    certificates. First `python3 -I scripts/hygiene.py --language
#                                    DIR/layers.toml`, the lexical check of the same modules (a
#                                    `native_decide` in an `example`); then it builds every module
#                                    and executable root (`lake build`, in DIR) and gates them.
#                                    From a language's folder, in the copy of FVM that Lake checked
#                                    out: sh .lake/packages/fvm/fvm/scripts/axioms.sh --language .
#   sh scripts/axioms.sh --self-test   gate temporary modules, executable roots and language
#                                      packages (plain `lean`, no build); every case but the
#                                      controls must fail for its planted reason (the cases are
#                                      listed in self_test). The gate program is compiled once,
#                                      and the cases run at once, as many as the replay's workers
#                                      (each through `--self-test-case TMP NAME`).
set -u
lang=
if [ "${1:-}" = --language ]; then
  [ $# -eq 2 ] || { echo "usage: sh scripts/axioms.sh --language DIR"; exit 2; }
  lang=$(cd "$2" 2>/dev/null && pwd) || { echo "axioms.sh: no folder $2"; exit 2; }
fi
cd "$(dirname "$0")/.." || exit 2
here=$(pwd)
ROOT_LINES=8
# The kernel replay's workers, and the self-test's cases run at once: LEAN_NUM_THREADS if set, else
# the CPUs this process may use.
jobs=${LEAN_NUM_THREADS:-$(nproc 2>/dev/null || getconf _NPROCESSORS_ONLN 2>/dev/null)}
case $jobs in ''|0|*[!0-9]*) jobs=1 ;; esac

# modules DIR ROOT...: the module of each file DIR/ROOT.lean and DIR/ROOT/**/*.lean, one per line,
# where ROOT's dots are slashes in the paths.
# (sh has no local variables: the helpers' variables start with an underscore.)
modules() {
  _mdir=$1; shift
  for _r in "$@"; do
    _rp=$(echo "$_r" | tr . /)
    [ -f "$_mdir/$_rp.lean" ] && echo "$_r"
    [ -d "$_mdir/$_rp" ] && (cd "$_mdir" && find "$_rp" -name '*.lean' | sort | sed -e 's/\.lean$//' -e 's|/|.|g')
  done
}

# pkg_py DIR WHAT: read the package in DIR with Python's `tomllib`. WHAT is
#   exes  the root module of each `lean_exe` of DIR/lakefile.toml (Lake's default root is the
#         executable's name) that is no module of a `lean_lib` of the file (under its root, its
#         `roots`, else its name), one per line;
#   plan  a language's row in DIR/layers.toml, checked, one item per line: `root R` for each of its
#         `roots` and `tests`, `module M` for each module of their files (as `modules` reads them,
#         once each) but the executable roots, `exe R` for each executable root, `bv R` for each
#         root of `bv_decide` (under a root or a root of the tests of the row) and `cert C` for each
#         of `bv_decide_certificates`. Other keys are layers.py's.
# Exits 2 with a message if a file cannot be read or the row is wrong.
pkg_py() {
  python3 -I - "$@" <<'PY'
import os
import sys
import tomllib

d, what = sys.argv[1], sys.argv[2]


def fail(msg):
    print(f"axioms.sh: {msg}", file=sys.stderr)
    sys.exit(2)


def load(name):
    path = os.path.join(d, name)
    try:
        with open(path, "rb") as fh:
            return tomllib.load(fh)
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
        fail(f"cannot read {path}: {e}")


def under(m, r):
    return m == r or m.startswith(r + ".")


def exes():
    lake = load("lakefile.toml")
    libroots = [r for lib in lake.get("lean_lib", []) for r in lib.get("roots", [lib["name"]])]
    roots = [exe.get("root", exe["name"]) for exe in lake.get("lean_exe", [])]
    return [r for r in roots if not any(under(r, x) for x in libroots)]


def files(r):
    base = os.path.join(d, *r.split("."))
    out = [r] if os.path.isfile(base + ".lean") else []
    for dp, dns, fns in os.walk(base):
        dns.sort()
        for f in sorted(fns):
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(dp, f), d)[: -len(".lean")]
                out.append(rel.replace(os.sep, "."))
    return out


if what == "exes":
    for r in exes():
        print(r)
elif what == "plan":
    row = load("layers.toml")

    def names(k):
        v = row.get(k, [])
        if not isinstance(v, list) or not all(isinstance(x, str) for x in v):
            fail(f"{k} in {d}/layers.toml is not a list of names")
        return v

    roots, tests, bv, certs = (
        names(k) for k in ("roots", "tests", "bv_decide", "bv_decide_certificates")
    )
    if not roots:
        fail(f"{d}/layers.toml has no root module (roots)")
    mine = roots + tests
    for r in bv:
        if not any(under(r, x) for x in mine):
            fail(f"bv_decide root {r} is not under a root or a root of the tests of the row")
    xs = exes()
    seen, mods = set(xs), []
    for r in mine:
        for m in files(r):
            if m not in seen:
                seen.add(m)
                mods.append(m)
    if not mods:
        fail(f"no module under the roots of {d}/layers.toml")
    for kind, items in (("root", mine), ("module", mods), ("exe", xs), ("bv", bv), ("cert", certs)):
        for x in items:
            print(kind, x)
PY
}

# plan_args PLAN: the gate's arguments for a language's plan (pkg_py's), one per line.
plan_args() {
  echo "$1" | while read -r _k _v; do
    case $_k in
      bv) printf -- '--bv-decide\n%s\n' "$_v" ;;
      cert) printf -- '--certificate\n%s\n' "$_v" ;;
      exe) printf -- '--exe-root\n%s\n' "$_v" ;;
    esac
  done
  echo "$1" | sed -n 's/^root //p'
  echo --
  echo "$1" | sed -n 's/^module //p'
}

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
# `lean --run Gate.lean [--jobs N] [--bv-decide ROOT]... [--certificate AXIOM]... [--exe-root
#   MODULE]... ROOT... -- MODULE...` with the modules' .olean files on LEAN_PATH; N workers replay
#   the modules through the kernel (default 1).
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

/-- The data of the module whose `.olean` is `file`, as an import reads it at the private level
(Lean's `readModuleDataPartsOfMod`): a file of the module system (`ModuleData.isModule`) keeps in
its `.olean` only what it exports, and its full data in `.olean.private`, read after `.olean` and
`.olean.server`, whose objects it shares. Another file has one part: other parts beside it, left
by an earlier build as a module, are not read. A part that cannot be read stops the gate. -/
def readModule (m : Name) (file : System.FilePath) : IO ModuleData := do
  let read (f : System.FilePath) (deps : Array CompactedRegion) : IO (ModuleData × CompactedRegion) :=
    try unsafe CompactedRegion.read (α := ModuleData) f deps
    catch e => throw <| IO.userError s!"axiom gate: cannot read {f}, a part of module {m}: {e}"
  let main ← read file #[]
  unless main.1.isModule do return main.1
  let server ← read (OLeanLevel.server.adjustFileName file) #[main.2]
  let priv ← read (OLeanLevel.private.adjustFileName file) #[main.2, server.2]
  return priv.1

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
      let d ← readModule m file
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

/-- The constant `f` that `c` is named as a lemma about, if `c` is named as one that Lean realizes
on demand (`realizeConst`), in each module that needs it, so that two modules may each hold a copy
with another proof of the same statement: an equation lemma of a definition (`f.eq_def`,
`f.eq_<n>`; `Lean.Meta.Eqns`), a congruence lemma (`f.congr_simp`, `f.hcongr_<n>`;
`Lean.Meta.CongrTheorems`). The caller checks that `f`, or the user name of a private `f`, is a
constant of the closure, as Lean's reserved-name predicates do. -/
def realizedFor? : Name → Option Name
  | .str f s =>
    let digitsAfter (k : String) := s.startsWith k && s.length > k.length &&
      (s.toList.drop k.length).all Char.isDigit
    if s == "eq_def" || s == "congr_simp" || digitsAfter "eq_" || digitsAfter "hcongr_" then some f
    else none
  | _ => none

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

/-- How the constant `ci` of `env`, an environment that imported its module, is trusted without
proof, if it is: an `opaque` (declared so, a `partial def`, a value set by `initialize`), whose
value no proof can unfold; `@[extern]` or `@[implemented_by]`, whose compiled code is not the
definition the proofs see. -/
def trustedHow (env : Environment) (ci : ConstantInfo) : Array String := Id.run do
  let name := ci.name
  let mut how : Array String := #[]
  if ci matches .opaqueInfo _ then
    how := how.push <|
      if env.contains (name ++ `_unsafe_rec) then "opaque (partial def)"
      else if (getInitFnNameFor? env name).isSome then "opaque (initialize)"
      else "opaque"
  if isExtern env name then how := how.push "@[extern]"
  if let some impl := Compiler.implementedByAttr.getParam? env name then
    how := how.push s!"@[implemented_by {impl}]"
  return how

/- `kernelAdd env ci`: `env` with `ci` added without the kernel's check, as an import adds each
constant of an imported module. It is Lean's `Kernel.Environment.add`, private to
`Lean.Environment`, so it is reached by its name; if a toolchain moves it, the gate does not
compile. The gate adds so only constants that the kernel checks in their own module's replay
(`replayModules`). -/
open Elab Command in
run_cmd liftTermElabM do
  let add := Name.num (`_private ++ `Lean.Environment) 0 ++ `Lean.Kernel.Environment.add
  let ty ← Meta.inferType (mkConst add)
  let decl := Declaration.defnDecl {
    name := `kernelAdd, levelParams := [], type := ty, value := mkConst add, hints := .abbrev,
    safety := .safe }
  addAndCompile decl

/-- The kernel replay of the package's modules `pkgMods`, one module at a time in each of `jobs`
workers, largest first. Module `m` replays its own constants, the names that `modOf` assigns to it,
over `base` (the toolchain's modules) and the first copy (`first`) of every other package name that
`m` or a package module of its import closure defines, added without a check: each of those is
replayed by the module that defines it, so every constant goes through the kernel once, over the
declarations that its module could use. An import closure that holds `m` itself (an import cycle)
fails `m`. Then each other copy of a realized lemma of `m` (`copies`) goes through the kernel on
its own, under a fresh name, over `m`'s replayed environment. Returns the errors and each module's
time in ms. -/
def replayModules (base : Kernel.Environment) (infos : Std.HashMap Name ModInfo)
    (pkgMods : Array Name) (modOf : Std.HashMap Name Name) (first : Std.HashMap Name ConstantInfo)
    (copies : Array (Name × ConstantInfo)) (jobs : Nat) :
    IO (Array String × Array (Name × Nat)) := do
  let info (m : Name) : ModInfo := infos.getD m default
  let isPkgMod (m : Name) : Bool := match infos[m]? with
    | some i => !i.toolchain
    | none => false
  -- The package modules of `m`'s import closure, `m` excluded; an error if `m` is among them.
  let closure (m : Name) : Except String (Array Name) := Id.run do
    let mut seen : Std.HashSet Name := {}
    let mut out : Array Name := #[]
    let mut todo := (info m).imports.filter isPkgMod
    repeat
      let some k := todo.back? | break
      todo := todo.pop
      if k == m then return .error s!"module {m} is in its own import closure (an import cycle)"
      if seen.contains k then continue
      seen := seen.insert k
      out := out.push k
      todo := todo ++ (info k).imports.filter isPkgMod
    return .ok out
  let work (m : Name) : IO (Array String) := do
    let ks ← match closure m with
      | .ok ks => pure ks
      | .error e => return #[e]
    let mut ctx := base
    for k in ks.push m do
      for c in (info k).names do
        if let some o := modOf[c]? then
          if o != m && isPkgMod o then ctx := kernelAdd ctx first[c]!
    let mut own : Std.HashMap Name ConstantInfo := {}
    for c in (info m).names, ci in (info m).consts do
      if modOf[c]? == some m then own := own.insert c ci
    let env ← try ctx.replay own catch e =>
      return #[s!"the kernel rejects a replayed constant: {e.toString.replace "\n" " "}"]
    let mut errs : Array String := #[]
    for (m', ci) in copies do
      unless m' == m do continue
      let .thmInfo v := ci | continue
      match env.addDeclCore 0 0 (.thmDecl { v with name := `_axiomGate.copy }) none with
      | .ok _ => pure ()
      | .error _ => errs := errs.push s!"the kernel rejects the proof of {v.name} in {m}"
    return errs
  let queue := pkgMods.qsort fun a b => (info a).consts.size > (info b).consts.size
  let next ← IO.mkRef 0
  let worker : IO (Array (Name × Array String × Nat)) := do
    let mut out := #[]
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      let some m := queue[i]? | break
      let t ← IO.monoMsNow
      let errs ← try work m catch e => pure #[s!"replaying module {m}: {e}"]
      out := out.push (m, errs, (← IO.monoMsNow) - t)
    return out
  let tasks ← (Array.range (max jobs 1)).mapM fun _ => IO.asTask worker .dedicated
  let mut errors : Array String := #[]
  let mut times : Array (Name × Nat) := #[]
  for t in tasks do
    match ← IO.wait t with
    | .ok r =>
      for (m, errs, ms) in r do
        errors := errors ++ errs
        times := times.push (m, ms)
    | .error e => errors := errors.push s!"a replay worker failed: {e}"
  return (errors, times)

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
  -- `--jobs N` first: the replay's workers.
  let (jobs, args) := match args with
    | "--jobs" :: n :: rest => (n.toNat?.getD 1, rest)
    | _ => (1, args)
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
        else if (realizedFor? c).any (fun f => modOf.contains f || modOf.contains (privateToUserName f))
            && sameTheorem false first[c]! ci then
          -- Another copy of a realized lemma about a constant of the closure (whose module comes
          -- first), checked on its own. A toolchain module's copy, as the one its .olean records,
          -- is the reference.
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
  let tRead ← IO.monoMsNow
  let readS := (tRead - start) / 1000
  -- The first copy of each of the package's names, as `modOf` and `first` have it; the others are
  -- `copies`, whose proofs go through the kernel on their own, in their module's replay.
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  for m in pkgMods do
    for c in (info m).names do
      if modOf[c]? == some m then newConsts := newConsts.insert c first[c]!
  let (replayErrors, times) ←
    replayModules base.toKernelEnv infos pkgMods modOf first copies jobs
  let tReplay ← IO.monoMsNow
  let replayS := (tReplay - tRead) / 1000
  for e in replayErrors do
    IO.println s!"error: axiom gate: {e}"
  -- A rejected copy of a realized lemma fails the gate; any other replay error stops it.
  if replayErrors.any (!·.startsWith "the kernel rejects the proof") then return 1
  unless replayErrors.isEmpty do rc := 1
  let slowest := (times.qsort fun a b => a.2 > b.2).toList.take 3 |>.map
    fun (m, ms) => s!"{m} {ms / 1000} s"
  IO.println <|
    s!"axiom gate: kernel replay in {jobs} workers, slowest modules: {", ".intercalate slowest}"
  -- A replayed constant is the one the kernel checked: inductive types' constructors and recursors
  -- were compared with those the kernel generates.
  let find? (n : Name) : Option ConstantInfo := newConsts[n]?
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
  -- What the modules trust without proof, and their instances, read from the modules imported with
  -- their extensions (attributes): only when each name is one constant, which the import needs.
  let mut trusted : Array (Name × Name × String) := #[]
  let mut nOpaque := 0
  let mut nExtern := 0
  let mut nImplementedBy := 0
  let mut nInstance := 0
  let tAxioms ← IO.monoMsNow
  if dupErrors.isEmpty then
    (unsafe enableInitializersExecution : BaseIO Unit)  -- each import with extensions needs it
    let full? ← try
        pure (Except.ok (← importModules (want.map fun m => ({ module := m } : Import)) {}
          (loadExts := true)))
      catch e => pure (Except.error e.toString)
    match full? with
    | .error e =>
      IO.println s!"error: axiom gate: cannot import the modules to list what they trust: {e}"
      rc := 1
    | .ok full =>
      for m in order do
        unless wanted.contains m do continue
        for ci in (info m).consts do
          if Meta.isInstanceCore full ci.name then nInstance := nInstance + 1
          let how := trustedHow full ci
          if how.isEmpty then continue
          if ci matches .opaqueInfo _ then nOpaque := nOpaque + 1
          if isExtern full ci.name then nExtern := nExtern + 1
          if (Compiler.implementedByAttr.getParam? full ci.name).isSome then
            nImplementedBy := nImplementedBy + 1
          trusted := trusted.push (m, ci.name, ", ".intercalate how.toList)
  let tTrusted ← IO.monoMsNow
  IO.println s!"axiom gate: times: reading and importing {readS} s, kernel replay {replayS} s, \
    axioms and executable roots {(tAxioms - tReplay) / 1000} s, \
    importing to list what is trusted {(tTrusted - tAxioms) / 1000} s"
  unless trusted.isEmpty do
    -- By module, then by name; a space sorts before the dot of a submodule.
    let key : Name × Name × String → String := fun (m, nm, _) => s!"{m} {nm}"
    IO.println s!"axiom gate: {trusted.size} constants trusted without proof, by module:"
    for (m, nm, how) in trusted.qsort (fun a b => key a < key b) do
      IO.println s!"  {nm} ({m}): {how}"
  let counts := ", ".intercalate <| (kinds.toList.mergeSort (fun a b => a.1 ≤ b.1)).map
    fun (k, c) => s!"{c} {k}"
  let accepted := (verdicts.toList.filter (·.2.isNone)).length
  let summary := s!"{n} constants in {want.size} modules of {roots.toList} ({counts}; " ++
    s!"{nPrivate} private, {nInternal} internal, {nInstance} instances; " ++
    s!"{trusted.size} trusted without proof: {nOpaque} opaque, {nExtern} @[extern], " ++
    s!"{nImplementedBy} @[implemented_by]; {nDup} theorems defined again by another " ++
    s!"module, {copies.size} of them realized lemmas with another proof, checked; " ++
    s!"{newConsts.size} constants replayed through " ++
    s!"the kernel in {replayS} s ({jobs} workers); {exeRoots.length} executable roots checked on their own; " ++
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

# language_gate DIR GATE CMD...: a language package in DIR, built: the lexical check of its
# modules (hygiene.py --language), the style rule of its executable roots, and the gate program
# GATE, run in DIR as `CMD --run GATE ARGS` (`lake env lean`; plain `lean` in the self-test). Status
# 2 if the row is wrong, 1 if a check fails, 0 otherwise.
language_gate() {
  _ld=$1; _lg=$2; shift 2
  _plan=$(pkg_py "$_ld" plan) || return 2
  _lrc=0
  python3 -I "$here/scripts/hygiene.py" --language "$_ld/layers.toml" || _lrc=1
  # shellcheck disable=SC2046  # module names, no whitespace
  style_roots "$_ld" $(echo "$_plan" | sed -n 's/^exe //p') || _lrc=1
  # shellcheck disable=SC2046  # module names, no whitespace
  (cd "$_ld" && "$@" --run "$_lg" --jobs "$jobs" $(plan_args "$_plan")) || _lrc=1
  return "$_lrc"
}

# self_test: temporary modules, gated without the package (plain `lean`, LEAN_PATH=tmp), executable
# roots and language packages. Each case must fail or pass as planted, and its output must match
# each of its reasons (extended regexes over the gate's output, separated by `;`): a failing case
# its planted offender, a passing one the property it exercises. The cases:
#   AxSorry       a private def using `sorry`
#   AxDecl        a private theorem using a declared axiom
#   AxOrphan      a `sorry` in a module under the root's directory that the root does not import
#   AxGroup.Lib   a `sorry` in a module under a dotted root's folder
#   AxMemo        one name, a def in one module and a `sorry` theorem in another
#   AxMainSorry   two modules defining `main`, one of them `sorry`
#   AxDupSame     one theorem name in two modules, proved by `sorry` in one and `rfl` in the other
#   AxBvOff       a `bv_decide` proof outside the roots allowed it
#   AxBvUnlisted  a `bv_decide` certificate that is not listed
#   AxBvNative    a `native_decide` proof in a root allowed `bv_decide`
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
#   AxCycle       an import cycle among the modules' .olean files, which the per-module replay
#                 must refuse
#   AxCongrForged a congruence lemma realized in one module, and its statement proved by `sorry`
#                 and added in another
#   AxCongrOrphan a theorem named as a congruence lemma of a constant that does not exist, in two
#                 modules
#   AxMod*        a dependency outside the file list whose files are of Lean's module system, as
#                 Mathlib is to a package that imports it, and a module of the file list that
#                 imports it: an axiom (AxModAxiom) or a `sorry` (AxModSorry) used by a private
#                 theorem behind a public one; a congruence lemma realized there and a theorem of
#                 another statement of the same name (AxModCongr). A module built as one, then
#                 built again outside the module system with a `sorry`, its old parts left beside
#                 it (AxModStale); a module of the module system without its `.olean.private`
#                 (AxModNoPriv)
#   Root*       an executable root module outside the libraries, checked in its own
#                 environment: `sorry` (RootSorry), `admit`, `sorryAx`, a `sorry` macro from a
#                 library (RootMacro), with no `root` line in lakefile.toml (RootNoRoot), with an
#                 indented `root` line, with a single-quoted one, a theorem of `False` added with
#                 `debug.skipKernelTC` (RootKtc); and the style rule (RootLong)
#   Lang*         a language package gated from its layers.toml as `--language` does: a
#                 `bv_decide` proof in its code, outside its `bv_decide` roots (LangBvOff), a
#                 `native_decide` in an `example`, which only the lexical check sees (LangNative),
#                 an executable root using `sorry` (LangExe), a `bv_decide` root outside the row
#                 (LangBvRoot), a row with no root (LangNoRow)
#   controls, which must pass: AxClean (nothing listed as trusted), AxTrust (an `opaque`, an
#   `@[extern]`, an `@[implemented_by]`, a `partial def` and an `initialize`, each listed as
#   trusted), AxBv (a listed `bv_decide` proof in a root allowed it), AxEqDup (an equation lemma
#   that two modules realize), AxCongrCore (a congruence lemma that a module realizes and a
#   toolchain module holds too), AxModOk (a dependency of the module system: a public theorem
#   whose proof uses a private one, which only the private part holds, and a congruence lemma that
#   two of its modules realize), RootOk (an executable root that only calls a library function),
#   LangOk (a language with tests, an executable root and a listed certificate)
self_test() {
  tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
  printf 'private def planted : Nat := sorry\ntheorem fine : True := trivial\n' \
    > "$tmp/AxSorry.lean"
  printf 'axiom planted : False\nprivate theorem bad : 1 = 2 := planted.elim\n' \
    > "$tmp/AxDecl.lean"
  printf 'def clean (n : Nat) : Nat := n + 1\ninstance : Inhabited (Fin 1) := ⟨0⟩\n' \
    > "$tmp/AxClean.lean"
  # AxOrphan imports AxOrphan.A only; AxOrphan/B.lean (a `sorry`) is imported by nothing in the
  # library, as a module that only the tests import.
  mkdir -p "$tmp/AxOrphan" "$tmp/AxMemo" "$tmp/AxMainSorry" "$tmp/AxDupSame" "$tmp/AxCertZz" \
    "$tmp/AxCertFar" "$tmp/AxEqDup" "$tmp/AxEqForged" "$tmp/AxGroup/Lib"
  printf 'theorem AxOrphan.A.fine : True := trivial\n' > "$tmp/AxOrphan/A.lean"
  printf 'theorem AxOrphan.B.cheat : 1 = 2 := sorry\n' > "$tmp/AxOrphan/B.lean"
  printf 'import AxOrphan.A\n' > "$tmp/AxOrphan.lean"
  # AxGroup.Lib: a dotted root, files AxGroup/Lib.lean and AxGroup/Lib/, as a library of a group.
  printf 'theorem AxGroup.Lib.A.cheat : 1 = 2 := sorry\n' > "$tmp/AxGroup/Lib/A.lean"
  printf 'theorem AxGroup.Lib.fine : True := trivial\n' > "$tmp/AxGroup/Lib.lean"
  printf 'def AxMemo.dup : Nat := 1\n' > "$tmp/AxMemo/A.lean"
  { echo 'theorem AxMemo.dup : 1 = 2 := sorry'
    echo 'theorem AxMemo.B.boom : False := absurd AxMemo.dup (by decide)'; } > "$tmp/AxMemo/B.lean"
  printf 'def main : IO Unit := pure ()\n' > "$tmp/AxMainSorry/A.lean"
  printf 'def main : IO Unit := sorry\n' > "$tmp/AxMainSorry/B.lean"
  printf 'theorem AxDupSame.t : 1 = 1 := sorry\n' > "$tmp/AxDupSame/A.lean"
  printf 'theorem AxDupSame.t : 1 = 1 := rfl\n' > "$tmp/AxDupSame/B.lean"
  printf 'import AxDupSame.A\nimport AxDupSame.B\n' > "$tmp/AxDupSame.lean"
  # AxTrust: each way a build trusts a constant without proof, and no axiom, so it passes.
  {
    printf 'opaque AxTrust.hook : Nat → Nat\n'
    printf '@[extern "ax_hook"] opaque AxTrust.cHook : Nat → Nat\n'
    printf 'def AxTrust.spec (n : Nat) : Nat := n + 1\n'
    printf '@[implemented_by AxTrust.spec] def AxTrust.fast (n : Nat) : Nat := n + 1\n'
    printf 'partial def AxTrust.loop (n : Nat) : Nat := AxTrust.loop n\n'
    printf 'initialize AxTrust.counter : IO.Ref Nat ← IO.mkRef 0\n'
  } > "$tmp/AxTrust.lean"
  # What the gate must list of AxTrust: each constant, with how it is trusted, and the count.
  t1='AxTrust\.hook \(AxTrust\): opaque$'
  t2='AxTrust\.cHook \(AxTrust\): opaque, @\[extern\]$'
  t3='AxTrust\.fast \(AxTrust\): @\[implemented_by AxTrust\.spec\]$'
  t4='AxTrust\.loop \(AxTrust\): opaque \(partial def\)$'
  t5='AxTrust\.counter \(AxTrust\): opaque \(initialize\)$'
  t6=' 5 trusted without proof: 4 opaque, 1 @\[extern\], 1 @\[implemented_by\]'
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
  # Congruence lemmas, which Lean realizes on demand as it does equation lemmas. AxCongrForged.A
  # realizes `f.hcongr_1`; AxCongrForged.B adds its statement, as Lean computes it, proved by
  # `sorry`, and comes second. AxCongrOrphan.A and .B each declare a theorem named as a congruence
  # lemma of `AxCongrOrphan.g`, which does not exist. AxCongrCore.B realizes
  # `Quotient.lift.congr_simp`, which the toolchain's Std.Data.ExtDHashMap.Lemmas, imported by
  # AxCongrCore.A, holds too.
  mkdir -p "$tmp/AxCongrForged" "$tmp/AxCongrOrphan" "$tmp/AxCongrCore"
  printf 'def AxCongrForged.f (n : Nat) : Nat := n + 1\n' > "$tmp/AxCongrForged/F.lean"
  { echo 'import AxCongrForged.F'
    echo 'theorem AxCongrForged.A.t : True := by have := @AxCongrForged.f.hcongr_1; trivial'
  } > "$tmp/AxCongrForged/A.lean"
  { echo 'import Lean'
    echo 'import AxCongrForged.F'
    echo 'open Lean Elab Command Term Meta'
    echo 'run_cmd liftTermElabM do'
    echo '  let thm ← mkHCongrWithArity (mkConst `AxCongrForged.f) 1'
    echo '  addDecl (.thmDecl { name := `AxCongrForged.f.hcongr_1, levelParams := [],'
    echo '                      type := thm.type, value := ← mkSorry thm.type false })'
  } > "$tmp/AxCongrForged/B.lean"
  # Two proofs, or the copies would be one theorem with one proof, which needs no exception.
  printf 'theorem AxCongrOrphan.g.congr_simp : True := trivial\n' > "$tmp/AxCongrOrphan/A.lean"
  printf 'theorem AxCongrOrphan.g.congr_simp : True := True.intro\n' > "$tmp/AxCongrOrphan/B.lean"
  printf 'import Std.Data.ExtDHashMap.Lemmas\ntheorem AxCongrCore.A.t : True := trivial\n' \
    > "$tmp/AxCongrCore/A.lean"
  printf 'theorem AxCongrCore.B.t : True := by have := @Quotient.lift.congr_simp.{1, 1}; trivial\n' \
    > "$tmp/AxCongrCore/B.lean"
  # AxMod*: the dependency ${case}Dep, files of Lean's module system (`module`, `public`, `private`)
  # but AxModCongrDep.C, and the case's own modules, outside it, which import the dependency.
  # The private theorem `h` is in the dependency's .olean.private only, and the public `bad` and
  # `f_eq` are axioms in its .olean.
  for m in AxModOk AxModAxiom AxModSorry AxModCongr; do mkdir -p "$tmp/${m}Dep"; done
  mkdir -p "$tmp/AxModCongr"
  { echo 'module'
    echo 'public def AxModOkDep.f (n : Nat) : Nat := n + 1'
    echo 'private theorem AxModOkDep.h (n : Nat) : AxModOkDep.f n = n + 1 := rfl'
    echo 'public theorem AxModOkDep.f_eq (n : Nat) : AxModOkDep.f n = n + 1 := AxModOkDep.h n'
  } > "$tmp/AxModOkDep/A.lean"
  printf 'module\npublic def AxModCongrDep.f (n : Nat) : Nat := n + 1\n' > "$tmp/AxModCongrDep/A.lean"
  for d in AxModOkDep/B AxModOkDep/C AxModCongrDep/B; do
    p=${d%%/*}; q=$(echo "$d" | tr / .)
    { echo 'module'
      echo "public import $p.A"
      echo "public theorem $q.c (a b : Nat) (h : a = b) : $p.f a = $p.f b :="
      echo "  $p.f.congr_simp _ _ h"
    } > "$tmp/$d.lean"
  done
  { echo 'import Lean'
    echo 'import AxModCongrDep.A'
    echo 'open Lean Elab Command'
    echo 'def AxModCongrDep.C.decl : Declaration := .thmDecl {'
    echo '  name := `AxModCongrDep.f.congr_simp, levelParams := [], type := mkConst ``True,'
    echo '  value := mkConst ``True.intro, all := [`AxModCongrDep.f.congr_simp] }'
    echo 'run_cmd liftCoreM <| addDecl AxModCongrDep.C.decl'
  } > "$tmp/AxModCongrDep/C.lean"
  { echo 'import AxModOkDep.B'
    echo 'import AxModOkDep.C'
    echo 'theorem AxModOk.t : AxModOkDep.f 1 = 2 := AxModOkDep.f_eq 1'
    echo 'theorem AxModOk.u (a b : Nat) (h : a = b) : AxModOkDep.f a = AxModOkDep.f b :='
    echo '  AxModOkDep.C.c a b h'
  } > "$tmp/AxModOk.lean"
  { echo 'module'
    echo 'private axiom AxModAxiomDep.planted : 1 = 2'
    echo 'private theorem AxModAxiomDep.h : 1 = 2 := AxModAxiomDep.planted'
    echo 'public theorem AxModAxiomDep.bad : 1 = 2 := AxModAxiomDep.h'
  } > "$tmp/AxModAxiomDep/A.lean"
  { echo 'module'
    echo 'private theorem AxModSorryDep.h : 1 = 2 := sorry'
    echo 'public theorem AxModSorryDep.bad : 1 = 2 := AxModSorryDep.h'
  } > "$tmp/AxModSorryDep/A.lean"
  for m in AxModAxiom AxModSorry; do
    printf 'import %sDep.A\ntheorem %s.t : 1 = 2 := %sDep.bad\n' "$m" "$m" "$m" > "$tmp/$m.lean"
  done
  printf 'import AxModCongrDep.B\ntheorem AxModCongr.t : True := trivial\n' > "$tmp/AxModCongr.lean"
  printf 'import AxModCongrDep.C\ntheorem AxModCongr.C.t : True := trivial\n' \
    > "$tmp/AxModCongr/C.lean"
  # The gate, compiled once: each case runs it as `lean --run Run.lean`, a module that imports it,
  # rather than elaborating it again.
  mkdir -p "$tmp/gate"
  gate_source > "$tmp/gate/Gate.lean"
  printf 'import Gate\n' > "$tmp/gate/Run.lean"
  if ! lean -R "$tmp/gate" -o "$tmp/gate/Gate.olean" "$tmp/gate/Gate.lean" > "$tmp/gate.build" 2>&1
  then
    cat "$tmp/gate.build"; echo "axioms self-test: FAILED (the gate program does not compile)"
    return 1
  fi
  # The cases, NAME:WANT:REASONS, one per line of $tmp/cases; self_test_case runs each.
  for case in \
    'AxSorry:fail:sorry: _private.*planted uses \[sorryAx\]' \
    'AxDecl:fail:_private.*bad uses \[planted\]' \
    'AxOrphan:fail:sorry: AxOrphan.B.cheat uses \[sorryAx\]' \
    'AxGroup.Lib:fail:sorry: AxGroup.Lib.A.cheat uses \[sorryAx\]' \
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
    'AxCycle:fail:module AxCycle.A is in its own import closure;module AxCycle.B is in its own' \
    'AxEqForged:fail:AxEqForged.f.eq_1._copy_in.AxEqForged.B uses \[sorryAx\]' \
    'AxCongrForged:fail:AxCongrForged.f.hcongr_1._copy_in.AxCongrForged.B uses \[sorryAx\]' \
    'AxCongrOrphan:fail:AxCongrOrphan.g.congr_simp is defined twice' \
    'AxModAxiom:fail:AxModAxiom.t uses \[_private\..*AxModAxiomDep\.planted\]' \
    'AxModSorry:fail:sorry: AxModSorry.t uses \[sorryAx\]' \
    'AxModCongr:fail:AxModCongrDep.f.congr_simp is defined twice' \
    'AxModStale:fail:sorry: AxModStale.t uses \[sorryAx\]' \
    'AxModNoPriv:fail:cannot read .*AxModNoPriv.olean.private, a part of module AxModNoPriv' \
    'AxCongrCore:pass:[1-9][0-9]* of them realized lemmas with another proof;standard axioms only' \
    'AxModOk:pass:[1-9][0-9]* theorems defined again by another module;standard axioms only' \
    'AxBv:pass:[1-9][0-9]* use bv_decide certificates \(1 rechecked\)' \
    'AxEqDup:pass:[1-9][0-9]* theorems defined again by another module' \
    'AxClean:pass: 0 trusted without proof: 0 opaque;standard axioms only' \
    "AxTrust:pass:$t1;$t2;$t3;$t4;$t5;$t6"; do
    printf '%s\n' "$case"
  done > "$tmp/cases"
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
    printf '%s\n' "$case"
  done >> "$tmp/cases"
  # Language packages, gated from their layers.toml as `--language` does, with plain `lean`: the
  # code `Lang` (with `Lang.Proofs`, the user proofs allowed `bv_decide`), its tests `Lang.Tests`,
  # and an executable root `LangMain` among the roots of the tests.
  for case in \
    'LangBvOff:fail:Lang.Fast.ok uses \[Lang.Fast.ok._native.bv_decide;Lang/Fast.lean:2:.*bv_decide' \
    'LangNative:fail:Lang/Tests/Ex.lean:1:.*native_decide;standard axioms only' \
    'LangExe:fail:executable root LangMain: main uses \[sorryAx\]' \
    'LangBvRoot:fail:bv_decide root Other.Proofs is not under a root' \
    'LangNoRow:fail:has no root module' \
    'LangOk:pass:1 executable roots checked on their own;[1-9][0-9]* use bv_decide certificates \(1 rechecked\)'; do
    printf '%s\n' "$case"
  done >> "$tmp/cases"
  # Every case built and gated at once, $jobs at a time; then each verdict, in the order above.
  sed 's/:.*//' "$tmp/cases" |
    xargs -P "$jobs" -n 1 sh "$here/scripts/axioms.sh" --self-test-case "$tmp"
  errors=0; cases=0
  # check NAME WANT REASONS: record one case's verdict, from its status $rc and output
  # $tmp/NAME.out; each of the REASONS (`;`-separated) must show in the output.
  check() {
    cases=$((cases + 1))
    got=pass; [ "$rc" -ne 0 ] && got=fail
    # The first reason the output does not match, if any (no globbing: the reasons hold brackets).
    missing=; set -f; _ifs=$IFS; IFS=';'
    for _r in $3; do
      [ -z "$missing" ] && ! grep -q -E -- "$_r" "$tmp/$1.out" && missing=$_r
    done
    IFS=$_ifs; set +f
    if [ "$got" != "$2" ]; then
      echo "FAIL $1: gate ${got}ed, expected $2:"; cat "$tmp/$1.out"; errors=$((errors + 1))
    elif [ -n "$missing" ]; then
      echo "FAIL $1: ${got}ed, but its output does not match the planted reason ($missing):"
      cat "$tmp/$1.out"; errors=$((errors + 1))
    else
      echo "ok   $1: ${got}ed$([ -n "$3" ] && echo " ($(grep -m1 -o -E -- "${3%%;*}" "$tmp/$1.out"))")"
    fi
  }
  while IFS= read -r case; do
    m=${case%%:*}; rest=${case#*:}; want=${rest%%:*}; reason=${rest#*:}
    if [ -f "$tmp/$m.nocompile" ]; then
      cat "$tmp/$m.nocompile"; errors=$((errors + 1)); cases=$((cases + 1))
    elif [ ! -f "$tmp/$m.rc" ]; then
      echo "FAIL $m: the case did not finish"; errors=$((errors + 1)); cases=$((cases + 1))
    else
      rc=$(cat "$tmp/$m.rc"); check "$m" "$want" "$reason"
    fi
  done < "$tmp/cases"
  echo "axioms self-test: $([ "$errors" -eq 0 ] && echo ok || echo FAILED) ($errors errors, $cases cases)"
  [ "$errors" -eq 0 ]
}

# self_test_case TMP NAME: one case of the self-test, in the folder TMP that self_test prepared: its
# modules built, then the compiled gate run on them as the real run does, with two workers (the
# replay's parallel path). Writes the gate's output to TMP/NAME.out and its status to TMP/NAME.rc,
# or, if a module does not compile, why to TMP/NAME.nocompile.
self_test_case() {
  tmp=$1; m=$2; jobs=2; run="$tmp/gate/Run.lean"
  # build DIR MODULE...: compile each module of DIR, in order; status 1 if one does not compile.
  build() {
    _bd=$1; shift
    for _f in "$@"; do
      _src="$_bd/$(echo "$_f" | tr . /).lean"
      if ! LEAN_PATH="$_bd" lean -R "$_bd" -o "${_src%.lean}.olean" "$_src" > "$tmp/$m.build" 2>&1
      then
        { echo "FAIL $m: $_f does not compile"; cat "$tmp/$m.build"; } > "$tmp/$m.nocompile"
        return 1
      fi
    done
  }
  case $m in
    AxCycle)
      # AxCycle.A, then AxCycle.B, which imports it, then AxCycle.A again, importing AxCycle.B:
      # building it reads the first AxCycle.A through AxCycle.B.
      mkdir -p "$tmp/AxCycle"
      printf 'theorem AxCycle.A.t : True := trivial\n' > "$tmp/AxCycle/A.lean"
      build "$tmp" AxCycle.A || return 0
      printf 'import AxCycle.A\ntheorem AxCycle.B.t : True := AxCycle.A.t\n' > "$tmp/AxCycle/B.lean"
      build "$tmp" AxCycle.B || return 0
      printf 'import AxCycle.B\ntheorem AxCycle.A.u : True := trivial\n' > "$tmp/AxCycle/A.lean"
      build "$tmp" AxCycle.A || return 0
      LEAN_PATH="$tmp:$tmp/gate" lean --run "$run" --jobs "$jobs" "$m" -- AxCycle.A AxCycle.B \
        > "$tmp/$m.out" 2>&1
      echo $? > "$tmp/$m.rc" ;;
    AxModStale|AxModNoPriv)
      # A module of the module system, built; then AxModStale is built again outside it, with a
      # `sorry`, which writes its .olean only, and AxModNoPriv loses its .olean.private.
      printf 'module\npublic theorem %s.t : 1 = 1 := rfl\n' "$m" > "$tmp/$m.lean"
      build "$tmp" "$m" || return 0
      case $m in
        AxModStale) printf 'theorem AxModStale.t : 1 = 2 := sorry\n' > "$tmp/$m.lean"
                    build "$tmp" "$m" || return 0 ;;
        AxModNoPriv) rm -f "$tmp/$m.olean.private" ;;
      esac
      LEAN_PATH="$tmp:$tmp/gate" lean --run "$run" --jobs "$jobs" "$m" -- "$m" > "$tmp/$m.out" 2>&1
      echo $? > "$tmp/$m.rc" ;;
    AxMod*)
      # The dependency first (A before the modules that import it), then the case's modules,
      # which alone are the file list.
      # shellcheck disable=SC2046  # module names, no whitespace
      build "$tmp" $(modules "$tmp" "${m}Dep") $(modules "$tmp" "$m" | sort -r) || return 0
      # shellcheck disable=SC2046  # module names, no whitespace
      LEAN_PATH="$tmp:$tmp/gate" lean --run "$run" --jobs "$jobs" "$m" -- $(modules "$tmp" "$m") \
        > "$tmp/$m.out" 2>&1
      echo $? > "$tmp/$m.rc" ;;
    Ax*)
      # shellcheck disable=SC2046  # module names, no whitespace
      build "$tmp" $(modules "$tmp" "$m" | sort -r) || return 0  # AxOrphan.B, AxOrphan.A, AxOrphan
      case $m in
        AxBv) bv="--bv-decide $m --certificate $m.ok._native.bv_decide.ax_1_5" ;;
        AxCertZz|AxCertFar) bv="--bv-decide $m --certificate $m.Real.ok._native.bv_decide.ax_1_5" ;;
        AxBvUnlisted|AxBvNative) bv="--bv-decide $m" ;;
        AxForged*) bv="--bv-decide $m --certificate $m.cheat._native.bv_decide.ax_1_1" ;;
        AxStale) bv="--bv-decide $m --certificate $m.gone._native.bv_decide.ax_1_1" ;;
        *) bv="" ;;
      esac
      # shellcheck disable=SC2046,SC2086  # module names, no whitespace
      LEAN_PATH="$tmp:$tmp/gate" lean --run "$run" --jobs "$jobs" $bv "$m" -- \
        $(modules "$tmp" "$m") > "$tmp/$m.out" 2>&1
      echo $? > "$tmp/$m.rc" ;;
    Root*)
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
      build "$d" Lib "$m" || return 0
      {
        roots=$(pkg_py "$d" exes)
        [ "$roots" = "$m" ] || echo "error: the executable roots read are '$roots', not $m"
        # shellcheck disable=SC2086  # module names, no whitespace
        style_roots "$d" $roots; style=$?
        rootargs=""; for r in $roots; do rootargs="$rootargs --exe-root $r"; done
        # shellcheck disable=SC2086  # module names, no whitespace
        LEAN_PATH="$d:$tmp/gate" lean --run "$run" --jobs "$jobs" $rootargs Lib -- Lib
        [ $? -eq 0 ] && [ "$style" -eq 0 ] && [ "$roots" = "$m" ]
      } > "$tmp/$m.out" 2>&1
      echo $? > "$tmp/$m.rc" ;;
    Lang*)
      bvok='theorem Lang.Proofs.ok (x y : BitVec 8) (h : x < y) : x ≠ 255 := by bv_decide'
      d="$tmp/lang-$m"; mkdir -p "$d/Lang/Tests"
      cp "$here/lean-toolchain" "$d/"  # the gate runs in the package's folder, with its toolchain
      printf '[[lean_lib]]\nname = "Lang"\n\n[[lean_exe]]\nname = "lang-run"\nroot = "LangMain"\n' \
        > "$d/lakefile.toml"
      { case $m in LangNoRow) printf 'roots = []\n' ;; *) printf 'roots = ["Lang"]\n' ;; esac
        printf 'tests = ["Lang.Tests", "LangMain"]\nexternal = ["Init", "Std"]\nlibs = []\n'
        case $m in LangBvRoot) printf 'bv_decide = ["Other.Proofs"]\n' ;;
                   *) printf 'bv_decide = ["Lang.Proofs"]\n' ;; esac
        printf 'bv_decide_certificates = ["Lang.Proofs.ok._native.bv_decide.ax_1_5"]\n'
      } > "$d/layers.toml"
      printf 'def Lang.run : IO Unit := pure ()\n' > "$d/Lang.lean"
      printf 'import Std.Tactic.BVDecide\n%s\n' "$bvok" > "$d/Lang/Proofs.lean"
      printf 'import Lang\ntheorem Lang.Tests.fine : True := trivial\n' > "$d/Lang/Tests/A.lean"
      mods="Lang Lang.Proofs Lang.Tests.A"
      case $m in
        LangBvOff) printf 'import Std.Tactic.BVDecide\n%s\n' "$(echo "$bvok" | sed 's/Proofs/Fast/')" \
                     > "$d/Lang/Fast.lean"; mods="$mods Lang.Fast" ;;
        LangNative) printf 'example : 2 + 2 = 4 := by native_decide\n' > "$d/Lang/Tests/Ex.lean"
                    mods="$mods Lang.Tests.Ex" ;;
      esac
      case $m in LangExe) printf 'def main : IO Unit := sorry\n' ;;
                 *) printf 'import Lang\ndef main : IO Unit := Lang.run\n' ;; esac > "$d/LangMain.lean"
      # shellcheck disable=SC2086  # module names, no whitespace
      build "$d" $mods LangMain || return 0
      (LEAN_PATH="$d:$tmp/gate"; export LEAN_PATH; language_gate "$d" "$run" lean) \
        > "$tmp/$m.out" 2>&1
      echo $? > "$tmp/$m.rc" ;;
  esac
}

if [ "${1:-}" = --self-test ]; then self_test; exit $?; fi
if [ "${1:-}" = --self-test-case ]; then self_test_case "$2" "$3"; exit 0; fi

tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
gate_source > "$tmp/Gate.lean"

# A language package: its row's modules and executable roots, built as module targets (`+M`) in
# its folder, then gated there.
if [ -n "$lang" ]; then
  plan=$(pkg_py "$lang" plan) || exit 2
  targets=$(echo "$plan" | sed -n -e 's/^module /+/p' -e 's/^exe /+/p' | tr '\n' ' ')
  # shellcheck disable=SC2086  # module names, no whitespace
  out=$(cd "$lang" && lake build $targets 2>&1) ||
    { echo "$out"; echo "axioms.sh: lake build of the modules of $lang/layers.toml failed"; exit 1; }
  language_gate "$lang" "$tmp/Gate.lean" lake env lean
  exit $?
fi

# FVM: the requested roots (default FVM.Core); FVM allows `bv_decide` nowhere.
libs="${*:-FVM.Core}"
exes=$(pkg_py . exes) || exit 2
# shellcheck disable=SC2086  # module names, no whitespace
style_roots . $exes; style=$?
# Every module of the file list, built as a module target (`+M`): `lake build Lib` builds only the
# root's import closure, and a root module is not always the name of its lean_lib. The
# executables' roots too.
# shellcheck disable=SC2086  # library and module names, no whitespace
mods=$(modules . $libs)
targets=$( (echo "$mods"; echo "$exes") | sed '/^$/d; s/^/+/' | tr '\n' ' ')
# shellcheck disable=SC2086
out=$(lake build $targets 2>&1) || { echo "$out"; echo "axioms.sh: lake build $libs (and every module under it) failed"; exit 1; }
rootargs=""; for r in $exes; do rootargs="$rootargs --exe-root $r"; done
# shellcheck disable=SC2086  # module names, no whitespace
lake env lean --run "$tmp/Gate.lean" --jobs "$jobs" $rootargs $libs -- $mods; rc=$?
[ "$rc" -eq 0 ] && [ "$style" -eq 0 ]
