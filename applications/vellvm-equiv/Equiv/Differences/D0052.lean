import Equiv.Differences.Vellvm.D0052
import Equiv.Differences.D0050

/-! # D-0052: a definition at a C library prototype, the scope statement (DIFFERENCES.md)

Program `differences/D-0052.ll`: `define i32 @puts(ptr %x) { ret i32 7 }`, and `@main` returns
`call i32 @puts(ptr null)`.

- **Vellvm** (`Vellvm.D0052.obs_D0052`): the call runs the module's body, `ret i32 7`. The control
  `puts_i32_ctl.ll` (`@puts(i32)`, not C's prototype) returns `i32 1` (`obs_D0052_ctl`), and
  `puts_nobuiltin.ll` (the call site `nobuiltin`) returns `i32 7` (`obs_D0052_nobuiltin`).
- **LLVM2Lean** refuses the module at elaboration: `checkLibcDefinitions`
  (`LLVM2Lean/Frontend/Elab/Module.lean:833`) raises `unsupported definition of @puts
  at the prototype of a library function LLVM recognises …`. Two statements:
  - `#ll_refused` (below) checks, when this file is built, that the front end `llvm2lean-run` uses
    (`Frontend.elaborateText`) refuses `D-0052.ll` with exactly that message. It runs the front end
    at elaboration time, as `ll_file%` does for every module a theorem here is about (no theorem
    can name a module the front end does not give).
  - `d52_refused`, in the kernel (`decide +kernel`): on the parser's module of `D-0052.ll`
    (`ll_raw%`), `checkLibcDefinitions` raises that error, for any elaborated module whose functions
    are the reproducer's (`@puts` at `ptr → i32` and `@main`). The kernel does not reduce the whole
    elaborator (its hash maps), so this is the check that refuses, not the full pipeline.
  - `libraryProto` (`Module.lean:619`) asks TargetLibraryInfo's table
    (`StdLib.tliRecognises`, `IR/Syntax/StdLib.lean:266`), a `Std.HashMap` folded from the
    generated `Tli.lean` lines (`tliTable` :217, `tliProto?` :225), which the kernel does not
    reduce either. So `d52_refused` takes the table's `puts` entry as a hypothesis, `TliPuts`
    (`Tli.lean:416`, `puts Int Ptr`), and `libraryProto_eq` replaces the table by `protoK`, the
    same lookup with that entry written out. `TliPuts` is checked when this file is built
    (`#guard`, compiled code), as `#ll_refused` checks the whole refusal.
- **The mutation** (`d52nM`, `runL_d52n`): with a `nobuiltin` call site the front end accepts the
  module (`ll_file%` elaborates it, so `d52nM` exists), and LLVM2Lean returns `i32 7` at `Orc.zero`,
  as Vellvm does; `E2_d52n` is the agreement. (`checkLibcDefinitions` on its parse is not reduced in
  the kernel: there it consults `addressUses`, a hash set of names, and `String.hash` is compiled
  code.)
- **Scope**: the class is scope. LLVM2Lean's `unsupported` is a declared non-claim, so
  D-0052.ll has no LLVM2Lean module, no `m` with `CorrP p m`, and E1/E2 are not stated of it.
-/

namespace Equiv.Differences.D0052
open Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim
open Equiv.Differences.Vellvm.D0052 (d52nP obs_D0052_nobuiltin)
open Equiv.Differences.D0050 (quietRet quietRet_some)

section Meta
open Lean Elab Term Command

/-- `ll_raw% "path.ll"`: the parser's module of an `.ll` file (`Frontend.parseModule`), before
elaboration, as a literal. The `Repr` is printed on one line and the field `section` (a keyword) is
quoted, so that it re-reads. -/
elab "ll_raw% " s:str : term => do
  match LLVM2Lean.Frontend.parseModule (← Equiv.Corr.Literal.readFixture s.getString) with
  | .error e => throwError "ll_raw%: {e}"
  | .ok m =>
    let txt := ((repr m).pretty 1000000).replace "section :=" "«section» :="
    match Parser.runParserCategory (← getEnv) `term txt with
    | .error e => throwError "ll_raw%: cannot re-read the module: {e}"
    | .ok stx => elabTerm stx (some (mkConst ``LLVM2Lean.Frontend.Raw.Module))

/-- `#ll_refused "path.ll" "message"`: fails unless the front end (`Frontend.elaborateText`)
refuses the file with exactly `message`. -/
elab "#ll_refused " s:str e:str : command => do
  match LLVM2Lean.Frontend.elaborateText (← liftCoreM <| Equiv.Corr.Literal.readFixture s.getString) with
  | .ok _ => throwError "#ll_refused: the front end accepts {s.getString}"
  | .error err =>
    unless err == e.getString do
      throwError "#ll_refused: the front end refuses {s.getString} with another message: {err}"

end Meta

/-- The front end's refusal of D-0052.ll (`checkLibcDefinitions`). -/
def msg : String := "unsupported definition of @puts at the prototype of a library function LLVM recognises: LLVM treats its calls as the library function's, whose undefined behaviour running the module's body would not have (LangRef c46feed:14373-14377)"

-- **LLVM2Lean refuses D-0052.ll**, checked when this file is built.
#ll_refused "differences/D-0052.ll" "unsupported definition of @puts at the prototype of a library function LLVM recognises: LLVM treats its calls as the library function's, whose undefined behaviour running the module's body would not have (LangRef c46feed:14373-14377)"

section L
open LLVM2Lean FVM LLVM2Lean.IR

/-- D-0052.ll, LLVM2Lean's parser (before elaboration). -/
def d52R : LLVM2Lean.Frontend.Raw.Module := ll_raw% "differences/D-0052.ll"
/-- `puts_nobuiltin.ll`, LLVM2Lean's parser. -/
def d52nR : LLVM2Lean.Frontend.Raw.Module := ll_raw% "fixtures/d0052/puts_nobuiltin.ll"
/-- `puts_nobuiltin.ll`, LLVM2Lean's front end (it accepts the module). -/
def d52nM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0052/puts_nobuiltin.ll"

/-- The error of an `Except`, if any. -/
def errOf {α : Type} : Except String α → Option String
  | .error e => some e
  | .ok _ => none

/-- TargetLibraryInfo's prototype of `puts` in LLVM2Lean's table (`StdLib.tliProto?`,
`IR/Syntax/StdLib.lean:225`; generated line `Tli.lean:416`, `puts Int Ptr`): it returns `int` and
takes one pointer. The table is a hash map, which the kernel does not reduce. -/
def TliPuts : Prop := StdLib.tliProto? "puts" = some ["Int", "Ptr"]

-- `TliPuts` holds of the table, checked when this file is built (compiled code).
#guard StdLib.tliProto? "puts" == some ["Int", "Ptr"]

/-- `StdLib.tliProto?` with the `puts` entry written out (equal to it under `TliPuts`). -/
def protoK (n : String) : Option (List String) :=
  if n = "puts" then some ["Int", "Ptr"] else StdLib.tliProto? n

/-- `Frontend.Elab.libraryProto` (`Module.lean:619`) over `protoK` in place of the table: the
same match as `StdLib.tliRecognises` (`StdLib.lean:266`), and not a replaceable C++ allocation
function. -/
def libraryProtoK (d : Decl) : Bool :=
  (match protoK d.name with
    | some ("?" :: _) => true
    | some (r :: ks) => StdLib.tliTyMatches r d.ty.ret &&
        StdLib.tliArgsMatch d.ty.varargs ks d.ty.params (some d.ty.ret)
    | _ => false) && !StdLib.cxxReplaceable d.name

/-- Under `TliPuts`, `libraryProto` is `libraryProtoK`. -/
theorem libraryProto_eq (hT : TliPuts) : Frontend.Elab.libraryProto = libraryProtoK := by
  funext d
  have hp : StdLib.tliProto? d.name = protoK d.name := by
    unfold protoK; split
    · next h => rw [h]; exact hT
    · rfl
  simp only [Frontend.Elab.libraryProto, StdLib.tliRecognises, libraryProtoK, hp]
  split <;> split <;> simp_all

set_option maxRecDepth 100000 in
/-- **The refusing check, in the kernel**: on D-0052.ll's parse, `checkLibcDefinitions` raises
`msg` for any module whose functions are the reproducer's (those of `d52nM`, the same `@puts` and
`@main` up to the call site's `nobuiltin`), given the table's `puts` entry (`TliPuts`). -/
theorem d52_refused (hT : TliPuts) (m : Module) (h : m.funcs = d52nM.funcs) :
    errOf (Frontend.Elab.checkLibcDefinitions d52R m) = some msg := by
  unfold Frontend.Elab.checkLibcDefinitions
  rw [h, libraryProto_eq hT]
  decide +kernel

set_option maxRecDepth 100000 in
/-- LLVM2Lean's run of `puts_nobuiltin.ll` at `Orc.zero`, in the kernel: the body runs, `ret 7`. -/
theorem d52n_run0 : quietRet (Exec.run {} d52nM (Exec.callSetup d52nM 1 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel

/-- The same run as an observation. -/
theorem runL_d52n : ObsL (runL d52nM 1 (pure []) Orc.zero) = .fin {} (.ret (.int 32 (.val 7))) := by
  obtain ⟨s, hr⟩ := quietRet_some d52n_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} d52nM 1 [] Orc.zero _ 1000 () () #[] _ hr]
  rfl

theorem start_d52n : startL d52nM "puts_nobuiltin.ll" = some (1, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := d52nM.funcs[1]) (by decide +kernel) (by rfl) (by rfl)

end L

open Equiv.Bridge (PtrMap ValRel)

/-- **E2 holds on the mutation** `puts_nobuiltin.ll`: both sides run the body and return `i32 7`. -/
theorem E2_d52n (ι : PtrMap) : E2 ι d52nP d52nM "puts_nobuiltin.ll" :=
  ⟨1, pure [], start_d52n, _, obs_D0052_nobuiltin, by
    rw [runL_d52n]
    exact ⟨rfl, ValRel.int (ι := ι) 32 (Vellvm.Numeric.Integers.repr 32 7)⟩⟩

end Equiv.Differences.D0052
