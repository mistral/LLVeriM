import Equiv.Obs
import Equiv.Bridge.Val
import Equiv.Fragment
import Equiv.Corr.Fragment
import Equiv.Sim.LCfg

/-!
# Whole programs: the observations compared by the flagship theorems

`E1 ι p m` is notion **E1, exact** for the two runs the executables make on one `.ll` file:

* **Vellvm**: `TopLevel.interpreter [string% "todo"] (TopLevel.link_all [p] [])`, exactly the
  run Vellvm in Lean makes of one file (`VellvmDriver/Main.lean:56-57`: `link_all` resolves the
  module's `#N` attribute groups and `!N` metadata, `resolve_module_refs`; `interpreter` then links
  the predefined functions, so the program it denotes is `Corr.lower p`), with Vellvm in Lean's
  default argument list (a singleton, so `argc = 1`), at the interpreter's parameters `ParamsV IPZ IPZTheory`
  (`TopLevel.lean:344`, infinite pointers). Its observation is `ObsV` (`Equiv/Obs.lean`), unique
  by `ObsV.unique`.
* **LLVM2Lean**: `runL m f args o`, the run `llvm2lean-run` makes of `main` (`Exec.run_done`),
  started as `Interp.prepare` starts it (`startL`, `Interp.lean:843-848`): for
  `i32 (i32, ptr)`, `argc = 1` and `argv = {file, NULL}`; for `i32 ()`, no argument
  (`mainArgsL`, `mainSetupG`, literal copies of `Interp.lean:517` and `:817`). Default configuration `SemCfg := {}` (no stack budget,
  `Budget.lean:72`), **every** oracle `o`. For `i32 (i32, ptr)` the run is `L.runMainL`.

`argv[0]` differs: Vellvm stores `"todo"`, LLVM2Lean the file name. F0 and F1 have no memory
operation, so no program in them reads it; from F3 on, E1 needs the same string on both sides.
The file name must be shorter than `2 ^ 32` bytes (`L.mainSetupL_argc1`: above that,
`argv[0]`'s allocation can be `oom` on LLVM2Lean's side).

Returned values are related by `ValRel ι` at `main`'s return type `i32`. `ι` is quantified in the
theorems; for F0/F1 no pointer is ever returned, so it plays no role there.
-/

namespace Equiv.Whole

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Bridge (PtrMap ValRel)

attribute [local instance] IPZ IPZTheory

/-- Vellvm's run of `p`, as Vellvm in Lean makes it (`VellvmDriver/Main.lean:56-57`): the module
linked alone (`link_all [p] []`, which resolves its `#N`/`!N` references), then `main` with the
argument list `["todo"]`. -/
def runV (p : Equiv.Fragment.Prog) : V.Tree :=
  Vellvm.Semantics.TopLevel.interpreter [string% "todo"] (Vellvm.Semantics.TopLevel.link_all [p] [])

/-- `main`'s index in `m`, as `llvm2lean-run` finds it (`Interp.lean:843`). -/
def mainIdx (m : LLVM2Lean.IR.Module) : Option LLVM2Lean.IR.FnId :=
  m.funcs.findIdx? (·.name == "main")

section Setup
open LLVM2Lean LLVM2Lean.IR FVM
variable {H : Type}

/-- The arguments `llvm2lean-run` passes to `main` (`Interp.lean:517`, `mainArgs`, copied
literally): `argc = 1` and `argv` for
`i32 (i32, ptr)`, otherwise the null value of each parameter (none for `i32 ()`). -/
def mainArgsL [HeapView H] [HeapMem H] (file : String) (fn : Func) :
    Except String (MG H (List Val)) :=
  if fn.ty == ⟨[.int 32, .ptr], .int 32, false⟩ then
    .ok do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]
  else do
    let vs ← fn.ty.params.mapM fun
      | .int w => pure (Val.int w (.val 0))
      | .fp f => pure (Val.int f.width (.val 0))
      | .ptr => pure (Val.ptr (.val Ptr.null))
      | t => throw s!"main parameter of type {repr t}"
    return pure vs

/-- `llvm2lean-run`'s set-up of `main` (`Interp.lean:817`, `mainSetup`, copied literally). -/
def mainSetupG [LHeap H] (m : Module) (f : FnId) (args : MG H (List Val)) : MG H CallTarget :=
  haveI : Who := Who.main
  do
    initModule m
    return { code := .fn f, args := ← args }

end Setup

/-- LLVM2Lean's run of `main` (index `f`, set-up `args` from `mainArgsL`) of `m`, as
`llvm2lean-run` makes it (`Exec.run_done`), at the default configuration `{}` and oracle `o`.

The executable runs at `Opts.cfg` (`Interp.lean:596`) instead: `bulkLimit := some (4 MiB)`,
`heapLimit`, `fp` and `noaliasExact` from its options, plus any per-file `; ORACLE-ARGS:` flags
(`Interp.lean:568`). On F0/F1 the two agree: there is no bulk operation, no heap, no floating
point and no `noalias`, and `noaliasExact := true` is the default exact run. From F3 on (memory,
`memcpy`/`memset`, heap) this configuration must be restated, not inherited. -/
def runL (m : LLVM2Lean.IR.Module) (f : LLVM2Lean.IR.FnId) (args : LLVM2Lean.IR.M (List LLVM2Lean.IR.Val))
    (o : FVM.Orc) :
    FVM.T LLVM2Lean.IR.Event (Except LLVM2Lean.IR.Outcome LLVM2Lean.IR.Ret × LLVM2Lean.IR.St) :=
  LLVM2Lean.IR.Exec.finish <$>
    (LLVM2Lean.IR.runSetup {} m (mainSetupG m f args)).run o LLVM2Lean.IR.St.init

/-- How `llvm2lean-run` starts `m` with file name `file`: `main`'s index `f` and the set-up of its
arguments (`Interp.prepare`, `Interp.lean:843-848`); `none` where the executable rejects the run
(no `main`, or a parameter type `mainArgs` cannot fill). -/
def startL (m : LLVM2Lean.IR.Module) (file : String) :
    Option (LLVM2Lean.IR.FnId × LLVM2Lean.IR.M (List LLVM2Lean.IR.Val)) := do
  let f ← mainIdx m
  let fn ← m.funcs[f]?
  match mainArgsL file fn with
  | .ok args => some (f, args)
  | .error _ => none

/-- The value relation of a whole run: `main` returns `i32`. -/
def RetRel (ι : PtrMap) : dvalue → LLVM2Lean.IR.Val → Prop :=
  ValRel ι (DTYPE_Base (DTYPE_I 32))

/-- `RetRel` does not depend on `ι`: at `i32` only `int` and `poison` relate, and neither
mentions `ι`. So quantifying `ι` in the theorems is not vacuous and costs nothing. -/
theorem RetRel_indep (ι ι' : PtrMap) (v : dvalue) (w : LLVM2Lean.IR.Val) :
    RetRel ι v w → RetRel ι' v w := by
  intro h
  unfold RetRel at *
  cases h with
  | int => exact .int _ _
  | poison _ _ ht => exact .poison _ _ ht

theorem RetRel_eq_empty (ι : PtrMap) : RetRel ι = RetRel PtrMap.empty := by
  funext v w
  exact propext ⟨RetRel_indep ι _ v w, RetRel_indep _ ι v w⟩

/-- A file name `llvm2lean-run` can be given without `argv`'s allocation running out of memory. -/
def FileOk (file : String) : Prop := file.toUTF8.toList.length < 2 ^ 32

/-- **E1, exact**: Vellvm's observation of `p` agrees with LLVM2Lean's observation of `m` under
every oracle; `m` has a `main`. -/
def E1 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String) : Prop :=
  ∃ f args, startL m file = some (f, args) ∧
    ∃ oV, ObsV (runV p) oV ∧ ∀ o, Agree (RetRel ι) oV (ObsL (runL m f args o))

/-- **E2, deterministic**: the same at LLVM2Lean's deterministic oracle `Orc.zero` only (the
fragments with `freeze`, `InF0fr`/`InF1fr`: D-0037, E-0006). -/
def E2 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String) : Prop :=
  ∃ f args, startL m file = some (f, args) ∧
    ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args FVM.Orc.zero))

theorem E1.E2 {ι p m file} (h : E1 ι p m file) : E2 ι p m file :=
  let ⟨f, a, hf, oV, hV, hA⟩ := h; ⟨f, a, hf, oV, hV, hA _⟩

/-- **E3, inclusion** (`∃ o, Agree (obsV p)
(obsL m o)`): Vellvm's observation of `p` agrees with LLVM2Lean's observation of `m` under
**some** oracle, so Vellvm's behaviour is one of LLVM2Lean's; `m` has a `main`. It is the target
where LLVM2Lean has choices that Vellvm does not make: NaN results (F5, D-0011) and observed
addresses (F6, D-0020). The oracle may depend on the program (it is chosen after `p`, `m`, `file`
and `ι`). -/
def E3 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String) : Prop :=
  ∃ f args, startL m file = some (f, args) ∧
    ∃ oV, ObsV (runV p) oV ∧ ∃ o, Agree (RetRel ι) oV (ObsL (runL m f args o))

/-- E1 (every oracle) gives E3, at `Orc.zero`. -/
theorem E1.E3 {ι p m file} (h : E1 ι p m file) : E3 ι p m file :=
  let ⟨f, a, hf, oV, hV, hA⟩ := h; ⟨f, a, hf, oV, hV, FVM.Orc.zero, hA _⟩

/-- E2 (the deterministic oracle `Orc.zero`) gives E3, at `Orc.zero`. -/
theorem E2.E3 {ι p m file} (h : E2 ι p m file) : E3 ι p m file :=
  let ⟨f, a, hf, oV, hV, hA⟩ := h; ⟨f, a, hf, oV, hV, FVM.Orc.zero, hA⟩

/-- An `E3` instance at a pair whose start and Vellvm observation are known: some oracle gives
LLVM2Lean's run that observation. -/
theorem agree_of_E3 {ι : PtrMap} {p m file f args oV} (hE : E3 ι p m file)
    (hs : startL m file = some (f, args)) (hV : ObsV (runV p) oV) :
    ∃ o, Agree (RetRel ι) oV (ObsL (runL m f args o)) := by
  obtain ⟨f', a', hs', oV', hV', hA⟩ := hE
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
  rw [ObsV.unique hV hV']; exact hA

/-- **The oracles under which LLVM2Lean's library calls succeed** (F4 on, `equiv_F4`; D-0047,
both-allowed: library calls may fail in LLVM2Lean, never in Vellvm). It is a condition on the
oracle only, not on Vellvm's run, so it is visible in `E1ok`'s statement. It excludes the oracle
choices of LLVM2Lean's library failures (paths under
`../../llvm2lean/LLVM2Lean/IR/Sem/Libc/`):
* (a) `malloc` returning null: `Libc.allocSucceeds` (`Base.lean:136`, internal choice answer `1`
  fails), read by `Libc.allocOk` (`Base.lean:153`) in `Libc.heapAlloc` (`Stdlib.lean:24-28`);
* (b) `puts`/`putchar` failing with `EOF`: `Libc.writeOrFail` (`Base.lean:203`, an odd environment
  answer is a write error);
* (c) an output built-in trapping or hanging: `Libc.outEnd?`/`Libc.outAct` (`Base.lean:606`, an
  environment answer that decodes to `abort`/`spin`);
The definition is **pointwise and conservative**: no internal choice answers `1` and every
environment answer is `0`. That excludes (a)-(c) at every position, but **also unrelated choices**:
LLVM2Lean draws block placements by `chooseInt` too (allocas `Step.lean:903`, byval copies
`Step.lean:435`, globals and functions `Run.lean:39,99,107`), so every layout with a placement
answer `1` is excluded, as is every non-zero environment answer. `E1ok` quantifies over fewer
oracles than D-0047 alone justifies.
The exact, position-sensitive set (only the positions a library call reads) is a strengthening of
`E1ok` left to the proof of `equiv_F4`; any exact `LibOk'` contains this one, so `E1ok` here is
implied by the exact version. **Why the extra exclusions are harmless in F4**: internal answers
other than `allocSucceeds`'s are, below F6, only layout choices,
and addresses are unobservable in F4 (no `ptrtoint`/`inttoptr`/pointer `icmp`); F4 has no `freeze`;
F3's deciders exclude `volatile`, so `volatileTraps` reads no environment answer; and in F4 only
`puts`/`putchar` read the environment (callbacks and havoc need externals F4 does not declare). So
within F4 the extra excluded answers change no observation. **Do not reuse `LibOk`/`E1ok` at F6
or at any F≥4fr without revisiting this**: at F6 an address-1 layout is observable, and in F4fr
`freeze` answers `1` are excluded (harmless there, since Fxfr is stated as E2). The exact version
is `LibOk'` (`Whole/LibOkExact.lean`), with `libOk_libOk'`, the
converse `not_libOk'`, `E1ok'`, and a `LibOk'` oracle that is not `LibOk`
(`LibOkExactExamples.libOk'_not_libOk`). Witness that the condition is needed:
`Equiv.Differences.D0047.not_E1_D0047` (at `orcFail`, `¬ LibOk`, `malloc(4)` is null and the
observations differ). `Orc.zero` is `LibOk` (`libOk_zero`). -/
def LibOk (_m : LLVM2Lean.IR.Module) (_file : String) (o : FVM.Orc) : Prop :=
  (∀ n, o.int n ≠ 1) ∧ (∀ n, o.env n = 0)

/-- The zero oracle is a `LibOk` oracle: `chooseInt = 0 ≠ 1` and every environment answer is `0`
(`allocSucceeds`, `outAct`, `writeOrFail`: "the zero oracle succeeds"). -/
theorem libOk_zero (m : LLVM2Lean.IR.Module) (file : String) : LibOk m file FVM.Orc.zero :=
  ⟨fun _ => by simp [FVM.Orc.zero], fun _ => by simp [FVM.Orc.zero]⟩

/-- **E1 at the succeeding oracles**: `E1` with LLVM2Lean's oracle restricted to `LibOk`. The
notion of `equiv_F4`. The
excluded oracles are D-0047 (`DIFFERENCES.md`, both-allowed: LLVM2Lean's library calls may
fail, Vellvm's never do), shown explicitly by `Equiv.Differences.D0047.not_E1_D0047`. It implies
E2 and E3 (`E1ok.E2`, `E1ok.E3`). -/
def E1ok (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String) : Prop :=
  ∃ f args, startL m file = some (f, args) ∧
    ∃ oV, ObsV (runV p) oV ∧ ∀ o, LibOk m file o → Agree (RetRel ι) oV (ObsL (runL m f args o))

theorem E1.E1ok {ι p m file} (h : E1 ι p m file) : E1ok ι p m file :=
  let ⟨f, a, hf, oV, hV, hA⟩ := h; ⟨f, a, hf, oV, hV, fun o _ => hA o⟩

theorem E1ok.E2 {ι p m file} (h : E1ok ι p m file) : E2 ι p m file :=
  let ⟨f, a, hf, oV, hV, hA⟩ := h; ⟨f, a, hf, oV, hV, hA _ (libOk_zero m file)⟩

theorem E1ok.E3 {ι p m file} (h : E1ok ι p m file) : E3 ι p m file := h.E2.E3

end Equiv.Whole
