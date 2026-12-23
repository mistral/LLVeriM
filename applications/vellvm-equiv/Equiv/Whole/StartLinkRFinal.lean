import Equiv.Whole.StartLinkRel
import Equiv.Whole.StartLinkPrologue
import Equiv.Whole.StartLinkObsDiv

/-!
# From R at `main`'s result to the same run

R is `StartLinkRel.Rel`. This file states the
end of the lock-step simulation. The two runs end in one of two ways.

* **`main` returns or unwinds into the start frame.** The unlinked configuration is
  `(.ret r rootStack, sU)` (not `InMain`), and the linked one is `(.ret r' (.fn sf :: rootStack), sL)`
  with `r' = renRet ren r` (`MRel`). The linked start function's epilogue
  (`StartLinkPrologue.epilogueRet_stmt`, 2 silent steps; `epilogueUnwind_stmt`, 1) brings the linked
  side to `(.ret r' rootStack, poppedSt sL mem')`. Both sides then resume the start frame
  (`EnvFrame.resume`, Callback.lean:2282: `exit := some .main`) and exit with no handler
  (`exitStep`, Callback.lean:1926; no `__cxa_atexit`/`atexit`, so `handlers = []`).
  `sameRun_of_rel_ret_stmt` concludes `StartLinkObsDiv.SameRun` of the two finished runs: the same
  (empty) trace and the same `Except Outcome Ret`. `main` returns `i32`, and `renVal` is the
  identity on `.int`, so `r' = r` on a return; an unwind is `trap` on both sides (`Exec.finish`).
  Under `LinkedShape` (`ShapeMS lm` along the linked run) every result is `.ret v`, so the
  `.unwind` arm (`epilogueUnwind_stmt`) is vacuous; it is kept so the proof needs no shape fact.
* **A step inside `main` ends the run** (`StepSim`'s `.inr` arm: the same events, and
  `r'.1 = r.1.map (renRet ren)`). `finish_renRet_stmt` says `Exec.finish` makes the two results
  equal when the unlinked one is no returned pointer (`RetNoPtr`): an outcome is unchanged by
  `Except.map`, and a returned `.int` is unchanged by `renVal`.

So the assembly consumes `obsSame_of_sameRun` (StartLinkObsDiv) with
`SameRun` from here (halting runs) or from lock-step cofinality (diverging runs, `SameEvents`).

**Status: statements only (`_stmt` defs), no proof, no sorry.**
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLink (withStart startOf startDraws runLinked)

namespace Equiv.Whole.StartLinkRFinal
set_option autoImplicit false

/-- **A result that is no returned pointer**: an outcome, a returned non-pointer, or an unwind. The
results `main` gives in F4 (`i32`), and every `.inr` end of a step inside `main`. -/
def RetNoPtr (a : Except Outcome Ret) : Prop :=
  ∀ v, a = .ok (.ret v) → ∃ w b, v = .int w b

/-- **`main`'s result into the start frame is no pointer**:
at a reachable unlinked configuration where the entry call has returned onto `rootStack`, the
result is `RetNoPtr`. In F4, `main` is `i32()` or `i32(i32, ptr)` (`mainSigL`, through `sigL4?`),
and the vendored checker-soundness invariant along the run (`MachOk`, transported along `ReachL`
in `UBFreeOracleIndepAFnStepRetPlaced`) gives the entry call's `Post` there: a returned value has
the callee's return type, so it is an `i32` integer. No oracle premise is needed. -/
def retNoPtr_reach_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m →
    startL m file = some (f, args) →
    ∀ (r : Ret) (s : St), ReachL m f args o (.ret r rootStack, s) → RetNoPtr (.ok r)

/-- **`Exec.finish` equalises renamed results** (`StepSim`'s `.inr` arm): if the linked result is
the unlinked one renamed and the unlinked one is no returned pointer, the finished results are
equal (the final states may differ). -/
def finish_renRet_stmt : Prop :=
  ∀ (ren : BlockId → BlockId) (a a' : Except Outcome Ret) (s s' : St),
    RetNoPtr a → a' = a.map (renRet ren) →
    (Exec.finish (a', s')).1 = (Exec.finish (a, s)).1

/-- **The linked run is the machine from `main`'s call** (the prologue is silent,
`StartLinkPrologue.silent_iter_stmt`): after the linked set-up returns the call `c1` with no event,
and `N` silent steps reach `xL`, `runLinked` is `Exec.finish` of the machine's `iter` from `xL`. -/
def runLinked_from_main_stmt : Prop :=
  ∀ (m lm : Module) (file : String) (o : Orc) (c1 : CallTarget) (s1 : St) (N : Nat) (xL : MCfg),
    (mainSetupG lm (Start.startFn lm) (pure [])).run (withStart (startOf m lm file) o) St.init =
      .ret [] (.ok c1, s1) →
    StartLinkPrologue.Silent lm (withStart (startOf m lm file) o) N (.call c1 rootStack, s1) xL →
    runLinked m lm file o = Exec.finish <$> iter (machineT {} lm (withStart (startOf m lm file) o)) xL

/-- **R-final**: under `stepSim_stmt`'s premises, at a reachable pair where `main` has ended into
the start frame (unlinked `.ret r rootStack`, linked `.ret r' (.fn sf :: rootStack)` with `sf` the
suspended start frame) and R holds, the two finished runs are `SameRun`: both halt with the same
trace and the same `Except Outcome Ret`. -/
def sameRun_of_rel_ret_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m →
    GlueF4.RunHypF4 p → StartLink.StartFileOk file → UBFreeOracleIndep.NoWrapGep p →
    Start.refusal? m = none →
    Start.link m = .ok lm → startL m file = some (f, args) → LibOk m file o →
    ∀ (δ : Nat) (Z : List (BlockId × Nat)) (sf : FnFrame) (r r' : Ret)
      (sU sL : St),
      StartLinkPrologue.IsStartSusp lm sf →
      ReachPair m lm f args o (withStart (startOf m lm file) o)
        (.ret r rootStack, sU) (.ret r' (.fn sf :: rootStack), sL) →
      Rel (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z (Start.startFn lm) sf
        (.ret r rootStack, sU) (.ret r' (.fn sf :: rootStack), sL) →
      StartLinkObsDiv.SameRun
        (Exec.finish <$> iter (machineT {} m o)
          (.ret r rootStack, sU))
        (Exec.finish <$> iter (machineT {} lm (withStart (startOf m lm file) o))
          (.ret r' (.fn sf :: rootStack), sL))

end Equiv.Whole.StartLinkRFinal
