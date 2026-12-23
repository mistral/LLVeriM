import Equiv.Whole.GlueF4fr
import Equiv.Whole.CalleeKeepExamples
/-!
# Rule 6 for F4fr's `keepG`

`StepF4Fr` instantiates `StepF3FrG`'s `keepG` with `GlueF4.CalleeKeep4Os` (`GlueF4.CalleeKeep4` and the
OS clause), the same predicate as F4's `StepF4`
(`keepG` of `GlueF3.StepF3G`). `stepF4Fr_keepG` records this
instantiation, and `calleeKeep4_fr` restates `CalleeKeepExamples`' instance on `argc_f4.ll`'s real
zero-oracle setup run together with its two mutations (one per clause the resume reads: a new
fragment byte, a hidden global block). So the premise `keepG s1 s2` that the F4fr def-call resume
gets holds on a real run and is not vacuous. The caveats are `CalleeKeepExamples`': the pair
is the setup state and `@main`'s entry, not a callee's return.
-/

namespace Equiv.Whole.CalleeKeepFrExamples

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Corr
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Bridge (MemMap)
open Equiv.Sim.LocalsLive4Examples

/-- `StepF4Fr`'s first alternative is `StepF3FrG` with `keepG := GlueF4.CalleeKeep4Os` and
`logK := GlueF4.HeapRetLog4 q F`. -/
theorem stepF4Fr_keepG {F : FTab} {m : Module} {q} {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} :
    GlueF4fr.StepF4Fr F m q R μ x cv cl ↔
      (GlueF3fr.StepF3FrG (GlueF4fr.VSteps4Fr q F) (GlueF4fr.VStep4Fr q F) F m Orc.zero R μ x cv cl
          (GlueF4.declFix m) GlueF4.CalleeKeep4Os (GlueF4.HeapRetLog4 q F) ∨
        GlueF4fr.ExcusedV4Fr q F x cv ∨ GlueF4fr.LibStepFr q F m R μ x cv cl ∨
        GlueF4fr.CallUb4Fr F cv cl) := Iff.rfl

/-- The instance and both mutations of F4fr's `keepG` (`CalleeKeepExamples`), on the same real
setup state `sL` of `argc_f4.ll`. -/
theorem calleeKeep4_fr : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    GlueF4.CalleeKeep4 sL (sL.setMem (haveI : Who := Who.main; enterSt {} 0 {} sL).mem) ∧
    ¬ GlueF4.CalleeKeep4 sL (sL.setMem (sL.mem.writeBytes 1 0 [sL.mem.byteAt 5 0])) ∧
    ¬ GlueF4.CalleeKeep4 sL (sL.setMem (sL.mem.modifyMeta 1 (fun k => { k with hidden := true }))) := by
  obtain ⟨sL, hrun, hI⟩ := CalleeKeepExamples.argc_calleeKeep4_entry
  obtain ⟨sL1, hrun1, hF⟩ := CalleeKeepExamples.argc_not_calleeKeep4_frag
  obtain ⟨sL2, hrun2, hH⟩ := CalleeKeepExamples.argc_not_calleeKeep4_hide
  -- the three are the same deterministic run
  have e1 : sL1 = sL := by
    obtain ⟨pl, h1⟩ := hrun; obtain ⟨pl', h2⟩ := hrun1
    rw [h1] at h2; injection h2 with _ h2; injection h2 with _ h3; exact h3.symm
  have e2 : sL2 = sL := by
    obtain ⟨pl, h1⟩ := hrun; obtain ⟨pl', h2⟩ := hrun2
    rw [h1] at h2; injection h2 with _ h2; injection h2 with _ h3; exact h3.symm
  subst e1; subst e2
  exact ⟨_, hrun, hI, hF, hH⟩

/-- The instance and the mutation of `keepG`'s OS clause (`GlueF4.CalleeKeep4Os`) on the same real
setup state `sL`: it is unstarted
(`GlueF4.os_mainSetupL_run`), the pair from `sL` to `@main`'s entry meets `CalleeKeep4Os` (`enterSt` keeps
`os`), and a callee that starts the OS breaks it. -/
theorem calleeKeep4Os_fr : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    sL.os.started = false ∧
    GlueF4.CalleeKeep4Os sL (sL.setMem (haveI : Who := Who.main; enterSt {} 0 {} sL).mem) ∧
    ¬ GlueF4.CalleeKeep4Os sL (sL.setOs { sL.os with started := true }) := by
  obtain ⟨sL, hrun, hI⟩ := CalleeKeepExamples.argc_calleeKeep4_entry
  have hos : sL.os.started = false := by
    obtain ⟨pl, h⟩ := hrun
    exact GlueF4.os_mainSetupL_run (m := mA) h
  exact ⟨sL, hrun, hos, ⟨hI, fun h => by simpa [StG.setMem] using h⟩,
    (CalleeKeepExamples.not_calleeKeep4Os_start sL hos).2⟩

end Equiv.Whole.CalleeKeepFrExamples
