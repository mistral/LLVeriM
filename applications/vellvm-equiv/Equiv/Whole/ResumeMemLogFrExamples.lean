import Equiv.Whole.GlueF4fr
import Equiv.Whole.ResumeMemLogReach
/-!
# Rule 6 for F4fr's `logK`

`StepF4Fr` instantiates `StepF3FrG`'s `logK` with `GlueF4.HeapRetLog4 q F`, the same predicate as
F4's `StepF4`. `stepF4Fr_logK` records this instantiation, and
`heapRetLog4_fr` restates the reached instance of `ResumeMemLogReach.heapRetLog4_u` together with
its two mutations, one each for `HeapRetLog4`'s first two conjuncts (`RetMemInLogG`, `HeapLogged`):
the premise the F4fr resume now requires holds at a real `ret` reached on `uncalled.ll` with a
pointer byte in memory, and fails when the pointed-to aid, or the heap block's aid, is unlogged.
The mutations of the third and fourth conjuncts are F4's and apply unchanged, since the predicate is
the same: `RetConstGlobalsReach.heapRetLog4_u_const` (`RetConstGlobals`) and
`RetBlockSaneReach.not_heapRetLog4_u_align0`/`not_heapRetLog4_u_hidden` (`BlockSane4`).
The caveats are `ResumeMemLogReach`'s: the position is `@main`'s own `ret` (main as the callee),
and the memory/log are `ptrY` edits of the reached state.
-/

namespace Equiv.Whole.ResumeMemLogFrExamples

open LLVM2Lean.IR FVM Equiv.Corr
open Equiv.Whole.RunHypF3 (FTab VPos)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Bridge (MemMap)

/-- `StepF4Fr`'s first alternative is `StepF3FrG` with `logK := GlueF4.HeapRetLog4 q F`. -/
theorem stepF4Fr_logK {F : FTab} {m : Module} {q} {R : MemMap → VPos → SegV → SegL → Prop}
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} :
    GlueF4fr.StepF4Fr F m q R μ x cv cl ↔
      (GlueF3fr.StepF3FrG (GlueF4fr.VSteps4Fr q F) (GlueF4fr.VStep4Fr q F) F m Orc.zero R μ x cv cl
          (GlueF4.declFix m) GlueF4.CalleeKeep4Os (GlueF4.HeapRetLog4 q F) ∨
        GlueF4fr.ExcusedV4Fr q F x cv ∨ GlueF4fr.LibStepFr q F m R μ x cv cl ∨
        GlueF4fr.CallUb4Fr F cv cl) := Iff.rfl

/-- The reached instance of F4fr's `logK` and the mutations of its first two conjuncts
(`ResumeMemLogReach.heapRetLog4_u`). -/
theorem heapRetLog4_fr : ∃ F y, GlueF4.Reach4 ResumeMemLogReach.uP F y ∧
    GlueF4.HeapRetLog4 (lower ResumeMemLogReach.uP) F HeapLoggedRetExamples.μH
      (ResumeMemLogReach.ptrY (fun _ => some ⟨Z.ofInt 0, 1, 1⟩) y) HeapLoggedRetExamples.memH ∧
    ¬ GlueF4.HeapRetLog4 (lower ResumeMemLogReach.uP) F HeapLoggedRetExamples.μH
      (ResumeMemLogReach.ptrY (fun a => if a = 8 then none else some ⟨Z.ofInt 0, 1, 1⟩) y)
      HeapLoggedRetExamples.memH ∧
    ¬ GlueF4.HeapRetLog4 (lower ResumeMemLogReach.uP) F HeapLoggedRetExamples.μH
      (ResumeMemLogReach.ptrY (fun a => if a = 0 then none else some ⟨Z.ofInt 0, 1, 1⟩) y)
      HeapLoggedRetExamples.memH :=
  ResumeMemLogReach.heapRetLog4_u

end Equiv.Whole.ResumeMemLogFrExamples
