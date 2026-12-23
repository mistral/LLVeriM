import Equiv.Whole.F6FullAAMReloc
import Equiv.Whole.AARelocLinkHeadRelocRExamples
import Equiv.Whole.RelocRNotAllocExamples

/-!
# Rule 6 for `F6FullAAMReloc`

* **Instance (non-empty `MallocMade`, link into `MallocAid`)**: `mallocLinkHead_heap_gap_F0`. On
  `heap_gap.ll` (`%p = malloc(8)`, `%q = malloc(8)`, two `ptrtoint`s), at the glue's own table
  `F0 heap_gapP` and set `relocR heap_gapP (F0 heap_gapP)`, a reached `ptrtoint` head with
  `LogClosedAt` observes a pointer of id `aid` in `relocR`. `mallocLinkHead_relocR_F0` concludes
  `MallocAid heap_gapP (F0 heap_gapP) x aid` there, so `MallocMade` holds at that `aid` (the
  `malloc`'s id is the id `RelocAid` reads in `x.log`). `mallocAid_relocR_heap_gap_F0` is the same
  through the per-position form `mallocAid_relocR`.
* **Mutation (link)**: `not_mallocLinkHead_plain`. At the set `{aid}` of heap_gap's other block, the
  16-aligned one, `MallocLinkHead` fails (`LinkHeadRelocRExamples.not_relocLinkHead_plain` and
  `MallocAid ⊆ RelocAid`). So the link is not trivially true.
* **Instance ((c), `alloca`)**: `sir_store_ok_notMallocMade`. On `sir_store_ok.ll` the reached
  `alloca` head's id is not in `MallocMade` (`mallocMade_not_alloca`).
* **Instance ((c), call)**: `callchain_notMallocMade`. On `callchain.ll` the id that the reached call of
  the defined `@f` takes is not in `MallocMade` (`mallocMade_not_call`).
* **Mutation ((c))**: `mut_madeAny_alloca`. If `MallocMade`'s `malloc`-head conjunct is dropped (any
  reached position's next id), the `alloca` head's own id is in the set. So `mallocMade_not_alloca`
  uses that conjunct and needs no conjunct saying that the `malloc` completes.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Equiv.Whole.RunHypF3 (VPos FTab EvalTo)
open Equiv.Whole.F6 (Reach6 headAddrObs)
open Equiv.Whole.F6Corpus (heap_gapP inF6_heap_gap sir_store_okP inF6_sir_store_ok)
open Equiv.Whole.RelocTestAA (relocR F0)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6FullAAM.RelocExamples

open Equiv.Whole.RelocTestAA.NotAllocExamples (so_alloca_head cc_call_head inF6_callchain callF)
open Equiv.Whole.RunHypF3Reach (xId i32 al4)
open Equiv.Whole.ExamplesRunF1 (callchainP)
open Equiv.Whole.F6TypingLocalsFitRetExamples (cm)

/-- **Instance (non-empty `MallocMade`)**: on heap_gap.ll at `F0 heap_gapP`, a reached `ptrtoint` head
with `LogClosedAt` observes a pointer of id `aid` in `relocR heap_gapP (F0 heap_gapP)`, and
`mallocLinkHead_relocR_F0` concludes `MallocAid` there, so `aid` is `MallocMade`. -/
theorem mallocLinkHead_heap_gap_F0 : ∃ (x : VPos) (aid : N),
    Reach6 heap_gapP (F0 heap_gapP) x ∧ AALogClosed.LogClosedAt (lower heap_gapP) x ∧
    (∃ o ∈ headAddrObs x, ∃ q, EvalTo (F0 heap_gapP) (some o.1) o.2 x.st
      (DVALUE_Base (DVALUE_Pointer q)) ∧ q.2 = some [aid]) ∧
    relocR heap_gapP (F0 heap_gapP) aid ∧ MallocAid heap_gapP (F0 heap_gapP) x aid ∧
    MallocMade heap_gapP (F0 heap_gapP) aid := by
  obtain ⟨x, d, v, m, c, a, aid, hx, hc, hv, hL, -, hr⟩ := LogClosedAtExamples.heap_gap_relocHead_F0
  obtain ⟨o, ho, hev⟩ := AARelocSink.LinkHeadRelocRExamples.p2i_obs _ x d v m c hc a aid hv
  have hM := mallocLinkHead_relocR_F0 inF6_heap_gap x hx hL o ho _ hev _ _ rfl rfl hr
  exact ⟨x, aid, hx, hL, ⟨o, ho, _, hev, rfl⟩, hr, hM, hM.2⟩

/-- **Instance (per-position form)**: the same reached head, through `mallocAid_relocR` (the `relocR`
id is logged there, since `RelocAid` holds). -/
theorem mallocAid_relocR_heap_gap_F0 : ∃ (x : VPos) (aid : N),
    Reach6 heap_gapP (F0 heap_gapP) x ∧ relocR heap_gapP (F0 heap_gapP) aid ∧
    (x.log aid).isSome = true ∧ MallocAid heap_gapP (F0 heap_gapP) x aid := by
  obtain ⟨x, d, v, m, c, a, aid, hx, hc, hv, hL, ⟨le, hle, -⟩, hr⟩ :=
    LogClosedAtExamples.heap_gap_relocHead_F0
  have hl : (x.log aid).isSome = true := by rw [hle]; rfl
  exact ⟨x, aid, hx, hr, hl, mallocAid_relocR inF6_heap_gap hx hr hl⟩

/-- **Mutation (link)**: at the set `{aid}` of heap_gap's 16-aligned block, `MallocLinkHead` fails at
an entry's table. -/
theorem not_mallocLinkHead_plain : ∃ (F : FTab) (aid : N),
    (∃ e, Equiv.Whole.F6.Entry6 heap_gapP e ∧ e.1 = F) ∧
    ¬ MallocLinkHead (fun a => a = aid) heap_gapP F := by
  obtain ⟨F, aid, he, h⟩ := AARelocSink.LinkHeadRelocRExamples.not_relocLinkHead_plain
  exact ⟨F, aid, he, fun hM => h (relocLinkHead_of_malloc hM)⟩

/-- **Instance ((c), `alloca`)**: at `sir_store_ok.ll`'s reached `alloca` head, the `alloca`'s id is not
`MallocMade`. -/
theorem sir_store_ok_notMallocMade : ∃ F x md c, Reach6 sir_store_okP F x ∧
    x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), md) :: c ∧
    ¬ MallocMade sir_store_okP F
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) := by
  obtain ⟨F, x, md, c, hR, hc⟩ := so_alloca_head
  exact ⟨F, x, md, c, hR, hc, mallocMade_not_alloca inF6_sir_store_ok x _ _ _ _ _ hR hc⟩

/-- **Instance ((c), call)**: at `callchain.ll`'s reached call of `@f`, the varargs block's id is not
`MallocMade`. -/
theorem callchain_notMallocMade : ∃ (F : FTab) (x : VPos), Reach6 callchainP F x ∧
    x.top.code = callF :: cm ∧
    ¬ MallocMade callchainP F
      (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) := by
  obtain ⟨F, x, hR, hc, hcall, hnl, hio⟩ := cc_call_head
  exact ⟨F, x, hR, hc, mallocMade_not_call inF6_callchain x _ _ hR hc hcall hnl hio⟩

/-- **Mutation ((c))**: `MallocMade` without its `malloc`-head conjunct (the next id of any reached
position) contains the reached `alloca` head's own id on `sir_store_ok.ll`. -/
theorem mut_madeAny_alloca : ∃ (F : FTab) (x : VPos) (md : List (metadata dtyp)) (c : code dtyp), Reach6 sir_store_okP F x ∧
    x.top.code = ((IId xId, INSTR_Alloca i32 [al4]), md) :: c ∧
    (∃ y : VPos, Reach6 sir_store_okP F y ∧
      Vellvm.Semantics.Interfaces.Provenance.next_provenance y.st.1.state_provenance =
        Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance) := by
  obtain ⟨F, x, md, c, hR, hc⟩ := so_alloca_head
  exact ⟨F, x, md, c, hR, hc, x, hR, rfl⟩

end Equiv.Whole.F6FullAAM.RelocExamples
