import Equiv.Whole.AARelocSink
import Equiv.Sim.InstrF6Mem
import Equiv.Whole.LogClosedAt

/-!
# The head operand premise at `ArgvAid ∨ R`

The op class (`PtrOpStepF6`) reads its operand premise
`ExemptSealedOpd E p F` only at the operands of a `ptrtoint` or pointer `icmp` head. On the
relocation route `E = ArgvAid ∨ R`, and `ExemptSealedOpd (ArgvAid ∨ R)` is **not** a consequence of
`NoRelocObs`: it quantifies over every operand of every instruction, so it also forbids storing,
loading through, passing or returning a relocated pointer, which `NoRelocObs` allows (and the
relocation route needs: relocated blocks are used through memory). `NoRelocObs` constrains exactly
the operands of `F6.headAddrObs`, minus `icmp e, e` (`AASink.HeadICmpSelf`).

So this file states the head form, `ExemptHeadOpd E p F`, and derives it at `E = ArgvAid ∨ R`:

* `ExemptHeadOpd E p F`: at every reached head where the log guard `LogClosedAt (lower p) x`
  holds and that is not `icmp e, e`, each operand of
  `headAddrObs` that evaluates to a pointer with one allocation id has that id outside `E`
  (`HeadNotReloc p F E`, in `InstrF6Ptr.NotExemptVal`'s form).
* `exemptHeadOpd_of_sealed`: `ArgvSealedOpd p F` gives it at `ArgvAid` (`headAddrObs` operands are
  operands of the head).
* `exemptHeadOpd_reloc`: `NoRelocObs p` gives it at `R`, given the link `RelocLinkHead R p F`
  (an observed `R` id is `RelocAid` there; `relocAid_of_relocSet` pointwise).
* `exemptHeadOpd_AA`: the two combine at `ArgvAid ∨ R`.
* `exemptHeadOpd_notExemptVal`: the consumer's read, as `PtrOpStepF6.notExemptVal_of_sealed`;
  `exemptHeadOpd_ptrtoint` / `exemptHeadOpd_icmp` (`a ≠ b`) in the op class's `hna` shapes. The op
  class's step lemmas have `Reach6 p F x` in scope (`CodeStep6`'s binder), so no field changes;
  they supply the guard from `Mid6` (`AALogClosed.logClosedAt_of`).
* `RelocLinkHead` is guarded the same way: the link is asked only at heads where `LogClosedAt`
  holds, which is where an observed id is logged.

All proofs use the three standard axioms.
-/

namespace Equiv.Whole.AARelocSink
open ITree Equiv Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Interfaces.Pointer
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.AASink Equiv.Whole.F6FullAA
open Equiv.Sim.OpdF5 (atomVal5)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The head operand premise at an exemption set `E`**: at a reached head with the log guard
`LogClosedAt` (`hLC`, right after the `Reach6` binder), other than `icmp e, e`,
no operand of `headAddrObs` evaluates to a pointer whose single allocation id is in `E`. -/
def ExemptHeadOpd (E : N → Prop) (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ x, Reach6 p F x → AALogClosed.LogClosedAt (Equiv.Corr.lower p) x → ¬ HeadICmpSelf x →
    ∀ o ∈ headAddrObs x, ∀ v,
    EvalTo F (some o.1) o.2 x.st v → ∀ q aid, v = DVALUE_Base (DVALUE_Pointer q) →
      q.2 = some [aid] → ¬ E aid

/-- **The link** between the proof side's relocated set `R` and `RelocAid` at the observed operands:
an `R` id that a reached head with the log guard `LogClosedAt` observes is `RelocAid` there. -/
def RelocLinkHead (R : N → Prop) (p : Equiv.Fragment.Prog) (F : FTab) : Prop :=
  ∀ x, Reach6 p F x → AALogClosed.LogClosedAt (Equiv.Corr.lower p) x →
    ∀ o ∈ headAddrObs x, ∀ v, EvalTo F (some o.1) o.2 x.st v →
    ∀ q aid, v = DVALUE_Base (DVALUE_Pointer q) → q.2 = some [aid] → R aid → RelocAid x aid

/-- The link from a pointwise one (`relocAid_of_relocSet` at every reached position). -/
theorem relocLinkHead_of {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (h : ∀ x, Reach6 p F x → ∀ aid, R aid → RelocAid x aid) : RelocLinkHead R p F :=
  fun x hx _ _ _ _ _ _ aid _ _ hr => h x hx aid hr

/-- `headAddrObs` operands are operands of the head instruction. -/
theorem headAddrObs_sub {x : VPos} {i : VInstrT} {c : code dtyp} (hc : x.top.code = i :: c)
    {o : dtyp × exp dtyp} (ho : o ∈ headAddrObs x) : o ∈ Equiv.Corr.instrOpdsD i.1.2 := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [headAddrObs, hc] at ho
  cases ins with
  | INSTR_Op e =>
    cases e with
    | OP_Conversion cv t a dt =>
      cases cv with
      | CONV_Impure ci =>
        cases ci <;> simp_all [Equiv.Corr.instrOpdsD, Equiv.Corr.opOpdsD]
      | _ => simp at ho
    | OP_ICmp ss cmp t a b =>
      simp only [List.mem_filter] at ho
      simpa [Equiv.Corr.instrOpdsD, Equiv.Corr.opOpdsD] using ho.1
    | _ => simp at ho
  | _ => simp at ho

/-- **`ArgvSealedOpd` gives the head form at `ArgvAid`.** -/
theorem exemptHeadOpd_of_sealed {p : Equiv.Fragment.Prog} {F : FTab}
    (hAS : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F) : ExemptHeadOpd RelF6.ArgvAid p F := by
  intro x hx _ _ o ho v hv q aid hq hqa
  obtain ⟨i, c, hc⟩ : ∃ i c, x.top.code = i :: c := by
    revert ho; simp only [headAddrObs]; split <;> simp_all
  refine hAS x i c o v hx hc (headAddrObs_sub hc ho) hv aid ?_
  subst hq
  obtain ⟨a, pr⟩ := q
  simp only at hqa
  subst hqa
  simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]

/-- **`NoRelocObs` gives the head form at `R`**, through the link. -/
theorem exemptHeadOpd_reloc {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (hNR : NoRelocObs p) (hRL : RelocLinkHead R p F) : ExemptHeadOpd R p F := by
  intro x hx hLC hs o ho v hv q aid hq hqa hr
  subst hq
  exact hNR F x hx (.inl ⟨o, _, q.1, aid, ho, hv, ptrOf_one hqa, hRL x hx hLC o ho _ hv q aid rfl hqa hr, hs⟩)

/-- Two head premises combine at the union. -/
theorem exemptHeadOpd_or {A R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (hA : ExemptHeadOpd A p F) (hR : ExemptHeadOpd R p F) :
    ExemptHeadOpd (fun a => A a ∨ R a) p F :=
  fun x hx hLC hs o ho v hv q aid hq hqa h =>
    h.elim (hA x hx hLC hs o ho v hv q aid hq hqa) (hR x hx hLC hs o ho v hv q aid hq hqa)

/-- **The relocation route's head premise** at `ArgvAid ∨ R`: `ArgvSealedOpd` (today's premise) and
`NoRelocObs` (`RunHypF6AA`'s new conjunct) with the link. -/
theorem exemptHeadOpd_AA {R : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (hAS : Equiv.Sim.InstrF6Mem.ArgvSealedOpd p F) (hNR : NoRelocObs p) (hRL : RelocLinkHead R p F) :
    ExemptHeadOpd (fun a => RelF6.ArgvAid a ∨ R a) p F :=
  exemptHeadOpd_or (exemptHeadOpd_of_sealed hAS) (exemptHeadOpd_reloc hNR hRL)

/-- **The consumer's read** (`PtrOpStepF6.notExemptVal_of_sealed`'s shape, at a head operand): an
F5 atom value of a `headAddrObs` operand, at a head that is not `icmp e, e`, has no `E` provenance. -/
theorem exemptHeadOpd_notExemptVal {E : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (h : ExemptHeadOpd E p F) {x : VPos} (hx : Reach6 p F x)
    (hLC : AALogClosed.LogClosedAt (Equiv.Corr.lower p) x) (hs : ¬ HeadICmpSelf x)
    {o : dtyp × exp dtyp} (ho : o ∈ headAddrObs x) {v : dvalue}
    (hv : atomVal5 (locals x.st) (globals x.st) (some o.1) o.2 = some v) :
    ∀ q aid, v = DVALUE_Base (DVALUE_Pointer q) → q.2 = some [aid] → ¬ E aid :=
  h x hx hLC hs o ho v (evalTo_atom5 hv)

/-- **The op class's `ptrtoint` read** (`PtrOpStepF6`'s `hna` at a `ptrtoint` head): the operand's
F5 atom value has no `E` provenance. A `ptrtoint` head is never `icmp e, e`. -/
theorem exemptHeadOpd_ptrtoint {E : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (h : ExemptHeadOpd E p F) {x : VPos} (hx : Reach6 p F x)
    (hLC : AALogClosed.LogClosedAt (Equiv.Corr.lower p) x) {iid : instr_id} {t : dtyp}
    {e : exp dtyp} {dt' : dtyp} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) t e dt')), md) :: c) :
    ∀ v, atomVal5 (locals x.st) (globals x.st) (some t) e = some v → NotRelocVal E v := by
  intro v hv
  refine exemptHeadOpd_notExemptVal h hx hLC
    (not_headICmpSelf_of_code hc fun _ _ _ _ _ _ h' => by simp at h') (o := (t, e))
    (by simp [headAddrObs, hc]) hv

/-- **The pointer `icmp a, b` read, `a ≠ b`** (`hna` at an `icmp` head):
each operand's atom value has no `E` provenance. A `null` operand has no allocation id. The
`a = b` case is `icmp e, e`, which needs no premise (`icmpPtr_step_self`). -/
theorem exemptHeadOpd_icmp {E : N → Prop} {p : Equiv.Fragment.Prog} {F : FTab}
    (h : ExemptHeadOpd E p F) {x : VPos} (hx : Reach6 p F x)
    (hLC : AALogClosed.LogClosedAt (Equiv.Corr.lower p) x) {iid : instr_id} {ss : Bool}
    {cc : icmp} {t : dtyp} {e₁ e₂ : exp dtyp} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((iid, INSTR_Op (OP_ICmp ss cc t e₁ e₂)), md) :: c) (hab : e₁ ≠ e₂) :
    ∀ e v, atomVal5 (locals x.st) (globals x.st) (some t) e = some v → e ∈ [e₁, e₂] →
      NotRelocVal E v := by
  intro e v hv hm q aid hq hqa
  have hne : e ≠ EXP_Null := by
    rintro rfl
    obtain ⟨a, pr⟩ := q
    simp only at hqa
    subst hq hqa
    exact atomVal5_null_ne hv
  have ho : (t, e) ∈ headAddrObs x := by
    simp only [headAddrObs, hc, List.mem_filter]
    have hm' : (t, e) ∈ [(t, e₁), (t, e₂)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> simp
    refine ⟨hm', ?_⟩
    cases e <;> simp_all
  exact exemptHeadOpd_notExemptVal h hx hLC (not_headICmpSelf_icmp hc hab) ho hv q aid hq hqa

end Equiv.Whole.AARelocSink
