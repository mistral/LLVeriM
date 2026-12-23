import Equiv.Whole.ClassesOpAA
import Equiv.Whole.AARelocSinkExamples
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.RunHypTplF6Inst
import Equiv.Whole.GlueF6FullExamples
import Equiv.Whole.LogClosedAtExamples

/-!
# Rule 6

The op class at the relocation route takes the operand premise in head form,
`AARelocSink.ExemptHeadOpd (ArgvAid ∨ R) p F`, not in the `_rq` arms' sealed form
`PtrOpStepF6.ExemptSealedOpd (ArgvAid ∨ R) p F`.

* `exemptHeadOpd_so` (instance): on `sir_store_ok.ll` (allocas, an `i32` store, `store ptr %x, ptr %s`,
  two loads), no reached head is a `ptrtoint` or an `icmp`, so the head form holds at every `E`.
* `not_exemptSealedOpd_so` (the sealed form fails there): a reached `store` has `%x`'s pointer
  `(ax, some [aidx])` as an operand, so `ExemptSealedOpd (ArgvAid ∨ (· = aidx))` fails.
* `head_not_sealed_so`: the two together at one `F` and one relocated id. `_hd` is strictly weaker
  in its premise than `_rq` (`exemptHeadOpd_of_exemptSealed` is the other direction). The
  measurement (the sealed form fails on all 2,182 admitted rows) is the corpus-wide evidence.
* `ptrOp_field_so`: the `StepParts6F.ptrOp` field at `AdAA R relocK` with `R := (· = aidx)` on
  `sir_store_ok.ll`, i.e. `ptrOpStep6W'_AA_field` applies where the `_rq` arm's premise is false.
* `ptrOp_field_ret1` / `op_field_ret1`: the fields on `ret1.ll` at the non-empty `R := fun _ => True`,
  from `F6FullAAExamples.runHypF6AA_ret1` and `AARelocSinkExamples.exemptHeadOpd_ret1`.
* Mutation: `LogClosedAtExamples.not_exemptHeadOpd_heap_gap'` (unconditional: the log guard is
  discharged at the head; `LogClosedAtF0.not_exemptHeadOpd_heap_gap_F0` is the same at `F0` and
  `relocR`). On `heap_gap.ll`, the reached `ptrtoint` of the relocated block observes it, so the
  head premise fails at `{aid}` where `LogClosedAt` holds;
  `AARelocSinkExamples.heap_gap_ptrtoint_notReloc` is the non-relocated block's control.

`CorrWith ws (lower p) m` stays a parameter, as in `GlueF6FullExamples`. Axioms: `propext`,
`Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.ClassesOpAAExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6RunHypInst
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8 c42)
open Equiv.Whole.F6Mutations (soDf soB0 sId qId)
open Equiv.Whole.AARelocSink (ExemptHeadOpd)
open Equiv.Whole.PtrOpStepF6 (ExemptSealedOpd)
open Equiv.Whole.RelF6 (AdAA ArgvAid)
open Equiv.Whole.RelF6.Reloc (relocK)
open Equiv.Whole.F6OracleAA (Rq6AA)
open Equiv.Whole.AAStmtProvisional (Bad6AA)
open Equiv.Corr (CorrWith FnWit)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

set_option maxRecDepth 10000 in
/-- **Instance**: on `sir_store_ok.ll` no reached head observes an address (`headAddrObs x = []`),
so the head form holds at every exemption set. -/
theorem exemptHeadOpd_so (E : N → Prop) (F : FTab) : ExemptHeadOpd E sir_store_okP F := by
  intro x hR _ _ o ho
  obtain ⟨-, -, k, hk, hcode, -⟩ := reach_inv hR
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, -, -, -⟩ := so_code
  rw [hblk] at hcode
  unfold headAddrObs at ho
  rw [hcode] at ho
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [List.drop] at ho

set_option maxRecDepth 10000 in
/-- **The sealed form fails** on `sir_store_ok.ll`: a reached `store` has `%x`'s pointer, of
allocation `aidx`, as an operand (the address of `store i32 42, ptr %x`, or the value of
`store ptr %x, ptr %s`). -/
theorem not_exemptSealedOpd_so : ∃ F aid, ∀ A : N → Prop,
    ¬ ExemptSealedOpd (fun a => A a ∨ a = aid) sir_store_okP F := by
  obtain ⟨F, x, hR, ⟨id, tv, ev, pa, anns, md, c, hc⟩, -⟩ :=
    Equiv.Whole.F6Mutations.sir_store_ok_store_ok
  obtain ⟨-, -, k, hk, hcode, -, -, h1⟩ := reach_inv hR
  obtain ⟨mdA, mdS, mdA2, mdS2, mdL, mdL2, hblk, -, -, -⟩ := so_code
  rw [hblk, hc] at hcode
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp only [List.drop, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode
    · omega
  obtain ⟨ax, aidx, ⟨hlx, -⟩, -⟩ := h1 hk1
  have hx : (ptrT, EXP_Ident (ID_Local xId)) ∈ Equiv.Corr.instrOpdsD (INSTR_Store (tv, ev) pa anns) := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
    all_goals first
      | omega
      | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode; done)
      | skip
    · simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hcode
      obtain ⟨⟨⟨-, -, rfl, -⟩, -⟩, -⟩ := hcode
      simp [Equiv.Corr.instrOpdsD]
    · simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Store.injEq] at hcode
      obtain ⟨⟨⟨-, ⟨rfl, rfl⟩, -⟩, -⟩, -⟩ := hcode
      simp [Equiv.Corr.instrOpdsD]
  refine ⟨F, aidx, fun A h => h x _ c _ _ hR hc hx
    (Equiv.Whole.F6RunHypInstClauses.evalTo_local hlx) aidx ?_ (.inr rfl)⟩
  simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]

/-- **`_hd` is strictly weaker in its premise than `_rq`**: on `sir_store_ok.ll`, at one `F` and the
relocated set `{aid}`, the head form holds and the sealed form fails. -/
theorem head_not_sealed_so : ∃ F aid,
    ExemptHeadOpd (fun a => ArgvAid a ∨ a = aid) sir_store_okP F ∧
    ¬ ExemptSealedOpd (fun a => ArgvAid a ∨ a = aid) sir_store_okP F := by
  obtain ⟨F, aid, h⟩ := not_exemptSealedOpd_so
  exact ⟨F, aid, exemptHeadOpd_so _ F, h ArgvAid⟩

/-- **Instance (field, where `_rq` does not apply)**: `ptrOpStep6W'_AA_field` on `sir_store_ok.ll` at
`R := (· = aid)`, the id at which `head_not_sealed_so`'s sealed form fails. The choice of `R` is
not a constraint: `exemptHeadOpd_so` holds at every `E`, so the field holds at every `R`. -/
theorem ptrOp_field_so (ws : List FnWit) (hC : CorrWith ws (lower sir_store_okP) sir_store_okM)
    (aid : N) :
    ∀ F genv o, (∀ n, FVM.Orc.int o n ≠ 1) →
      Equiv.Whole.WalkStepF6.PtrOpStep6 sir_store_okP ws sir_store_okM F genv o true (Rq := Rq6AA)
        (Ad := AdAA (fun a => a = aid) (relocK : Int)) (Bx := Bad6AA (lower sir_store_okP) F) :=
  ClassesOpAA.ptrOpStep6W'_AA_field sir_store_okP ws sir_store_okM hC corrP_sir_store_ok
    inF6_sir_store_ok Equiv.Whole.RunHypTplF6Inst.runHypF6_so_tpl (fun a => a = aid)
    (fun F => exemptHeadOpd_so _ F)

/-- **Instance (field, AA run hypothesis)**: `ptrOpStep6W'_AA_field` on `ret1.ll` at the non-empty
`R := fun _ => True`, with `RunHypF6X (AddrAdmissibleAA ret1P)` from `runHypF6AA_ret1`. -/
theorem ptrOp_field_ret1 (ws : List FnWit)
    (hC : CorrWith ws (lower Equiv.Whole.ExamplesRunF1.ret1P) Equiv.Whole.ExamplesRunF1.ret1M) :
    ∀ F genv o, (∀ n, FVM.Orc.int o n ≠ 1) →
      Equiv.Whole.WalkStepF6.PtrOpStep6 Equiv.Whole.ExamplesRunF1.ret1P ws
        Equiv.Whole.ExamplesRunF1.ret1M F genv o true (Rq := Rq6AA)
        (Ad := AdAA (fun _ => True) (relocK : Int))
        (Bx := Bad6AA (lower Equiv.Whole.ExamplesRunF1.ret1P) F) :=
  ClassesOpAA.ptrOpStep6W'_AA_field _ ws _ hC Equiv.Whole.ExamplesRunF1.corrP_ret1
    Equiv.Whole.GlueF6FullExamples.inF6_ret1 Equiv.Whole.F6FullAAExamples.runHypF6AA_ret1.1
    (fun _ => True) (fun F => (Equiv.Whole.AARelocSinkExamples.exemptHeadOpd_ret1 _ F).1)

/-- **Instance (op field)**: `opStep6W_AA_field` on `ret1.ll` at `R := fun _ => True`. -/
theorem op_field_ret1 (ws : List FnWit)
    (hC : CorrWith ws (lower Equiv.Whole.ExamplesRunF1.ret1P) Equiv.Whole.ExamplesRunF1.ret1M) :
    ∀ F genv o, (∀ n, FVM.Orc.int o n ≠ 1) →
      Equiv.Whole.WalkStepF6.OpStep6 Equiv.Whole.ExamplesRunF1.ret1P ws
        Equiv.Whole.ExamplesRunF1.ret1M F genv o true (Rq := Rq6AA)
        (Ad := AdAA (fun _ => True) (relocK : Int))
        (Bx := Bad6AA (lower Equiv.Whole.ExamplesRunF1.ret1P) F) :=
  ClassesOpAA.opStep6W_AA_field _ ws _ hC Equiv.Whole.ExamplesRunF1.corrP_ret1
    Equiv.Whole.GlueF6FullExamples.inF6_ret1 Equiv.Whole.F6FullAAExamples.runHypF6AA_ret1.1
    (fun _ => True)

/-- **Mutation** (cited): on `heap_gap.ll` the head premise fails at the relocated block's id, at
the reached `ptrtoint` head where the log guard holds (discharged there, not assumed). -/
example : ∃ F aid x, Equiv.Whole.F6.Reach6 Equiv.Whole.F6Corpus.heap_gapP F x ∧
    Equiv.Whole.AALogClosed.LogClosedAt (lower Equiv.Whole.F6Corpus.heap_gapP) x ∧
      ¬ ExemptHeadOpd (fun a => a = aid) Equiv.Whole.F6Corpus.heap_gapP F :=
  let ⟨F, aid, x, hR, _, hLC, hn⟩ := Equiv.Whole.LogClosedAtExamples.not_exemptHeadOpd_heap_gap'
  ⟨F, aid, x, hR, hLC, hn⟩

end Equiv.Whole.ClassesOpAAExamples
