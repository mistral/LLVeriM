import Equiv.Whole.OpStepWildF6
import Equiv.Whole.HeapF6Reloc
import Equiv.Whole.HeapLogAlign
import Equiv.Whole.AAStmtProvisional
import Equiv.Whole.StoreNoBVF6W
import Equiv.Whole.MemPtrsCodeF6W

/-!
# `alloca` at `AdAA`

The alloca class layer at the relocation route's address agreement `AdAA R relocK`
(`RelF6AdCarry`). The generic lemmas are: `AllocaF6.memF6_alloca_at`,
`AllocaSimF6.alloca_core6`, `AllocaSimGlueF6.alloca_sim6'_at` and `OpStepWildF6.allocaStep6W_rq`
(the class wrapper, at `{Rq}{Ad}{Bx}` and `RunHypF6X`). This file instantiates their three
`Ad`-specific premises at `AdAA`:

* `place_allocaAA` (`hplace`): under `PlaceOk`, `Mem.place` takes Vellvm's address. It is
  `AllocaF6.place_alloca` with `admissible_allocaAA` (HeapF6Reloc, the A5 Reloc branch) and the
  `PlaceInvR` that `AdAA` carries (`AdAA.placeInvR`).
* `newAA_alloca` (`hNew`): the new stack block at Vellvm's address `c` under `PlaceOk` satisfies
  `NewAA R relocK` when its id is neither `argv`'s nor in `R`. The id is not `argv`'s on every
  reached state (`AllocaSimGlueF6.not_argvAid_next`); that it is not in `R` is the open premise
  `hnR` (an `alloca` is answered at `c`, not `c + relocK`, so `R` must contain no `alloca` id).
  For `R := relocR p F` it is `relocR_not_alloca`.
* `allocaStep6W_AA`: `allocaStep6W_rq` at `Ad := AdAA R relocK`, with `hnR` and `hBx`.
* `allocaStep6W_AA_field`: the `alloca` field of `GlueF6Full.StepParts6F` at `Rq := Rq6AA`,
  `Ad := AdAA R relocK` and `Bx := AAStmtProvisional.Bad6AA (lower p)`. `hMPS` comes from `RunHypF6X`'s
  `NoWildAccess` clause (`memPtrsCode6_of_inF6W`), `hSBR` from `storeNoBVR6W_adAA` and `hBx` from
  `Bad6AA`'s `BadPlaceAA` disjunct, whose first arm is `BadPlaceAlloca`. The only open premise left
  is `hnR` at every `F`.
* `memF6_allocaAA`: `memF6_alloca_at` at `AdAA` under `PlaceOk` and `¬ R`, the point form.
* `heapLogAlign_alloca`: `HeapLogAlign` across an `alloca` (`HeapLogAlign.extend_nonmalloc`: the new
  block is a stack block, `LLVMKit.MemOps.alloca_new`).

Rule 6 is in `AllocaF6AAExamples`.
-/

namespace Equiv.Whole.RelF6.Reloc

open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Memory
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Bridge (MemMap PtrMap VState TyRel)
open Equiv.Ops (runMemE StoreSizeAgree)
open LLVM2Lean.IR (Mem BlockMeta BlockId Ptr Ty Module)
open Equiv.Corr (CorrWith FnWit)
open Equiv.Whole.RunHypF3 (VPos LogExt)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`hplace` at `AdAA`**: under `PlaceOk`, LLVM2Lean's `Mem.place` takes Vellvm's address
(`AllocaF6.place_alloca` with the A5 Reloc branch `admissible_allocaAA`). -/
theorem place_allocaAA {R : N → Prop} {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    (hM : MemF6 μ σ m wild (AdAA R relocK)) {size align : Nat} {c : Int}
    (hok : F6.PlaceOk σ size align c) :
    m.place .alive size align c.toNat = some c.toNat := by
  rw [Mem.place_eq_decode hM.inv.wf.placed.marked, Mem.rivals, ite_eq_left rfl]
  exact LLVM2Lean.IR.Layout.decode_complete
    (admissible_allocaAA hM (hM.addr.placeInvR hM.place) hok)

/-- **`hNew` at `AdAA`**: a block at Vellvm's address `c` under `PlaceOk`, no larger than the
request, whose id is neither `argv`'s nor relocated, satisfies `NewAA R relocK`. -/
theorem newAA_alloca {R : N → Prop} {aid : N} (hna : ¬ ArgvAid aid) (hnR : ¬ R aid)
    {σ : VState} {size align : Nat} {cA : Int} (hok : F6.PlaceOk σ size align cA) {base : Z}
    {k' : BlockMeta} (hbase : base.toInt = cA) (hka : k'.addr = BitVec.ofInt 64 cA)
    (hks : k'.size = size) : NewAA R (relocK : Int) aid base k' :=
  ⟨fun _ => by rw [hka, hbase], fun h => absurd h hnR,
    newR_of_placeOk hna hnR hok hka (Nat.le_of_eq hks)⟩

/-- **`memF6_alloca` at `AdAA`**: `AllocaF6.memF6_alloca_at` with `hpl`, `hb` and `hnew` discharged
from `PlaceOk` and `¬ R` at Vellvm's new id. -/
theorem memF6_allocaAA {R : N → Prop} {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    (hM : MemF6 μ σ m wild (AdAA R relocK))
    (dt : dtyp) (t : Ty) (hty : TyRel dt t) (hvoid : t ≠ .void)
    (hss : StoreSizeAgree dt t) (hsz : t.allocSize = t.storeSize)
    (n : N) (align : Option N) (al : Nat)
    (hpos : 0 < n.toNat * t.allocSize) (hmax : n.toNat * t.allocSize < Mem.maxAlloc) {c : Int}
    (hc : c = (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory (AllocaF6.vAllocaAlign dt align)).toInt)
    (hok : F6.PlaceOk σ (n.toNat * t.allocSize) al c)
    (hna : ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    (hnR : ¬ R (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    {σ' : VState} {v : dvalue} {q : Ptr} {m' : Mem}
    (hr : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Alloca dt n align)) σ =
      .raise_ret (σ', v))
    (hL : m.alloca (n.toNat * t.allocSize) al false c.toNat = .ok (q, m')) :
    ∃ (aid : N) (addr : Z), μ.ι.blockOf aid = none ∧
      v = .DVALUE_Base (.DVALUE_Pointer (addr, some [aid])) ∧
      μ.Le (μ.extend aid q.blk addr (n.toNat * t.storeSize)) ∧
      MemF6 (μ.extend aid q.blk addr (n.toNat * t.storeSize)) σ' m' wild (AdAA R relocK) ∧
      Equiv.Bridge.ValRel (μ.extend aid q.blk addr (n.toNat * t.storeSize)).ι Equiv.Ops.ptrT v
        (.ptr (.val q)) := by
  haveI := adCarry_AA R (relocK : Int)
  exact AllocaF6.memF6_alloca_at hM dt t hty hvoid hss hsz n align al hpos hmax hc
    (by have h1 := place_allocaAA hM hok; rwa [← AllocaF6.max_one_of_placeOk hok] at h1)
    (by have := hok.2.2.2.1; simp only [F6.argvLow] at this; omega)
    hna (fun _ _ hbase hka hks _ => newAA_alloca hna hnR hok hbase hka hks) hr hL

/-- **`HeapLogAlign` across an `alloca`**: the new id is mapped to the `alloca`'s block, a stack
block (`HeapLogAlign.extend_nonmalloc`); the log changes at most at the new id and grows. -/
theorem heapLogAlign_alloca {μ : MemMap} {x x' : VPos} {m m' : Mem} {aid : N} {base : Z}
    {n size al c : Nat} {d : Bool} {q : Ptr} (h : HeapLogAlign μ x m)
    (hfresh : μ.ι.blockOf aid = none) (hvo : μ.vo aid = false)
    (hmapped : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hL : m.alloca size al d c = .ok (q, m'))
    (hlog : ∀ a, a ≠ aid → x'.log a = x.log a) (hext : LogExt x.log x'.log) :
    HeapLogAlign (μ.extend aid q.blk base n) x' m' := by
  refine h.extend_nonmalloc hfresh hvo hmapped (GlueF6NullBlk.fixedKept_alloca hL) ?_ hlog hext
  intro k hk
  obtain ⟨-, -, k0, hk0, -, -, hkind, -⟩ := LLVMKit.MemOps.alloca_new hL
  rw [hk0] at hk; cases hk; rw [hkind]; exact fun h => nomatch h

section Classes
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap Vellvm.Semantics.Denotation.function_denotation)
  (genv : Vellvm.Syntax.RawIdMaps.rmap dvalue) (o : FVM.Orc)

/-- **The alloca class wrapper at `AdAA R relocK`** (`OpStepWildF6.allocaStep6W_rq` with `hplace` by
`place_allocaAA` and `hNew` by `newAA_alloca`). Open premises: `hnR`, no reached `alloca` allocates
a relocated id (for `R := relocR p F`, `relocR_not_alloca`), and `hBx`, the excluded
positions contain `BadPlace`'s `alloca` arm (for `Bad6AA`: `F6OracleAA.BadPlaceAA`'s first
disjunct, which is `AllocaSimGlueF6.BadPlaceAlloca` verbatim). -/
theorem allocaStep6W_AA (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {R : N → Prop} {Bx : VPos → Prop}
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F true)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o true (Rq := Rq)
      (Ad := AdAA R relocK))
    (hBx : ∀ x, Equiv.Whole.AllocaSimGlueF6.BadPlaceAlloca F x → Bx x)
    (hnR : ∀ (x : VPos) (id : raw_id) (dt : dtyp) (anns : List (annotation dtyp))
      (md : List (metadata dtyp)) (c : code dtyp),
      Equiv.Whole.F6.Reach6 p F x →
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ¬ R (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance)) :
    Equiv.Whole.WalkStepF6.AllocaStep6 p ws m F genv o true (Rq := Rq) (Ad := AdAA R relocK)
      (Bx := Bx) := by
  haveI := adCarry_AA R (relocK : Int)
  have h := @Equiv.Whole.OpStepWildF6.allocaStep6W_rq p ws m F genv o hC hP hF6 Adm hrun Rq hRqN
    (AdAA R relocK) _ _ _ Bx hMPS hSBR hBx
  apply h (fun hM hok => place_allocaAA hM hok)
  intro x id dt anns md c hR hcode _ _ _ _ _ hok hbase hka hks _
  exact newAA_alloca (Equiv.Whole.AllocaSimGlueF6.not_argvAid_next
    (Equiv.Whole.AllocaSimGlueF6.provGe2_reach6 hR)) (hnR x id dt anns md c hR hcode) hok hbase hka hks

end Classes

/-- **The `StepParts6F.alloca` field on the relocation route**: `allocaStep6W_AA` at
`Rq := F6OracleAA.Rq6AA`, `Ad := AdAA R relocK` and `Bx := AAStmtProvisional.Bad6AA (lower p) F`, for
every `F`, `genv` and oracle, at `wild := true`. `hMPS` comes from `RunHypF6X`'s `NoWildAccess`
clause, `hSBR` from `StoreNoBVF6W.storeNoBVR6W_adAA`, and `hBx` from `Bad6AA`'s `BadPlaceAA`
disjunct (its `alloca` arm is `BadPlaceAlloca`). The only remaining premise is `hnR`, at every `F`:
no reached `alloca` allocates an id in `R`. -/
theorem allocaStep6W_AA_field (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hP : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {R : N → Prop}
    (hnR : ∀ (F : Equiv.Whole.RunHypF3.FTab) (x : VPos) (id : raw_id) (dt : dtyp)
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp),
      Equiv.Whole.F6.Reach6 p F x →
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
      ¬ R (Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance)) :
    ∀ F genv o, (∀ n, FVM.Orc.int o n ≠ 1) →
      Equiv.Whole.WalkStepF6.AllocaStep6 p ws m F genv o true
        (Rq := Equiv.Whole.F6OracleAA.Rq6AA) (Ad := AdAA R relocK)
        (Bx := Equiv.Whole.AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F) :=
  fun F genv o _ =>
    allocaStep6W_AA p ws m F genv o hC hP hF6 hrun
      (Rq := Equiv.Whole.F6OracleAA.Rq6AA)
      (Equiv.Whole.F6OracleAA.rqStd_rq6AA : Equiv.Whole.F6.RqStd Equiv.Whole.F6OracleAA.Rq6AA)
      (Bx := Equiv.Whole.AAStmtProvisional.Bad6AA (Equiv.Corr.lower p) F)
      (Equiv.Whole.MemPtrsCodeF6W.memPtrsCode6_of_inF6W hF6 hrun.2.2.2.1 F)
      (Equiv.Whole.StoreNoBVF6W.storeNoBVR6W_adAA hC hF6 R F genv o true)
      (fun _ h => Or.inr (Or.inl (Or.inl h))) (hnR F)

end Equiv.Whole.RelF6.Reloc
