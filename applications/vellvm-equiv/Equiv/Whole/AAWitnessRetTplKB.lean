import Equiv.Whole.AAWitnessRetTplReach

/-!
# The heap roots of `witness_ret.ll`, and (1)

```
%p = malloc(8); %q = malloc(8); store i32 40, %p; store i32 2, %q;
%a = load %p; %b = load %q; %s = add %a, %b; free(%q); free(%p); ret i32 %s
```

The table `WRJ` (`AAWitnessRetTplFacts`) gives the key bound at the `malloc`s and the
`Slot4` facts at the `store`s and `load`s of `AAWitnessRetHeadOk.WRHeadFacts`. The `free` clauses
(`LiveFree`) need Vellvm's heap map, which `WRJ` does not track. `WRH b k x` does, at index `k` of
`witness_retB0.blk_code`:

* `k = 0`: the heap map is empty (entry: `FreeF4Examples.heap_none_of_pin`, `heap_keep_va`).
* `k = 1`: its only root is `%p`'s address.
* `2 ≤ k ≤ 7` (`Roots`): `%p`'s address is a root, and `%q`'s root holds exactly `%q`'s 8 pointers
  (the heap had no root there before its `malloc`).
* `k = 8` (after `free(%q)`): `%p` is a live heap start of its own allocation. `free(%q)` deletes
  only `%q`'s root and `%q`'s 8 bytes, and `%p`'s block lies below `%q`'s (`WRJ`'s `Two`).

`WRJH := WRJ ∧ WRH` is a `RunHypTplF6` table (`reach_wrJH`, through `reach6_tplN`, reusing
`wrJ_entry`/`wrJ_instr`/`wrJ_lib`), and `wrJH_head` gives `WRHeadFacts` at each
index. Then:

* `runHypF6X_witness_ret`: (1), `AAWitnessRetRunHyp.RunHypF6XWitnessRetStmt`,
  unconditionally (`AAWitnessRetHeadOk.runHypF6X_witness_ret_of`).
* `witness_ret_aa`: `¬ RunHypF6 witness_retP ∧ RunHypF6AA witness_retP`, from (1) and
  (2) `AAWitnessRetTplReach.noAddrObs_witness_ret`.
* `witness_ret_badPlace_contrast`: a reached position where `BadPlace` holds and `BadPlaceAA`
  does not (the per-position contrast).

No `sorry`. Standard axioms only.
-/

namespace Equiv.Whole.AAWitnessRetTplKB
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.AARelocWitnessF6More Equiv.Whole.AAWitnessRetNoObs Equiv.Whole.AAWitnessRetTplSteps
open Equiv.Whole.RunHypTplF6 Equiv.Whole.AAWitnessRetTplFacts Equiv.Whole.AAWitnessRetTplLib
open Equiv.Whole.AAWitnessRetTplReach
open Equiv.Whole.AAWitnessRetHeadOk (KB LiveFree WRHeadFacts)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The heap-root table -/

/-- `%y` is the pointer `(a, some [aid])`. -/
def PtrAt (y : raw_id) (x : VPos) (a : Z) (aid : N) : Prop :=
  Maps.lookup y (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid])))

/-- After both `malloc`s: `%p`'s address is a heap root, and `%q`'s root holds exactly `%q`'s 8
pointers. -/
def Roots (x : VPos) : Prop :=
  ∃ ap aidp aq aidq, PtrAt pId x ap aidp ∧ PtrAt qId x aq aidq ∧
    (Vellvm.Utils.IntMaps.lookup ap (Equiv.Ops.heapV x.st.1)).isSome ∧
    Vellvm.Utils.IntMaps.lookup aq (Equiv.Ops.heapV x.st.1) = some (Equiv.Bridge.allocPtrs aidq aq 8).reverse

/-- **`witness_ret.ll`'s heap roots**, at index `k` of its single block (module docstring). -/
def WRH (_ : block dtyp) (k : Nat) (x : VPos) : Prop :=
  (k = 0 → ∀ r, Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV x.st.1) = none) ∧
    (k = 1 → ∃ ap aidp, PtrAt pId x ap aidp ∧ (Vellvm.Utils.IntMaps.lookup ap (Equiv.Ops.heapV x.st.1)).isSome ∧
      ∀ r, r ≠ ap → Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV x.st.1) = none) ∧
    (2 ≤ k → k ≤ 7 → Roots x) ∧ (k = 8 → LiveFree pId x)

/-- **The combined table**: `WRJ` and the heap roots `WRH`. -/
def WRJH (b : block dtyp) (k : Nat) (x : VPos) : Prop := WRJ b k x ∧ WRH b k x

theorem roots_keep {x x' : VPos} (h : Roots x)
    (hh : Equiv.Ops.heapV x'.st.1 = Equiv.Ops.heapV x.st.1)
    (hp : Maps.lookup pId (locals x'.st) = Maps.lookup pId (locals x.st))
    (hq : Maps.lookup qId (locals x'.st) = Maps.lookup qId (locals x.st)) : Roots x' := by
  obtain ⟨ap, aidp, aq, aidq, h1, h2, h3, h4⟩ := h
  exact ⟨ap, aidp, aq, aidq, hp.trans h1, hq.trans h2, by rw [hh]; exact h3, by rw [hh]; exact h4⟩

theorem wrH_of_roots {b : block dtyp} {k : Nat} {x : VPos} (hk : 2 ≤ k) (hk' : k ≤ 7) (h : Roots x) :
    WRH b k x :=
  ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ => h, fun h => absurd h (by omega)⟩

theorem ofInt_add0 (a : Z) : Z.ofInt (a.toInt + ((0 : Nat) : Int)) = a := by
  simpa using Equiv.Bridge.Num.Z_ofInt_toInt a

/-! ## The obligations -/

/-- **Entry**: `WRJ` (`wrJ_entry`) and an empty heap map. -/
theorem wrJH_entry : TplEntry wrL WRJH := by
  intro F fv a s0 x0 he ha hP
  refine ⟨wrJ_entry F fv a s0 x0 he ha hP, ?_⟩
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, -, hA, hS, rfl⟩ := he
  have hba : mcfg_block_addresses (lower witness_retP) = [] := by rw [lower_witness_ret]; decide +kernel
  have hpin := GlueF4.entryPin4_F4 modF4_witness_ret hba hP.1
  refine ⟨fun _ r => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega)⟩
  show Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV σ2) = none
  rw [Equiv.Whole.FreeF4Examples.heap_keep_va s0 _ _ (Equiv.Whole.FreeF4Examples.dt_nv _) hA hS]
  exact Equiv.Whole.FreeF4Examples.heap_none_of_pin (.inr hpin) r

set_option maxRecDepth 10000 in
/-- **Non-call steps** (`k = 2..6`): the `store`s keep the heap map and the locals
(`wr_store_res`), the `load`s and the `add` set a local other than `%p`, `%q`. -/
theorem wrJH_instr : TplInstrN wrL WRJH := by
  intro F b k x i c s' log' hb hcs hc hd hnc hI hr hla hg
  refine ⟨wrJ_instr F b k x i c s' log' hb hcs hc hd hnc hI.1 hr hla hg, ?_⟩
  have hb0 : b = witness_retB0 := List.mem_singleton.1 hb
  subst hb0
  have hi : i ∈ witness_retB0.blk_code := List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self ..)
  have hlm : Equiv.Corr.loadMdNone i.2 = true := wr_loadMd i hi
  obtain ⟨⟨-, -, hI2, -⟩, -, -, hR, -⟩ := hI
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hcode⟩ := wr_code
  rw [hcode] at hd
  have hpa : aId ≠ pId := by decide
  have hqa : aId ≠ qId := by decide
  have hpb : bId ≠ pId := by decide
  have hqb : bId ≠ qId := by decide
  have hps : AAWitnessRetNoObs.sId ≠ pId := by decide
  have hqs : AAWitnessRetNoObs.sId ≠ qId := by decide
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    simp [isCall] at hnc
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    simp [isCall] at hnc
  · -- k = 2: `store i32 40, ptr %p`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ap, aidp, aq, aidq, hP, -, -⟩ := hI2 (by omega) (by omega)
    obtain ⟨-, hloc, -, -, -, hheap, -⟩ := wr_store_res (Or.inl rfl) hP.1 (by have := hP.2.2.2.1; omega)
      (fun j hj => hP.2.2.2.2.2 j (by omega)) hr hla
    exact wrH_of_roots (by omega) (by omega)
      (roots_keep (x' := ⟨_, [], s', log'⟩) (hR (by omega) (by omega)) hheap (by show _ = _; rw [hloc])
        (by show _ = _; rw [hloc]))
  · -- k = 3: `store i32 2, ptr %q`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ap, aidp, aq, aidq, -, hQ, -⟩ := hI2 (by omega) (by omega)
    obtain ⟨-, hloc, -, -, -, hheap, -⟩ := wr_store_res (Or.inr rfl) hQ.1 (by have := hQ.2.2.2.1; omega)
      (fun j hj => hQ.2.2.2.2.2 j (by omega)) hr hla
    exact wrH_of_roots (by omega) (by omega)
      (roots_keep (x' := ⟨_, [], s', log'⟩) (hR (by omega) (by omega)) hheap (by show _ = _; rw [hloc])
        (by show _ = _; rw [hloc]))
  · -- k = 4: `%a = load i32, ptr %p`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ap, aidp, aq, aidq, hP, -, -⟩ := hI2 (by omega) (by omega)
    obtain ⟨v, rfl, rfl⟩ := wr_load_res hlm hP.1 hr hla
    exact wrH_of_roots (by omega) (by omega)
      (roots_keep (x' := ⟨_, [], _, x.log⟩) (hR (by omega) (by omega)) rfl
        (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hpa])
        (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hqa]))
  · -- k = 5: `%b = load i32, ptr %q`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ap, aidp, aq, aidq, -, hQ, -⟩ := hI2 (by omega) (by omega)
    obtain ⟨v, rfl, rfl⟩ := wr_load_res hlm hQ.1 hr hla
    exact wrH_of_roots (by omega) (by omega)
      (roots_keep (x' := ⟨_, [], _, x.log⟩) (hR (by omega) (by omega)) rfl
        (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hpb])
        (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hqb]))
  · -- k = 6: `%s = add i32 %a, %b`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨v, rfl, rfl⟩ := wr_add_res hr hla
    exact wrH_of_roots (by omega) (by omega)
      (roots_keep (x' := ⟨_, [], _, x.log⟩) (hR (by omega) (by omega)) rfl
        (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hps])
        (by rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hqs]))
  · rcases k with _ | _ | k
    · simp only [List.drop, List.cons.injEq] at hd
      obtain ⟨rfl, -⟩ := hd
      simp [isCall] at hnc
    · simp only [List.drop, List.cons.injEq] at hd
      obtain ⟨rfl, -⟩ := hd
      simp [isCall] at hnc
    · simp at hd

set_option maxRecDepth 10000 in
/-- **Library steps**: the `malloc`s add one root each (`malloc8_heap`); `free(%q)` removes `%q`'s
root and bytes only, so `%p` stays a live heap start (`wr_free_res`, `read_freeHeap`,
`lookup_delete`). -/
theorem wrJH_lib : TplLib wrL WRJH := by
  intro F b k x i c n s' log' hb hcs hc hd hI hn hr hla hg
  refine ⟨wrJ_lib F b k x i c n s' log' hb hcs hc hd hI.1 hn hr hla hg, ?_⟩
  have hb0 : b = witness_retB0 := List.mem_singleton.1 hb
  subst hb0
  have hi : i ∈ witness_retB0.blk_code := List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self ..)
  have hmd : metadata_range i.2 = none := wr_md i hi
  obtain ⟨⟨-, hJ1, hJ2, -⟩, hH0, hH1, hH2, -⟩ := hI
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hcode⟩ := wr_code
  rw [hcode] at hd
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · -- k = 0: `%p = malloc(8)`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨hs, hl⟩ := wr_malloc_res hmd hr hla
    subst hs; subst hl
    have he := hH0 rfl
    refine ⟨fun h => absurd h (by omega), fun _ => ⟨nk8 x.st, np8 x.st, ?_, ?_, fun r hrn => ?_⟩,
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · show Maps.lookup pId (locals (malloc8St x.st pId)) = _
      rw [malloc8_locals, if_pos rfl]
    · show (Vellvm.Utils.IntMaps.lookup (nk8 x.st) (Equiv.Ops.heapV (malloc8St x.st pId).1)).isSome
      rw [malloc8_heap, if_pos rfl]; rfl
    · show Vellvm.Utils.IntMaps.lookup r (Equiv.Ops.heapV (malloc8St x.st pId).1) = none
      rw [malloc8_heap, if_neg (fun h => hrn h.symm)]; exact he r
  · -- k = 1: `%q = malloc(8)`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨hs, hl⟩ := wr_malloc_res hmd hr hla
    subst hs; subst hl
    obtain ⟨-, a, aid, hB, -⟩ := hJ1 rfl
    obtain ⟨ap, aidp, hyp, hsome, hnone⟩ := hH1 rfl
    obtain ⟨e1, -⟩ := ptr_inj (hB.1.symm.trans hyp)
    have hlt : ap.toInt < (nk8 x.st).toInt := by
      obtain ⟨mb, h⟩ := hB.2.2.2.2.2 0 (by omega)
      have := (nk8_facts x.st).2.2 _ _ h
      rw [Z.toInt_ofInt] at this
      rw [← e1]; omega
    have hne : nk8 x.st ≠ ap := fun h => by rw [h] at hlt; omega
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun _ _ => ⟨ap, aidp, nk8 x.st, np8 x.st, ?_, ?_, ?_, ?_⟩, fun h => absurd h (by omega)⟩
    · show Maps.lookup pId (locals (malloc8St x.st qId)) = _
      rw [malloc8_locals, if_neg qId_ne_pId]; exact hyp
    · show Maps.lookup qId (locals (malloc8St x.st qId)) = _
      rw [malloc8_locals, if_pos rfl]
    · show (Vellvm.Utils.IntMaps.lookup ap (Equiv.Ops.heapV (malloc8St x.st qId).1)).isSome
      rw [malloc8_heap, if_neg hne]; exact hsome
    · show Vellvm.Utils.IntMaps.lookup (nk8 x.st) (Equiv.Ops.heapV (malloc8St x.st qId).1) = _
      rw [malloc8_heap, if_pos rfl, hnone _ hne]; simp
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    simp [GlueF4.libIntr?] at hn
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    simp [GlueF4.libIntr?] at hn
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    simp [GlueF4.libIntr?] at hn
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    simp [GlueF4.libIntr?] at hn
  · simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    simp [GlueF4.libIntr?] at hn
  · -- k = 7: `free(%q)`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨ap, aidp, aq, aidq, hP, hQ, hpq⟩ := hJ2 (by omega) (by omega)
    obtain ⟨ap', aidp', aq', aidq', hyp, hyq, hsp, hsq⟩ := hH2 (by omega) (by omega)
    obtain ⟨ep, -⟩ := ptr_inj (hP.1.symm.trans hyp)
    obtain ⟨eq, eqa⟩ := ptr_inj (hQ.1.symm.trans hyq)
    rw [← ep] at hsp
    rw [← eq, ← eqa] at hsq
    obtain ⟨hs, -⟩ := wr_free_res hmd hQ.1 (by have := hQ.2.1; omega) hsq hr hla
    subst hs
    have hne : aq ≠ ap := fun h => by rw [h] at hpq; omega
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ => ⟨ap, aidp, hP.1, ?_, ?_⟩⟩
    · show (Vellvm.Utils.IntMaps.lookup ap (Vellvm.Utils.IntMaps.delete aq (Equiv.Ops.heapV x.st.1))).isSome
      rw [Equiv.Ops.lookup_delete, if_neg hne]; exact hsp
    · obtain ⟨mb, hm⟩ := hP.2.2.2.2.2 0 (by omega)
      rw [ofInt_add0] at hm
      refine ⟨mb, ?_⟩
      show read_byte_raw_mem (Memory_stack_memory (state_memory_stack
        (Equiv.Ops.VState.freeHeap x.st.1 aq (Equiv.Bridge.allocPtrs aidq aq 8).reverse))) ap = _
      rw [Equiv.Whole.FreeF4Examples.read_freeHeap, if_neg]
      · exact hm
      · rintro ⟨p, hp, hp1⟩
        rw [List.mem_reverse] at hp
        obtain ⟨j, hj, rfl⟩ := Equiv.Bridge.mem_allocPtrs.1 hp
        have := congrArg Z.toInt hp1
        simp only [Z.toInt_ofInt] at this
        omega
  · -- k = 8: `free(%p)`; every clause at `k = 9` is vacuous
    exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  · simp at hd

/-- **No jump**: the block ends in `ret`. -/
theorem wrJH_jump : TplJump wrL WRJH := by
  intro F b k x tgt b' s' s'' hb _ _ _ _ _ _ ht _ _ _
  have hb : b ∈ [witness_retB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨iid, t, op, md, hret⟩ := wr_term
  rw [hret] at ht
  exact (Equiv.Whole.RunHypF3Reach.ret_term_not_jump iid t op md _ _ tgt ht).elim

/-- **The combined table is reached.** -/
theorem reach_wrJH : ∀ F x, Reach6 witness_retP F x → TInv wrL WRJH x :=
  reach6_tplN wrL WRJH wrJH_entry wrJH_instr wrJH_lib wrJH_jump

/-! ## `WRHeadFacts` and (1) -/

/-- **`WRHeadFacts` from the combined table** (`hJ` of `runHypF6X_witness_ret_of`). -/
theorem wrJH_head {b : block dtyp} {k : Nat} {x : VPos} (h : WRJH b k x) : WRHeadFacts k x := by
  obtain ⟨hJ, -, -, hH2, hH8⟩ := h
  have hs := wrJ_slot hJ
  obtain ⟨hJ0, hJ1, hJ2, -⟩ := hJ
  refine ⟨fun hk => ?_, hs.1, hs.2, fun hk => ?_, hH8⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · obtain ⟨B, h1, h2, h3⟩ := hJ0 rfl
      exact ⟨B, h1, by omega, h3⟩
    · obtain ⟨⟨B, h1, h2, h3⟩, -⟩ := hJ1 rfl
      exact ⟨B, h1, by omega, h3⟩
  · subst hk
    obtain ⟨ap, aidp, aq, aidq, -, hQ, -⟩ := hJ2 (by omega) (by omega)
    obtain ⟨-, -, aq', aidq', -, hyq, -, hsq⟩ := hH2 (by omega) (by omega)
    obtain ⟨eq, -⟩ := ptr_inj (hQ.1.symm.trans hyq)
    obtain ⟨mb, hm⟩ := hQ.2.2.2.2.2 0 (by omega)
    rw [ofInt_add0] at hm
    refine ⟨aq, aidq, hQ.1, ?_, mb, hm⟩
    show (Vellvm.Utils.IntMaps.lookup aq (Equiv.Ops.heapV x.st.1)).isSome
    rw [eq, hsq]; rfl

/-- **(1), unconditionally**: `witness_ret` meets F6's run hypotheses with clause 1
replaced by `AddrAdmissibleAA`. -/
theorem runHypF6X_witness_ret : AAWitnessRetRunHyp.RunHypF6XWitnessRetStmt :=
  AAWitnessRetHeadOk.runHypF6X_witness_ret_of WRJH reach_wrJH (fun _ _ _ _ _ h => wrJH_head h)

/-- **(3), unconditionally**: on `witness_ret.ll` the old run hypothesis fails and the
AA one holds (the non-vacuity instance of the AA headline). -/
theorem witness_ret_aa : ¬ RunHypF6 witness_retP ∧ F6FullAA.RunHypF6AA witness_retP :=
  AAWitnessRetRunHyp.witness_ret_aa_of runHypF6X_witness_ret noAddrObs_witness_ret

/-- **The per-position contrast** (rule 6 for the relocating `malloc` arm): on the same program and the same run, Vellvm reaches a position where the old placement
predicate `BadPlace` holds and the AA one `BadPlaceAA` does not. The proof is by contradiction, not
by naming the position: `AddrAdmissibleAA`'s first clause is `AddrAdmissible`'s word for word, so if
every reached `BadPlace` were also `BadPlaceAA`, `witness_ret_aa`'s `AddrAdmissibleAA` would give
`AddrAdmissible witness_retP`, against `not_addrAdmissible_witness_ret` (whose reached `BadPlace` is a
relocated `malloc(8)`, from `reach_bad_two_malloc8`). -/
theorem witness_ret_badPlace_contrast :
    ∃ F x, Reach6 witness_retP F x ∧ BadPlace F x ∧ ¬ F6OracleAA.BadPlaceAA F x :=
  have hAA := witness_ret_aa.2.1.2.1
  Classical.byContradiction fun hne => not_addrAdmissible_witness_ret
    ⟨hAA.1, fun F x hR hB => hne ⟨F, x, hR, hB, hAA.2 F x hR⟩⟩

end Equiv.Whole.AAWitnessRetTplKB
