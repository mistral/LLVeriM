import Equiv.Whole.RunHypG7wFactsF6
import Equiv.Whole.F6RunHypInstClauses
import Equiv.Whole.EntryF6VEntry
import Equiv.Whole.F6Mutations

/-!
# `AddrAdmissible` on `g7w_memcpy.ll`

`RunHypG7wFactsF6.runHypF6_g7w_facts` gives `RunHypF6 g7wP` from `G7wFacts` at every reached position
and `AddrAdmissible g7wP`. This file proves `AddrAdmissible g7wP` from `G7wFacts` and one more
per-position fact at the `malloc`:

* `notBadPlace_g7w`, per position: at the two `alloca`s (`k = 0, 1`), Vellvm's next address under
  keys below `B < 2^20` is a place LLVM2Lean accepts (`F6RunHypInstClauses.placeOk_next`); at the
  `malloc(i64 8)` (`k = 6`), Vellvm's address `nk8` (alignment 8) is one LLVM2Lean accepts at its
  `malloc` alignment 16 exactly when `16 ∣ nk8` (`placeOk_malloc8`; D-0039 is the other case,
  `F6Mutations.badPlace_malloc8`).
* `notBadPlaceInit_g7w`: the initialisation arm. `@gd` is placed at its `Tab` address (aligned to
  `ptr`'s preferred alignment 8, below `lowBound`), and `@main`/`@malloc` below `lowBound`.
* `addrAdmissible_g7w_of`: `AddrAdmissible g7wP` from `G7wFacts` and `MallocAligned16`, the
  `malloc` arm's fact: at `k = 6`, `16 ∣ nk8`. That fact needs Vellvm's exact memory at the `malloc`
  (its greatest key), not a `KeysBelow` bound, so it is a named premise here.

Standard axioms only.
-/

namespace Equiv.Whole.RunHypG7wAddrF6
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus
open Equiv.Whole.MemIntrReachedF6 Equiv.Whole.RunHypF6G7wStatic Equiv.Whole.RunHypG7wFactsF6
open Equiv.Whole.RunHypF3Reach (xId ptrT i32 al4 al8)
open Equiv.Whole.F6Mutations (pId sId c8 nk8)
open Equiv.Whole.F6CoverageCexRun (i64)
open Equiv.Whole.F6PtrMixRun (locE i1 memcpyS yId qId)
open Equiv.Whole.LdstReachedF6 (aId)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-! ## The `alloca` and `malloc` arms, per position -/

/-- **Vellvm's `malloc` address is a place LLVM2Lean accepts when it is 16-aligned**: under keys
below `B < 2^40`, Vellvm's next address at alignment 8 (`nk8`), if divisible by 16, passes
`PlaceOk` for a block of at most 8 bytes at alignment `mallocAlignL = 16`. -/
theorem placeOk_malloc8 {st : FusedS} {B : Nat} (hB : 1 ≤ B) (hBl : B < 2 ^ 40)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV st.1) B) (h16 : (16 : Int) ∣ (nk8 st).toInt)
    (size : Nat) (hs : size ≤ 8) :
    PlaceOk st.1 size mallocAlignL (nextAddr st.1 GlueF4.mallocAlign.toNat) := by
  have e : nextAddr st.1 GlueF4.mallocAlign.toNat = (nk8 st).toInt := rfl
  have e2 : mallocAlignL = 16 := rfl
  rw [e, e2]
  have hn := Equiv.Ops.MemInvInitF4.nextKey_le hB hK 8
  have h8 : (8 : N).toNat = 8 := rfl
  rw [h8] at hn
  change 0 < (nk8 st).toInt ∧ (nk8 st).toInt ≤ B + 8 at hn
  have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
  obtain ⟨hpos, hle⟩ := hn
  refine ⟨by omega, ⟨by omega, by omega, by rw [htop]; omega⟩, ?_, by unfold argvLow; omega, ?_⟩
  · intro j _ hl
    have hf := Equiv.Ops.AllocaAux.next_key_fresh (Equiv.Ops.memV st.1) 8 j
    unfold VLiveAt vmem read_byte_raw_mem at hl
    change (Vellvm.Utils.IntMaps.IM.find (Z.ofInt ((nk8 st).toInt + j)) (Equiv.Ops.memV st.1)).isSome at hl
    rw [hf] at hl
    exact absurd hl (by simp)
  · intro h; rw [h] at h16; omega

set_option maxRecDepth 10000 in
/-- **AddrAdmissible's `alloca`/`malloc` arm, per position**: at the two `alloca`s (`k = 0, 1`) and
the `malloc` (`k = 6`), Vellvm's keys are below some `B` with `1 ≤ B < 2^20`; at the `malloc`,
Vellvm's address `nk8` is also 16-aligned. -/
theorem notBadPlace_g7w {F : FTab} {x : VPos} {k : Nat} (hcode : x.top.code = g7wB0.blk_code.drop k)
    (hK : k ≤ 1 ∨ k = 6 → ∃ B, 1 ≤ B ∧ B < 2 ^ 20 ∧
      Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) B)
    (hM : k = 6 → (16 : Int) ∣ (nk8 x.st).toInt) :
    ¬ BadPlace F x := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hblk⟩ := g7w_code
  rw [hblk] at hcode
  rintro (⟨id, t, anns, md, c, n, tl, al, hc, hn, htl, hal, hbad⟩ | ⟨t, e, v, vb, hm, hev, hvb, hbad⟩)
  · rw [hc] at hcode
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp only [List.drop] at hcode
    all_goals first
      | (simp only [List.cons.injEq, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at hcode; done)
      | (simp at hcode; done)
      | skip
    · obtain ⟨B, hB1, hB2, hKB⟩ := hK (.inl (by omega))
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at hcode
      obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := hcode
      have hn1 : n = 1 := hn
      subst hn1
      have e1 : allocaAlignL i32 [al4] = some 4 := by decide +kernel
      rw [e1] at hal; cases hal
      have e2 : Equiv.Bridge.toTy? i32 = some (.int 32) := rfl
      rw [e2] at htl; cases htl
      have e3 : (declAlign i32 [al4]).toNat = 4 := by decide +kernel
      rw [e3] at hbad
      rcases hbad with h | h
      · exact h (by decide +kernel)
      · exact h (F6RunHypInstClauses.placeOk_next 4 (.inl rfl) hB1 (by omega) hKB _ (by decide))
    · obtain ⟨B, hB1, hB2, hKB⟩ := hK (.inl (by omega))
      simp only [List.cons.injEq, Prod.mk.injEq, instr.INSTR_Alloca.injEq] at hcode
      obtain ⟨⟨⟨-, rfl, rfl⟩, -⟩, -⟩ := hcode
      have hn1 : n = 1 := hn
      subst hn1
      have e1 : allocaAlignL ptrT [al8] = some 8 := by decide +kernel
      rw [e1] at hal; cases hal
      have e2 : Equiv.Bridge.toTy? ptrT = some (.ptr 0) := rfl
      rw [e2] at htl; cases htl
      have e3 : (declAlign ptrT [al8]).toNat = 8 := by decide +kernel
      rw [e3] at hbad
      rcases hbad with h | h
      · exact h (by decide +kernel)
      · exact h (F6RunHypInstClauses.placeOk_next 8 (.inr rfl) hB1 (by omega) hKB _ (by decide))
  · unfold GlueF4.headMalloc at hm
    rw [hcode] at hm
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
      simp [List.drop] at hm
    -- `k = 6`
    obtain ⟨-, rfl, rfl⟩ := hm
    have hl8 : EvalTo F (some i64) c8 x.st
        (DVALUE_Base (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 8))) := by
      intro T O r _ k
      exact VRun_atom r _ _ k _ _ (FnF4AggI64RunHypPuts.atom_dec8 _)
    cases Equiv.Whole.RunHypF3Reach.EvalTo.det hev hl8
    simp only [dvalue_to_dvalue_base] at hvb
    cases hvb
    rw [FnF4AggI64RunHypStore.req8] at hbad
    obtain ⟨B, hB1, hB2, hKB⟩ := hK (.inr rfl)
    exact hbad (placeOk_malloc8 hB1 (by omega) hKB (hM rfl) 8 (Nat.le_refl _))

/-- **AddrAdmissible's `alloca`/`malloc` arm at an empty block.** -/
theorem notBadPlace_nil {F : FTab} {x : VPos} (hcode : x.top.code = []) : ¬ BadPlace F x := by
  rintro (⟨id, t, anns, md, c, n, tl, al, hc, -⟩ | ⟨t, e, v, vb, hm, -⟩)
  · rw [hcode] at hc; cases hc
  · unfold GlueF4.headMalloc at hm
    rw [hcode] at hm; cases hm

/-! ## The initialisation arm -/

/-- `g7w_memcpy.ll`'s `lowBound` is small. -/
theorem lowBound_g7w : Equiv.Ops.MemInvInitF4.lowBound (lower g7wP) < 200 := by
  rw [lower_g7w]; decide +kernel

/-- `g7w_memcpy.ll` has one global, `@gd = global ptr null`, without `align`. -/
theorem g7w_glob : ∃ g0, (lower g7wP).m_globals = [g0] ∧ g0.g_typ = ptrT ∧ g_align g0 = none := by
  rw [lower_g7w]; exact ⟨_, rfl, rfl, rfl⟩

/-- `ptr`'s preferred alignment is 8. -/
theorem prefAlign_ptr :
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment ptrT).preferred_alignment.toNat = 8 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **AddrAdmissible's initialisation arm on `g7w_memcpy.ll`** (no run invariant needed). The entry
state is `interpreter_main_entry_runs6`'s (`VPre` is deterministic), whose table `AInv` places every
table name at a positive address aligned to its type's preferred alignment, with its store-size bytes
owned, so below `lowBound` (`EntryPin4.bounds`):
* `@gd` (`ptr`, no `align`): LLVM2Lean's alignment is `Ty.globalAlign (.ptr 0) = 8`, the preferred
  alignment of `ptr`; it is the first global, so `Admissible []` is `Static`;
* `@main` and `@malloc`… : the definitions and the non-intrinsic declarations are table names below
  `lowBound`; the intrinsic declarations (`llvm.memcpy`, and `malloc`, which Vellvm treats as an
  intrinsic) are unbound in Vellvm's global environment. -/
theorem notBadPlaceInit_g7w (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue))
    (hP : GlueF4.PinF4 (lower g7wP) F s0 a) : ¬ BadPlaceInit (lower g7wP) s0 := by
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 g7wP inF6_g7w
  have hnd := Equiv.Whole.EntryF6.nodup_of_F6 inF6_g7w
  have hal := Equiv.Whole.EntryF6PtrLeaves.alias_of_F6 inF6_g7w
  have hv : ∀ g ∈ (lower g7wP).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Whole.EntryF6PtrA.dtyp_eqb_void_of_memTyD6
      (Equiv.Whole.EntryF6PtrLow.globalOkD6 g7wP inF6_g7w g hg).2
  have hgi := Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_F6 inF6_g7w corrP_g7w
  have hni := Equiv.Whole.HniFX.hni_of_F6 g7wP inF6_g7w
  have hmain : g7wDf ∈ (lower g7wP).m_definitions := by
    rw [lower_g7w, g7w_facts.1]; exact List.mem_singleton_self _
  obtain ⟨F1, fv1, a1, s0', -, -, -, -, -, -, -, -, -, hintr, -, -, hA, s1, ra, rb⟩ :=
    Equiv.Whole.EntryF6VEntry.interpreter_main_entry_runs6 (link_all [g7wP] []) (lower g7wP) g7wDf rfl
      hba hnd hni hal hv hgi hmain (by rw [Equiv.Sim.VMainF1.main_str]; unfold g7wDf g7wV; rfl)
  have hV' : Equiv.Ops.MemInvInitF4.VPre (lower g7wP) s0' := ⟨s1, a1, ra, rb⟩
  obtain rfl := GlueF4.vpre_det hV' hP.1
  have hK := (Equiv.Whole.EntryF6VEntryPin.entryPin4_F6 hnd hal hv hgi hba hP.1).bounds.1
  have hlb := lowBound_g7w
  have htop : LLVM2Lean.IR.Mem.layout.top = 2 ^ 47 := by decide
  obtain ⟨g0, hglob, hty, hga⟩ := g7w_glob
  rintro (⟨pre, g, post, tl, gv, c, aid, hg, htl, hl, hp, hbad⟩ | ⟨f, fv, c, aid, hf, hl, hp, hbad⟩)
  · -- `@gd`
    rw [hglob] at hg
    obtain ⟨rfl, rfl, rfl⟩ : pre = [] ∧ g = g0 ∧ post = [] := by
      cases pre with
      | nil => simp only [List.nil_append, List.cons.injEq] at hg; exact ⟨rfl, hg.1.symm, hg.2.symm⟩
      | cons h t => cases t <;> simp at hg
    rw [hty] at htl
    cases htl
    have hm : (g.g_ident, g.g_typ) ∈ Equiv.Ops.MainEntryF4.declTab ((lower g7wP).m_declarations ++
        (lower g7wP).m_definitions.map df_prototype) ++
        Equiv.Ops.MainEntryF4.globTab (lower g7wP).m_globals := by
      apply List.mem_append_right
      rw [hglob]; exact List.mem_singleton_self _
    obtain ⟨c', aid', hl', hpos, hAl, -, how⟩ := hA.2.2.1 _ hm
    rw [hl'] at hl
    cases hl
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp only at how hAl
    rw [hty] at how hAl
    obtain ⟨mb, hmb⟩ := how 7 (by decide +kernel)
    have hlt := (hK _ _ hmb).2
    simp only [Z.toInt_ofInt] at hlt
    unfold Equiv.Ops.MainEntryF4.Aligned at hAl
    rw [prefAlign_ptr] at hAl
    unfold LLVM2Lean.IR.alignTo at hAl
    simp only [Nat.succ_ne_zero, ite_false] at hAl
    have hsz : LLVM2Lean.IR.Ty.ptr.allocSize = 8 := by decide
    have hga' : globalAlignL g .ptr = 8 := by
      unfold globalAlignL; rw [hga]; decide
    rw [hsz, hga', hty] at hbad
    rcases hbad with h | h | h
    · exact h (by decide +kernel)
    · unfold argvLow at h; omega
    · apply h
      rw [List.filterMap_nil, LLVM2Lean.IR.Layout.admissible_nil]
      exact ⟨by omega, by omega, by rw [htop]; omega⟩
  · -- `@main`, `@malloc`, `@llvm.memcpy`
    have hm : (f, DTYPE_Base DTYPE_Pointer) ∈
        Equiv.Ops.MainEntryF4.declTab ((lower g7wP).m_declarations ++
          (lower g7wP).m_definitions.map df_prototype) ++
        Equiv.Ops.MainEntryF4.globTab (lower g7wP).m_globals := by
      apply List.mem_append_left
      rcases hf with hf | hf
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf
        exact Equiv.Ops.MainEntryF4.mem_declTab (List.mem_append_right _ (List.mem_map_of_mem hd))
          (hni d hd)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hf
        cases hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d)
        · exact Equiv.Ops.MainEntryF4.mem_declTab (List.mem_append_left _ hd) hi
        · rw [hintr d hd hi] at hl; cases hl
    obtain ⟨c', aid', hl', hpos, -, -, how⟩ := hA.2.2.1 _ hm
    rw [hl'] at hl
    cases hl
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨mb, hmb⟩ := how 0 (show 0 < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base DTYPE_Pointer)).toNat by decide +kernel)
    have hlt := (hK _ _ hmb).2
    simp only [Z.toInt_ofInt] at hlt
    rcases hbad with h | h
    · unfold argvLow at h; omega
    · exact h ⟨by omega, Nat.mod_one _, by rw [htop]; omega⟩

/-! ## `AddrAdmissible g7wP` and `RunHypF6 g7wP` -/

/-- The malloc-alignment obligation: at the `malloc` (`k = 6`) of every
reached position, Vellvm's next key `nk8` is 16-aligned. It follows from the greatest key being the
top of the second `alloca`'s block, `nextKey_of_top`, and the entry layout; it is not proved here. -/
def MallocAligned16 : Prop :=
  ∀ F x, Reach6 g7wP F x → x.top.code = g7wB0.blk_code.drop 6 → (16 : Int) ∣ (nk8 x.st).toInt

/-- **`AddrAdmissible g7wP`** from `G7wFacts` at every reached position and `MallocAligned16`. The
initialisation arm needs neither. -/
theorem addrAdmissible_g7w_of (hI : ∀ F x, Reach6 g7wP F x → G7wFacts x)
    (hM : MallocAligned16) : AddrAdmissible g7wP := by
  refine ⟨fun F _ a s0 _ _ _ hP => notBadPlaceInit_g7w F s0 a hP, fun F x hR => ?_⟩
  rcases hI F x hR with h0 | ⟨k, hc, hK, -⟩
  · exact notBadPlace_nil h0
  · exact notBadPlace_g7w hc hK (fun h => hM F x hR (h ▸ hc))

/-- **`RunHypF6 g7wP`** from `G7wFacts` at every reached position and `MallocAligned16`. -/
theorem runHypF6_g7w_of_facts (hI : ∀ F x, Reach6 g7wP F x → G7wFacts x)
    (hM : MallocAligned16) : RunHypF6 g7wP :=
  runHypF6_g7w_facts hI (addrAdmissible_g7w_of hI hM)

end Equiv.Whole.RunHypG7wAddrF6
