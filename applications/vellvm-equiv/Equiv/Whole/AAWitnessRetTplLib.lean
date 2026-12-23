import Equiv.Whole.AAWitnessRetTplFacts
import Equiv.Whole.AAWitnessRetHeadOkInit

/-!
# `witness_ret.ll`'s library-step obligation

`wrJ_lib : TplLib wrL WRJ`: each library call of `witness_ret.ll`'s single block keeps the table
`WRJ` (`AAWitnessRetTplFacts`):

* `k = 0`, `%p = malloc(8)`: keys below `B + 16 < 216` (`keysBelow_malloc8`) and `One`: `%p` is the
  fresh block `⟨nk8, np8⟩` (`wr_malloc_res`, `malloc8_read_in`, `nk8_le`, `nk8_facts`, `malloc8_prov`).
* `k = 1`, `%q = malloc(8)`: `Two`. `%p`'s block survives: its aid is at most the old provenance, so
  below `np8` (the log), and its bytes lie below `nk8` (`malloc8_read_out`); `ap + 8 ≤ nk8` as both
  are 8-aligned.
* `k = 7, 8`, `free`: the locals and the log are kept (`wr_free_keep`), so `Lg` carries.
* The other indices are not library calls.

`wrJ_entry : TplEntry wrL WRJ`: at `@main`'s entry, keys lie below `lowBound + 13 < 200`
(`keysBelow_of_vpre`, `keysBelow_va`, `lowBound_wr`). `wrJ_jump : TplJump wrL WRJ`: the block ends in
`ret`, which never jumps.

No `sorry`. Standard axioms only.
-/

namespace Equiv.Whole.AAWitnessRetTplLib
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.AARelocWitnessF6More Equiv.Whole.AAWitnessRetNoObs Equiv.Whole.AAWitnessRetTplSteps
open Equiv.Whole.RunHypTplF6 Equiv.Whole.AAWitnessRetTplFacts
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

set_option maxRecDepth 100000 in
theorem wr_md : ∀ i ∈ witness_retB0.blk_code, metadata_range i.2 = none := by decide +kernel

theorem qId_ne_pId : qId ≠ pId := by decide

/-- The fresh block of `malloc(8)` is a `Blk` of `%y` after the call. -/
theorem blk_malloc8 {st : FusedS} {B : Nat} (hB : 1 ≤ B) (hB' : B + 8 < 2 ^ 40)
    (hK : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV st.1) B) (y : raw_id) (top : VFrm)
    (log : N → Option LogE) :
    Blk y ⟨top, [], malloc8St st y,
      fun a => if a = np8 st then some ⟨nk8 st, size8N, GlueF4.mallocAlign⟩ else log a⟩ (nk8 st) (np8 st) := by
  have hn := nk8_le hB hK
  have hf := nk8_facts st
  refine ⟨?_, hn.1, by omega, hf.2.1, by simp, fun j hj => ⟨_, malloc8_read_in st y j hj⟩⟩
  show Maps.lookup y (locals (malloc8St st y)) = _
  rw [malloc8_locals]; simp

set_option maxRecDepth 10000 in
/-- **`witness_ret.ll`'s library steps keep `WRJ`.** -/
theorem wrJ_lib : TplLib wrL WRJ := by
  intro F b k x i c n s' log' hb hcs hc hd hI hn hr hla hg
  have hb0 : b = witness_retB0 := List.mem_singleton.1 hb
  subst hb0
  have hi : i ∈ witness_retB0.blk_code := List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self ..)
  have hmd : metadata_range i.2 = none := wr_md i hi
  obtain ⟨hI0, hI1, hI2, -, -, hI7⟩ := hI
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, hcode⟩ := wr_code
  rw [hcode] at hd
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · -- k = 0: `%p = malloc(8)`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨hs, hl⟩ := wr_malloc_res hmd hr hla
    subst hs; subst hl
    obtain ⟨B, hB1, hB2, hK⟩ := hI0 rfl
    refine ⟨fun h => absurd h (by omega), fun _ => ⟨⟨B + 16, by omega, by omega, keysBelow_malloc8 hB1 hK pId⟩,
      ⟨nk8 x.st, np8 x.st, blk_malloc8 hB1 (by omega) hK pId _ x.log, ?_⟩⟩, fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    show (np8 x.st).toNat ≤ (np8 x.st).toNat
    exact Nat.le_refl _
  · -- k = 1: `%q = malloc(8)`
    simp only [List.drop, List.cons.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    obtain ⟨hs, hl⟩ := wr_malloc_res hmd hr hla
    subst hs; subst hl
    obtain ⟨⟨B, hB1, hB2, hK⟩, a, aid, ⟨hy, ha0, ha40, ha8, hal, hown⟩, hprov⟩ := hI1 rfl
    have hf := nk8_facts x.st
    have hn := nk8_le hB1 hK
    have hlt : ∀ j : Nat, j < 8 → a.toInt + j < (nk8 x.st).toInt := fun j hj => by
      obtain ⟨mb, h⟩ := hown j hj
      have := hf.2.2 _ _ h
      rwa [Z.toInt_ofInt] at this
    have h7 := hlt 7 (by omega)
    have hne : aid ≠ np8 x.st := by
      intro e; subst e; have := (malloc8_prov x.st qId).2; omega
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ _ => ⟨a, aid, nk8 x.st, np8 x.st,
      ⟨?_, ha0, ha40, ha8, ?_, fun j hj => ?_⟩, blk_malloc8 hB1 (by omega) hK qId _ x.log, by omega⟩,
      fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · show Maps.lookup pId (locals (malloc8St x.st qId)) = _
      rw [malloc8_locals, if_neg qId_ne_pId]; exact hy
    · show (if aid = np8 x.st then _ else x.log aid) = _
      rw [if_neg hne]; exact hal
    · obtain ⟨mb, h⟩ := hown j hj
      refine ⟨mb, ?_⟩
      rw [malloc8_read_out x.st qId _ (Or.inl (by rw [Z.toInt_ofInt]; exact hlt j hj))]
      exact h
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
    obtain ⟨hloc, -, hl⟩ := wr_free_keep hi hr hla
    subst hl
    obtain ⟨⟨a, aid, hy, hal⟩, ⟨a', aid', hy', hal'⟩⟩ := hI7 (by omega) (by omega)
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega), fun _ h => absurd h (by omega), fun _ _ =>
      ⟨⟨a, aid, ?_, hal⟩, ⟨a', aid', ?_, hal'⟩⟩⟩
    · show Maps.lookup pId (locals s') = _; rw [hloc]; exact hy
    · show Maps.lookup qId (locals s') = _; rw [hloc]; exact hy'
  · -- k = 8: `free(%p)`; every clause at `k = 9` is vacuous
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega), fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩
  · simp at hd

/-- **`WRJ` at `@main`'s entry**: keys below `lowBound + 13 < 200`, as `RunHypTplF6Inst.so_entry`. -/
theorem wrJ_entry : TplEntry wrL WRJ := by
  intro F fv a s0 x0 he ha hP
  obtain ⟨hdf, hfind, hargs, -⟩ := witness_ret_facts
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdm, -, -, hb, hcomb, hA, hS, rfl⟩ := he
  rw [lower_witness_ret, hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  rw [hfind] at hb; cases hb
  have ha' := hP.2.2.2
  subst ha'
  have e : combine_lists_varargs (df_args witness_retDf) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre modF4_witness_ret
    (by rw [lower_witness_ret]; decide +kernel) hP.1
  have hlb := Equiv.Whole.AAWitnessRetHeadOkInit.lowBound_wr
  refine ⟨fun _ => ⟨_, by omega, by omega, Equiv.Whole.F6Mutations.keysBelow_va
    (by unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS⟩, fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega)⟩

/-- **No jump**: `witness_ret.ll`'s block ends in `ret`. -/
theorem wrJ_jump : TplJump wrL WRJ := by
  intro F b k x tgt b' s' s'' hb _ _ _ _ _ _ ht _ _ _
  have hb : b ∈ [witness_retB0] := hb
  rw [List.mem_singleton] at hb; subst hb
  obtain ⟨iid, t, op, md, hret⟩ := wr_term
  rw [hret] at ht
  exact (Equiv.Whole.RunHypF3Reach.ret_term_not_jump iid t op md _ _ tgt ht).elim

end Equiv.Whole.AAWitnessRetTplLib
