import Equiv.Whole.FnF4AggI64RunHypBad

/-!
# `c_constWrite` and `c_intrAccess` for `@h0(i64 7)`

Both clauses come from the reductions `FnF4AggI64RunHypStore.not_badConstWrite_h0_of` and
`FnF4AggI64RunHypPuts.not_badIntrAccess_h0_of`, whose position facts `reach_ipos`'s `H0Inv` gives:

* the allocation ids that `@h0`'s pointer locals hold are fresh (`FreshPtr`: above `st0`'s
  provenance), while every global of the module points into an allocation id at most the call's
  entry provenance (`keysGenv_of_vpreC`), which is below `st0`'s; so no local's id is a `constant`
  global's (`noConst_fresh`);
* at the `memcpy(%h6, @g1, 8)` head, `%h6` is the logged 8-byte `malloc` block (`H0Mem`), and
  `@g1` is the module's first global, an 8-byte constant: its id is not in the position's log
  (every logged id is fresh), so `logG` reads `globalLogE`'s entry for `@g1`.
-/

namespace Equiv.Whole.FnF4AggI64RunHypCtl

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4 Equiv.Whole.FnF4AggI64Examples Equiv.Whole.FnF4AggI64RunHypPos
open Equiv.Whole.FnF4AggI64RunHypInv Equiv.Whole.FnF4AggI64RunHypStore Equiv.Whole.FnF4AggI64RunHypPuts
open Vellvm.Syntax.CFG Vellvm.Syntax.RawIdMaps
open Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4 Equiv.Sim.VInstr
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- The globals of the call's entry state point into allocation ids at most its provenance. -/
theorem genv_of {s0 : FusedS} (hV : VPreCall (Equiv.Corr.lower i64P) s0) :
    ∀ g ∈ (Equiv.Corr.lower i64P).m_globals, ∃ a aid,
      Maps.lookup g.g_ident s0.2.2 = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) ∧
      0 < a.toInt ∧ a.toInt + Equiv.Ops.MainEntryF4.SS g.g_typ ≤ Equiv.Ops.MemInvInitF4.lowBound (Equiv.Corr.lower i64P) ∧
      aid.toNat ≤ (prov s0).toNat :=
  (Equiv.Ops.MemInvInitF4.keysGenv_of_vpreC
    (Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_i64 corrP_i64) (Equiv.Whole.BaFX.mcfg_ba_F4 i64P inF4_i64) hV).2

/-- **A fresh allocation id is no `constant` global's.** -/
theorem noConst_fresh {x : VPos} {s0 st0 : FusedS} {aid : N} (hV : VPreCall (Equiv.Corr.lower i64P) s0)
    (hg : x.st.2.2 = s0.2.2) (hP : (prov s0).toNat < (prov st0).toNat) (hi : (prov st0).toNat < aid.toNat) :
    NoConstAid (Equiv.Corr.lower i64P) x aid := by
  intro g hgm _ gv gaddr hgv hp
  obtain ⟨a, aid', hl, -, -, hle⟩ := genv_of hV g hgm
  have hgl : globals x.st = s0.2.2 := hg
  rw [hgl, hl] at hgv
  cases hgv
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨-, rfl⟩ := hp
  omega

set_option maxRecDepth 100000 in
/-- **`c_constWrite`**: the three `store`s go through `%p1`, `%p4`, `%q7`, whose ids are fresh. -/
theorem c_constWrite_of : ∀ F x, Reach4Call i64P s64 "h0" argsV7 F x →
    ¬ BadConstWrite (Equiv.Corr.lower i64P) F x :=
  not_badConstWrite_h0_of fun F x n t du y anns m c h hs => by
    obtain ⟨va, st0, s0, hV, ⟨-, -, -, k, hk, hc, hI⟩, hg, hP⟩ := reach_ipos h
    have hc' : x.top.code = h0B0.blk_code.drop k := hc
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
      hcode, -⟩ := h0_code
    have hT := h0_tail_named
    rw [hcode] at hT hc'
    simp only [List.drop, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hT
    obtain ⟨hn15, hn16, hn17, hn18⟩ := hT
    obtain ⟨-, ⟨-, -, hP1, hP4, hH6⟩, -⟩ := hI
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
          k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
    all_goals simp only [List.drop] at hc'
    all_goals rw [hc'] at hs
    all_goals first
      | (cases hs; done)
      | (cases hs; simp [namesResult] at *; done)
      | skip
    · -- k = 1: `store … %p1`
      cases hs
      obtain ⟨a, i, hl, hi, -⟩ := hP1 (by decide)
      exact ⟨a, i, hl, noConst_fresh hV hg hP hi⟩
    · -- k = 5: `store … %p4`
      cases hs
      obtain ⟨a, i, hl, hi, -⟩ := hP4 (by decide)
      exact ⟨a, i, hl, noConst_fresh hV hg hP hi⟩
    · -- k = 10: `store … %q7`
      cases hs
      obtain ⟨a, i, ⟨-, hi, -⟩, hq7, -⟩ := hH6 (by decide)
      obtain ⟨a', -, hl⟩ := hq7 (by decide)
      exact ⟨a', i, hl, noConst_fresh hV hg hP hi⟩

set_option maxRecDepth 100000 in
/-- `@g1` is the first global of the module, an 8-byte `constant`. -/
theorem globals_i64 : ∃ g g2 g3, i64V.m_globals = [g, g2, g3] ∧ g.g_ident = Name (string% "g1") ∧
    (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ).toNat = 8 :=
  ⟨_, _, _, rfl, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem lowBound_i64 : Equiv.Ops.MemInvInitF4.lowBound (Equiv.Corr.lower i64P) < 200 := by
  rw [lower_i64]; decide +kernel

set_option maxRecDepth 100000 in
/-- **`c_intrAccess`**: the `memcpy(%h6, @g1, 8)` writes the logged 8-byte `malloc` block, whose id
is fresh, and reads the 8-byte constant `@g1`, which `logG` logs through `globalLogE`. -/
theorem c_intrAccess_of : ∀ F x, Reach4Call i64P s64 "h0" argsV7 F x →
    ¬ BadIntrAccess (Equiv.Corr.lower i64P) F x :=
  not_badIntrAccess_h0_of fun F x m c h hs => by
    obtain ⟨va, st0, s0, hV, ⟨-, -, -, k, hk, hc, hI⟩, hg, hP⟩ := reach_ipos h
    have hc' : x.top.code = h0B0.blk_code.drop k := hc
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, i15, i16, i17, i18,
      hcode, -, -, -, -, -, hq⟩ := h0_code
    rw [hcode] at hc'
    have hq15 := (hq i15 (by simp)).1; have hq16 := (hq i16 (by simp)).1
    have hq17 := (hq i17 (by simp)).1; have hq18 := (hq i18 (by simp)).1
    obtain ⟨-, ⟨-, -, -, -, hH6⟩, ⟨hfr, -, -, hM6⟩⟩ := hI
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
          k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 := by omega
    all_goals simp only [List.drop] at hc'
    all_goals rw [hc'] at hs
    all_goals first
      | (cases hs; done)
      | (cases hs; simp [isCall] at *; done)
      | skip
    -- k = 8: `memcpy(%h6, @g1, 8)`
    cases hs
    obtain ⟨a, i, ⟨hl, hi, -, ha0, haK, -⟩, -⟩ := hH6 (by decide)
    simp only [KB] at haK; push_cast at haK
    have hlog := (hM6 (by decide) a i hl).1
    refine ⟨⟨a, i, hl, by omega, by omega, ⟨⟨a, 8, mallocAlign⟩, ?_, rfl, by show 8 ≤ (8 : N).toNat; decide⟩,
      fun _ => noConst_fresh hV hg hP hi⟩, ?_⟩
    · show (x.log i).or _ = _
      rw [hlog]; rfl
    -- `@g1`
    obtain ⟨g, g2, g3, hgs, hgi, hsz⟩ := globals_i64
    have hgm : g ∈ (Equiv.Corr.lower i64P).m_globals := by rw [lower_i64, hgs]; exact List.mem_cons_self
    obtain ⟨ga, gaid, hgl, hga0, hgaK, hgaid⟩ := genv_of hV g hgm
    have hlb := lowBound_i64
    have hgx : globals x.st = s0.2.2 := hg
    have hnone : x.log gaid = none := by
      cases hx : x.log gaid with
      | none => rfl
      | some e => have := hfr gaid e hx; omega
    have hSS : Equiv.Ops.MainEntryF4.SS g.g_typ = 8 := hsz
    refine ⟨ga, gaid, by rw [hgx, ← hgi, hgl], by omega, by omega, ⟨⟨ga, Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ, declAlign g.g_typ []⟩, ?_, rfl,
      by show 8 ≤ (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ).toNat; omega⟩, nofun⟩
    show (x.log gaid).or (globalLogE (Equiv.Corr.lower i64P) x gaid) = _
    rw [hnone, Option.none_or, globalLogE, lower_i64, hgs, List.findSome?_cons, hgx, hgl]
    simp [ptrOf, Equiv.Bridge.VPtr.aid?]

end Equiv.Whole.FnF4AggI64RunHypCtl
