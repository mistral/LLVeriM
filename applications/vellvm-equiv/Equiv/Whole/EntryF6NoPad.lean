import Equiv.Whole.EntryF6PtrLow

/-!
# `NoInitPad` and `GlobalsNoTail` for every F6 program

`MemF6InitF6Ext6.memF6_init_main0_ext6` / `MemF6InitF6Ext6Argc.memF6_init_argc_ext6` need two
type facts. They are derived from this file:

* `hnp : MemF3InitF4Live.NoInitPad m`: no global type has padding within its store size;
* `hnt : MemInvInitF4.GlobalsNoTail (lower p)`: Vellvm's `alloc_size_dtyp` of each global's type
  is its `Store_size_dtyp`.

The F6 forms under `NoPtrGlob6` use `EntryF6.noPadF4_of_F6` and
`globalsNoTail_of_F6`, through F5's `globalOk 5`. Here they are proved for every `InF6 p`, so
pointer-typed globals are included:

* `noInitPad_of_F6 : InF6 p → CorrP p m → NoInitPad m`. This is `layPF6`, which is
  `EntryF5.layPF5` with a `ptr` case: `layoutPF` gives 8 bytes aligned 8, and LLVM2Lean's `ptr` has
  store size, alloc size and ABI alignment 8, with no padding byte. It is read at `globalOk 6`'s
  `padFree` through `CorrP`'s `TyRel`.
* `globalsNoTail_of_F6' : InF6 p → GlobalsNoTail (lower p)`. This is `allocEqD_ft6`, which is
  `LowerF5.allocEqD_ft` at `memTyOk 6` through `EntryF6PtrLow.lay_ft6`, read at `globalOk 6`'s
  `padFree`.

There is no new definition. Rule 6 is in `EntryF6NoPadExamples`, at `entry_f4_ptrinit.ll` (`PB`,
`@p = global ptr @g`). That program is outside `NoPtrGlob6`, and both facts hold there.
-/

namespace Equiv.Whole.EntryF6NoPad

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp
open Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Bridge (TyRel TyRelList)
open Equiv.FragX (memTyOk memTyOkL layoutPF layoutFields padFree globalOk)
open Equiv.Ops.NoPadOfInF4 (LayPF)
open Equiv.Corr (CorrP lower)
open Equiv.Fragment (InF6)
open LLVM2Lean.IR

set_option autoImplicit false

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

mutual
/-- **A padding-free F6 memory type has no padding** in its `TyRel` image (`EntryF5.layPF5` with
a `ptr` case). -/
theorem layPF6 : (t : typ) → memTyOk 6 t = true → ∀ sz al, layoutPF t = some (sz, al) →
    ∀ T, TyRel (τ t) T → LayPF T sz al
  | t, h, sz, al, hl, T, hT => by
    rcases Equiv.Corr.FactsF6.memTyOk6_cases h with ⟨w, rfl, hw⟩ | ⟨n, w, rfl, -, hw⟩ |
      ⟨n, u, he, -, hu⟩ | ⟨ts, he, -, hts⟩ | ⟨u, rfl⟩ | rfl | rfl
    · rw [Equiv.Corr.typ_to_dtyp_I] at hT
      cases hT
      simp only [layoutPF, hw, ite_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have hs : (Ty.int w.toNat).storeSize = w.toNat / 8 := by
        simp only [Ty.storeSize_int]; rcases Equiv.Ops.NoPadOfInF4.bw_cases hw with h | h | h | h <;> omega
      have ha : (Ty.int w.toNat).abiAlign = w.toNat / 8 := by
        simp only [Ty.abiAlign_int, intAlign]; rcases Equiv.Ops.NoPadOfInF4.bw_cases hw with h | h | h | h <;> simp [h]
      have hp : 0 < w.toNat / 8 := by rcases Equiv.Ops.NoPadOfInF4.bw_cases hw with h | h | h | h <;> omega
      exact ⟨hs, Equiv.Ops.NoPadOfInF4.alloc_of _ hs ha (Nat.dvd_refl _), ha, hp, fun _ _ => rfl⟩
    · rw [Equiv.Corr.typ_to_dtyp_VecI] at hT
      cases hT with | vec _ _ U hU => ?_
      cases hU
      simp only [layoutPF, hw, Bool.true_and] at hl
      split at hl
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨hpos, hand⟩ := hc
        have hpow : (n.toNat * (w.toNat / 8)).isPowerOfTwo :=
          (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).1 hand
        have hs : (Ty.vec n.toNat (.int w.toNat)).storeSize = n.toNat * (w.toNat / 8) := by
          simp only [Ty.storeSize_vec, Ty.bits_int]
          rcases Equiv.Ops.NoPadOfInF4.bw_cases hw with h | h | h | h <;> rw [h] <;> omega
        have ha : (Ty.vec n.toNat (.int w.toNat)).abiAlign = n.toNat * (w.toNat / 8) := by
          show (Ty.layout (.vec n.toNat (.int w.toNat))).align = _
          simp only [Ty.layout]
          have : (n.toNat * w.toNat + 7) / 8 = n.toNat * (w.toNat / 8) := by
            rcases Equiv.Ops.NoPadOfInF4.bw_cases hw with h | h | h | h <;> rw [h] <;> omega
          rw [this, Nat.nextPowerOfTwo_eq_self hpow]
        exact ⟨hs, Equiv.Ops.NoPadOfInF4.alloc_of _ hs ha (Nat.dvd_refl _), ha, hpos, fun _ _ => rfl⟩
      · cases hl
    · subst he
      rw [Equiv.Corr.typ_to_dtyp_Array] at hT
      cases hT with | arr _ _ U hU => ?_
      simp only [layoutPF, Option.map_eq_some_iff] at hl
      obtain ⟨⟨su, au⟩, hlu, he⟩ := hl
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hs, hal, ha, hp, hpad⟩ := layPF6 u hu su au hlu U hU
      have hs' : (Ty.arr n.toNat U).storeSize = n.toNat * su := by
        rw [Ty.storeSize_arr, hal]
      have ha' : (Ty.arr n.toNat U).abiAlign = au := by rw [Ty.abiAlign_arr, ha]
      refine ⟨hs', by rw [Ty.allocSize_arr, hal], ha', hp, fun i hi => ?_⟩
      have hsu : 0 < su := by
        rcases Nat.eq_zero_or_pos su with h0 | h0
        · rw [h0, Nat.mul_zero] at hi; omega
        · exact h0
      have hm : i % su < su := Nat.mod_lt _ hsu
      simp only [Ty.isPad, hs, hal, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
      exact ⟨hm, hpad _ hm⟩
    · subst he
      rw [Equiv.Corr.typ_to_dtyp_Struct] at hT
      cases hT with | struct _ _ Ts hTs => ?_
      simp only [layoutPF] at hl
      split at hl
      · rename_i r1 r2 hr
        split at hl
        · rename_i hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          have hts' : memTyOkL 6 ts = true := by
            simp only [memTyOk, Bool.and_eq_true] at h; exact h.2
          obtain ⟨hlf, hmx, hpad⟩ := layPFL6 ts hts' 0 1 r1 r2 hr Ts hTs
          have hdv : r2 ∣ r1 := Nat.dvd_of_mod_eq_zero (by simpa using hd)
          have hs : (Ty.struct false Ts).storeSize = r1 := by
            rw [Ty.storeSize_struct, hlf]; exact alignTo_of_dvd hdv
          have ha : (Ty.struct false Ts).abiAlign = r2 := by
            show (Ty.layout (.struct false Ts)).align = _
            simp only [Ty.layout, hlf]
          exact ⟨hs, Equiv.Ops.NoPadOfInF4.alloc_of _ hs ha hdv, ha, by omega,
            fun i hi => by simp only [Ty.isPad]; exact hpad i (Nat.zero_le _) hi⟩
        · cases hl
      · cases hl
    · rw [Equiv.Corr.typ_to_dtyp_Pointer] at hT
      cases hT
      simp only [layoutPF, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨by decide, by decide, by decide, by decide, fun _ _ => rfl⟩
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP] at hT
      cases hT with | fp _ f hf => ?_
      simp only [Equiv.Bridge.fpTy?, Option.some.injEq] at hf; subst hf
      simp only [layoutPF, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨rfl, rfl, rfl, by decide, fun _ _ => rfl⟩
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP] at hT
      cases hT with | fp _ f hf => ?_
      simp only [Equiv.Bridge.fpTy?, Option.some.injEq] at hf; subst hf
      simp only [layoutPF, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨rfl, rfl, rfl, by decide, fun _ _ => rfl⟩
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)

/-- `layPF6` over struct fields laid out from offset `off` with running alignment `mx`
(`EntryF5.layPFL5` at `memTyOkL 6`). -/
theorem layPFL6 : (ts : List typ) → memTyOkL 6 ts = true → ∀ off mx sz al,
    layoutFields ts off mx = some (sz, al) → ∀ Ts, TyRelList (ts.map τ) Ts →
    Ty.layoutFields false Ts off mx = (sz, al) ∧ mx ≤ al ∧
      ∀ i, off ≤ i → i < sz → Ty.isPadFields false Ts off i = false
  | [], _, off, mx, sz, al, hl, Ts, hTs => by
    cases hTs
    simp only [layoutFields, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    refine ⟨rfl, Nat.le_refl _, fun i h1 h2 => ?_⟩
    omega
  | t :: ts, h, off, mx, sz, al, hl, Ts, hTs => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    cases hTs with | cons hT hTs => ?_
    rename_i T Ts'
    rw [layoutFields] at hl
    split at hl
    · rename_i st at_ hlt
      split at hl
      · cases hl
      · rename_i hc
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
        obtain ⟨ha0, hmod⟩ := hc
        obtain ⟨hs, hal, ha, hp, hpad⟩ := layPF6 t h.1 st at_ hlt T hT
        obtain ⟨hlf, hmx, hpadL⟩ := layPFL6 ts h.2 _ _ sz al hl Ts' hTs
        have hfa : T.fieldAlign false = at_ := by simp [Ty.fieldAlign, ha]
        have hao : alignTo off at_ = off := alignTo_of_dvd (Nat.dvd_of_mod_eq_zero hmod)
        refine ⟨?_, Nat.le_trans (Nat.le_max_left _ _) hmx, fun i h1 h2 => ?_⟩
        · simp only [Ty.layoutFields, Bool.false_eq_true, ite_false]
          rw [show T.layout.align = at_ from ha, show T.layout.allocSize = st from hal, hao]; exact hlf
        · simp only [Ty.isPadFields, hfa, hao, hs, hal]
          by_cases hi1 : i < off
          · omega
          · simp only [hi1, ↓reduceIte]
            by_cases hi2 : i < off + st
            · simp only [hi2, ↓reduceIte]; exact hpad _ (by omega)
            · simp only [hi2, ↓reduceIte]; exact hpadL i (by omega) h2
    · cases hl
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

/-- **`padFree` gives `allocEqD` after lowering, at F6** (`LowerF5.allocEqD_ft` through
`EntryF6PtrLow.lay_ft6`): `layoutPF`'s alignment divides its size, and they are Vellvm's preferred
alignment and store size, so `pad_to` adds nothing. -/
theorem allocEqD_ft6 (t : typ) (h : memTyOk 6 t = true) (hp : padFree t = true) :
    Equiv.Corr.allocEqD (τ t) = true := by
  unfold padFree at hp
  obtain ⟨⟨sz, al⟩, hl⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨⟨hs, ha⟩, -, hd⟩ := Equiv.Whole.EntryF6PtrLow.lay_ft6 env t h sz al hl
  simp only [Equiv.Corr.allocEqD, beq_iff_eq]
  apply Equiv.Bridge.Num.N_toNat_inj
  have hd' : (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
      (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment (τ t))).toNat ∣
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (τ t)).toNat := by
    rw [ha, hs]; exact hd
  exact Equiv.Corr.GcostF4.pad_to_dvd hd'

end Env

/-- **`NoInitPad` for every F6 program** (`EntryF6.noPadF4_of_F6` without `NoPtrGlob6`):
`globalOk 6`'s `padFree`, then `layPF6` at `CorrP`'s `TyRel`. -/
theorem noInitPad_of_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p) (hc : CorrP p m) :
    Equiv.Ops.MemF3InitF4Live.NoInitPad m := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  intro gl hgl i hi
  obtain ⟨g, hg, hrel⟩ := Equiv.Ops.NoPadOfInF4.forall2_mem_right hw.globals hgl
  obtain ⟨-, hT, -⟩ := hrel
  rw [Equiv.Whole.BaFX.lower_globals'] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have hok := Equiv.Whole.EntryF6PtrLow.globalOk6_of_F6 hp g0 hg0
  simp only [globalOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨-, hmt⟩, hpf⟩, -⟩, -⟩ := hok
  obtain ⟨⟨sz, al⟩, hl⟩ := Option.isSome_iff_exists.1 hpf
  obtain ⟨hs, -, -, -, hpad⟩ := layPF6 _ g0.g_typ hmt sz al hl gl.ty hT
  exact hpad i (hs ▸ hi)

/-- **`GlobalsNoTail` for every F6 program** (`EntryF6.globalsNoTail_of_F6` without
`NoPtrGlob6`): `globalOk 6`'s `memTyOk 6` and `padFree`, then `allocEqD_ft6`. -/
theorem globalsNoTail_of_F6' {p : Equiv.Fragment.Prog} (hp : InF6 p) :
    Equiv.Ops.MemInvInitF4.GlobalsNoTail (lower p) := by
  intro g hg
  rw [Equiv.Whole.BaFX.lower_globals'] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have hok := Equiv.Whole.EntryF6PtrLow.globalOk6_of_F6 hp g0 hg0
  simp only [globalOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨-, hmt⟩, hpf⟩, -⟩, -⟩ := hok
  have h := allocEqD_ft6 ((resolve_module_refs p).flatMap Vellvm.Syntax.CFG.type_defs_of) g0.g_typ hmt hpf
  rcases g0 with ⟨gid, gt, gc, ge, gext, galias, gann⟩
  simpa [Equiv.Corr.allocEqD, tfmap] using h

end Equiv.Whole.EntryF6NoPad
