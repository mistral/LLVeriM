import Equiv.Ops.MemInvInitF4Mod
import Equiv.Ops.GlobalsLive4Entry

/-!
# `NoPadF4` from the fragment and the correspondence

`GlobalsLive4Entry.memInv_init_F4_main0_pushed4`/`argc_pushed4` take `NoPadF4 m`: no global of
`m` has a padding byte (`Ty.isPad`) inside its store size. `noPadF4_of_inF4` derives it for a
program `p` of F4 whose lowering `Corr`-relates to `m` (`CorrP p m`), from `InF4 p` alone. It costs
**0 programs beyond `InF4`**: D-0027 already keeps padded globals out of F4 (`FragmentX.globalOk`'s
`padFree`).

* Each global `gl` of `m` is `GlobalRel`-related to a global `g` of `lower p` (`Corr`'s `globals`,
  `forall2_mem_right`), the lowering of a source global `g0` with `globalOk 4`: `memTyOk 4` and
  `padFree` (`layoutPF g0.g_typ = some (sz, al)`), and `TyRel (typ_to_dtyp env g0.g_typ) gl.ty`.
* `layPF`: for such a type, `TyRel`'s LLVM2Lean type has store size and allocation size `sz`, ABI
  alignment `al > 0`, and no padding byte below `sz`. By induction on the type, with `layPFL` for
  struct fields: `layoutFields`' check `off % al = 0` makes every `alignTo` of `Ty.layoutFields` and
  `Ty.isPadFields` the identity, and a field's store size equals its allocation size, so no byte
  between fields or past the last one is padding; the struct's final `sz % al = 0` removes the tail.
  An array's element has no tail (store size = allocation size), and a vector `<n x iN>` has a
  power-of-two byte size (`layoutPF`'s `b &&& (b - 1) = 0`), so `nextPowerOfTwo` keeps it.

The instance is in `NoPadOfInF4Examples` (`noPad_PA`). The lemma adds no premise or clause; its
non-vacuity witness is `GlobalsLive4EntryExamples.not_noPad_P` on `pad_global.ll` (with
`NoPadOfInF4Examples.not_padFree_s`: that program is outside F4, D-0027).

`noPadF4_of_f4fr` covers both F4 (`noPadF4_of_inF4`) and F4fr (`noPadF4_of_inF4fr`).

**Status: proved** (no `sorry`; axioms propext, Classical.choice, Quot.sound).
-/

namespace Equiv.Ops.NoPadOfInF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Bridge (TyRel TyRelList)
open Equiv.Fragment Equiv.FragX
open Equiv.Ops.MemInvInitF4.ModF4Of (memTyOk4_cases forall2_mem_left)
open Equiv.Ops.GlobalsLive4Entry (NoPadF4)
open LLVM2Lean.IR

theorem forall2_mem_right {α β} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Equiv.Corr.Forall2 R as bs) {b : β} (hb : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hr⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem bw_cases {sz : positive} (h : byteWidth sz = true) :
    sz.toNat = 8 ∨ sz.toNat = 16 ∨ sz.toNat = 32 ∨ sz.toNat = 64 := by
  simpa [byteWidth] using h

theorem alloc_of (T : Ty) {sz al : Nat} (hs : T.storeSize = sz) (ha : T.abiAlign = al)
    (hd : al ∣ sz) : T.allocSize = sz := by
  show alignTo T.storeSize T.abiAlign = sz
  rw [hs, ha]; exact alignTo_of_dvd hd

/-- The layout facts `layoutPF` gives on LLVM2Lean's side. -/
def LayPF (T : Ty) (sz al : Nat) : Prop :=
  T.storeSize = sz ∧ T.allocSize = sz ∧ T.abiAlign = al ∧ 0 < al ∧ ∀ i < sz, T.isPad i = false

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

mutual
/-- **A padding-free memory type has no padding** in its `TyRel` image (D-0027). -/
theorem layPF : (t : typ) → memTyOk 4 t = true → ∀ sz al, layoutPF t = some (sz, al) →
    ∀ T, TyRel (τ t) T → LayPF T sz al
  | t, h, sz, al, hl, T, hT => by
    rcases memTyOk4_cases h with ⟨w, rfl, hw⟩ | ⟨n, w, rfl, hw⟩ | ⟨n, u, he, hu⟩ | ⟨ts, he, hts⟩
    · rw [Equiv.Corr.typ_to_dtyp_I] at hT
      cases hT
      simp only [layoutPF, hw, ite_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have hs : (Ty.int w.toNat).storeSize = w.toNat / 8 := by
        simp only [Ty.storeSize_int]; rcases bw_cases hw with h | h | h | h <;> omega
      have ha : (Ty.int w.toNat).abiAlign = w.toNat / 8 := by
        simp only [Ty.abiAlign_int, intAlign]; rcases bw_cases hw with h | h | h | h <;> simp [h]
      have hp : 0 < w.toNat / 8 := by rcases bw_cases hw with h | h | h | h <;> omega
      exact ⟨hs, alloc_of _ hs ha (Nat.dvd_refl _), ha, hp, fun _ _ => rfl⟩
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
          rcases bw_cases hw with h | h | h | h <;> rw [h] <;> omega
        have ha : (Ty.vec n.toNat (.int w.toNat)).abiAlign = n.toNat * (w.toNat / 8) := by
          show (Ty.layout (.vec n.toNat (.int w.toNat))).align = _
          simp only [Ty.layout]
          have : (n.toNat * w.toNat + 7) / 8 = n.toNat * (w.toNat / 8) := by
            rcases bw_cases hw with h | h | h | h <;> rw [h] <;> omega
          rw [this, Nat.nextPowerOfTwo_eq_self hpow]
        exact ⟨hs, alloc_of _ hs ha (Nat.dvd_refl _), ha, hpos, fun _ _ => rfl⟩
      · cases hl
    · subst he
      rw [Equiv.Corr.typ_to_dtyp_Array] at hT
      cases hT with | arr _ _ U hU => ?_
      simp only [layoutPF, Option.map_eq_some_iff] at hl
      obtain ⟨⟨su, au⟩, hlu, he⟩ := hl
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hs, hal, ha, hp, hpad⟩ := layPF u hu su au hlu U hU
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
          have hts' : memTyOkL 4 ts = true := by
            simp only [memTyOk, Bool.and_eq_true] at h; exact h.2
          obtain ⟨hlf, hmx, hpad⟩ := layPFL ts hts' 0 1 r1 r2 hr Ts hTs
          have hdv : r2 ∣ r1 := Nat.dvd_of_mod_eq_zero (by simpa using hd)
          have hs : (Ty.struct false Ts).storeSize = r1 := by
            rw [Ty.storeSize_struct, hlf]; exact alignTo_of_dvd hdv
          have ha : (Ty.struct false Ts).abiAlign = r2 := by
            show (Ty.layout (.struct false Ts)).align = _
            simp only [Ty.layout, hlf]
          exact ⟨hs, alloc_of _ hs ha hdv, ha, by omega,
            fun i hi => by simp only [Ty.isPad]; exact hpad i (Nat.zero_le _) hi⟩
        · cases hl
      · cases hl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)

/-- `layPF` over struct fields laid out from offset `off` with running alignment `mx`. -/
theorem layPFL : (ts : List typ) → memTyOkL 4 ts = true → ∀ off mx sz al,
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
        obtain ⟨hs, hal, ha, hp, hpad⟩ := layPF t h.1 st at_ hlt T hT
        obtain ⟨hlf, hmx, hpadL⟩ := layPFL ts h.2 _ _ sz al hl Ts' hTs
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

end Env

open Equiv.Ops.MemInvInitF4.ModF4Of in
/-- **`NoPadF4` from the fragment and the correspondence**, for F4 with or without `freeze`
(`f4fr? fr p`; the proof reads only `tleX 4`'s `globalOk`, which `fxfr? 4 fr` checks for both `fr`):
for such a program `p` whose lowering `Corr`-relates to `m`, no global of `m` has padding inside its
store size. -/
theorem noPadF4_of_f4fr {fr : Bool} {p : Prog} {m : Module} (hp : Equiv.FragX.f4fr? fr p = true)
    (hc : Equiv.Corr.CorrP p m) : NoPadF4 m := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  have hp' := hp
  unfold Equiv.FragX.f4fr? Equiv.FragX.fxfr? at hp'
  simp only [Bool.and_eq_true, List.all_eq_true] at hp'
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  intro gl hgl i hi
  obtain ⟨g, hg, hrel⟩ := forall2_mem_right hw.globals hgl
  obtain ⟨-, hT, -⟩ := hrel
  rw [Whole.BaFX.lower_globals'] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have hok := htle _ (Whole.BaFX.mem_globals hg0)
  simp only [Equiv.FragX.tleX, Equiv.Fragment.tleOk, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, Nat.le_refl, true_and] at hok
  simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨-, hmt⟩, hpf⟩, -⟩, -⟩ := hok
  obtain ⟨⟨sz, al⟩, hl⟩ := Option.isSome_iff_exists.1 hpf
  obtain ⟨hs, -, -, -, hpad⟩ := layPF _ g0.g_typ hmt sz al hl gl.ty hT
  exact hpad i (hs ▸ hi)

/-- **`NoPadF4` for F4** (`InF4 p`, `equiv_F4`'s premise): `noPadF4_of_f4fr` at `fr = false`. -/
theorem noPadF4_of_inF4 {p : Prog} {m : Module} (hp : InF4 p) (hc : Equiv.Corr.CorrP p m) :
    NoPadF4 m := noPadF4_of_f4fr hp hc

/-- **`NoPadF4` for F4fr** (`InF4fr p`, `equiv_F4fr`'s premise): `noPadF4_of_f4fr` at
`fr = true`. -/
theorem noPadF4_of_inF4fr {p : Prog} {m : Module} (hp : InF4fr p) (hc : Equiv.Corr.CorrP p m) :
    NoPadF4 m := noPadF4_of_f4fr hp hc

end Equiv.Ops.NoPadOfInF4
