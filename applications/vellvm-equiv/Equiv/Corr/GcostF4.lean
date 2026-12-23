import Equiv.Ops.LayoutMemTy
import Equiv.Corr.FragmentF2

/-!
# `gcostX` is Vellvm's cost of a global on F4's global types

`FragX.gcostX t` (alignment plus byte size from `layoutPF`) is what one global adds to FragX's
`lowBoundX`; `lowBoundD` (FragmentF4) adds Vellvm's preferred alignment plus
`Store_size_dtyp` of the lowered type. On a type of F4's globals (`memTyOk 4 t` and `padFree t`)
the two are **equal** (`gcostX_eq`): `lay_ft` shows that `layoutPF`'s size and alignment are
Vellvm's store size and preferred alignment of `typ_to_dtyp env t`. The induction also carries
`0 < al` and `al ∣ sz`, so Vellvm's `pad_to_align` of a field, of an array element and of the
struct's tail adds nothing, and `layoutFields`' gap-free offsets are Vellvm's `vEnd`.
`lower_f4fr` uses `gcostX_eq` to carry `globalsSmallX` to `globalsSmallD` (`lowBoundD_lower`).

**Status: proved** (no `sorry`).
-/

namespace Equiv.Corr.GcostF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp
open Vellvm.Semantics.Interfaces.Sizeof (pad_to pad_to_align preferred_alignment)
open Vellvm.Semantics.Implementations.Sizeof (Store_size_dtyp Dtyp_alignment)
open Equiv.FragX

theorem pad_to_dvd {a x : N} (h : a.toNat ∣ x.toNat) : (pad_to a x).toNat = x.toNat := by
  rw [Vellvm.Semantics.Interfaces.Sizeof.pad_to_toNat, Nat.mod_eq_zero_of_dvd h]; simp

theorem int_ft (sz : positive) (h : byteWidth sz = true) :
    (Store_size_dtyp (.DTYPE_Base (.DTYPE_I sz))).toNat = sz.toNat / 8 ∧
    (preferred_alignment (Dtyp_alignment (.DTYPE_Base (.DTYPE_I sz)))).toNat = sz.toNat / 8 := by
  have hs : sz = positive.ofNat sz.toNat := (Equiv.Bridge.Num.pos_ofNat_toNat sz).symm
  have h' := Equiv.Ops.LayoutMemTy.bw_cases h
  clear h
  revert hs
  generalize sz.toNat = k at *
  intro hs; subst hs
  rcases h' with rfl | rfl | rfl | rfl <;>
  · refine ⟨?_, ?_⟩
    · rw [Store_size_dtyp.eq_def]; decide
    · rw [Dtyp_alignment.eq_def]; decide

theorem vec_ft (n : N) (sz : positive) (h : byteWidth sz = true)
    (hb : (byteWidth sz && decide (n.toNat * (sz.toNat / 8) > 0) &&
      (n.toNat * (sz.toNat / 8) &&& (n.toNat * (sz.toNat / 8) - 1) == 0)) = true) :
    (Store_size_dtyp (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)))).toNat = n.toNat * (sz.toNat / 8) ∧
    (preferred_alignment (Dtyp_alignment (.DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz))))).toNat =
      n.toNat * (sz.toNat / 8) := by
  have hc := Equiv.Ops.LayoutMemTy.bw_cases h
  have hss : ((n * Npos sz + 7) / 8).toNat = n.toNat * (sz.toNat / 8) := by
    simp only [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_div', Vellvm.Semantics.Interfaces.Sizeof.N_toNat_add',
      Vellvm.Semantics.Interfaces.Sizeof.N_toNat_mul']
    show (n.toNat * sz.toNat + 7) / 8 = _
    rcases hc with h8 | h8 | h8 | h8 <;> rw [h8] <;> omega
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨⟨-, hpos⟩, hand⟩ := hb
  have hp2 := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).1 hand
  refine ⟨?_, ?_⟩
  · rw [Store_size_dtyp.eq_def]; exact hss
  · rw [Dtyp_alignment.eq_def]
    show (N.pow (Npos (xO xH)) (N.log2_up ((n * Npos sz + 7) / 8))).toNat = _
    rw [Equiv.Ops.LayoutMemTy.pow2_log2_up, hss, Nat.nextPowerOfTwo_eq_self hp2]

/-- Vellvm's store size and preferred alignment of `d` are `sz` and `al`. -/
def LayPF (d : dtyp) (sz al : Nat) : Prop :=
  (Store_size_dtyp d).toNat = sz ∧ (preferred_alignment (Dtyp_alignment d)).toNat = al

theorem memTyOk4_cases {t : typ} (h : memTyOk 4 t = true) :
    (∃ sz, t = TYPE_I sz ∧ byteWidth sz = true) ∨
    (∃ n sz, t = TYPE_Vector n (TYPE_I sz) ∧ byteWidth sz = true) ∨
    (∃ n u, t = TYPE_Array n u ∧ memTyOk 4 u = true) ∨
    (∃ ts, t = TYPE_Struct ts ∧ memTyOkL 4 ts = true) := by
  unfold memTyOk at h
  split at h <;> simp_all <;> first | exact ⟨_, _, ⟨rfl, rfl⟩, h⟩ | exact ⟨_, _, ⟨rfl, rfl⟩, h.2⟩

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

mutual
/-- **`layoutPF` is Vellvm's layout** on F4's memory types: size and alignment are Vellvm's store
size and preferred alignment of the lowered type, the alignment is positive and divides the size. -/
theorem lay_ft : (t : typ) → memTyOk 4 t = true → ∀ sz al, layoutPF t = some (sz, al) →
    LayPF (τ t) sz al ∧ 0 < al ∧ al ∣ sz
  | t, h, sz, al, hl => by
    rcases memTyOk4_cases h with ⟨w, rfl, hw⟩ | ⟨n, w, rfl, hw⟩ | ⟨n, u, he, hu⟩ | ⟨ts, he, hts⟩
    · rw [Equiv.Corr.typ_to_dtyp_I]
      simp only [layoutPF, hw, ite_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have hc := Equiv.Ops.LayoutMemTy.bw_cases hw
      exact ⟨int_ft w hw, by omega, Nat.dvd_refl _⟩
    · rw [Equiv.Corr.typ_to_dtyp_VecI]
      simp only [layoutPF] at hl
      split at hl
      · rename_i hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        have hpos : 0 < n.toNat * (w.toNat / 8) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb.1.2
        exact ⟨vec_ft n w hw hb, hpos, Nat.dvd_refl _⟩
      · cases hl
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Array]
      simp only [layoutPF, Option.map_eq_some_iff] at hl
      obtain ⟨⟨sz', al'⟩, hl', he⟩ := hl
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨⟨hs, ha⟩, hpos, hdvd⟩ := lay_ft u hu sz' al' hl'
      refine ⟨⟨?_, ?_⟩, hpos, Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _)⟩
      · rw [Store_size_dtyp.eq_def]
        show (n * pad_to (preferred_alignment (Dtyp_alignment (τ u))) (Store_size_dtyp (τ u))).toNat = _
        rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_mul', pad_to_dvd (by rw [ha, hs]; exact hdvd), hs]
      · rw [Dtyp_alignment.eq_def]; exact ha
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Struct]
      simp only [layoutPF] at hl
      split at hl
      · rename_i s a hf
        split at hl
        · rename_i hmod
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          obtain ⟨hs, ha, h1⟩ := lay_fields ts hts 0 1 0 1 rfl rfl s a hf
          have hpos : 0 < a := by omega
          have hdvd : a ∣ s := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
          have hpa := Vellvm.Semantics.Implementations.Sizeof.preferred_Dtyp_alignment_Struct
            (ts.map τ)
          have ha' : (Vellvm.Semantics.Implementations.Sizeof.max_preferred_dtyp_alignment
              (ts.map τ)).toNat = a := ha
          refine ⟨⟨?_, by rw [hpa]; exact ha'⟩, hpos, hdvd⟩
          have := Equiv.Ops.store_size_struct false (ts.map τ)
          simp only [Bool.false_eq_true, ite_false] at this
          show (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (.DTYPE_Struct false (ts.map τ))).toNat = _
          rw [this, pad_to_dvd]
          · exact hs
          · show (Vellvm.Semantics.Implementations.Sizeof.max_preferred_dtyp_alignment
              (ts.map τ)).toNat ∣ _
            rw [ha', hs]; exact hdvd
        · cases hl
      · cases hl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)

/-- The struct fold: from offset `o` (`off`) and running maximum `m` (`mx`), `layoutFields`' end
offset and alignment are Vellvm's `vEnd` and maximum of preferred alignments. -/
theorem lay_fields : (ts : List typ) → memTyOkL 4 ts = true → ∀ (off mx : Nat) (o m : N),
    o.toNat = off → m.toNat = mx → ∀ s a, layoutFields ts off mx = some (s, a) →
    (Equiv.Ops.vEnd false (ts.map τ) o).toNat = s ∧
    (List.foldl (fun acc d => N.max acc (preferred_alignment (Dtyp_alignment d))) m
      (ts.map τ)).toNat = a ∧ mx ≤ a
  | [], _, off, mx, o, m, ho, hm, s, a, hl => by
    simp only [layoutFields, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨ho, hm, Nat.le_refl _⟩
  | t :: ts, h, off, mx, o, m, ho, hm, s, a, hl => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    rw [layoutFields] at hl
    split at hl
    · rename_i sz al hlt
      split at hl
      · cases hl
      · rename_i hc
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
        obtain ⟨⟨hs, ha⟩, hpos, hdvd⟩ := lay_ft t h.1 sz al hlt
        have hoal : (pad_to (preferred_alignment (Dtyp_alignment (τ t))) o).toNat = off := by
          rw [pad_to_dvd (by rw [ha, ho]; exact Nat.dvd_of_mod_eq_zero hc.2), ho]
        have hsz : (pad_to (preferred_alignment (Dtyp_alignment (τ t))) (Store_size_dtyp (τ t))).toNat
            = sz := by
          rw [pad_to_dvd (by rw [ha, hs]; exact hdvd), hs]
        obtain ⟨h1, h2, h3⟩ := lay_fields ts h.2 (off + sz) (max mx al)
          (pad_to (preferred_alignment (Dtyp_alignment (τ t))) o +
            pad_to (preferred_alignment (Dtyp_alignment (τ t))) (Store_size_dtyp (τ t)))
          (N.max m (preferred_alignment (Dtyp_alignment (τ t))))
          (by rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_add', hoal, hsz])
          (by rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_max, hm, ha]) s a hl
        refine ⟨h1, h2, by omega⟩
    · cases hl
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

/-- **`gcostX` is the summand of `lowBoundD`** on a global type of F4 (`memTyOk 4`, `padFree`). -/
theorem gcostX_eq (t : typ) (h : memTyOk 4 t = true) (hp : padFree t = true) :
    gcostX t = (preferred_alignment (Dtyp_alignment (τ t))).toNat + (Store_size_dtyp (τ t)).toNat := by
  unfold padFree at hp
  obtain ⟨⟨sz, al⟩, hl⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨⟨hs, ha⟩, -⟩ := lay_ft env t h sz al hl
  unfold gcostX; rw [hl, hs, ha]

end Env

end Equiv.Corr.GcostF4
