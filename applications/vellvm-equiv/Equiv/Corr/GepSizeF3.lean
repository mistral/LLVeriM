import Equiv.Corr.AlignF3

/-!
# `getelementptr` steps stay in the signed 64-bit range

F3's `getelementptr` clause (`opOkD3`, `FragmentX.opF3`) bounds the source type's store size by
`2^63` (`gepSizeD`/`gepSizeOk`, a scope bound: such types are beyond LLVM's `DataLayout`). Then
every step of Vellvm's `gep_steps` has an index in `[-2^63, 2^63)`: an array or vector step carries
`gep_index`'s `i64` value, and a struct step carries the field offset, which is at most the
struct's store size (`field_end_le`, `store_struct_ge`), itself at most the parent's
(`store_arr`, `store_le_alloc`). Without the bound, a `gep nuw` off a pointer with empty
provenance through field 1 of `{[2^64 x i8], i8}` wraps in Vellvm and poisons in LLVM2Lean.
`gepStepBound_of_opOkD3` is the form `gep_sim3'` consumes.
-/
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.DynamicValues (dvalue)
open Vellvm.Semantics.Implementations.Sizeof (Store_size_dtyp Dtyp_alignment)
open Vellvm.Semantics.Interfaces.Sizeof (alloc_size_dtyp store_size_dtyp pad_to)
open Vellvm.Semantics.Operations.Gep (gep_steps gep_steps_h gep_index)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Ops

namespace Equiv.Corr.GepSizeF3

theorem store_le_alloc (e : dtyp) : (Store_size_dtyp e).toNat ≤ (alloc_size_dtyp e).toNat := by
  show _ ≤ (pad_to _ _).toNat
  rw [pad_to_toNat]; exact LLVM2Lean.IR.le_alignTo _ _

theorem store_arr (n : N) (e : dtyp) :
    (Store_size_dtyp (.DTYPE_Array false n e)).toNat = n.toNat * (alloc_size_dtyp e).toNat := by
  rw [Store_size_dtyp.eq_def]
  exact Vellvm.Semantics.Interfaces.Sizeof.N_toNat_mul' _ _

theorem vStep_ge (p : Bool) (acc : N) (d : dtyp) : acc.toNat ≤ (vStep p acc d).toNat := by
  unfold vStep vAlign
  rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_add']
  split
  · omega
  · show acc.toNat ≤ (pad_to _ _).toNat + _
    rw [pad_to_toNat]; have := LLVM2Lean.IR.le_alignTo acc.toNat
      (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
        (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment d)).toNat
    omega

theorem foldl_vStep_ge (p : Bool) : ∀ (ds : List dtyp) (o : N),
    o.toNat ≤ (ds.foldl (vStep p) o).toNat
  | [], _ => Nat.le_refl _
  | d :: ds, o => Nat.le_trans (vStep_ge p o d) (foldl_vStep_ge p ds _)

/-- A field's offset plus its alloc size is at most the end of the fields. -/
theorem field_end_le (p : Bool) (ds : List dtyp) (n : Nat) (e : dtyp) (he : ds[n]? = some e) :
    (vAlign p e ((ds.take n).foldl (vStep p) 0)).toNat + (alloc_size_dtyp e).toNat ≤
      (vEnd p ds 0).toNat := by
  have hn : n < ds.length := (List.getElem?_eq_some_iff.mp he).1
  have hd : ds = ds.take n ++ e :: ds.drop (n + 1) := by
    conv => lhs; rw [← List.take_append_drop n ds]
    congr 1
    rw [List.drop_eq_getElem_cons hn]
    rw [(List.getElem?_eq_some_iff.mp he).2]
  rw [vEnd_foldl]
  conv => rhs; rw [hd]
  rw [List.foldl_append, List.foldl_cons]
  have := foldl_vStep_ge p (ds.drop (n + 1)) (vStep p ((ds.take n).foldl (vStep p) 0) e)
  unfold vStep at this
  rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_add'] at this
  exact this

theorem store_struct_ge (ds : List dtyp) :
    (vEnd false ds 0).toNat ≤ (Store_size_dtyp (.DTYPE_Struct false ds)).toNat := by
  have := store_size_struct false ds
  simp only [Bool.false_eq_true, ite_false] at this
  show _ ≤ (store_size_dtyp (.DTYPE_Struct false ds)).toNat
  rw [this, pad_to_toNat]; exact LLVM2Lean.IR.le_alignTo _ _


theorem memTyDL_get : ∀ (ds : List dtyp) (n : Nat) (e : dtyp), memTyDL ds = true → ds[n]? = some e →
    memTyD e = true
  | [], _, _, _, he => by simp at he
  | d :: ds, 0, e, h, he => by simp only [memTyDL, Bool.and_eq_true] at h; simp at he; exact he ▸ h.1
  | d :: ds, n + 1, e, h, he => by
    simp only [memTyDL, Bool.and_eq_true] at h; exact memTyDL_get ds n e h.2 (by simpa using he)

/-- Every step's index is a signed 64-bit value. -/
def StepsBound (steps : List (Z × Z)) : Prop := ∀ s ∈ steps, -2 ^ 63 ≤ s.1.toInt ∧ s.1.toInt < 2 ^ 63

theorem bound_cons {k : Z} {sz : Z} {steps : List (Z × Z)} (hk : -2 ^ 63 ≤ k.toInt ∧ k.toInt < 2 ^ 63)
    (h : StepsBound steps) : StepsBound ((k, sz) :: steps) := by
  intro s hs; rcases List.mem_cons.mp hs with rfl | hs
  · exact hk
  · exact h s hs

theorem steps_h_bound : ∀ (dt : dtyp) (vs : List dvalue), GepPathOk dt vs →
    memTyD dt = true → (Store_size_dtyp dt).toNat < 2 ^ 63 →
    ∀ steps, gep_steps_h dt vs = .raise_ret (some steps) → StepsBound steps := by
  intro dt vs hp
  induction hp with
  | nil dt =>
    intro _ _ steps h; rw [steps_h_nil] at h; cases h; intro s hs; cases hs
  | poison dt vs hix _ =>
    intro _ _ steps h; rw [steps_h_poison dt vs hix] at h; cases h
  | arr vec n e sz i vs hix hpe ih =>
    intro hd hs steps h
    obtain ⟨k, hk, hkv⟩ := gep_index_int sz i
    rw [steps_h_arr vec n e sz i vs hix k hk, eoup_map] at h
    split at h <;> try cases h
    rename_i steps' h'
    have hk' : -2 ^ 63 ≤ k.toInt ∧ k.toInt < 2 ^ 63 := hkv ▸ idx64_range _
    refine bound_cons hk' ?_
    cases vec
    · simp only [memTyD, Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
      apply ih hd.2 _ steps' h'
      rw [store_arr] at hs
      have := store_le_alloc e
      have : (alloc_size_dtyp e).toNat ≤ n.toNat * (alloc_size_dtyp e).toNat :=
        Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hd.1)
      omega
    · -- a vector's element is an integer: no further step
      have hb : ∃ b, e = .DTYPE_Base b := by
        unfold memTyD at hd; split at hd <;> simp_all
      obtain ⟨b, rfl⟩ := hb
      cases hpe with
      | nil => rw [steps_h_nil] at h'; cases h'; intro s hs; cases hs
      | poison _ _ _ hsh => rcases hsh with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | struct p dts i e vs hdt _ _ ih =>
    intro hd hs steps h
    obtain ⟨off, hoff⟩ := Equiv.Ops.gep_struct_field_some p dts _ e hdt
    rw [steps_h_struct32 p dts i vs off e hoff, eoup_map] at h
    split at h <;> try cases h
    rename_i steps' h'
    cases p
    · simp only [memTyD, Bool.and_eq_true] at hd
      have hoff' := gep_struct_field_eq false dts _ e hdt
      rw [hoff] at hoff'; cases hoff'
      have h1 := field_end_le false dts _ e hdt
      have h2 := store_struct_ge dts
      have h3 := store_le_alloc e
      refine bound_cons ⟨?_, ?_⟩ (ih (memTyDL_get dts _ e hd.2 hdt) (by omega) steps' h')
      · rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega
      · rw [Equiv.Bridge.Num.Z_of_N_toInt]; omega
    · simp [memTyD] at hd

/-- **G6's step bound**: on a source type of F3 (`memTyD`) whose store size is
below `2^63` (`gepSizeD`), every step of a `getelementptr` both sides walk (`GepOk`) has an index
in the signed 64-bit range. Array and vector steps carry the `i64`-truncated index (`gep_index`);
a struct step carries the field offset, which is at most the struct's store size. -/
theorem gep_steps_bound {dt : dtyp} {vs : List dvalue} {steps : List (Z × Z)}
    (hd : memTyD dt = true) (hs : gepSizeD dt = true) (hok : GepOk dt vs)
    (h : gep_steps dt vs = .raise_ret (some steps)) : StepsBound steps := by
  obtain ⟨v, vs', rfl, hv, hp⟩ := hok
  have hs' : (Store_size_dtyp dt).toNat < 2 ^ 63 := of_decide_eq_true hs
  rcases hv with ⟨sz, i, rfl⟩ | rfl
  · obtain ⟨k, hk, hkv⟩ := gep_index_int sz i
    rw [steps_int dt sz i vs' k hk, eoup_map] at h
    split at h <;> try cases h
    rename_i steps' h'
    exact bound_cons (hkv ▸ idx64_range _) (steps_h_bound dt vs' hp hd hs' steps' h')
  · rw [steps_poison] at h; cases h


open Vellvm.Syntax.LLVMAst in
/-- The form for `gep_sim3'`: under F3's `getelementptr` clause (`opOkD3`), every step of
a `getelementptr` both sides walk has an index below `2^64` (in fact in `[-2^63, 2^63)`). -/
theorem gepStepBound_of_opOkD3 {fr : Bool} {fl : gep_flags} {dt pt : dtyp} {p : exp dtyp}
    {idxs : List (dtyp × exp dtyp)}
    (hF : opOkD3 fr (.OP_GetElementPtr fl dt (pt, p) idxs) = true) {vs : List dvalue}
    (hok : GepOk dt vs) {steps : List (Z × Z)} (h : gep_steps dt vs = .raise_ret (some steps)) :
    ∀ s ∈ steps, -2 ^ 63 ≤ s.1.toInt ∧ s.1.toInt < 2 ^ 63 := by
  simp only [opOkD3, Bool.or_eq_true, Bool.and_eq_true] at hF
  rcases hF with hF | hF
  · simp [opOkD] at hF
  · exact gep_steps_bound hF.1.1.1.1.1 hF.2 hok h

end Equiv.Corr.GepSizeF3
