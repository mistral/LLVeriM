import Equiv.Whole.F6TypingLocalsFit

/-!
# `opResult_fits`

The value an F5 operation computes from operands that fit their types fits `opTy`
(`opResult_fits_stmt`).
-/

namespace Equiv.Whole.F6Typing

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.EOU Vellvm.Semantics.VellvmIntegers
open Equiv.Sim.VInstr
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos EvalTo ptrOf)
open Equiv.Whole.RelF4 (KeepS GlobPtrs vrun_bind_ret vrun_ret_ret vrun_eou_ret vrun_lread_ret
  vrun_gread_ret)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace OpFits
open Equiv.Whole.RelF4 (eou_bind_ret eou_map_ret eou_pure_ret vec_loop_mem)
open Equiv.Whole.RelF3 (map_monad_EOU_mem)

/-! ## Base values -/

theorem fitsD_base {b : dtyp_base} (hb : b ≠ DTYPE_Pointer) {r : dvalue_base}
    (h : plainBase r = true) : fitsD (DTYPE_Base b) (DVALUE_Base r) = true := by
  cases b <;> first | exact absurd rfl hb | (cases r <;> simp_all [fitsD, plainBase])

theorem fitsDA_map_base {u : dtyp} (hu : ∀ r, plainBase r = true → fitsD u (DVALUE_Base r) = true) :
    ∀ (ans : List dvalue_base), (∀ r ∈ ans, plainBase r = true) → fitsDA u (ans.map DVALUE_Base) = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [List.map, fitsDA, Bool.and_eq_true]
    exact ⟨hu r (h r (List.mem_cons_self ..)), fitsDA_map_base hu rs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem fits_canon_base {v : Bool} {n : N} {b : dtyp_base} (hb : b ≠ DTYPE_Pointer)
    (ans : List dvalue_base) (h : ∀ r ∈ ans, plainBase r = true) :
    fitsD (DTYPE_Array v n (DTYPE_Base b)) (canonicalize_agg (DTYPE_Array v n (DTYPE_Base b))
      (ans.map DVALUE_Base)) = true := by
  rcases canon_cases (DTYPE_Array v n (DTYPE_Base b)) (ans.map DVALUE_Base) with h1 | ⟨_, _, h1, _⟩ |
    ⟨v', n', u, h1, h2⟩
  · rw [h1]; exact fitsD_poisonBase _
  · cases h1
  · cases h1; rw [h2]; simp only [fitsD]
    exact fitsDA_map_base (fun r hr => fitsD_base hb hr) ans h

/-! ## Integer operations -/

set_option hygiene false in
macro "eou_peel" : tactic => `(tactic| repeat' (first
  | (obtain ⟨_, -, h⟩ := eou_bind_ret h)
  | (obtain ⟨_, -, h⟩ := eou_map_ret h)
  | (have h := eou_pure_ret h)
  | (split at h)
  | (cases h; done)
  | (dsimp only at h)))

theorem eval_int_op_pb {Int : Type} [VMemInt Int] [ToDvalueBase Int]
    (htdb : ∀ (z : Int), plainBase (tdb z : dvalue_base) = true) (iop : ibinop) (x y : Int)
    (r : dvalue_base) (h : eval_int_op iop x y = raise_ret r) : plainBase r = true := by
  cases iop <;> simp only [eval_int_op] at h <;> eou_peel <;> subst h <;>
    first | exact htdb _ | rfl

theorem eval_iop_base_pb (iop : ibinop) (a b r : dvalue_base)
    (h : eval_iop_integer_base iop a b = raise_ret r) : plainBase r = true := by
  unfold eval_iop_integer_base at h
  split at h
  · split at h
    · exact eval_int_op_pb (fun _ => rfl) iop _ _ r h
    · cases h
  · exact eval_int_op_pb (fun _ => rfl) iop _ _ r h
  all_goals (eou_peel <;> subst h <;> rfl)

theorem eval_iop_pb (iop : ibinop) {b : dtyp_base} (hb : b ≠ DTYPE_Pointer) (dt : dtyp)
    (hdt : dt = DTYPE_Base b ∨ ∃ n, dt = DTYPE_Array true n (DTYPE_Base b)) (v1 v2 r : dvalue)
    (h : eval_iop iop dt v1 v2 = raise_ret r) : fitsD dt r = true := by
  rcases hdt with rfl | ⟨n, rfl⟩
  · simp only [eval_iop] at h
    split at h
    · obtain ⟨b', hb', rfl⟩ := eou_map_ret h
      exact fitsD_base hb (eval_iop_base_pb iop _ _ b' hb')
    · cases h
  · simp only [eval_iop] at h
    split at h
    · split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine fits_canon_base hb ans fun r hr => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl r hr
        exact eval_iop_base_pb iop _ _ r he
      · cases h
    · cases h

theorem eval_int_icmp_pb {Int : Type} [VMemInt Int] (ss : Bool) (c : icmp) (x y : Int)
    (r : dvalue_base) (h : eval_int_icmp ss c x y = raise_ret r) : plainBase r = true := by
  cases c <;> simp only [eval_int_icmp] at h <;> eou_peel <;> subst h <;> rfl

theorem eval_icmp_int_base_pb (ss : Bool) (c : icmp) (a b r : dvalue_base)
    (h : Vellvm.Semantics.Operations.Compare.eval_icmp_int_base ss c a b = raise_ret r) :
    plainBase r = true := by
  unfold Vellvm.Semantics.Operations.Compare.eval_icmp_int_base at h
  split at h
  · split at h
    · exact eval_int_icmp_pb ss c _ _ r h
    · cases h
  · exact eval_int_icmp_pb ss c _ _ r h
  all_goals (eou_peel <;> subst h <;> rfl)

theorem eval_icmp_base_pb (ss : Bool) (c : icmp) (a b r : dvalue_base)
    (h : Vellvm.Semantics.Operations.Compare.eval_icmp_base ss c a b = raise_ret r) :
    plainBase r = true := by
  unfold Vellvm.Semantics.Operations.Compare.eval_icmp_base at h
  split at h
  · obtain ⟨_, -, h⟩ := eou_bind_ret h
    obtain ⟨_, -, h⟩ := eou_bind_ret h
    exact eval_icmp_int_base_pb ss c _ _ r h
  · exact eval_icmp_int_base_pb ss c _ _ r h

theorem eval_icmp_pb (ss : Bool) (c : icmp) (dt : dtyp) (v1 v2 r : dvalue)
    (h : Vellvm.Semantics.Operations.Compare.eval_icmp ss c dt v1 v2 = raise_ret r) :
    fitsD (cmpTy dt) r = true := by
  unfold Vellvm.Semantics.Operations.Compare.eval_icmp at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine fits_canon_base (b := DTYPE_I 1) (by nofun) ans fun r hr => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl r hr
        exact eval_icmp_base_pb ss c _ _ r he
      · cases h
    · cases h
  · rename_i hne
    split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      have : cmpTy dt = i1D := by
        unfold cmpTy; split
        · rename_i n u; exact absurd rfl (hne n u)
        · rfl
      rw [this]; exact fitsD_base (b := DTYPE_I 1) (by nofun) (eval_icmp_base_pb ss c _ _ b hb)
    · cases h

/-- A base type `b`, or an aggregate of `b`. -/
def BShape (b : dtyp_base) (dt : dtyp) : Prop :=
  dt = DTYPE_Base b ∨ ∃ v n, dt = DTYPE_Array v n (DTYPE_Base b)

theorem fits_canon_shape {b : dtyp_base} (hb : b ≠ DTYPE_Pointer) {dt : dtyp} (hs : BShape b dt)
    (ans : List dvalue_base) (h : ∀ r ∈ ans, plainBase r = true) :
    fitsD dt (canonicalize_agg dt (ans.map DVALUE_Base)) = true := by
  rcases hs with rfl | ⟨v, n, rfl⟩
  · rcases canon_cases (DTYPE_Base b) (ans.map DVALUE_Base) with h1 | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _⟩
    · rw [h1]; exact fitsD_poisonBase _
    · cases h1
    · cases h1
  · exact fits_canon_base hb ans h


theorem convert_pure_base_pb (c : pure_conversion) (t1 : dtyp_base) (x : dvalue_base) (t2 : dtyp_base)
    (r : dvalue_base)
    (h : Vellvm.Semantics.Operations.Conversion.convert_pure_base c t1 x t2 = raise_ret r) :
    plainBase r = true := by
  cases c <;> simp only [Vellvm.Semantics.Operations.Conversion.convert_pure_base] at h <;>
    eou_peel <;> subst h <;> rfl

theorem convert_pure_pb (c : pure_conversion) (dt dt' : dtyp) {b : dtyp_base} (hb : b ≠ DTYPE_Pointer)
    (hs : BShape b dt') (v r : dvalue)
    (h : Vellvm.Semantics.Operations.Conversion.convert_pure c dt v dt' = raise_ret r) :
    fitsD dt' r = true := by
  unfold Vellvm.Semantics.Operations.Conversion.convert_pure at h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := eou_bind_ret h
      obtain ⟨vals, hl, h⟩ := eou_bind_ret h
      cases h
      refine fits_canon_shape hb hs vals fun b hb => ?_
      obtain ⟨e, -, he⟩ := map_monad_EOU_mem _ _ _ hl b hb
      exact convert_pure_base_pb c _ _ _ b he
    all_goals cases h
  · split at h
    · rcases hs with rfl | ⟨w, n, rfl⟩
      · split at h
        · obtain ⟨b, hb', rfl⟩ := eou_map_ret h
          exact fitsD_base hb (convert_pure_base_pb c _ _ _ b hb')
        · cases h
      · cases dt <;> simp [Vellvm.Semantics.Operations.Conversion.get_base_conversion_type] at h
    · cases h

/-! ## Floating-point operations -/

theorem eval_fop_base_pb (fop : fbinop) (a b r : dvalue_base)
    (h : eval_fop_base fop a b = raise_ret r) : plainBase r = true := by
  unfold eval_fop_base at h
  split at h
  · cases fop <;> simp only [float_op] at h <;> eou_peel <;> subst h <;> rfl
  · cases fop <;> simp only [double_op] at h <;> eou_peel <;> subst h <;> rfl
  all_goals (eou_peel <;> subst h <;> rfl)

theorem eval_fop_pb (fop : fbinop) {b : dtyp_base} (hb : b ≠ DTYPE_Pointer) (dt : dtyp)
    (hdt : dt = DTYPE_Base b) (v1 v2 r : dvalue)
    (h : eval_fop fop dt v1 v2 = raise_ret r) : fitsD dt r = true := by
  subst hdt
  simp only [eval_fop] at h
  split at h
  · obtain ⟨b', hb', rfl⟩ := eou_map_ret h
    exact fitsD_base hb (eval_fop_base_pb fop _ _ b' hb')
  · cases h

theorem eval_fneg_base_pb (a r : dvalue_base) (h : eval_fneg_base a = raise_ret r) :
    plainBase r = true := by
  unfold eval_fneg_base at h
  split at h <;> (eou_peel <;> subst h <;> rfl)

theorem eval_fneg_pb {b : dtyp_base} (hb : b ≠ DTYPE_Pointer) (dt : dtyp) (hdt : dt = DTYPE_Base b)
    (v r : dvalue) (h : eval_fneg dt v = raise_ret r) : fitsD dt r = true := by
  subst hdt
  unfold eval_fneg at h
  split at h
  · obtain ⟨b', hb', rfl⟩ := eou_map_ret h
    exact fitsD_base hb (eval_fneg_base_pb _ b' hb')
  · obtain ⟨_, -, h⟩ := eou_bind_ret h
    obtain ⟨ans, hl, h⟩ := eou_bind_ret h
    cases h
    exact fits_canon_shape hb (.inl rfl) ans fun r hr => by
      obtain ⟨e, -, he⟩ := map_monad_EOU_mem _ _ _ hl r hr
      exact eval_fneg_base_pb _ r he
  · cases h

theorem float_cmp_pb (c : fcmp) (x y : ll_float) : plainBase (float_cmp c x y) = true := by
  unfold float_cmp; cases c <;> dsimp only <;> split <;> rfl

theorem double_cmp_pb (c : fcmp) (x y : ll_double) : plainBase (double_cmp c x y) = true := by
  unfold double_cmp; cases c <;> dsimp only <;> split <;> rfl

theorem eval_fcmp_base_pb (c : fcmp) (a b r : dvalue_base)
    (h : eval_fcmp_base c a b = raise_ret r) : plainBase r = true := by
  unfold eval_fcmp_base at h
  split at h
  · eou_peel; subst h; exact float_cmp_pb c _ _
  · eou_peel; subst h; exact double_cmp_pb c _ _
  all_goals (eou_peel <;> subst h <;> rfl)

theorem eval_fcmp_pb (c : fcmp) (dt : dtyp) (v1 v2 r : dvalue)
    (h : eval_fcmp c dt v1 v2 = raise_ret r) : fitsD (cmpTy dt) r = true := by
  unfold eval_fcmp at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine fits_canon_base (b := DTYPE_I 1) (by nofun) ans fun r hr => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl r hr
        exact eval_fcmp_base_pb c _ _ r he
      · cases h
    · cases h
  · rename_i hne
    split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      have : cmpTy dt = i1D := by
        unfold cmpTy; split
        · rename_i n u; exact absurd rfl (hne n u)
        · rfl
      rw [this]; exact fitsD_base (b := DTYPE_I 1) (by nofun) (eval_fcmp_base_pb c _ _ b hb)
    · cases h

/-! ## `bitcast` -/

open Vellvm.Semantics.MemoryBytes in
theorem mbtd_base_pb (dbs : List memory_byte) {b : dtyp_base}
    (hb : b = DTYPE_I 32 ∨ b = DTYPE_I 64 ∨ b = DTYPE_FP FP_float ∨ b = DTYPE_FP FP_double)
    (v : dvalue) (h : memory_bytes_to_dvalue dbs (DTYPE_Base b) = raise_ret v) :
    fitsD (DTYPE_Base b) v = true := by
  rw [memory_bytes_to_dvalue.eq_def] at h
  simp only at h
  obtain ⟨x, hx, rfl⟩ := eou_map_ret h
  rcases hb with rfl | rfl | rfl | rfl <;>
  · simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at hx
    obtain ⟨y, -, hy⟩ := eou_bind_ret hx
    cases y <;> cases hy <;> rfl

/-- F5's `bitcast` (`fpBitcast`) gives a value that fits its target type. -/
theorem bitcastV_pb {gl : List global_id} {t t' : dtyp} {a : exp dtyp} {a1 r : dvalue}
    (hF : Equiv.Corr.opOkD5 false gl (OP_Conversion CONV_Bitcast t a t') = true)
    (hr : Equiv.Sim.VInstrFloat.bitcastV t a1 t' = raise_ret r) : fitsD t' r = true := by
  simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  have hm : (∃ b, t' = DTYPE_Base b ∧
      (b = DTYPE_I 32 ∨ b = DTYPE_I 64 ∨ b = DTYPE_FP FP_float ∨ b = DTYPE_FP FP_double)) ∧
      dtyp_eqb t t' = false := by
    revert hF; unfold Equiv.Corr.fpBitcast
    split <;> (intro h; first
      | exact ⟨⟨_, rfl, by simp <;> first | exact .inl rfl | exact .inr rfl⟩, by decide⟩
      | simp at h)
  obtain ⟨⟨b, rfl, hb⟩, he⟩ := hm
  unfold Equiv.Sim.VInstrFloat.bitcastV at hr
  rw [he] at hr
  simp only [Bool.false_eq_true, ↓reduceIte] at hr
  split at hr
  · obtain ⟨bs, -, hr⟩ := eou_bind_ret hr
    exact mbtd_base_pb bs hb r hr
  · cases hr

/-! ## Shapes from `opOkD5` -/

theorem shape_of_intOrVec {t : dtyp} (h : Equiv.Corr.intTyD t = true ∨ Equiv.Corr.vecIntD t = true) :
    ∃ b, b ≠ DTYPE_Pointer ∧ BShape b t := by
  rcases h with h | h
  · unfold Equiv.Corr.intTyD at h; split at h
    · exact ⟨DTYPE_I _, nofun, .inl rfl⟩
    · cases h
  · unfold Equiv.Corr.vecIntD at h; split at h
    · exact ⟨DTYPE_I _, nofun, .inr ⟨_, _, rfl⟩⟩
    · cases h

theorem shape_of_fp {t : dtyp} (h : Equiv.Corr.fpTyD t = true) :
    ∃ b, b ≠ DTYPE_Pointer ∧ BShape b t := by
  unfold Equiv.Corr.fpTyD at h; split at h
  · exact ⟨DTYPE_FP FP_float, nofun, .inl rfl⟩
  · exact ⟨DTYPE_FP FP_double, nofun, .inl rfl⟩
  · cases h

theorem conv_shape {gl : List global_id} {c : pure_conversion} {t t' : dtyp} {a : exp dtyp}
    (hF : Equiv.Corr.opOkD5 false gl (OP_Conversion (CONV_Pure c) t a t') = true) :
    ∃ b, b ≠ DTYPE_Pointer ∧ BShape b t' := by
  unfold Equiv.Corr.opOkD5 at hF
  simp only [Bool.or_eq_true] at hF
  rcases hF with hF | hF
  · cases c <;> simp [Equiv.Corr.opOkD] at hF
    all_goals exact shape_of_intOrVec (.inl hF.2)
  · cases c <;> simp at hF
    · exact shape_of_intOrVec (.inr hF.1.2)
    · exact shape_of_intOrVec (.inr hF.1.2)
    · exact shape_of_intOrVec (.inr hF.1.2)
    · exact shape_of_fp hF.1.2
    · exact shape_of_fp hF.1.2
    all_goals first
      | exact shape_of_intOrVec (.inl hF.1.2)
      | (cases t with
         | DTYPE_Base b =>
           cases b <;> simp at hF
           have h2 := hF.2
           split at h2
           · exact ⟨DTYPE_FP FP_float, nofun, .inl rfl⟩
           · exact ⟨DTYPE_FP FP_double, nofun, .inl rfl⟩
           · cases h2
         | _ => simp at hF)

/-! ## Aggregates -/

theorem fitsDA_iff {u : dtyp} : ∀ {vs : List dvalue}, fitsDA u vs = true ↔ ∀ w ∈ vs, fitsD u w = true
  | [] => by simp [fitsDA]
  | v :: vs => by simp [fitsDA, fitsDA_iff (vs := vs)]

theorem fits_canon_arr {v v' : Bool} {n n' : N} {u u' : dtyp} {vs : List dvalue}
    (h : ∀ w ∈ vs, fitsD u w = true) :
    fitsD (DTYPE_Array v n u) (canonicalize_agg (DTYPE_Array v' n' u') vs) = true := by
  rcases canon_cases (DTYPE_Array v' n' u') vs with h1 | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, h2⟩
  · rw [h1]; exact fitsD_poisonBase _
  · cases h1
  · rw [h2]; simp only [fitsD]; exact fitsDA_iff.2 h

theorem fits_canon_struct {p : Bool} {ts : List dtyp} {vs : List dvalue} (h : fitsDL ts vs = true) :
    fitsD (DTYPE_Struct p ts) (canonicalize_agg (DTYPE_Struct p ts) vs) = true := by
  rcases canon_cases (DTYPE_Struct p ts) vs with h1 | ⟨_, _, h1, h2⟩ | ⟨_, _, _, h1, _⟩
  · rw [h1]; exact fitsD_poisonBase _
  · cases h1; rw [h2]; simpa [fitsD] using h
  · cases h1

theorem fitsDL_get : ∀ {ts : List dtyp} {vs : List dvalue} {k : Nat} {t : dtyp} {v : dvalue},
    fitsDL ts vs = true → ts[k]? = some t → vs[k]? = some v → fitsD t v = true
  | _ :: _, _ :: _, 0, _, _, h, ht, hv => by
    simp only [fitsDL, Bool.and_eq_true] at h; simp at ht hv; subst ht; subst hv; exact h.1
  | _ :: _, _ :: _, _ + 1, _, _, h, ht, hv => by
    simp only [fitsDL, Bool.and_eq_true] at h; simp at ht hv; exact fitsDL_get h.2 ht hv
  | [], _, _, _, _, _, ht, _ => by simp at ht
  | _ :: _, [], _, _, _, _, _, hv => by simp at hv

theorem fitsDL_set : ∀ {ts : List dtyp} {vs : List dvalue} {k : Nat} {t : dtyp} {w : dvalue},
    fitsDL ts vs = true → ts[k]? = some t → fitsD t w = true →
    fitsDL ts (vs.take k ++ w :: vs.drop (k + 1)) = true
  | _ :: _, _ :: _, 0, _, _, h, ht, hw => by
    simp only [fitsDL, Bool.and_eq_true] at h; simp at ht; subst ht
    simp [fitsDL, hw, h.2]
  | _ :: _, _ :: _, _ + 1, _, _, h, ht, hw => by
    simp only [fitsDL, Bool.and_eq_true] at h; simp at ht
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, fitsDL, h.1,
      fitsDL_set h.2 ht hw, Bool.and_self]
  | [], _, _, _, _, _, ht, _ => by simp at ht
  | _ :: _, [], _, _, _, h, _, _ => by simp [fitsDL] at h

theorem fitsDL_poison : ∀ (ts : List dtyp), fitsDL ts (ts.map poison_of_dtyp) = true
  | [] => rfl
  | t :: ts => by simp [fitsDL, fitsD_poison, fitsDL_poison ts]

theorem split_get {A : Type} {l : List A} {z : Z} {a c : List A} {b : A}
    (h : split [] z l = some ((a, b), c)) :
    l[z.toInt.toNat]? = some b ∧ a = l.take z.toInt.toNat ∧ c = l.drop (z.toInt.toNat + 1) := by
  by_cases hz : z.toInt < 0
  · unfold split at h
    have : Z.ltb z 0 = true := by rw [Equiv.Bridge.Num.Z_ltb_toInt]; simpa using hz
    simp [this] at h
  · rw [Equiv.Ops.split_eq l z z.toInt.toNat (by omega)] at h
    cases hl : l[z.toInt.toNat]? with
    | none => simp [hl] at h
    | some b' => simp [hl] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩

theorem litInt_eq (i : int_syntax) :
    Equiv.Corr.litInt i = (Vellvm.Semantics.Attributes.denote_int_syntax i).toInt := rfl

theorem extract_value_fits : ∀ (idxs : List int_syntax) (dt t : dtyp) (v r : dvalue),
    extract_value dt v (idxs.map Vellvm.Semantics.Attributes.denote_int_syntax) = raise_ret r →
    fitsD dt v = true → pathTy dt idxs = some t → fitsD t r = true
  | [], dt, t, v, r, h, hv, hp => by
    simp only [List.map_nil, extract_value] at h; cases h
    simp [pathTy] at hp; subst hp; exact hv
  | i :: is, dt, t, v, r, h, hv, hp => by
    simp only [List.map_cons] at h
    unfold extract_value at h
    split at h
    · rename_i p ts
      obtain ⟨⟨⟨pt, st⟩, qt⟩, hs, h⟩ := eou_bind_ret h
      dsimp only at h
      have hs' := Equiv.Sim.InstrF3.option_ub_inv hs
      obtain ⟨hst, -, -⟩ := split_get hs'
      have hp' : pathTy st is = some t := by
        simp only [pathTy, litInt_eq] at hp; rw [hst] at hp; simpa using hp
      split at h
      · rename_i q elts
        obtain ⟨⟨⟨a, sb⟩, c⟩, he, h⟩ := eou_bind_ret h
        dsimp only at h
        obtain ⟨hsb, -, -⟩ := split_get (Equiv.Sim.InstrF3.option_ub_inv he)
        simp only [fitsD] at hv
        exact extract_value_fits is st t sb r h (fitsDL_get hv hst hsb) hp'
      · exact extract_value_fits is st t _ r h (fitsD_poison st) hp'
      · cases h
    · rename_i sz u
      have hp' : pathTy u is = some t := by simpa [pathTy] using hp
      split at h
      · rename_i elts
        obtain ⟨⟨⟨a, sb⟩, c⟩, he, h⟩ := eou_bind_ret h
        dsimp only at h
        obtain ⟨hsb, -, -⟩ := split_get (Equiv.Sim.InstrF3.option_ub_inv he)
        simp only [fitsD] at hv
        exact extract_value_fits is u t sb r h (fitsDA_iff.1 hv sb (List.mem_of_getElem? hsb)) hp'
      · exact extract_value_fits is u t _ r h (fitsD_poison u) hp'
      · cases h
    · cases h
    · cases h

theorem insert_value_fits : ∀ (idxs : List int_syntax) (dt te : dtyp) (v e r : dvalue),
    insert_value dt v e (idxs.map Vellvm.Semantics.Attributes.denote_int_syntax) = raise_ret r →
    fitsD dt v = true → pathTy dt idxs = some te → fitsD te e = true → fitsD dt r = true
  | [], dt, te, v, e, r, h, _, hp, he => by
    simp only [List.map_nil, insert_value] at h; cases h
    simp [pathTy] at hp; subst hp; exact he
  | i :: is, dt, te, v, e, r, h, hv, hp, he => by
    simp only [List.map_cons] at h
    unfold insert_value at h
    split at h
    · rename_i p ts
      obtain ⟨⟨⟨pt, st⟩, qt⟩, hs, h⟩ := eou_bind_ret h
      dsimp only at h
      obtain ⟨hst, hpt, hqt⟩ := split_get (Equiv.Sim.InstrF3.option_ub_inv hs)
      have hp' : pathTy st is = some te := by
        simp only [pathTy, litInt_eq] at hp; rw [hst] at hp; simpa using hp
      split at h
      · rename_i q elts
        obtain ⟨⟨⟨a, sb⟩, c⟩, he', h⟩ := eou_bind_ret h
        dsimp only at h
        obtain ⟨hsb, rfl, rfl⟩ := split_get (Equiv.Sim.InstrF3.option_ub_inv he')
        obtain ⟨m, hm, h⟩ := eou_bind_ret h
        cases h
        simp only [fitsD] at hv
        have hmf := insert_value_fits is st te sb e m hm (fitsDL_get hv hst hsb) hp' he
        exact fits_canon_struct (by simpa using fitsDL_set hv hst hmf)
      · obtain ⟨m, hm, h⟩ := eou_bind_ret h
        cases h
        have hmf := insert_value_fits is st te _ e m hm (fitsD_poison st) hp' he
        subst hpt hqt
        have := fitsDL_set (fitsDL_poison ts) (by simpa using hst) hmf
        simp only [List.map_take, List.map_drop] at this ⊢
        exact fits_canon_struct (by simpa using this)
      · cases h
    · rename_i sz u
      have hp' : pathTy u is = some te := by simpa [pathTy] using hp
      split at h
      · rename_i elts
        obtain ⟨⟨⟨a, sb⟩, c⟩, he', h⟩ := eou_bind_ret h
        dsimp only at h
        obtain ⟨hsb, rfl, rfl⟩ := split_get (Equiv.Sim.InstrF3.option_ub_inv he')
        obtain ⟨m, hm, h⟩ := eou_bind_ret h
        cases h
        simp only [fitsD] at hv
        have hv' := fitsDA_iff.1 hv
        have hmf := insert_value_fits is u te sb e m hm (hv' sb (List.mem_of_getElem? hsb)) hp' he
        refine fits_canon_arr fun w hw => ?_
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | hw | hw
        · exact hv' w (List.mem_of_mem_take hw)
        · subst hw; exact hmf
        · exact hv' w (List.mem_of_mem_drop hw)
      · obtain ⟨⟨pre, post⟩, hsi, h⟩ := eou_bind_ret h
        obtain ⟨m, hm, h⟩ := eou_bind_ret h
        cases h
        have hmf := insert_value_fits is u te _ e m hm (fitsD_poison u) hp' he
        refine fits_canon_arr fun w hw => ?_
        simp only [List.mem_append, List.mem_singleton, Equiv.Ops.repeatN_eq] at hw
        rcases hw with hw | hw | hw
        · rw [List.eq_of_mem_replicate hw]; exact fitsD_poison u
        · subst hw; exact hmf
        · rw [List.eq_of_mem_replicate hw]; exact fitsD_poison u
      · cases h
    · cases h
    · cases h

/-! ## Vectors -/

theorem extract_element_fits {n : N} {t : dtyp} {v i r : dvalue} (h : extract_element v i = raise_ret r)
    (hv : fitsD (DTYPE_Array true n t) v = true) : fitsD t r = true := by
  unfold extract_element at h
  split at h
  · cases h; exact fitsD_poisonBase _
  · simp only [fitsD] at hv
    split at h
    · split at h
      · cases h; exact fitsD_poisonBase _
      · cases h; exact fitsDA_iff.1 hv _ (Equiv.Whole.RelF4.split_acc_mem ‹_›).1
    · split at h
      · cases h; exact fitsD_poisonBase _
      · cases h
  · cases h; exact fitsD_poisonBase _
  · cases h

theorem insert_element_fits {sz : N} {t : dtyp} {v e i r : dvalue}
    (h : insert_element (DTYPE_Array true sz t) v e i = raise_ret r)
    (hv : fitsD (DTYPE_Array true sz t) v = true) (he : fitsD t e = true) :
    fitsD (DTYPE_Array true sz t) r = true := by
  have key : ∀ (elts pre post : List dvalue) (x : dvalue) (z : Z), (∀ w ∈ elts, fitsD t w = true) →
      split_acc z elts = some ((pre, x), post) →
      fitsD (DTYPE_Array true sz t)
        (canonicalize_agg (DTYPE_Array true sz t) (pre ++ ([e] ++ post))) = true := by
    intro elts pre post x z hw hs
    obtain ⟨-, hpre, hpost⟩ := Equiv.Whole.RelF4.split_acc_mem hs
    refine fits_canon_arr fun w hw' => ?_
    simp only [List.mem_append, List.mem_singleton] at hw'
    rcases hw' with hw' | hw' | hw'
    · exact hw w (hpre w hw')
    · subst hw'; exact he
    · exact hw w (hpost w hw')
  cases v with
  | DVALUE_Array vec elts =>
    cases vec with
    | true =>
      simp only [fitsD] at hv
      dsimp only [insert_element] at h
      have HW := fitsDA_iff.1 hv
      split at h
      · split at h
        · cases h; exact fitsD_poisonBase _
        · rename_i hs; cases h; exact key _ _ _ _ _ HW hs
      · split at h
        · cases h; exact fitsD_poisonBase _
        · cases h
    | false => cases h
  | DVALUE_Base b =>
    cases b with
    | DVALUE_Poison =>
      dsimp only [insert_element] at h
      have HW : ∀ w ∈ List.replicate (N.to_nat sz) (DVALUE_Base DVALUE_Poison), fitsD t w = true :=
        fun w hw => by rw [List.eq_of_mem_replicate hw]; exact fitsD_poisonBase _
      split at h
      · split at h
        · cases h; exact fitsD_poisonBase _
        · rename_i hs; cases h; exact key _ _ _ _ _ HW hs
      · split at h
        · cases h; exact fitsD_poisonBase _
        · cases h
    | _ => cases h
  | DVALUE_Struct _ _ => cases h

theorem vector_elts_fits {sz n : N} {t : dtyp} {v : dvalue} {elts : List dvalue}
    (h : vector_elts sz v = some elts) (hv : fitsD (DTYPE_Array true n t) v = true) :
    ∀ w ∈ elts, fitsD t w = true := by
  unfold vector_elts at h
  split at h
  · cases h; simp only [fitsD] at hv; exact fitsDA_iff.1 hv
  · cases h; intro w hw; rw [List.eq_of_mem_replicate hw]; exact fitsD_poisonBase _
  · cases h

theorem shuffle_vector_fits {sz n : N} {t : dtyp} {v1 v2 m r : dvalue}
    (h : shuffle_vector (DTYPE_Array true sz t) v1 v2 m = raise_ret r)
    (h1 : fitsD (DTYPE_Array true sz t) v1 = true) (h2 : fitsD (DTYPE_Array true sz t) v2 = true) :
    fitsD (DTYPE_Array true n t) r = true := by
  dsimp only [shuffle_vector] at h
  split at h
  · rename_i elts1 elts2 idxs he1 he2
    cases h
    have hc : ∀ w ∈ elts1 ++ elts2, fitsD t w = true := by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact vector_elts_fits he1 h1 w hw
      · exact vector_elts_fits he2 h2 w hw
    refine fits_canon_arr fun w hw => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw
    try dsimp only
    split
    · split
      · exact hc _ (List.mem_of_getElem? ‹_›)
      · exact fitsD_poisonBase _
    · exact fitsD_poisonBase _
  · cases h; exact fitsD_poisonBase _
  · cases h

/-! ## `select` -/

open Vellvm.Semantics.Operations.Select in
theorem select_base_cases {c : dvalue_base} {v1 v2 r : dvalue}
    (h : eval_select_base_dvalue c v1 v2 = raise_ret r) :
    r = DVALUE_Base DVALUE_Poison ∨ r = v1 ∨ r = v2 := by
  unfold eval_select_base_dvalue at h
  split at h
  · cases h; exact .inl rfl
  · split at h
    · cases h; exact .inr (.inl rfl)
    · cases h; exact .inr (.inr rfl)
  · cases h

open Vellvm.Semantics.Operations.Select in
theorem select_lanes_fit {t : dtyp} {conds : List dvalue_base} {xs ys rs : List dvalue}
    (hx : ∀ w ∈ xs, fitsD t w = true) (hy : ∀ w ∈ ys, fitsD t w = true)
    (h : Vellvm.Utils.ListUtil.vec_loop (fun c => fun (v1, v2) => eval_select_base_dvalue c v1 v2)
      (List.zip conds (List.zip xs ys)) = raise_ret rs) :
    ∀ w ∈ rs, fitsD t w = true := by
  intro w hw
  obtain ⟨⟨c, a, b⟩, he, hf⟩ := vec_loop_mem h w hw
  have hab := (List.of_mem_zip he).2
  obtain ⟨ha, hb⟩ := List.of_mem_zip hab
  rcases select_base_cases hf with rfl | rfl | rfl
  · exact fitsD_poisonBase _
  · exact hx _ ha
  · exact hy _ hb

open Vellvm.Semantics.Operations.Select in
theorem select_fits {c : dvalue} {vt : dtyp} {v1 v2 r : dvalue}
    (h : eval_select c vt v1 v2 = raise_ret r) (h1 : fitsD vt v1 = true) (h2 : fitsD vt v2 = true) :
    fitsD vt r = true := by
  unfold eval_select at h
  split at h
  · cases h; exact fitsD_poison vt
  · rcases select_base_cases h with rfl | rfl | rfl
    · exact fitsD_poisonBase _
    · exact h1
    · exact h2
  · split at h
    · rename_i sz t
      obtain ⟨conds', -, h⟩ := eou_bind_ret h
      have rep : ∀ w ∈ List.replicate (N.to_nat sz) (DVALUE_Base DVALUE_Poison), fitsD t w = true :=
        fun w hw => by rw [List.eq_of_mem_replicate hw]; exact fitsD_poisonBase _
      split at h
      · obtain ⟨rs, hl, rfl⟩ := eou_map_ret h
        simp only [fitsD] at h1 h2
        exact fits_canon_arr (select_lanes_fit (fitsDA_iff.1 h1) (fitsDA_iff.1 h2) hl)
      · obtain ⟨rs, hl, rfl⟩ := eou_map_ret h
        simp only [fitsD] at h2
        exact fits_canon_arr (select_lanes_fit rep (fitsDA_iff.1 h2) hl)
      · obtain ⟨rs, hl, rfl⟩ := eou_map_ret h
        simp only [fitsD] at h1
        exact fits_canon_arr (select_lanes_fit (fitsDA_iff.1 h1) rep hl)
      · cases h; exact fitsD_poisonBase _
      · cases h
    · cases h
  · cases h

/-! ## `getelementptr` -/

theorem eval_gep_fits {fl : gep_flags} {dt : dtyp} {v : dvalue} {vs : List dvalue} {r : dvalue}
    (h : Vellvm.Semantics.Operations.Gep.eval_gep fl dt v vs = raise_ret r) :
    fitsD (DTYPE_Base DTYPE_Pointer) r = true := by
  cases v with
  | DVALUE_Base b =>
    cases b with
    | DVALUE_Pointer a =>
      rcases Equiv.Sim.InstrF3.eval_gep_prov (a := a) h with rfl | ⟨_, rfl⟩ <;> rfl
    | DVALUE_Poison => cases h; rfl
    | _ => cases h
  | _ => cases h

theorem vecIntD_shape {t : dtyp} (h : Equiv.Corr.vecIntD t = true) :
    ∃ n w, t = DTYPE_Array true n (DTYPE_Base (DTYPE_I w)) := by
  unfold Equiv.Corr.vecIntD at h; split at h
  · exact ⟨_, _, rfl⟩
  · cases h

theorem fp_shape {t : dtyp} (h : Equiv.Corr.fpTyD t = true) :
    ∃ b, b ≠ DTYPE_Pointer ∧ t = DTYPE_Base b := by
  unfold Equiv.Corr.fpTyD at h; split at h
  · exact ⟨DTYPE_FP FP_float, nofun, rfl⟩
  · exact ⟨DTYPE_FP FP_double, nofun, rfl⟩
  · cases h

theorem int_shape {t : dtyp} (h : Equiv.Corr.intTyD t = true ∨ Equiv.Corr.vecIntD t = true) :
    ∃ b, b ≠ DTYPE_Pointer ∧ (t = DTYPE_Base b ∨ ∃ n, t = DTYPE_Array true n (DTYPE_Base b)) := by
  rcases h with h | h
  · unfold Equiv.Corr.intTyD at h; split at h
    · exact ⟨DTYPE_I _, nofun, .inl rfl⟩
    · cases h
  · obtain ⟨n, w, rfl⟩ := vecIntD_shape h
    exact ⟨DTYPE_I w, nofun, .inr ⟨n, rfl⟩⟩

end OpFits

open OpFits Equiv.Sim.InstrF2 in
/-- **`opResult_fits_stmt`**: the value of an F5 operation fits `opTy`. Each case runs the
operation's operands (`KeepS.atom5`: they keep the state), gives the operands' fits
(`atom_fits`), and reads the evaluator (`OpFits`). -/
theorem opResult_fits : opResult_fits_stmt := by
  intro ctx q x hgp env hE op t s1 v hF ho hsel hel ht hev
  have D := fun e (h : Equiv.Corr.atomD e = true) => atomD5_of_atomD (Equiv.Corr.globNamesD q) h
  have K := fun dt e h => Equiv.Whole.WalkLeafF5.KeepS.atom5 ctx (Equiv.Corr.globNamesD q) dt e h
  cases op with
  | OP_IBinop iop dt a b =>
    have ⟨hty, ha', hb⟩ : (Equiv.Corr.intTyD dt = true ∨ Equiv.Corr.vecIntD dt = true) ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) a = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) b = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨h0, ha⟩, hb⟩ | ⟨⟨h0, ha⟩, hb⟩
      · exact ⟨.inl h0, D _ ha, D _ hb⟩
      · exact ⟨.inr h0, ha, hb⟩
    simp only [opTy, Option.some.injEq] at ht; subst ht
    rw [denote_exp'_ibinop] at hev
    obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ ha' _ _ _ h1; subst e1
    obtain ⟨s3, b1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hb _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    obtain ⟨bb, hbb, hdt⟩ := int_shape hty
    exact eval_iop_pb iop hbb _ hdt _ _ _ hr
  | OP_ICmp ss c dt a b =>
    have ⟨ha', hb⟩ : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) a = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) b = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨_, ha⟩, hb⟩ | ⟨⟨_, ha⟩, hb⟩
      · exact ⟨D _ ha, D _ hb⟩
      · exact ⟨ha, hb⟩
    simp only [opTy, Option.some.injEq] at ht; subst ht
    rw [denote_exp'_icmp] at hev
    obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ ha' _ _ _ h1; subst e1
    obtain ⟨s3, b1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hb _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    exact eval_icmp_pb ss c dt _ _ _ hr
  | OP_Conversion cv dt a dt' =>
    have ha' := Equiv.Whole.WalkLeafF5.conv_atom5 hF
    simp only [opTy, Option.some.injEq] at ht; subst ht
    cases cv with
    | CONV_Pure c =>
      obtain ⟨bb, hbb, hsh⟩ := conv_shape hF
      rw [denote_exp'_conv] at hev
      obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
      have e1 := K _ _ ha' _ _ _ h1; subst e1
      obtain ⟨hr, -⟩ := vrun_eou_ret h2
      exact convert_pure_pb c dt _ hbb hsh _ _ hr
    | CONV_Bitcast =>
      rw [Equiv.Sim.VInstrFloat.denote_exp'_bitcast] at hev
      obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
      have e1 := K _ _ ha' _ _ _ h1; subst e1
      obtain ⟨hr, -⟩ := vrun_eou_ret h2
      exact bitcastV_pb hF hr
    | CONV_Impure c => simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  | OP_FBinop fop fm dt a b =>
    have ⟨ha', hb⟩ := Equiv.Whole.WalkLeafF5.fbinop_atoms5 hF
    have hfp : Equiv.Corr.fpTyD dt = true := by
      simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF; simp_all
    simp only [opTy, Option.some.injEq] at ht; subst ht
    rw [Equiv.Sim.VInstrFloat.denote_exp'_fbinop] at hev
    obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ ha' _ _ _ h1; subst e1
    obtain ⟨s3, b1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hb _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    obtain ⟨bb, hbb, hdt⟩ := fp_shape hfp
    exact eval_fop_pb fop hbb _ hdt _ _ _ hr
  | OP_Fneg fm ta =>
    obtain ⟨dt, a⟩ := ta
    have ha' := Equiv.Whole.WalkLeafF5.fneg_atom5 hF
    have hfp : Equiv.Corr.fpTyD dt = true := by
      simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF; simp_all
    simp only [opTy, Option.some.injEq] at ht; subst ht
    rw [Equiv.Sim.VInstrFloat.denote_exp'_fneg] at hev
    obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ ha' _ _ _ h1; subst e1
    obtain ⟨hr, -⟩ := vrun_eou_ret h2
    obtain ⟨bb, hbb, hdt⟩ := fp_shape hfp
    exact eval_fneg_pb hbb _ hdt _ _ hr
  | OP_FCmp c fm dt a b =>
    have ⟨ha', hb⟩ := Equiv.Whole.WalkLeafF5.fcmp_atoms5 hF
    simp only [opTy, Option.some.injEq] at ht; subst ht
    rw [Equiv.Sim.VInstrFloat.denote_exp'_fcmp] at hev
    obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ ha' _ _ _ h1; subst e1
    obtain ⟨s3, b1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hb _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    exact eval_fcmp_pb c dt _ _ _ hr
  | OP_Select fm c y z =>
    obtain ⟨tc, c⟩ := c; obtain ⟨ty, y⟩ := y; obtain ⟨tz, z⟩ := z
    have ⟨hc, hy, hz, hty, htz⟩ : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) c = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) z = true ∧
        Equiv.Corr.tyD5 ty = true ∧ Equiv.Corr.tyD5 tz = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.intAtomD, Equiv.Corr.tatomD5,
        Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨⟨⟨_, _⟩, hc⟩, ty, hx⟩, tz, hy⟩ | ⟨⟨⟨⟨_, _⟩, hc⟩, ty, hx⟩, tz, hy⟩
      · exact ⟨D _ hc, D _ hx, D _ hy, Equiv.Corr.intTyD_tyD5 ty, Equiv.Corr.intTyD_tyD5 tz⟩
      · exact ⟨hc, hx, hy, ty, tz⟩
    have hyz : ty = tz := dtEq_eq (by simpa [selectOk] using hsel)
    subst hyz
    simp only [opTy, Option.some.injEq] at ht; subst ht
    rw [denote_exp'_select] at hev
    obtain ⟨s2, c1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hc _ _ _ h1; subst e1
    obtain ⟨s3, y1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hy _ _ _ h3; subst e2
    obtain ⟨s4, z1, h5, h6⟩ := vrun_bind_ret h4
    have e3 := K _ _ hz _ _ _ h5; subst e3
    obtain ⟨hr, -⟩ := vrun_eou_ret h6
    exact select_fits hr
      (atom_fits ctx q x hgp env hE _ _ hty hy (ho _ (by simp [opOperands])) _ _ h3)
      (atom_fits ctx q x hgp env hE _ _ htz hz (ho _ (by simp [opOperands])) _ _ h5)
  | OP_ExtractValue y idxs =>
    obtain ⟨ty, y⟩ := y
    have ⟨hty, hy⟩ : Equiv.Corr.tyD5 ty = true ∧ Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) y = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact hF
    simp only [opTy] at ht
    rw [denote_exp'_extractvalue] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨hr, -⟩ := vrun_eou_ret h2
    exact extract_value_fits idxs ty t y1 v hr
      (atom_fits ctx q x hgp env hE _ _ hty hy (ho _ (by simp [opOperands])) _ _ h1) ht
  | OP_InsertValue y e idxs =>
    obtain ⟨ty, y⟩ := y; obtain ⟨te, e⟩ := e
    have ⟨⟨hty, hy⟩, hte, he⟩ : (Equiv.Corr.tyD5 ty = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) y = true) ∧
        Equiv.Corr.tyD5 te = true ∧ Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact hF
    simp only [opTy, Option.some.injEq] at ht; subst ht
    simp only [opEltOk] at hel
    rw [denote_exp'_insertvalue] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨s3, e1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ he _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    exact insert_value_fits idxs ty te y1 e1 v hr
      (atom_fits ctx q x hgp env hE _ _ hty hy (ho _ (by simp [opOperands])) _ _ h1) hel
      (atom_fits ctx q x hgp env hE _ _ hte he (ho _ (by simp [opOperands])) _ _ h3)
  | OP_ExtractElement y i =>
    obtain ⟨ty, y⟩ := y; obtain ⟨ti, i⟩ := i
    have ⟨hvi, hy, hi⟩ : Equiv.Corr.vecIntD ty = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) i = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1, hF.1.1.2.2, hF.2⟩
    have hty := Equiv.Corr.vecIntD_tyD5 hvi
    obtain ⟨n, w, rfl⟩ := vecIntD_shape hvi
    simp only [opTy, vecElt, Option.some.injEq] at ht; subst ht
    rw [denote_exp'_extractelement] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨s3, i1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hi _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    exact extract_element_fits hr
      (atom_fits ctx q x hgp env hE _ _ hty hy (ho _ (by simp [opOperands])) _ _ h1)
  | OP_InsertElement y e i =>
    obtain ⟨ty, y⟩ := y; obtain ⟨te, e⟩ := e; obtain ⟨ti, i⟩ := i
    have ⟨hvi, hy, hte, he, hi⟩ : Equiv.Corr.vecIntD ty = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) y = true ∧ Equiv.Corr.tyD5 te = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) i = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.1, hF.1.1.1.2.2, hF.1.1.2.1, hF.1.1.2.2, hF.2⟩
    have hty := Equiv.Corr.vecIntD_tyD5 hvi
    obtain ⟨n, w, rfl⟩ := vecIntD_shape hvi
    simp only [opTy, Option.some.injEq] at ht; subst ht
    simp only [opEltOk, vecElt, Option.some.injEq] at hel; subst hel
    rw [denote_exp'_insertelement] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨s3, e1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ he _ _ _ h3; subst e2
    obtain ⟨s4, eb, h5, h6⟩ := vrun_bind_ret h4
    obtain ⟨hb, rfl⟩ := vrun_eou_ret h5
    obtain ⟨s5, i1, h7, h8⟩ := vrun_bind_ret h6
    have e4 := K _ _ hi _ _ _ h7; subst e4
    obtain ⟨hr, -⟩ := vrun_eou_ret h8
    have hbe : DVALUE_Base eb = e1 := by
      unfold dvalue_to_dvalue_base at hb; split at hb <;> cases hb; rfl
    rw [hbe] at hr
    exact insert_element_fits hr
      (atom_fits ctx q x hgp env hE _ _ hty hy (ho _ (by simp [opOperands])) _ _ h1)
      (atom_fits ctx q x hgp env hE _ _ hte he (ho _ (by simp [opOperands])) _ _ h3)
  | OP_ShuffleVector y z mk =>
    obtain ⟨ty, y⟩ := y; obtain ⟨tz, z⟩ := z; obtain ⟨tm, mk⟩ := mk
    have ⟨hvi, hy, hz, hvm, hm⟩ : Equiv.Corr.vecIntD ty = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) z = true ∧ Equiv.Corr.vecIntD tm = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) mk = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.1, hF.1.1.1.2.2, hF.1.1.2.2, hF.1.2, hF.2⟩
    have hty := Equiv.Corr.vecIntD_tyD5 hvi
    simp only [opEltOk] at hel; subst hel
    obtain ⟨n, w, rfl⟩ := vecIntD_shape hvi
    obtain ⟨nm, wm, rfl⟩ := vecIntD_shape hvm
    simp only [opTy, vecElt, Option.map_some, Option.some.injEq] at ht; subst ht
    rw [denote_exp'_shuffle] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨s3, z1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hz _ _ _ h3; subst e2
    obtain ⟨s4, m1, h5, h6⟩ := vrun_bind_ret h4
    have e3 := K _ _ hm _ _ _ h5; subst e3
    obtain ⟨hr, -⟩ := vrun_eou_ret h6
    exact shuffle_vector_fits hr
      (atom_fits ctx q x hgp env hE _ _ hty hy (ho _ (by simp [opOperands])) _ _ h1)
      (atom_fits ctx q x hgp env hE _ _ hty hz (ho _ (by simp [opOperands])) _ _ h3)
  | OP_GetElementPtr fl dt p idxs =>
    obtain ⟨tp, p⟩ := p
    have ⟨hp, hi⟩ : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) p = true ∧
        ∀ te ∈ idxs, Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) te.2 = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.or_eq_true, List.all_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2, fun te h => (hF.1.2 te h).2⟩
    simp only [opTy, Option.some.injEq] at ht; subst ht
    rw [Equiv.Sim.InstrF3.denote_exp'_gep] at hev
    obtain ⟨s2, p1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hp _ _ _ h1; subst e1
    obtain ⟨s3, vs, h3, h4⟩ := vrun_bind_ret h2
    have e2 := KeepS.mapM (ctx := ctx) idxs (fun te h => K _ _ (hi te h)) _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    exact eval_gep_fits hr
  | _ => simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF

end Equiv.Whole.F6Typing
