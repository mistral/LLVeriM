import Equiv.Whole.F6FullNoInbF6aFrames
import Equiv.Whole.ArgvSealedOpDeepA
import Equiv.Whole.OpRunsToF6
import Equiv.Whole.PtrOpStepF6

/-!
# The `%id = op` arm of `NoWildProv6`'s induction

At a reached head `%id = op` of an F6a program whose position satisfies `NoWildProv6`, the value of
`op` has no provenance-`none` pointer at any depth (`opNW`), so the new local keeps the locals
clause (`locals_op`).

The route is `ArgvSealedOpDeep*`'s (`ArgvSealedF6.OpDeepAt`), at `dvPtrsDeep` and with the conclusion taken
directly ("no wildcard pointer") instead of through an operand:
* arithmetic, comparisons, `fneg`, pure conversions and `bitcast` give no pointer (`*_ptrs`, the
  `dvPtrsDeep` twins of `ArgvSealedOpDeepA/B`'s `*_deep`);
* `select`, `shufflevector` and the element/aggregate operations take their pointers from operands
  (`select_ptrs`, `shuffle_ptrs`, `extract/insertvalue_ptrs`, `extract/insertelement_ptrs`), and an
  operand is an F5 atom, whose value has no wildcard pointer (`nw_atom5`, through `nw_of_opd`);
* `getelementptr` keeps its base's provenance (`InstrF3.eval_gep_prov`, through `gep_ptrs`);
* `inttoptr`, Vellvm's only source of `wildcard_prov`, is not an F6a head (`noIntToPtr`, through
  `PtrOpStepF6.noIntToPtr_lower`); `ptrtoint`/`ptrtoaddr` give an integer (`convert_impure_ptrs`).
  Rule 6: `convert_inttoptr_wild_mut` (§3) at the operation, and `F6FullNoInbF6a`'s
  `not_noWildProv6_wild_inbounds` at a reached position of `wild_inbounds.ll`;
* `freeze` and splat are not F6 operations (`head_opX6`).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Corr (CorrWith lower)
open Equiv.Whole.RunHypF3 (FTab VPos VFrm EvalTo RunsTo isCall)
open Equiv.Whole.F6 (Reach6 VStep6 InF6a vmem)
open Equiv.Bridge (VPtr)
open Vellvm.Semantics.EOU
open Equiv.Sim.InstrF2 Equiv.Whole.RelF3 Equiv.Whole.RelF4
open Equiv.Sim.VInstr
open Vellvm.Semantics.VellvmIntegers
open Equiv.Whole.ArgvSealedF6 (keepS_atom5 opd_atomD5 head_opX6 head_instrX bitcast_of_instrX mem_append3
  runMemE_map_monad_mem runMemE_map)
open Equiv.Whole.PtrOpStepF6 (noIntToPtr_lower)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- `InstrF3`'s list lemmas carry an unused `Who` section instance; any value serves. -/
private local instance whoMain : LLVM2Lean.IR.Who := .main

namespace Equiv.Whole.F6FullNoInbF6a

/-! ## 1. Values: results without pointers, and pointers taken from operands -/

section Results

theorem ptrs_canon_base {dt : dtyp} {bs : List dvalue_base}
    (h : ∀ b ∈ bs, dvPtrsDeep (DVALUE_Base b) = []) :
    dvPtrsDeep (canonicalize_agg dt (bs.map DVALUE_Base)) = [] := by
  rcases hc : dvPtrsDeep (canonicalize_agg dt (bs.map DVALUE_Base)) with _ | ⟨k, _⟩
  · rfl
  · obtain ⟨v, hv, hk⟩ := ptrs_canon (dt := dt) (by rw [hc]; exact List.mem_cons_self ..)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
    rw [h b hb] at hk; cases hk

theorem eval_int_op_ptrs {Int : Type} [VMemInt Int] [ToDvalueBase Int]
    (htdb : ∀ z : Int, dvPtrsDeep (DVALUE_Base (tdb z)) = []) (iop : ibinop) (x y : Int)
    (r : dvalue_base) (h : eval_int_op iop x y = raise_ret r) : dvPtrsDeep (DVALUE_Base r) = [] := by
  cases iop <;> simp only [eval_int_op] at h <;> eou_peel <;> subst h <;> first | exact htdb _ | rfl

theorem eval_iop_base_ptrs (iop : ibinop) (a b r : dvalue_base)
    (h : eval_iop_integer_base iop a b = raise_ret r) : dvPtrsDeep (DVALUE_Base r) = [] := by
  unfold eval_iop_integer_base at h
  split at h
  · split at h
    · exact eval_int_op_ptrs (fun _ => rfl) iop _ _ r h
    · cases h
  · exact eval_int_op_ptrs (fun _ => rfl) iop _ _ r h
  all_goals (eou_peel <;> subst h <;> rfl)

theorem eval_iop_ptrs (iop : ibinop) (dt : dtyp) (v1 v2 r : dvalue)
    (h : eval_iop iop dt v1 v2 = raise_ret r) : dvPtrsDeep r = [] := by
  unfold eval_iop at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine ptrs_canon_base fun b hb => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl b hb
        exact eval_iop_base_ptrs iop _ _ b he
      · cases h
    · cases h
  · split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      exact eval_iop_base_ptrs iop _ _ b hb
    · cases h

theorem eval_int_icmp_ptrs {Int : Type} [VMemInt Int] (ss : Bool) (c : icmp) (x y : Int)
    (r : dvalue_base) (h : eval_int_icmp ss c x y = raise_ret r) : dvPtrsDeep (DVALUE_Base r) = [] := by
  cases c <;> simp only [eval_int_icmp] at h <;> eou_peel <;> subst h <;> rfl

theorem eval_icmp_int_base_ptrs (ss : Bool) (c : icmp) (a b r : dvalue_base)
    (h : Vellvm.Semantics.Operations.Compare.eval_icmp_int_base ss c a b = raise_ret r) :
    dvPtrsDeep (DVALUE_Base r) = [] := by
  unfold Vellvm.Semantics.Operations.Compare.eval_icmp_int_base at h
  split at h
  · split at h
    · exact eval_int_icmp_ptrs ss c _ _ r h
    · cases h
  · exact eval_int_icmp_ptrs ss c _ _ r h
  all_goals (eou_peel <;> subst h <;> rfl)

theorem eval_icmp_base_ptrs (ss : Bool) (c : icmp) (a b r : dvalue_base)
    (h : Vellvm.Semantics.Operations.Compare.eval_icmp_base ss c a b = raise_ret r) :
    dvPtrsDeep (DVALUE_Base r) = [] := by
  unfold Vellvm.Semantics.Operations.Compare.eval_icmp_base at h
  split at h
  · obtain ⟨_, -, h⟩ := eou_bind_ret h
    obtain ⟨_, -, h⟩ := eou_bind_ret h
    exact eval_icmp_int_base_ptrs ss c _ _ r h
  · exact eval_icmp_int_base_ptrs ss c _ _ r h

theorem eval_icmp_ptrs (ss : Bool) (c : icmp) (dt : dtyp) (v1 v2 r : dvalue)
    (h : Vellvm.Semantics.Operations.Compare.eval_icmp ss c dt v1 v2 = raise_ret r) :
    dvPtrsDeep r = [] := by
  unfold Vellvm.Semantics.Operations.Compare.eval_icmp at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine ptrs_canon_base fun b hb => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl b hb
        exact eval_icmp_base_ptrs ss c _ _ b he
      · cases h
    · cases h
  · split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      exact eval_icmp_base_ptrs ss c _ _ b hb
    · cases h

theorem eval_fop_base_ptrs (fop : fbinop) (a b r : dvalue_base)
    (h : eval_fop_base fop a b = raise_ret r) : dvPtrsDeep (DVALUE_Base r) = [] := by
  unfold eval_fop_base at h
  split at h
  · cases fop <;> simp only [float_op] at h <;> eou_peel <;> subst h <;> rfl
  · cases fop <;> simp only [double_op] at h <;> eou_peel <;> subst h <;> rfl
  all_goals (eou_peel <;> subst h <;> rfl)

theorem eval_fop_ptrs (fop : fbinop) (dt : dtyp) (v1 v2 r : dvalue)
    (h : eval_fop fop dt v1 v2 = raise_ret r) : dvPtrsDeep r = [] := by
  unfold eval_fop at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine ptrs_canon_base fun b hb => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl b hb
        exact eval_fop_base_ptrs fop _ _ b he
      · cases h
    · cases h
  · split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      exact eval_fop_base_ptrs fop _ _ b hb
    · cases h

theorem eval_fneg_base_ptrs (a r : dvalue_base) (h : eval_fneg_base a = raise_ret r) :
    dvPtrsDeep (DVALUE_Base r) = [] := by
  unfold eval_fneg_base at h
  split at h <;> (eou_peel <;> subst h <;> rfl)

theorem eval_fneg_ptrs (dt : dtyp) (v r : dvalue) (h : eval_fneg dt v = raise_ret r) :
    dvPtrsDeep r = [] := by
  unfold eval_fneg at h
  split at h
  · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
    exact eval_fneg_base_ptrs _ b hb
  · obtain ⟨_, -, h⟩ := eou_bind_ret h
    obtain ⟨ans, hl, h⟩ := eou_bind_ret h
    cases h
    refine ptrs_canon_base fun b hb => ?_
    obtain ⟨e, -, he⟩ := map_monad_EOU_mem _ _ _ hl b hb
    exact eval_fneg_base_ptrs _ b he
  · cases h

theorem float_cmp_ptrs (c : fcmp) (x y : ll_float) : dvPtrsDeep (DVALUE_Base (float_cmp c x y)) = [] := by
  unfold float_cmp; cases c <;> dsimp only <;> split <;> rfl

theorem double_cmp_ptrs (c : fcmp) (x y : ll_double) :
    dvPtrsDeep (DVALUE_Base (double_cmp c x y)) = [] := by
  unfold double_cmp; cases c <;> dsimp only <;> split <;> rfl

theorem eval_fcmp_base_ptrs (c : fcmp) (a b r : dvalue_base)
    (h : eval_fcmp_base c a b = raise_ret r) : dvPtrsDeep (DVALUE_Base r) = [] := by
  unfold eval_fcmp_base at h
  split at h
  · eou_peel; subst h; exact float_cmp_ptrs c _ _
  · eou_peel; subst h; exact double_cmp_ptrs c _ _
  all_goals (eou_peel <;> subst h <;> rfl)

theorem eval_fcmp_ptrs (c : fcmp) (dt : dtyp) (v1 v2 r : dvalue)
    (h : eval_fcmp c dt v1 v2 = raise_ret r) : dvPtrsDeep r = [] := by
  unfold eval_fcmp at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine ptrs_canon_base fun b hb => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl b hb
        exact eval_fcmp_base_ptrs c _ _ b he
      · cases h
    · cases h
  · split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      exact eval_fcmp_base_ptrs c _ _ b hb
    · cases h

theorem ptrs_struct {pk : Bool} {fs : List dvalue} {w : dvalue} (hw : w ∈ fs) {k : VPtr}
    (hk : k ∈ dvPtrsDeep w) : k ∈ dvPtrsDeep (DVALUE_Struct pk fs) := by
  simp only [dvPtrsDeep]; exact mem_dvPtrsDeepL_iff.2 ⟨w, hw, hk⟩

theorem ptrs_arr {b : Bool} {es : List dvalue} {w : dvalue} (hw : w ∈ es) {k : VPtr}
    (hk : k ∈ dvPtrsDeep w) : k ∈ dvPtrsDeep (DVALUE_Array b es) := by
  simp only [dvPtrsDeep]; exact mem_dvPtrsDeepL_iff.2 ⟨w, hw, hk⟩

theorem not_ptrs_poison {dt : dtyp} {k : VPtr} : k ∉ dvPtrsDeep (poison_of_dtyp dt) := by
  rw [ptrs_poison]; simp

theorem not_ptrs_Poison {k : VPtr} : k ∉ dvPtrsDeep (DVALUE_Base DVALUE_Poison) := by
  simp [dvPtrsDeep]

theorem not_ptrs_map_poison {ts : List dtyp} {w : dvalue} (hw : w ∈ ts.map poison_of_dtyp) {k : VPtr} :
    k ∉ dvPtrsDeep w := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw; exact not_ptrs_poison

theorem not_ptrs_repeatN {n : N} {dt : dtyp} {w : dvalue}
    (hw : w ∈ Vellvm.Utils.ListUtil.repeatN n (poison_of_dtyp dt)) {k : VPtr} : k ∉ dvPtrsDeep w := by
  rw [Equiv.Ops.repeatN_eq] at hw
  rw [List.eq_of_mem_replicate hw]; exact not_ptrs_poison

theorem not_ptrs_replicate_Poison {n : Nat} {w : dvalue}
    (hw : w ∈ List.replicate n (DVALUE_Base DVALUE_Poison)) {k : VPtr} : k ∉ dvPtrsDeep w := by
  rw [List.eq_of_mem_replicate hw]; exact not_ptrs_Poison

theorem sel_base_ptrs {c : dvalue_base} {w1 w2 w : dvalue} {k : VPtr}
    (hw : Vellvm.Semantics.Operations.Select.eval_select_base_dvalue c w1 w2 = raise_ret w)
    (ha : k ∈ dvPtrsDeep w) : k ∈ dvPtrsDeep w1 ∨ k ∈ dvPtrsDeep w2 := by
  unfold Vellvm.Semantics.Operations.Select.eval_select_base_dvalue at hw
  split at hw
  · cases hw; simp [dvPtrsDeep] at ha
  · split at hw <;> cases hw
    · exact .inl ha
    · exact .inr ha
  · cases hw

theorem sel_vec_ptrs {conds : List dvalue_base} {xs ys rs : List dvalue} {k : VPtr}
    (h : Vellvm.Utils.ListUtil.vec_loop
      (fun c (p : dvalue × dvalue) => match p with
        | (v1, v2) => Vellvm.Semantics.Operations.Select.eval_select_base_dvalue c v1 v2)
      (List.zip conds (List.zip xs ys)) = raise_ret rs)
    {w : dvalue} (hw : w ∈ rs) (ha : k ∈ dvPtrsDeep w) :
    (∃ x ∈ xs, k ∈ dvPtrsDeep x) ∨ (∃ y ∈ ys, k ∈ dvPtrsDeep y) := by
  obtain ⟨⟨c, w1, w2⟩, he, hf⟩ := vec_loop_mem h w hw
  have hm := (List.of_mem_zip he).2
  rcases sel_base_ptrs hf ha with h1 | h2
  · exact .inl ⟨w1, (List.of_mem_zip hm).1, h1⟩
  · exact .inr ⟨w2, (List.of_mem_zip hm).2, h2⟩

/-- **`select`'s deep pointers** come from the second or third operand (`RelF4.select_aids`, deep). -/
theorem select_ptrs {vc : dvalue} {dt : dtyp} {v1 v2 r : dvalue}
    (h : Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = raise_ret r) :
    ∀ k ∈ dvPtrsDeep r, k ∈ dvPtrsDeep v1 ∨ k ∈ dvPtrsDeep v2 := by
  intro k ha
  unfold Vellvm.Semantics.Operations.Select.eval_select at h
  split at h
  · cases h; rw [ptrs_poison] at ha; cases ha
  · exact sel_base_ptrs h ha
  · split at h
    · obtain ⟨conds', -, h⟩ := eou_bind_ret h
      split at h
      · obtain ⟨rs, hrs, rfl⟩ := eou_map_ret h
        obtain ⟨w, hw, ha⟩ := ptrs_canon ha
        rcases sel_vec_ptrs hrs hw ha with ⟨x, hx, hxa⟩ | ⟨y, hy, hya⟩
        · exact .inl (ptrs_arr hx hxa)
        · exact .inr (ptrs_arr hy hya)
      · obtain ⟨rs, hrs, rfl⟩ := eou_map_ret h
        obtain ⟨w, hw, ha⟩ := ptrs_canon ha
        rcases sel_vec_ptrs hrs hw ha with ⟨x, hx, hxa⟩ | ⟨y, hy, hya⟩
        · exact absurd hxa (not_ptrs_replicate_Poison hx)
        · exact .inr (ptrs_arr hy hya)
      · obtain ⟨rs, hrs, rfl⟩ := eou_map_ret h
        obtain ⟨w, hw, ha⟩ := ptrs_canon ha
        rcases sel_vec_ptrs hrs hw ha with ⟨x, hx, hxa⟩ | ⟨y, hy, hya⟩
        · exact .inl (ptrs_arr hx hxa)
        · exact absurd hya (not_ptrs_replicate_Poison hy)
      · cases h; cases ha
      · cases h
    · cases h
  · cases h

theorem vector_elts_ptrs {sz : N} {v : dvalue} {es : List dvalue} (h : vector_elts sz v = some es)
    {x : dvalue} (hx : x ∈ es) {k : VPtr} (ha : k ∈ dvPtrsDeep x) : k ∈ dvPtrsDeep v := by
  unfold vector_elts at h
  split at h
  · cases h; exact ptrs_arr hx ha
  · cases h; exact absurd ha (not_ptrs_replicate_Poison hx)
  · cases h

/-- **`shufflevector`'s deep pointers** come from the two vector operands (`RelF4.shuffle_aids`,
deep). -/
theorem shuffle_ptrs {dt : dtyp} {v1 v2 m r : dvalue} (h : shuffle_vector dt v1 v2 m = raise_ret r) :
    ∀ k ∈ dvPtrsDeep r, k ∈ dvPtrsDeep v1 ∨ k ∈ dvPtrsDeep v2 := by
  intro k ha
  unfold shuffle_vector at h
  split at h
  · split at h
    · rename_i e1 e2 idxs h1 h2
      cases h
      obtain ⟨w, hw, ha⟩ := ptrs_canon ha
      obtain ⟨iv, -, rfl⟩ := List.mem_map.1 hw
      split at ha
      · split at ha
        · rename_i hget
          rcases List.mem_append.1 (List.mem_of_getElem? hget) with hx | hx
          · exact .inl (vector_elts_ptrs h1 hx ha)
          · exact .inr (vector_elts_ptrs h2 hx ha)
        · cases ha
      · cases ha
    · cases h; cases ha
    · cases h
  · cases h


theorem convert_pure_base_ptrs (c : pure_conversion) (t1 : dtyp_base) (x : dvalue_base) (t2 : dtyp_base)
    (r : dvalue_base)
    (h : Vellvm.Semantics.Operations.Conversion.convert_pure_base c t1 x t2 = raise_ret r) :
    dvPtrsDeep (DVALUE_Base r) = [] := by
  cases c <;> simp only [Vellvm.Semantics.Operations.Conversion.convert_pure_base] at h <;>
    eou_peel <;> subst h <;> rfl

theorem convert_pure_ptrs (c : pure_conversion) (dt dt' : dtyp) (v r : dvalue)
    (h : Vellvm.Semantics.Operations.Conversion.convert_pure c dt v dt' = raise_ret r) :
    dvPtrsDeep r = [] := by
  unfold Vellvm.Semantics.Operations.Conversion.convert_pure at h
  split at h
  · split at h
    · obtain ⟨_, -, h⟩ := eou_bind_ret h
      obtain ⟨vals, hl, h⟩ := eou_bind_ret h
      cases h
      rcases hr : dvPtrsDeep (canonicalize_agg _ (vals.map DVALUE_Base)) with _ | ⟨k, _⟩
      · rfl
      · obtain ⟨w, hw, hk⟩ := ptrs_canon (q := k) (by rw [hr]; exact List.mem_cons_self ..)
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
        obtain ⟨e, -, he⟩ := map_monad_EOU_mem _ _ _ hl b hb
        rw [convert_pure_base_ptrs c _ _ _ b he] at hk; cases hk
    all_goals cases h
  · split at h
    · split at h
      · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
        exact convert_pure_base_ptrs c _ _ _ b hb
      · cases h
    · cases h

theorem bitcastV_ptrs {gl : List global_id} {t t' : dtyp} {a : exp dtyp} {a1 r : dvalue}
    (hF : Equiv.Corr.opOkD5 false gl (OP_Conversion CONV_Bitcast t a t') = true)
    (hr : Equiv.Sim.VInstrFloat.bitcastV t a1 t' = raise_ret r) : dvPtrsDeep r = [] := by
  simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  have hm : (t' = DTYPE_Base (DTYPE_I 32) ∨ t' = DTYPE_Base (DTYPE_I 64) ∨
      t' = DTYPE_Base (DTYPE_FP FP_float) ∨ t' = DTYPE_Base (DTYPE_FP FP_double)) ∧
      dtyp_eqb t t' = false := by
    revert hF; unfold Equiv.Corr.fpBitcast
    split <;> (intro h; first | exact ⟨.inl rfl, by decide⟩ | exact ⟨.inr (.inl rfl), by decide⟩ |
      exact ⟨.inr (.inr (.inl rfl)), by decide⟩ | exact ⟨.inr (.inr (.inr rfl)), by decide⟩ | simp at h)
  unfold Equiv.Sim.VInstrFloat.bitcastV at hr
  rw [hm.2] at hr
  simp only [Bool.false_eq_true, ↓reduceIte] at hr
  split at hr
  · obtain ⟨bs, -, hr⟩ := eou_bind_ret hr
    rcases hm.1 with rfl | rfl | rfl | rfl <;>
      simp only [Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue,
        Vellvm.Semantics.MemoryBytes.memory_bytes_to_dvalue_base] at hr <;>
      obtain ⟨b, hb, rfl⟩ := eou_map_ret hr <;>
      simp only [Vellvm.Semantics.MemoryBytes.absorb_pois, catch_pois] at hb <;>
      obtain ⟨y, -, hy⟩ := eou_bind_ret hb <;>
      cases y <;> cases hy <;> rfl
  · cases hr

/-- **`extractvalue` at deep pointers (`dvPtrsDeep`)** (`RelF4.extractvalue_aids` at `dvPtrsDeep`). -/
theorem extractvalue_ptrs : ∀ (zs : List Z) (dt : dtyp) (v r : dvalue),
    extract_value dt v zs = .raise_ret r → ∀ k ∈ dvPtrsDeep r, k ∈ dvPtrsDeep v
  | [], dt, v, r, h, k, hk => by simp only [extract_value] at h; cases h; exact hk
  | z :: zs, dt, v, r, h, k, hk => by
    rcases dt with b | ⟨pk, ts⟩ | ⟨_ | _, sz, t⟩
    · simp [extract_value] at h
    · simp only [extract_value] at h
      cases hs : split [] z ts with
      | none => simp [hs, option_ub, Bind.bind] at h
      | some x =>
        obtain ⟨⟨pre_t, sub_t⟩, post_t⟩ := x
        simp only [hs, option_ub, Bind.bind, Pure.pure] at h
        split at h
        · rename_i q elts
          cases he : split [] z elts with
          | none => simp [he] at h
          | some y =>
            obtain ⟨⟨pre, sub⟩, post⟩ := y
            simp only [he] at h
            exact ptrs_struct (Equiv.Sim.InstrF3.split_mem he).1 (extractvalue_ptrs zs _ _ _ h k hk)
        · exact absurd (extractvalue_ptrs zs _ _ _ h k hk) not_ptrs_poison
        · cases h
    · simp only [extract_value, option_ub, Bind.bind, Pure.pure] at h
      split at h
      · rename_i elts
        cases he : split [] z elts with
        | none => simp [he] at h
        | some y =>
          obtain ⟨⟨pre, sub⟩, post⟩ := y
          simp only [he] at h
          exact ptrs_arr (Equiv.Sim.InstrF3.split_mem he).1 (extractvalue_ptrs zs _ _ _ h k hk)
      · exact absurd (extractvalue_ptrs zs _ _ _ h k hk) not_ptrs_poison
      · cases h
    · simp [extract_value] at h

/-- **`insertvalue` at deep pointers (`dvPtrsDeep`)** (`RelF4.insertvalue_aids` at `dvPtrsDeep`). -/
theorem insertvalue_ptrs : ∀ (zs : List Z) (dt : dtyp) (v e r : dvalue),
    insert_value dt v e zs = .raise_ret r → ∀ k ∈ dvPtrsDeep r, k ∈ dvPtrsDeep v ∨ k ∈ dvPtrsDeep e
  | [], dt, v, e, r, h, k, hk => by simp only [insert_value] at h; cases h; exact .inr hk
  | z :: zs, dt, v, e, r, h, k, hk => by
    rcases dt with b | ⟨pk, ts⟩ | ⟨_ | _, sz, t⟩
    · simp [insert_value] at h
    · simp only [insert_value] at h
      obtain ⟨⟨⟨pre_t, sub_t⟩, post_t⟩, hs, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
      have hs := Equiv.Sim.InstrF3.option_ub_inv hs
      dsimp only at h
      split at h
      · rename_i q elts
        obtain ⟨⟨⟨pre, sub⟩, post⟩, he, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        have he := Equiv.Sim.InstrF3.split_mem (Equiv.Sim.InstrF3.option_ub_inv he)
        obtain ⟨mf, hm, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        cases h
        obtain ⟨w, hw, hkw⟩ := ptrs_canon hk
        rcases mem_append3 hw with hw | rfl | hw
        · exact .inl (ptrs_struct (he.2.1 _ hw) hkw)
        · rcases insertvalue_ptrs zs _ _ _ _ hm k hkw with h' | h'
          · exact .inl (ptrs_struct he.1 h')
          · exact .inr h'
        · exact .inl (ptrs_struct (he.2.2 _ hw) hkw)
      · obtain ⟨mf, hm, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        cases h
        obtain ⟨w, hw, hkw⟩ := ptrs_canon hk
        rcases mem_append3 hw with hw | rfl | hw
        · exact absurd hkw (not_ptrs_map_poison hw)
        · rcases insertvalue_ptrs zs _ _ _ _ hm k hkw with h' | h'
          · exact absurd h' not_ptrs_poison
          · exact .inr h'
        · exact absurd hkw (not_ptrs_map_poison hw)
      · cases h
    · simp only [insert_value] at h
      split at h
      · rename_i elts
        obtain ⟨⟨⟨pre, sub⟩, post⟩, he, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        have he := Equiv.Sim.InstrF3.split_mem (Equiv.Sim.InstrF3.option_ub_inv he)
        obtain ⟨mf, hm, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        cases h
        obtain ⟨w, hw, hkw⟩ := ptrs_canon hk
        rcases mem_append3 hw with hw | rfl | hw
        · exact .inl (ptrs_arr (he.2.1 _ hw) hkw)
        · rcases insertvalue_ptrs zs _ _ _ _ hm k hkw with h' | h'
          · exact .inl (ptrs_arr he.1 h')
          · exact .inr h'
        · exact .inl (ptrs_arr (he.2.2 _ hw) hkw)
      · obtain ⟨⟨pre, post⟩, _, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        obtain ⟨mf, hm, h⟩ := Equiv.Sim.InstrF3.EOU_bind_inv h
        cases h
        obtain ⟨w, hw, hkw⟩ := ptrs_canon hk
        rcases mem_append3 hw with hw | rfl | hw
        · exact absurd hkw (not_ptrs_repeatN hw)
        · rcases insertvalue_ptrs zs _ _ _ _ hm k hkw with h' | h'
          · exact absurd h' not_ptrs_poison
          · exact .inr h'
        · exact absurd hkw (not_ptrs_repeatN hw)
      · cases h
    · simp [insert_value] at h

/-- **`extractelement` at deep pointers (`dvPtrsDeep`)** (`RelF4.extractelement_aids` at `dvPtrsDeep`). -/
theorem extractelement_ptrs {v i r : dvalue} (h : extract_element v i = .raise_ret r) :
    ∀ k ∈ dvPtrsDeep r, k ∈ dvPtrsDeep v := by
  intro k hk
  unfold extract_element at h
  split at h
  · cases h; exact absurd hk not_ptrs_Poison
  · split at h
    · split at h
      · cases h; exact absurd hk not_ptrs_Poison
      · cases h; exact ptrs_arr (split_acc_mem (by assumption)).1 hk
    · split at h
      · cases h; exact absurd hk not_ptrs_Poison
      · cases h
  · cases h; exact absurd hk not_ptrs_Poison
  · cases h

theorem ins_list_ptrs {l pre post : List dvalue} {z : Z} {d e w : dvalue} {k : VPtr}
    (hs : split_acc z l = some ((pre, d), post)) (hw : w ∈ pre ++ ([e] ++ post))
    (hk : k ∈ dvPtrsDeep w) : (∃ x ∈ l, k ∈ dvPtrsDeep x) ∨ k ∈ dvPtrsDeep e := by
  obtain ⟨-, h2, h3⟩ := split_acc_mem hs
  rcases mem_append3 hw with hw | rfl | hw
  · exact .inl ⟨w, h2 w hw, hk⟩
  · exact .inr hk
  · exact .inl ⟨w, h3 w hw, hk⟩

/-- **`insertelement` at deep pointers (`dvPtrsDeep`)** (`RelF4.insertelement_aids` at `dvPtrsDeep`). -/
theorem insertelement_ptrs {dt : dtyp} {v e i r : dvalue} (h : insert_element dt v e i = .raise_ret r) :
    ∀ k ∈ dvPtrsDeep r, k ∈ dvPtrsDeep v ∨ k ∈ dvPtrsDeep e := by
  intro k hk
  unfold insert_element at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; exact absurd hk not_ptrs_Poison
        · cases h
          obtain ⟨w, hw, hk⟩ := ptrs_canon hk
          rcases ins_list_ptrs (by assumption) hw hk with ⟨x, hx, hxk⟩ | h
          · exact .inl (ptrs_arr hx hxk)
          · exact .inr h
      · split at h
        · cases h; exact absurd hk not_ptrs_Poison
        · cases h
    · split at h
      · dsimp only at h
        split at h
        · cases h; exact absurd hk not_ptrs_Poison
        · cases h
          obtain ⟨w, hw, hk⟩ := ptrs_canon hk
          rcases ins_list_ptrs (by assumption) hw hk with ⟨x, hx, hxk⟩ | h
          · exact absurd hxk (not_ptrs_replicate_Poison hx)
          · exact .inr h
      · split at h
        · cases h; exact absurd hk not_ptrs_Poison
        · cases h
    · cases h
  · cases h

theorem gep_ptrs {fl : gep_flags} {dt : dtyp} {vp r : dvalue} {vs : List dvalue}
    (h : Vellvm.Semantics.Operations.Gep.eval_gep fl dt vp vs = raise_ret r)
    (hvp : ∀ q ∈ dvPtrsDeep vp, q.2 ≠ none) : ∀ k ∈ dvPtrsDeep r, k.2 ≠ none := by
  intro k hk
  cases vp with
  | DVALUE_Base b =>
    cases b with
    | DVALUE_Pointer a =>
      obtain ⟨a1, a2⟩ := a
      rcases Equiv.Sim.InstrF3.eval_gep_prov (a := (a1, a2)) h with rfl | ⟨a', rfl⟩
      · cases hk
      · simp only [dvPtrsDeep, Equiv.Ops.vptr, List.mem_singleton] at hk
        subst hk; exact hvp (a1, a2) (by simp [dvPtrsDeep, Equiv.Ops.vptr])
    | DVALUE_Poison =>
      simp only [Vellvm.Semantics.Operations.Gep.eval_gep] at h; cases h; cases hk
    | _ => simp [Vellvm.Semantics.Operations.Gep.eval_gep] at h <;> cases h
  | _ => simp [Vellvm.Semantics.Operations.Gep.eval_gep] at h <;> cases h

section Impure
open Vellvm.Semantics.Handlers.Memory

/-- `ptrtoint`/`ptrtoaddr` at a base value give an integer or poison. (`inttoptr` is excluded: it
gives Vellvm's `wildcard_prov`.) -/
theorem convert_impure_base_ptrs (c : impure_conversion) (hc : c ≠ Inttoptr) (t1 : dtyp_base)
    (x : dvalue_base) (t2 : dtyp_base) (s s' : Equiv.Bridge.VState) (r : dvalue_base)
    (h : Equiv.Ops.runMemE (convert_impure_base c t1 x t2) s = raise_ret (s', r)) :
    dvPtrsDeep (DVALUE_Base r) = [] := by
  cases c with
  | Inttoptr => exact absurd rfl hc
  | Ptrtoint | Ptrtoaddr =>
    simp only [convert_impure_base] at h
    split at h
    · rw [Equiv.Ops.runMemE_lift] at h
      obtain ⟨_, hq, h⟩ := eou_map_ret h; cases h; cases hq; rfl
    · rw [Equiv.Ops.runMemE_lift] at h
      obtain ⟨_, hq, h⟩ := eou_map_ret h; cases h
      simp only [coerce_integer_to_int] at hq
      obtain ⟨_, -, hq⟩ := eou_bind_ret hq; cases hq; rfl
    · rw [Equiv.Ops.runMemE_lift] at h
      obtain ⟨_, hq, h⟩ := eou_map_ret h; cases h; cases hq; rfl
    · rw [Equiv.Ops.runMemE_lift] at h
      obtain ⟨_, hq, h⟩ := eou_map_ret h; cases h; cases hq; rfl
    · cases h
  | Addrspacecast => cases h

theorem convert_impure_ptrs (c : impure_conversion) (hc : c ≠ Inttoptr) (t t' : dtyp) (v : dvalue)
    (s s' : Equiv.Bridge.VState) (r : dvalue)
    (h : Equiv.Ops.runMemE (convert_impure c t v t') s = raise_ret (s', r)) :
    dvPtrsDeep r = [] := by
  unfold convert_impure at h
  split at h
  · split at h
    · rw [Equiv.Ops.AllocaAux.runMemE_bind'] at h
      obtain ⟨⟨s1, _⟩, -, h⟩ := eou_bind_ret h
      dsimp only at h
      rw [Equiv.Ops.AllocaAux.runMemE_bind'] at h
      obtain ⟨⟨s2, vals⟩, hl, h⟩ := eou_bind_ret h
      dsimp only at h
      rw [Equiv.Ops.AllocaAux.runMemE_pure] at h; cases h
      refine ptrs_canon_base fun b hb => ?_
      obtain ⟨e, -, s0, s3, he⟩ := runMemE_map_monad_mem _ _ _ _ _ hl b hb
      exact convert_impure_base_ptrs c hc _ _ _ _ _ b he
    all_goals cases h
  · split at h
    · split at h
      · rw [runMemE_map] at h
        obtain ⟨⟨s1, b⟩, hb, h⟩ := eou_map_ret h; cases h
        exact convert_impure_base_ptrs c hc _ _ _ _ _ b hb
      · cases h
    · cases h
end Impure

end Results

/-! ## 2. The arms -/

section Arms
open Equiv.FragX Equiv.Fragment Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.TypToDtyp

/-- **The arm at one operation**: at a reached head `%id = op` of an F6a program, at a position with
no wildcard pointer, a run of `op` gives a value with no provenance-`none` pointer at any depth. -/
def OpNWAt (p : Equiv.Fragment.Prog) (op : exp dtyp) : Prop :=
  ∀ (F : FTab) (x : VPos) (id : raw_id) (md : List (metadata dtyp)) (c : code dtyp)
    (s' : FusedS) (v : dvalue),
    InF6a p → Reach6 p F x → NoWildProv6 x →
    x.top.code = ((IId id, INSTR_Op op), md) :: c →
    RunsTo F (denote_exp' none op) x.st v s' →
    ∀ k ∈ dvPtrsDeep v, k.2 ≠ none

/-- **An operand's sub-run** gives a value with no wildcard pointer: the operand is an F5 atom
(`opd_atomD5`), so `nw_atom5` applies. -/
theorem nw_of_opd {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {id : raw_id} {op : exp dtyp}
    {md : List (metadata dtyp)} {c : code dtyp} (hp : InF6a p) (hx : Reach6 p F x)
    (hN : NoWildProv6 x) (hc : x.top.code = ((IId id, INSTR_Op op), md) :: c)
    {o : dtyp × exp dtyp} (ho : o ∈ Equiv.Corr.opOpdsD op) {s1 : FusedS} {w : dvalue}
    (hr : TauTo (VRun (mcfg_ctx F) (denote_exp' (some o.1) o.2) x.st) (Ret (s1, w)))
    {k : VPtr} (hk : k ∈ dvPtrsDeep w) : k.2 ≠ none :=
  nw_atom5 _ _ x hN.1 hN.2.2 o.1 o.2 (opd_atomD5 hp.1 hx hc ho) s1 w hr k hk

variable {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos} {id : raw_id} {md : List (metadata dtyp)}
  {c : code dtyp} {s' : FusedS} {v : dvalue} {y : VPos}

/-- **The pure-conversion arm**: the result has no deep pointers. -/
theorem opNW_convPure {cv : pure_conversion} {t t' : dtyp} {a : exp dtyp}
    (_hp : InF6a p) (_hx : Equiv.Whole.F6.Reach6 p F x) (_hN : NoWildProv6 x)
    (_hc : x.top.code = ((IId id, INSTR_Op (OP_Conversion (CONV_Pure cv) t a t')), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_Conversion (CONV_Pure cv) t a t')) x.st v s') :
    ∀ k ∈ dvPtrsDeep v, k.2 ≠ none := by
  intro k hk
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_conv] at hev
  obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
  obtain ⟨he, -⟩ := vrun_eou_ret h2
  rw [convert_pure_ptrs _ _ _ _ _ he] at hk; cases hk

/-- **The `getelementptr` arm**: the result is poison or a pointer with the base's provenance (`InstrF3.eval_gep_prov`). -/
theorem opNW_gep {fl : gep_flags} {dt dt2 : dtyp} {e : exp dtyp} {idxs : List (dtyp × exp dtyp)}
    (hp : InF6a p) (hx : Equiv.Whole.F6.Reach6 p F x) (hN : NoWildProv6 x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_GetElementPtr fl dt (dt2, e) idxs)), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_GetElementPtr fl dt (dt2, e) idxs)) x.st v s') :
    ∀ k ∈ dvPtrsDeep v, k.2 ≠ none := by
  intro k hk
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.InstrF3.denote_exp'_gep] at hev
  obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
  obtain ⟨s3, vs, -, h4⟩ := vrun_bind_ret h2
  obtain ⟨he, -⟩ := vrun_eou_ret h4
  exact gep_ptrs he (fun q hq => nw_of_opd hp hx hN hc (o := (dt2, e)) (by simp [Equiv.Corr.opOpdsD]) h1 hq) k hk

/-- **The `bitcast` arm**: F6's `bitcast` is F5's scalar `fpBitcast`, so the result is
deserialised at `i32`/`i64`/`float`/`double` and has no deep pointers. -/
theorem opNW_bitcast {t t' : dtyp} {a : exp dtyp}
    (hp : InF6a p) (hx : Equiv.Whole.F6.Reach6 p F x) (_hN : NoWildProv6 x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_Conversion CONV_Bitcast t a t')), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_Conversion CONV_Bitcast t a t')) x.st v s') :
    ∀ k ∈ dvPtrsDeep v, k.2 ≠ none := by
  intro k hk
  obtain ⟨_, _, _, _, hX, he⟩ := head_instrX hp.1 hx hc
  have hF := bitcast_of_instrX hX he
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.VInstrFloat.denote_exp'_bitcast] at hev
  obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
  obtain ⟨hb, -⟩ := vrun_eou_ret h2
  rw [bitcastV_ptrs hF hb] at hk; cases hk

/-- **The impure-conversion arm**: F6a has no `inttoptr` head (`noIntToPtr_lower`), and
`ptrtoint`/`ptrtoaddr` give an integer or poison, with no pointer. -/
theorem opNW_convImpure {ct : impure_conversion} {t t' : dtyp} {a : exp dtyp}
    (hp : InF6a p) (hx : Equiv.Whole.F6.Reach6 p F x) (_hN : NoWildProv6 x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_Conversion (CONV_Impure ct) t a t')), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_Conversion (CONV_Impure ct) t a t')) x.st v s') :
    ∀ k ∈ dvPtrsDeep v, k.2 ≠ none := by
  intro k hk
  have hct : ct ≠ Inttoptr := by
    rintro rfl
    obtain ⟨d, hd, b, hb, hi⟩ :=
      Equiv.Whole.CallPremState.Reach4.head_mem (Equiv.Whole.F6.reach4_of_reach6 hx) hc
    exact noIntToPtr_lower hp.2 hd hb hi
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.InstrF6Ptr.denote_exp'_convImpure] at hev
  obtain ⟨s2, a1, -, h2⟩ := vrun_bind_ret hev
  rw [Equiv.Whole.RunHypF3.VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h2
  generalize hR : Equiv.Ops.runMemE (handle_memoryM (Conv ct t a1 t')) s2.1 = R at h2
  cases R with
  | raise_ret q =>
    obtain ⟨σ', w⟩ := q
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, Equiv.Sim.VInstr.VRun_ret] at h2
    cases Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv
      (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv h2)))
    rw [convert_impure_ptrs ct hct t t' a1 _ _ _ hR] at hk; cases hk
  | _ =>
    simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast',
      ITree.trigger, bind_vis, bind_bind] at h2
    exact (Equiv.Whole.RunHypF3.TauTo.not_vis_ret h2).elim


/-- **The `extractvalue` arm.** -/
theorem opNW_extractvalue {ty : dtyp} {y : exp dtyp} {idxs : List int_syntax}
    (hp : InF6a p) (hx : Equiv.Whole.F6.Reach6 p F x) (hN : NoWildProv6 x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_ExtractValue (ty, y) idxs)), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_ExtractValue (ty, y) idxs)) x.st v s') :
    ∀ k ∈ dvPtrsDeep v, k.2 ≠ none := by
  intro k hk
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_extractvalue] at hev
  obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
  obtain ⟨he, -⟩ := vrun_eou_ret h2
  exact nw_of_opd hp hx hN hc (o := (ty, y)) (by simp [Equiv.Corr.opOpdsD]) h1
    (extractvalue_ptrs _ _ _ _ he k hk)

/-- **The `insertvalue` arm.** -/
theorem opNW_insertvalue {ty te : dtyp} {y e : exp dtyp} {idxs : List int_syntax}
    (hp : InF6a p) (hx : Equiv.Whole.F6.Reach6 p F x) (hN : NoWildProv6 x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_InsertValue (ty, y) (te, e) idxs)), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_InsertValue (ty, y) (te, e) idxs)) x.st v s') :
    ∀ k ∈ dvPtrsDeep v, k.2 ≠ none := by
  intro k hk
  have hoy : (ty, y) ∈ Equiv.Corr.opOpdsD (OP_InsertValue (ty, y) (te, e) idxs) := by
    simp [Equiv.Corr.opOpdsD]
  have hoe : (te, e) ∈ Equiv.Corr.opOpdsD (OP_InsertValue (ty, y) (te, e) idxs) := by
    simp [Equiv.Corr.opOpdsD]
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_insertvalue] at hev
  obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
  have e1 := keepS_atom5 _ _ _ _ (opd_atomD5 hp.1 hx hc hoy) _ _ _ h1; subst e1
  obtain ⟨s3, e1, h3, h4⟩ := vrun_bind_ret h2
  obtain ⟨he, -⟩ := vrun_eou_ret h4
  rcases insertvalue_ptrs _ _ _ _ _ he k hk with h | h
  · exact nw_of_opd hp hx hN hc hoy h1 h
  · exact nw_of_opd hp hx hN hc hoe h3 h

/-- **The `extractelement` arm.** -/
theorem opNW_extractelement {ty ti : dtyp} {y i : exp dtyp}
    (hp : InF6a p) (hx : Equiv.Whole.F6.Reach6 p F x) (hN : NoWildProv6 x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_ExtractElement (ty, y) (ti, i))), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_ExtractElement (ty, y) (ti, i))) x.st v s') :
    ∀ k ∈ dvPtrsDeep v, k.2 ≠ none := by
  intro k hk
  have hoy : (ty, y) ∈ Equiv.Corr.opOpdsD (OP_ExtractElement (ty, y) (ti, i)) := by
    simp [Equiv.Corr.opOpdsD]
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_extractelement] at hev
  obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
  obtain ⟨s3, i1, h3, h4⟩ := vrun_bind_ret h2
  obtain ⟨he, -⟩ := vrun_eou_ret h4
  exact nw_of_opd hp hx hN hc hoy h1 (extractelement_ptrs he k hk)

/-- **The `insertelement` arm.** -/
theorem opNW_insertelement {ty te ti : dtyp} {y e i : exp dtyp}
    (hp : InF6a p) (hx : Equiv.Whole.F6.Reach6 p F x) (hN : NoWildProv6 x)
    (hc : x.top.code = ((IId id, INSTR_Op (OP_InsertElement (ty, y) (te, e) (ti, i))), md) :: c)
    (hr : RunsTo F (denote_exp' none (OP_InsertElement (ty, y) (te, e) (ti, i))) x.st v s') :
    ∀ k ∈ dvPtrsDeep v, k.2 ≠ none := by
  intro k hk
  have hoy : (ty, y) ∈ Equiv.Corr.opOpdsD (OP_InsertElement (ty, y) (te, e) (ti, i)) := by
    simp [Equiv.Corr.opOpdsD]
  have hoe : (te, e) ∈ Equiv.Corr.opOpdsD (OP_InsertElement (ty, y) (te, e) (ti, i)) := by
    simp [Equiv.Corr.opOpdsD]
  have hev := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_insertelement] at hev
  obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
  have e1 := keepS_atom5 _ _ _ _ (opd_atomD5 hp.1 hx hc hoy) _ _ _ h1; subst e1
  obtain ⟨s3, e1, h3, h4⟩ := vrun_bind_ret h2
  obtain ⟨s4, eb, h5, h6⟩ := vrun_bind_ret h4
  obtain ⟨hb, -⟩ := vrun_eou_ret h5
  obtain ⟨s5, i1, h7, h8⟩ := vrun_bind_ret h6
  obtain ⟨he, -⟩ := vrun_eou_ret h8
  have hbe : DVALUE_Base eb = e1 := by
    unfold dvalue_to_dvalue_base at hb; split at hb <;> cases hb; rfl
  rcases insertelement_ptrs he k hk with h | h
  · exact nw_of_opd hp hx hN hc hoy h1 h
  · rw [hbe] at h
    exact nw_of_opd hp hx hN hc hoe h3 h

/-- **An operation that no F6 head lowers to has `OpNWAt` vacuously.** -/
theorem opNWAt_of_not_head {p : Equiv.Fragment.Prog} {op : exp dtyp}
    (h : ∀ (id0 : instr_id) (op0 : exp typ) (ha : Bool),
      op = ft_exp (typ_to_dtyp (List.flatMap type_defs_of (resolve_module_refs p))) op0 →
      instrX 6 false (Equiv.Corr.FactsF6.envOf p) ha (id0, INSTR_Op op0) = true → False) :
    OpNWAt p op := by
  intro F x id md c s' v hp hx _ hc _ k _
  obtain ⟨id0, op0, ha, hop, hX⟩ := head_opX6 hp.1 hx hc
  exact (h id0 op0 ha hop hX).elim

/-- **`add`/`sub`/`mul`/shifts/bitwise**: an integer operation's value has no deep pointers
(`eval_iop_ptrs`). -/
theorem opNWAt_ibinop {p : Equiv.Fragment.Prog} (iop : ibinop) (t : dtyp) (a b : exp dtyp) :
    OpNWAt p (OP_IBinop iop t a b) := by
  intro F x id md c s' v hp hx hN hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_ibinop] at h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨hv, -⟩ := vrun_eou_ret h
  rw [eval_iop_ptrs _ _ _ _ _ hv] at hk; cases hk

/-- **`icmp`**: the value is an `i1` (or a vector of them), with no deep pointers (`eval_icmp_ptrs`). -/
theorem opNWAt_icmp {p : Equiv.Fragment.Prog} (ss : Bool) (cmp : icmp) (t : dtyp)
    (a b : exp dtyp) : OpNWAt p (OP_ICmp ss cmp t a b) := by
  intro F x id md c s' v hp hx hN hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_icmp] at h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨hv, -⟩ := vrun_eou_ret h
  rw [eval_icmp_ptrs _ _ _ _ _ _ hv] at hk; cases hk

/-- **`fadd`/`fsub`/...**: a float value has no deep pointers (`eval_fop_ptrs`). -/
theorem opNWAt_fbinop {p : Equiv.Fragment.Prog} (fop : fbinop) (fm : List fast_math)
    (t : dtyp) (a b : exp dtyp) : OpNWAt p (OP_FBinop fop fm t a b) := by
  intro F x id md c s' v hp hx hN hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.VInstrFloat.denote_exp'_fbinop] at h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨hv, -⟩ := vrun_eou_ret h
  rw [eval_fop_ptrs _ _ _ _ _ hv] at hk; cases hk

/-- **`fneg`**: a float value has no deep pointers (`eval_fneg_ptrs`). -/
theorem opNWAt_fneg {p : Equiv.Fragment.Prog} (fl : List fast_math) (a : dtyp × exp dtyp) :
    OpNWAt p (OP_Fneg fl a) := by
  obtain ⟨t, a⟩ := a
  intro F x id md c s' v hp hx hN hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.VInstrFloat.denote_exp'_fneg] at h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨hv, -⟩ := vrun_eou_ret h
  rw [eval_fneg_ptrs _ _ _ hv] at hk; cases hk

/-- **`fcmp`**: the value is an `i1` (or a vector of them) (`eval_fcmp_ptrs`). -/
theorem opNWAt_fcmp {p : Equiv.Fragment.Prog} (cmp : fcmp) (fm : List fast_math) (t : dtyp)
    (a b : exp dtyp) : OpNWAt p (OP_FCmp cmp fm t a b) := by
  intro F x id md c s' v hp hx hN hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.VInstrFloat.denote_exp'_fcmp] at h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨hv, -⟩ := vrun_eou_ret h
  rw [eval_fcmp_ptrs _ _ _ _ _ hv] at hk; cases hk

/-- **`select`**: the value's deep pointers are those of the chosen operand, the second or third
(`select_ptrs`). -/
theorem opNWAt_select {p : Equiv.Fragment.Prog} (fm : List fast_math)
    (c a b : dtyp × exp dtyp) : OpNWAt p (OP_Select fm c a b) := by
  obtain ⟨tc, ec⟩ := c; obtain ⟨ta, ea⟩ := a; obtain ⟨tb, eb⟩ := b
  intro F x id md c s' v hp hx hN hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_select] at h
  have hoc : (tc, ec) ∈ Equiv.Corr.opOpdsD (OP_Select fm (tc, ec) (ta, ea) (tb, eb)) := by
    simp [Equiv.Corr.opOpdsD]
  have hoa : (ta, ea) ∈ Equiv.Corr.opOpdsD (OP_Select fm (tc, ec) (ta, ea) (tb, eb)) := by
    simp [Equiv.Corr.opOpdsD]
  have hob : (tb, eb) ∈ Equiv.Corr.opOpdsD (OP_Select fm (tc, ec) (ta, ea) (tb, eb)) := by
    simp [Equiv.Corr.opOpdsD]
  obtain ⟨s2, c1, h1, h2⟩ := vrun_bind_ret h
  have e1 := keepS_atom5 (mcfg_ctx F) _ tc ec (opd_atomD5 hp.1 hx hc hoc) _ _ _ h1; subst e1
  obtain ⟨s3, y1, h3, h4⟩ := vrun_bind_ret h2
  have e2 := keepS_atom5 (mcfg_ctx F) _ ta ea (opd_atomD5 hp.1 hx hc hoa) _ _ _ h3; subst e2
  obtain ⟨s4, z1, h5, h6⟩ := vrun_bind_ret h4
  obtain ⟨hv, -⟩ := vrun_eou_ret h6
  rcases select_ptrs hv k hk with hk | hk
  · exact nw_of_opd hp hx hN hc hoa h3 hk
  · exact nw_of_opd hp hx hN hc hob h5 hk

/-- **`shufflevector`**: the result's lanes are lanes of the two vector operands
(`shuffle_ptrs`). -/
theorem opNWAt_shuffle {p : Equiv.Fragment.Prog} (a b m : dtyp × exp dtyp) :
    OpNWAt p (OP_ShuffleVector a b m) := by
  obtain ⟨ta, ea⟩ := a; obtain ⟨tb, eb⟩ := b; obtain ⟨tm, em⟩ := m
  intro F x id md c s' v hp hx hN hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.InstrF2.denote_exp'_shuffle] at h
  have hoa : (ta, ea) ∈ Equiv.Corr.opOpdsD (OP_ShuffleVector (ta, ea) (tb, eb) (tm, em)) := by
    simp [Equiv.Corr.opOpdsD]
  have hob : (tb, eb) ∈ Equiv.Corr.opOpdsD (OP_ShuffleVector (ta, ea) (tb, eb) (tm, em)) := by
    simp [Equiv.Corr.opOpdsD]
  obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret h
  have e1 := keepS_atom5 (mcfg_ctx F) _ ta ea (opd_atomD5 hp.1 hx hc hoa) _ _ _ h1; subst e1
  obtain ⟨s3, z1, h3, h4⟩ := vrun_bind_ret h2
  obtain ⟨s4, m1, -, h6⟩ := vrun_bind_ret h4
  obtain ⟨hv, -⟩ := vrun_eou_ret h6
  rcases shuffle_ptrs hv k hk with hk | hk
  · exact nw_of_opd hp hx hN hc hoa h1 hk
  · exact nw_of_opd hp hx hN hc hob h3 hk

/-- **`freeze`** is not an F6 operation (`InF6` has `fr = false`), so no reached head is a
`freeze`; the arm is vacuous. -/
theorem opNWAt_freeze {p : Equiv.Fragment.Prog} (a : dtyp × exp dtyp) :
    OpNWAt p (OP_Freeze a) := by
  refine opNWAt_of_not_head fun id0 op0 ha hop hX => ?_
  cases op0 <;> simp [ft_exp] at hop
  cases id0 <;> simp [instrX, instrOk, opOk, opX, opF2, opF3, opF5, opF6, instrF3] at hX

/-- **splat** is not an F6 operation (`FragmentX.opX` has no splat arm); the arm is vacuous. -/
theorem opNWAt_splat {p : Equiv.Fragment.Prog} (a : dtyp × exp dtyp) :
    OpNWAt p (EXP_Splat a) := by
  refine opNWAt_of_not_head fun id0 op0 ha hop hX => ?_
  cases op0 <;> simp [ft_exp] at hop
  cases id0 <;> simp [instrX, instrOk, opOk, opX, opF2, opF3, opF5, opF6, instrF3] at hX

/-! ### The aggregate arms in `OpNWAt` form

The arms (`opNW_extractvalue` …) are below, in the unbundled `hp hx hN hc hr` form; these
wrappers only re-bundle the binders. -/

theorem opNWAt_extractvalue {p : Equiv.Fragment.Prog} (a : dtyp × exp dtyp)
    (idxs : List int_syntax) : OpNWAt p (OP_ExtractValue a idxs) := by
  obtain ⟨ty, y⟩ := a
  exact fun _ _ _ _ _ _ _ hp hx hN hc hr => opNW_extractvalue hp hx hN hc hr

theorem opNWAt_insertvalue {p : Equiv.Fragment.Prog} (a b : dtyp × exp dtyp)
    (idxs : List int_syntax) : OpNWAt p (OP_InsertValue a b idxs) := by
  obtain ⟨ty, y⟩ := a; obtain ⟨te, e⟩ := b
  exact fun _ _ _ _ _ _ _ hp hx hN hc hr => opNW_insertvalue hp hx hN hc hr

theorem opNWAt_extractelement {p : Equiv.Fragment.Prog} (a b : dtyp × exp dtyp) :
    OpNWAt p (OP_ExtractElement a b) := by
  obtain ⟨ty, y⟩ := a; obtain ⟨ti, i⟩ := b
  exact fun _ _ _ _ _ _ _ hp hx hN hc hr => opNW_extractelement hp hx hN hc hr

theorem opNWAt_insertelement {p : Equiv.Fragment.Prog} (a b c : dtyp × exp dtyp) :
    OpNWAt p (OP_InsertElement a b c) := by
  obtain ⟨ty, y⟩ := a; obtain ⟨te, e⟩ := b; obtain ⟨ti, i⟩ := c
  exact fun _ _ _ _ _ _ _ hp hx hN hc hr => opNW_insertelement hp hx hN hc hr

/-! ### The conversion and `getelementptr` arms in `OpNWAt` form

The arms (`opNW_convPure`, `opNW_bitcast`, `opNW_convImpure`, `opNW_gep`) are below, in the same
unbundled form; the conversion wrapper splits on the conversion kind. -/

theorem opNWAt_conv {p : Equiv.Fragment.Prog} (cv : conversion_type) (t : dtyp) (a : exp dtyp)
    (t' : dtyp) : OpNWAt p (OP_Conversion cv t a t') := by
  cases cv with
  | CONV_Bitcast => exact fun _ _ _ _ _ _ _ hp hx hN hc hr => opNW_bitcast hp hx hN hc hr
  | CONV_Pure c => exact fun _ _ _ _ _ _ _ hp hx hN hc hr => opNW_convPure hp hx hN hc hr
  | CONV_Impure c => exact fun _ _ _ _ _ _ _ hp hx hN hc hr => opNW_convImpure hp hx hN hc hr

theorem opNWAt_gep {p : Equiv.Fragment.Prog} (fl : gep_flags) (dt : dtyp) (a : dtyp × exp dtyp)
    (idxs : List (dtyp × exp dtyp)) : OpNWAt p (OP_GetElementPtr fl dt a idxs) := by
  obtain ⟨dt2, e⟩ := a
  exact fun _ _ _ _ _ _ _ hp hx hN hc hr => opNW_gep hp hx hN hc hr

/-- **Assembly**: at a reached `%id = op` head of an F6a program, under `NoWildProv6`, the value
of `op` has no provenance-`none` pointer at any depth. Cases on `op`: the arms above; the other
expressions (constants, identifiers, aggregate literals) are not F6 operations, so no reached head
is one of them. -/
theorem opNW {p : Equiv.Fragment.Prog} (op : exp dtyp) : OpNWAt p op := by
  cases op with
  | OP_IBinop iop t a b => exact opNWAt_ibinop iop t a b
  | OP_ICmp ss cmp t a b => exact opNWAt_icmp ss cmp t a b
  | OP_FBinop fop fm t a b => exact opNWAt_fbinop fop fm t a b
  | OP_Fneg fl a => exact opNWAt_fneg fl a
  | OP_FCmp cmp fm t a b => exact opNWAt_fcmp cmp fm t a b
  | OP_Select fm c a b => exact opNWAt_select fm c a b
  | OP_ShuffleVector a b m => exact opNWAt_shuffle a b m
  | OP_Freeze a => exact opNWAt_freeze a
  | EXP_Splat a => exact opNWAt_splat a
  | OP_Conversion cv t a t' => exact opNWAt_conv cv t a t'
  | OP_GetElementPtr fl dt a idxs => exact opNWAt_gep fl dt a idxs
  | OP_ExtractValue a idxs => exact opNWAt_extractvalue a idxs
  | OP_InsertValue a b idxs => exact opNWAt_insertvalue a b idxs
  | OP_ExtractElement a b => exact opNWAt_extractelement a b
  | OP_InsertElement a b c => exact opNWAt_insertelement a b c
  | _ =>
    refine opNWAt_of_not_head fun id0 op0 ha hop hX => ?_
    cases op0 <;> simp [ft_exp] at hop
    all_goals cases id0 <;> simp [instrX, instrOk, opOk, opX, opF2, opF3, opF5, opF6, instrF3] at hX

/-- **`%id = op`** keeps the locals clause: the step's run of `op` keeps the state
(`OpRunsToF6.op_step_run`), and its value has no wildcard pointer (`opNW`); the other locals are
kept (`ArgvSealedStepF6.locals_op`'s route). -/
theorem locals_op (hH : NWHyps p F x) (hxy : VStep6 (lower p) F x y) {id : raw_id}
    {op : exp dtyp} {md : List (metadata dtyp)} {c : code dtyp}
    (hcode : x.top.code = ((.IId id, INSTR_Op op), md) :: c) : LocalsNW y := by
  obtain ⟨hrun, htop, hcal⟩ := Equiv.Whole.OpRunsToF6.vstep6_op hxy hcode
  obtain ⟨v, hR, hy⟩ := Equiv.Whole.OpRunsToF6.op_step_run hH.inF6 hH.reach hcode hrun
  have hv := opNW op F x id md c x.st v hH.inF6a hH.reach hH.inv hcode hR
  refine localsNW_top (by rw [htop]) hcal (fun z w hz => ?_) hH.inv.1
  rw [hy, locals_withLocals, Equiv.Sim.RMLaw.lookup_add] at hz
  split at hz
  · cases hz; exact .inl hv
  · exact .inr hz

end Arms

/-! ## 3. Rule 6: the `inttoptr` exclusion is load-bearing

Without `hc : c ≠ Inttoptr`, `convert_impure_ptrs` is false: Vellvm's `inttoptr` of the integer
`4098` gives the pointer `(4098, none)` (`wildcard_prov`, Memory.lean:169), a provenance-`none`
pointer of the result. So the `inttoptr` arm of `opNW` needs F6a's `noIntToPtr` (through
`noIntToPtr_lower`), and no premise about the operands could replace it. -/

theorem convert_inttoptr_wild_mut (s : Equiv.Bridge.VState) :
    ∃ r, Equiv.Ops.runMemE (convert_impure Inttoptr (DTYPE_I 64)
        (DVALUE_Base (DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 4098))) DTYPE_Pointer) s =
        .raise_ret (s, r) ∧ ∃ q ∈ dvPtrsDeep r, q.2 = none :=
  ⟨_, rfl, _, List.mem_singleton_self _, rfl⟩

end Equiv.Whole.F6FullNoInbF6a
