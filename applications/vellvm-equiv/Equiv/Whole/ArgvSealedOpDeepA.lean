import Equiv.Whole.ArgvSealedOpDeep
import Equiv.Whole.ArgvSealedOpDeepC
import Equiv.Whole.ArgvSealedOpDeepB

/-!
# `OpDeepAids`' arithmetic, comparison, `select`, `shufflevector`,
`freeze` and splat arms, and the assembly

`ArgvSealedPremsF6.OpDeepAids` is split by operation:
* this file: `opDeepAids_ibinop`, `_icmp`, `_fbinop`, `_fneg`, `_fcmp`, `_select`, `_freeze`,
  `_shuffle`, `_splat`, and the assembly `opDeepAids : InF6 p → OpDeepAids p`;
* `ArgvSealedOpDeepB`: `opDeep_convPure`, `_bitcast`, `_convImpure`,
  `_gep`, bundled here as `opDeepAids_conv` and `opDeepAids_gep`;
* `ArgvSealedOpDeepC`: `opDeep_extractvalue`, `_insertvalue`,
  `_extractelement`, `_insertelement`, bundled here as `opDeepAids_extractvalue` and so on.

Every arm has the same shape: at a reached head `%id = op` of an F6 program whose `op` runs (at
`denote_exp' none`) to `v`, each deep id of `v` is a deep id of the value of one of `op`'s
operands (`Corr.opOpdsD op`) in the same state. The arms peel `op`'s denotation into the operands'
sub-runs and close with `opDeep_of_opd` (`ArgvSealedOpDeep`).

The arithmetic and comparison results carry no deep id (`*_deep` below, the `dvAidsDeep` twins of
`RelF4.eval_iop_np` and `WalkLeafF5.eval_fop_np` and friends); `select` and `shufflevector` pick
their lanes from operands (`select_deep`, `shuffle_deep`, the twins of `RelF4.select_aids` and
`RelF4.shuffle_aids`). `freeze` and splat are not F6 operations (`InF6` has `fr = false`;
`FragmentX.opX` has no splat arm), so their heads do not occur (`head_opX6`).
-/

namespace Equiv.Whole.ArgvSealedF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo RunsTo)
open Equiv.Whole.F6 (Reach6)
open Equiv.Whole.AidsDeep (dvAidsDeep)
open Equiv.Sim.VInstr (TauTo)
open Vellvm.Semantics.EOU (raise_ret)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`OpDeepAids` at one operation** (the common shape of the arms): `OpDeepAids p`'s body with
`op` fixed. -/
def OpDeepAt (p : Equiv.Fragment.Prog) (op : exp dtyp) : Prop :=
  ∀ (F : FTab) (x : VPos) (id : raw_id) (md : List (metadata dtyp)) (c : code dtyp)
    (s' : FusedS) (v : dvalue),
    Equiv.Fragment.InF6 p → Reach6 p F x →
    x.top.code = ((IId id, INSTR_Op op), md) :: c →
    RunsTo F (denote_exp' none op) x.st v s' →
    ∀ k ∈ dvAidsDeep v,
      ∃ o ∈ Equiv.Corr.opOpdsD op, ∃ w, EvalTo F (some o.1) o.2 x.st w ∧ k ∈ dvAidsDeep w

/-- `OpDeepAids` is `OpDeepAt` at every operation. -/
theorem opDeepAids_of_at {p : Equiv.Fragment.Prog} (h : ∀ op, OpDeepAt p op) : OpDeepAids p :=
  fun F x id op md c s' v hp hx hc hr => h op F x id md c s' v hp hx hc hr

/-! ## Results without deep ids, and lane selection -/

section Results
open Vellvm.Semantics.EOU Equiv.Whole.RelF3 Equiv.Whole.RelF4 Vellvm.Semantics.VellvmIntegers
open Equiv.Whole.AidsDeep

theorem deep_canon_base {dt : dtyp} {bs : List dvalue_base}
    (h : ∀ b ∈ bs, dvAidsDeep (DVALUE_Base b) = []) :
    dvAidsDeep (canonicalize_agg dt (bs.map DVALUE_Base)) = [] := by
  rcases hc : dvAidsDeep (canonicalize_agg dt (bs.map DVALUE_Base)) with _ | ⟨k, _⟩
  · rfl
  · obtain ⟨v, hv, hk⟩ := deep_canon (dt := dt) (by rw [hc]; exact List.mem_cons_self ..)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hv
    rw [h b hb] at hk; cases hk

theorem eval_int_op_deep {Int : Type} [VMemInt Int] [ToDvalueBase Int]
    (htdb : ∀ z : Int, dvAidsDeep (DVALUE_Base (tdb z)) = []) (iop : ibinop) (x y : Int)
    (r : dvalue_base) (h : eval_int_op iop x y = raise_ret r) : dvAidsDeep (DVALUE_Base r) = [] := by
  cases iop <;> simp only [eval_int_op] at h <;> eou_peel <;> subst h <;> first | exact htdb _ | rfl

theorem eval_iop_base_deep (iop : ibinop) (a b r : dvalue_base)
    (h : eval_iop_integer_base iop a b = raise_ret r) : dvAidsDeep (DVALUE_Base r) = [] := by
  unfold eval_iop_integer_base at h
  split at h
  · split at h
    · exact eval_int_op_deep (fun _ => rfl) iop _ _ r h
    · cases h
  · exact eval_int_op_deep (fun _ => rfl) iop _ _ r h
  all_goals (eou_peel <;> subst h <;> rfl)

theorem eval_iop_deep (iop : ibinop) (dt : dtyp) (v1 v2 r : dvalue)
    (h : eval_iop iop dt v1 v2 = raise_ret r) : dvAidsDeep r = [] := by
  unfold eval_iop at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine deep_canon_base fun b hb => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl b hb
        exact eval_iop_base_deep iop _ _ b he
      · cases h
    · cases h
  · split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      exact eval_iop_base_deep iop _ _ b hb
    · cases h

theorem eval_int_icmp_deep {Int : Type} [VMemInt Int] (ss : Bool) (c : icmp) (x y : Int)
    (r : dvalue_base) (h : eval_int_icmp ss c x y = raise_ret r) : dvAidsDeep (DVALUE_Base r) = [] := by
  cases c <;> simp only [eval_int_icmp] at h <;> eou_peel <;> subst h <;> rfl

theorem eval_icmp_int_base_deep (ss : Bool) (c : icmp) (a b r : dvalue_base)
    (h : Vellvm.Semantics.Operations.Compare.eval_icmp_int_base ss c a b = raise_ret r) :
    dvAidsDeep (DVALUE_Base r) = [] := by
  unfold Vellvm.Semantics.Operations.Compare.eval_icmp_int_base at h
  split at h
  · split at h
    · exact eval_int_icmp_deep ss c _ _ r h
    · cases h
  · exact eval_int_icmp_deep ss c _ _ r h
  all_goals (eou_peel <;> subst h <;> rfl)

theorem eval_icmp_base_deep (ss : Bool) (c : icmp) (a b r : dvalue_base)
    (h : Vellvm.Semantics.Operations.Compare.eval_icmp_base ss c a b = raise_ret r) :
    dvAidsDeep (DVALUE_Base r) = [] := by
  unfold Vellvm.Semantics.Operations.Compare.eval_icmp_base at h
  split at h
  · obtain ⟨_, -, h⟩ := eou_bind_ret h
    obtain ⟨_, -, h⟩ := eou_bind_ret h
    exact eval_icmp_int_base_deep ss c _ _ r h
  · exact eval_icmp_int_base_deep ss c _ _ r h

theorem eval_icmp_deep (ss : Bool) (c : icmp) (dt : dtyp) (v1 v2 r : dvalue)
    (h : Vellvm.Semantics.Operations.Compare.eval_icmp ss c dt v1 v2 = raise_ret r) :
    dvAidsDeep r = [] := by
  unfold Vellvm.Semantics.Operations.Compare.eval_icmp at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine deep_canon_base fun b hb => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl b hb
        exact eval_icmp_base_deep ss c _ _ b he
      · cases h
    · cases h
  · split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      exact eval_icmp_base_deep ss c _ _ b hb
    · cases h

theorem eval_fop_base_deep (fop : fbinop) (a b r : dvalue_base)
    (h : eval_fop_base fop a b = raise_ret r) : dvAidsDeep (DVALUE_Base r) = [] := by
  unfold eval_fop_base at h
  split at h
  · cases fop <;> simp only [float_op] at h <;> eou_peel <;> subst h <;> rfl
  · cases fop <;> simp only [double_op] at h <;> eou_peel <;> subst h <;> rfl
  all_goals (eou_peel <;> subst h <;> rfl)

theorem eval_fop_deep (fop : fbinop) (dt : dtyp) (v1 v2 r : dvalue)
    (h : eval_fop fop dt v1 v2 = raise_ret r) : dvAidsDeep r = [] := by
  unfold eval_fop at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine deep_canon_base fun b hb => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl b hb
        exact eval_fop_base_deep fop _ _ b he
      · cases h
    · cases h
  · split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      exact eval_fop_base_deep fop _ _ b hb
    · cases h

theorem eval_fneg_base_deep (a r : dvalue_base) (h : eval_fneg_base a = raise_ret r) :
    dvAidsDeep (DVALUE_Base r) = [] := by
  unfold eval_fneg_base at h
  split at h <;> (eou_peel <;> subst h <;> rfl)

theorem eval_fneg_deep (dt : dtyp) (v r : dvalue) (h : eval_fneg dt v = raise_ret r) :
    dvAidsDeep r = [] := by
  unfold eval_fneg at h
  split at h
  · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
    exact eval_fneg_base_deep _ b hb
  · obtain ⟨_, -, h⟩ := eou_bind_ret h
    obtain ⟨ans, hl, h⟩ := eou_bind_ret h
    cases h
    refine deep_canon_base fun b hb => ?_
    obtain ⟨e, -, he⟩ := map_monad_EOU_mem _ _ _ hl b hb
    exact eval_fneg_base_deep _ b he
  · cases h

theorem float_cmp_deep (c : fcmp) (x y : ll_float) : dvAidsDeep (DVALUE_Base (float_cmp c x y)) = [] := by
  unfold float_cmp; cases c <;> dsimp only <;> split <;> rfl

theorem double_cmp_deep (c : fcmp) (x y : ll_double) :
    dvAidsDeep (DVALUE_Base (double_cmp c x y)) = [] := by
  unfold double_cmp; cases c <;> dsimp only <;> split <;> rfl

theorem eval_fcmp_base_deep (c : fcmp) (a b r : dvalue_base)
    (h : eval_fcmp_base c a b = raise_ret r) : dvAidsDeep (DVALUE_Base r) = [] := by
  unfold eval_fcmp_base at h
  split at h
  · eou_peel; subst h; exact float_cmp_deep c _ _
  · eou_peel; subst h; exact double_cmp_deep c _ _
  all_goals (eou_peel <;> subst h <;> rfl)

theorem eval_fcmp_deep (c : fcmp) (dt : dtyp) (v1 v2 r : dvalue)
    (h : eval_fcmp c dt v1 v2 = raise_ret r) : dvAidsDeep r = [] := by
  unfold eval_fcmp at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine deep_canon_base fun b hb => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl b hb
        exact eval_fcmp_base_deep c _ _ b he
      · cases h
    · cases h
  · split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      exact eval_fcmp_base_deep c _ _ b hb
    · cases h

theorem sel_base_deep {c : dvalue_base} {w1 w2 w : dvalue} {k : N}
    (hw : Vellvm.Semantics.Operations.Select.eval_select_base_dvalue c w1 w2 = raise_ret w)
    (ha : k ∈ dvAidsDeep w) : k ∈ dvAidsDeep w1 ∨ k ∈ dvAidsDeep w2 := by
  unfold Vellvm.Semantics.Operations.Select.eval_select_base_dvalue at hw
  split at hw
  · cases hw; simp [dvAidsDeep] at ha
  · split at hw <;> cases hw
    · exact .inl ha
    · exact .inr ha
  · cases hw

theorem sel_vec_deep {conds : List dvalue_base} {xs ys rs : List dvalue} {k : N}
    (h : Vellvm.Utils.ListUtil.vec_loop
      (fun c (p : dvalue × dvalue) => match p with
        | (v1, v2) => Vellvm.Semantics.Operations.Select.eval_select_base_dvalue c v1 v2)
      (List.zip conds (List.zip xs ys)) = raise_ret rs)
    {w : dvalue} (hw : w ∈ rs) (ha : k ∈ dvAidsDeep w) :
    (∃ x ∈ xs, k ∈ dvAidsDeep x) ∨ (∃ y ∈ ys, k ∈ dvAidsDeep y) := by
  obtain ⟨⟨c, w1, w2⟩, he, hf⟩ := vec_loop_mem h w hw
  have hm := (List.of_mem_zip he).2
  rcases sel_base_deep hf ha with h1 | h2
  · exact .inl ⟨w1, (List.of_mem_zip hm).1, h1⟩
  · exact .inr ⟨w2, (List.of_mem_zip hm).2, h2⟩

/-- **`select`'s deep ids** come from the second or third operand (`RelF4.select_aids`, deep). -/
theorem select_deep {vc : dvalue} {dt : dtyp} {v1 v2 r : dvalue}
    (h : Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = raise_ret r) :
    ∀ k ∈ dvAidsDeep r, k ∈ dvAidsDeep v1 ∨ k ∈ dvAidsDeep v2 := by
  intro k ha
  unfold Vellvm.Semantics.Operations.Select.eval_select at h
  split at h
  · cases h; rw [deep_poison] at ha; cases ha
  · exact sel_base_deep h ha
  · split at h
    · obtain ⟨conds', -, h⟩ := eou_bind_ret h
      split at h
      · obtain ⟨rs, hrs, rfl⟩ := eou_map_ret h
        obtain ⟨w, hw, ha⟩ := deep_canon ha
        rcases sel_vec_deep hrs hw ha with ⟨x, hx, hxa⟩ | ⟨y, hy, hya⟩
        · exact .inl (deep_arr hx hxa)
        · exact .inr (deep_arr hy hya)
      · obtain ⟨rs, hrs, rfl⟩ := eou_map_ret h
        obtain ⟨w, hw, ha⟩ := deep_canon ha
        rcases sel_vec_deep hrs hw ha with ⟨x, hx, hxa⟩ | ⟨y, hy, hya⟩
        · exact absurd hxa (not_deep_replicate_Poison hx)
        · exact .inr (deep_arr hy hya)
      · obtain ⟨rs, hrs, rfl⟩ := eou_map_ret h
        obtain ⟨w, hw, ha⟩ := deep_canon ha
        rcases sel_vec_deep hrs hw ha with ⟨x, hx, hxa⟩ | ⟨y, hy, hya⟩
        · exact .inl (deep_arr hx hxa)
        · exact absurd hya (not_deep_replicate_Poison hy)
      · cases h; cases ha
      · cases h
    · cases h
  · cases h

theorem vector_elts_deep {sz : N} {v : dvalue} {es : List dvalue} (h : vector_elts sz v = some es)
    {x : dvalue} (hx : x ∈ es) {k : N} (ha : k ∈ dvAidsDeep x) : k ∈ dvAidsDeep v := by
  unfold vector_elts at h
  split at h
  · cases h; exact deep_arr hx ha
  · cases h; exact absurd ha (not_deep_replicate_Poison hx)
  · cases h

/-- **`shufflevector`'s deep ids** come from the two vector operands (`RelF4.shuffle_aids`,
deep). -/
theorem shuffle_deep {dt : dtyp} {v1 v2 m r : dvalue} (h : shuffle_vector dt v1 v2 m = raise_ret r) :
    ∀ k ∈ dvAidsDeep r, k ∈ dvAidsDeep v1 ∨ k ∈ dvAidsDeep v2 := by
  intro k ha
  unfold shuffle_vector at h
  split at h
  · split at h
    · rename_i e1 e2 idxs h1 h2
      cases h
      obtain ⟨w, hw, ha⟩ := deep_canon ha
      obtain ⟨iv, -, rfl⟩ := List.mem_map.1 hw
      split at ha
      · split at ha
        · rename_i hget
          rcases List.mem_append.1 (List.mem_of_getElem? hget) with hx | hx
          · exact .inl (vector_elts_deep h1 hx ha)
          · exact .inr (vector_elts_deep h2 hx ha)
        · cases ha
      · cases ha
    · cases h; cases ha
    · cases h
  · cases h

end Results

/-! ## The head's source operation -/

section Head
open Equiv.FragX Equiv.Fragment Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.TypToDtyp

/-- **A reached `op` head lowers an F6 operation**: `op` is `ft_exp` of a source operation `op0`
whose instruction passes `FragmentX.instrX 6 false` (`InF6` has no `freeze`). -/
theorem head_opX6 {p : Equiv.Fragment.Prog} (hp : InF6 p) {F : FTab} {x : VPos} {id : raw_id}
    {op : exp dtyp} {md : List (metadata dtyp)} {c : code dtyp} (hx : Reach6 p F x)
    (hc : x.top.code = ((IId id, INSTR_Op op), md) :: c) :
    ∃ (id0 : instr_id) (op0 : exp typ) (ha : Bool),
      op = ft_exp (typ_to_dtyp (List.flatMap type_defs_of (resolve_module_refs p))) op0 ∧
      instrX 6 false (Equiv.Corr.FactsF6.envOf p) ha (id0, INSTR_Op op0) = true := by
  obtain ⟨d0, hd0, b0, pre0, hb0, hbc0⟩ :=
    PrefixLockDefBmap.Reach4.head_in_def (Equiv.Whole.F6.reach4_of_reach6 hx) hc
  have hi : ((IId id, INSTR_Op op), md) ∈ b0.blk_code := by
    rw [hbc0]; exact List.mem_append_right _ List.mem_cons_self
  have hvb := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb0
  obtain ⟨d1, hd1, rfl⟩ := Equiv.Corr.FactsF6.lower_def_mem hd0
  obtain ⟨rt, -, hbs, -⟩ := Equiv.Corr.FactsF6.defX6_parts (Equiv.Corr.FactsF6.defX6_of_inF6 hp hd1)
  rw [Equiv.Corr.LowerF4.lowerDef_blks, List.mem_map] at hvb
  obtain ⟨b, hb, rfl⟩ := hvb
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨-, hi0⟩, -⟩ := he
  have hbx := hbs b hb
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at hbx
  have hx := (hbx.1.2 _ hm).1
  cases i0 with
  | INSTR_Op e =>
    simp only [resolve_instr, tfmap] at hi0
    exact ⟨id0, e, _, by injection hi0 with h; exact h.symm, hx⟩
  | INSTR_Call f cargs anns obs => simp [resolve_instr, tfmap] at hi0
  | _ => simp [resolve_instr, tfmap] at hi0

/-- **An operation that no F6 head lowers to has `OpDeepAt` vacuously.** -/
theorem opDeepAt_of_not_head {p : Equiv.Fragment.Prog} {op : exp dtyp}
    (h : ∀ (id0 : instr_id) (op0 : exp typ) (ha : Bool),
      op = ft_exp (typ_to_dtyp (List.flatMap type_defs_of (resolve_module_refs p))) op0 →
      instrX 6 false (Equiv.Corr.FactsF6.envOf p) ha (id0, INSTR_Op op0) = true → False) :
    OpDeepAt p op := by
  intro F x id md c s' v hp hx hc _ k _
  obtain ⟨id0, op0, ha, hop, hX⟩ := head_opX6 hp hx hc
  exact (h id0 op0 ha hop hX).elim

end Head

/-! ## The arms -/

section Arms
open Vellvm.Semantics.EOU Equiv.Whole.RelF4 Equiv.Sim.VInstr
open Equiv.FragX Equiv.Fragment Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.TypToDtyp

/-- **`add`/`sub`/`mul`/shifts/bitwise**: an integer operation's value has no deep id
(`eval_iop_deep`), so the arm is vacuous. -/
theorem opDeepAids_ibinop {p : Equiv.Fragment.Prog} (iop : ibinop) (t : dtyp) (a b : exp dtyp) :
    OpDeepAt p (OP_IBinop iop t a b) := by
  intro F x id md c s' v hp hx hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_ibinop] at h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨hv, -⟩ := vrun_eou_ret h
  rw [eval_iop_deep _ _ _ _ _ hv] at hk; cases hk

/-- **`icmp`**: the value is an `i1` (or a vector of them), with no deep id (`eval_icmp_deep`);
the arm is vacuous. -/
theorem opDeepAids_icmp {p : Equiv.Fragment.Prog} (ss : Bool) (cmp : icmp) (t : dtyp)
    (a b : exp dtyp) : OpDeepAt p (OP_ICmp ss cmp t a b) := by
  intro F x id md c s' v hp hx hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_icmp] at h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨hv, -⟩ := vrun_eou_ret h
  rw [eval_icmp_deep _ _ _ _ _ _ hv] at hk; cases hk

/-- **`fadd`/`fsub`/...**: a float value has no deep id (`eval_fop_deep`). -/
theorem opDeepAids_fbinop {p : Equiv.Fragment.Prog} (fop : fbinop) (fm : List fast_math)
    (t : dtyp) (a b : exp dtyp) : OpDeepAt p (OP_FBinop fop fm t a b) := by
  intro F x id md c s' v hp hx hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.VInstrFloat.denote_exp'_fbinop] at h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨hv, -⟩ := vrun_eou_ret h
  rw [eval_fop_deep _ _ _ _ _ hv] at hk; cases hk

/-- **`fneg`**: a float value has no deep id (`eval_fneg_deep`). -/
theorem opDeepAids_fneg {p : Equiv.Fragment.Prog} (fl : List fast_math) (a : dtyp × exp dtyp) :
    OpDeepAt p (OP_Fneg fl a) := by
  obtain ⟨t, a⟩ := a
  intro F x id md c s' v hp hx hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.VInstrFloat.denote_exp'_fneg] at h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨hv, -⟩ := vrun_eou_ret h
  rw [eval_fneg_deep _ _ _ hv] at hk; cases hk

/-- **`fcmp`**: the value is an `i1` (or a vector of them) (`eval_fcmp_deep`). -/
theorem opDeepAids_fcmp {p : Equiv.Fragment.Prog} (cmp : fcmp) (fm : List fast_math) (t : dtyp)
    (a b : exp dtyp) : OpDeepAt p (OP_FCmp cmp fm t a b) := by
  intro F x id md c s' v hp hx hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.VInstrFloat.denote_exp'_fcmp] at h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨_, _, -, h⟩ := vrun_bind_ret h
  obtain ⟨hv, -⟩ := vrun_eou_ret h
  rw [eval_fcmp_deep _ _ _ _ _ hv] at hk; cases hk

/-- **`select`**: the value's deep ids are those of the chosen operand, the second or third
(`select_deep`). -/
theorem opDeepAids_select {p : Equiv.Fragment.Prog} (fm : List fast_math)
    (c a b : dtyp × exp dtyp) : OpDeepAt p (OP_Select fm c a b) := by
  obtain ⟨tc, ec⟩ := c; obtain ⟨ta, ea⟩ := a; obtain ⟨tb, eb⟩ := b
  intro F x id md c s' v hp hx hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [denote_exp'_select] at h
  have hoc : (tc, ec) ∈ Equiv.Corr.opOpdsD (OP_Select fm (tc, ec) (ta, ea) (tb, eb)) := by
    simp [Equiv.Corr.opOpdsD]
  have hoa : (ta, ea) ∈ Equiv.Corr.opOpdsD (OP_Select fm (tc, ec) (ta, ea) (tb, eb)) := by
    simp [Equiv.Corr.opOpdsD]
  have hob : (tb, eb) ∈ Equiv.Corr.opOpdsD (OP_Select fm (tc, ec) (ta, ea) (tb, eb)) := by
    simp [Equiv.Corr.opOpdsD]
  obtain ⟨s2, c1, h1, h2⟩ := vrun_bind_ret h
  have e1 := keepS_atom5 (mcfg_ctx F) _ tc ec (opd_atomD5 hp hx hc hoc) _ _ _ h1; subst e1
  obtain ⟨s3, y1, h3, h4⟩ := vrun_bind_ret h2
  have e2 := keepS_atom5 (mcfg_ctx F) _ ta ea (opd_atomD5 hp hx hc hoa) _ _ _ h3; subst e2
  obtain ⟨s4, z1, h5, h6⟩ := vrun_bind_ret h4
  obtain ⟨hv, -⟩ := vrun_eou_ret h6
  rcases select_deep hv k hk with hk | hk
  · exact opDeep_of_opd hp hx hc hoa h3 hk
  · exact opDeep_of_opd hp hx hc hob h5 hk

/-- **`shufflevector`**: the result's lanes are lanes of the two vector operands
(`shuffle_deep`). -/
theorem opDeepAids_shuffle {p : Equiv.Fragment.Prog} (a b m : dtyp × exp dtyp) :
    OpDeepAt p (OP_ShuffleVector a b m) := by
  obtain ⟨ta, ea⟩ := a; obtain ⟨tb, eb⟩ := b; obtain ⟨tm, em⟩ := m
  intro F x id md c s' v hp hx hc hr k hk
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hr
  rw [Equiv.Sim.InstrF2.denote_exp'_shuffle] at h
  have hoa : (ta, ea) ∈ Equiv.Corr.opOpdsD (OP_ShuffleVector (ta, ea) (tb, eb) (tm, em)) := by
    simp [Equiv.Corr.opOpdsD]
  have hob : (tb, eb) ∈ Equiv.Corr.opOpdsD (OP_ShuffleVector (ta, ea) (tb, eb) (tm, em)) := by
    simp [Equiv.Corr.opOpdsD]
  obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret h
  have e1 := keepS_atom5 (mcfg_ctx F) _ ta ea (opd_atomD5 hp hx hc hoa) _ _ _ h1; subst e1
  obtain ⟨s3, z1, h3, h4⟩ := vrun_bind_ret h2
  obtain ⟨s4, m1, -, h6⟩ := vrun_bind_ret h4
  obtain ⟨hv, -⟩ := vrun_eou_ret h6
  rcases shuffle_deep hv k hk with hk | hk
  · exact opDeep_of_opd hp hx hc hoa h1 hk
  · exact opDeep_of_opd hp hx hc hob h3 hk

/-- **`freeze`** is not an F6 operation (`InF6` has `fr = false`), so no reached head is a
`freeze`; the arm is vacuous. -/
theorem opDeepAids_freeze {p : Equiv.Fragment.Prog} (a : dtyp × exp dtyp) :
    OpDeepAt p (OP_Freeze a) := by
  refine opDeepAt_of_not_head fun id0 op0 ha hop hX => ?_
  cases op0 <;> simp [ft_exp] at hop
  cases id0 <;> simp [instrX, instrOk, opOk, opX, opF2, opF3, opF5, opF6, instrF3] at hX

/-- **splat** is not an F6 operation (`FragmentX.opX` has no splat arm); the arm is vacuous. -/
theorem opDeepAids_splat {p : Equiv.Fragment.Prog} (a : dtyp × exp dtyp) :
    OpDeepAt p (EXP_Splat a) := by
  refine opDeepAt_of_not_head fun id0 op0 ha hop hX => ?_
  cases op0 <;> simp [ft_exp] at hop
  cases id0 <;> simp [instrX, instrOk, opOk, opX, opF2, opF3, opF5, opF6, instrF3] at hX

/-! ### `ArgvSealedOpDeepC`'s aggregate arms in `OpDeepAt` form

`ArgvSealedOpDeepC` states them in the unbundled `hp hx hc hr` form
(`opDeep_extractvalue` …); these wrappers only re-bundle the binders. -/

theorem opDeepAids_extractvalue {p : Equiv.Fragment.Prog} (a : dtyp × exp dtyp)
    (idxs : List int_syntax) : OpDeepAt p (OP_ExtractValue a idxs) := by
  obtain ⟨ty, y⟩ := a
  exact fun _ _ _ _ _ _ _ hp hx hc hr => opDeep_extractvalue hp hx hc hr

theorem opDeepAids_insertvalue {p : Equiv.Fragment.Prog} (a b : dtyp × exp dtyp)
    (idxs : List int_syntax) : OpDeepAt p (OP_InsertValue a b idxs) := by
  obtain ⟨ty, y⟩ := a; obtain ⟨te, e⟩ := b
  exact fun _ _ _ _ _ _ _ hp hx hc hr => opDeep_insertvalue hp hx hc hr

theorem opDeepAids_extractelement {p : Equiv.Fragment.Prog} (a b : dtyp × exp dtyp) :
    OpDeepAt p (OP_ExtractElement a b) := by
  obtain ⟨ty, y⟩ := a; obtain ⟨ti, i⟩ := b
  exact fun _ _ _ _ _ _ _ hp hx hc hr => opDeep_extractelement hp hx hc hr

theorem opDeepAids_insertelement {p : Equiv.Fragment.Prog} (a b c : dtyp × exp dtyp) :
    OpDeepAt p (OP_InsertElement a b c) := by
  obtain ⟨ty, y⟩ := a; obtain ⟨te, e⟩ := b; obtain ⟨ti, i⟩ := c
  exact fun _ _ _ _ _ _ _ hp hx hc hr => opDeep_insertelement hp hx hc hr

/-! ### `ArgvSealedOpDeepB`'s conversion and `getelementptr` arms in `OpDeepAt` form

`ArgvSealedOpDeepB` states them in the same unbundled form (`opDeep_convPure`, `opDeep_bitcast`,
`opDeep_convImpure`, `opDeep_gep`); the conversion wrapper splits on the conversion kind. -/

theorem opDeepAids_conv {p : Equiv.Fragment.Prog} (cv : conversion_type) (t : dtyp) (a : exp dtyp)
    (t' : dtyp) : OpDeepAt p (OP_Conversion cv t a t') := by
  cases cv with
  | CONV_Bitcast => exact fun _ _ _ _ _ _ _ hp hx hc hr => opDeep_bitcast hp hx hc hr
  | CONV_Pure c => exact fun _ _ _ _ _ _ _ hp hx hc hr => opDeep_convPure hp hx hc hr
  | CONV_Impure c => exact fun _ _ _ _ _ _ _ hp hx hc hr => opDeep_convImpure hp hx hc hr

theorem opDeepAids_gep {p : Equiv.Fragment.Prog} (fl : gep_flags) (dt : dtyp) (a : dtyp × exp dtyp)
    (idxs : List (dtyp × exp dtyp)) : OpDeepAt p (OP_GetElementPtr fl dt a idxs) := by
  obtain ⟨dt2, e⟩ := a
  exact fun _ _ _ _ _ _ _ hp hx hc hr => opDeep_gep hp hx hc hr

/-- **Assembly**: every F6 program satisfies `OpDeepAids`. Cases
on `op`: the arms above, `ArgvSealedOpDeepB`'s (`opDeepAids_conv`, `_gep`) and
`ArgvSealedOpDeepC`'s (`opDeepAids_extractvalue`, `_insertvalue`, `_extractelement`,
`_insertelement`); the other expressions (constants, identifiers, aggregate literals) are not F6
operations, so no reached head is one of them. -/
theorem opDeepAids {p : Equiv.Fragment.Prog} (_hp : Equiv.Fragment.InF6 p) : OpDeepAids p := by
  refine opDeepAids_of_at fun op => ?_
  cases op with
  | OP_IBinop iop t a b => exact opDeepAids_ibinop iop t a b
  | OP_ICmp ss cmp t a b => exact opDeepAids_icmp ss cmp t a b
  | OP_FBinop fop fm t a b => exact opDeepAids_fbinop fop fm t a b
  | OP_Fneg fl a => exact opDeepAids_fneg fl a
  | OP_FCmp cmp fm t a b => exact opDeepAids_fcmp cmp fm t a b
  | OP_Select fm c a b => exact opDeepAids_select fm c a b
  | OP_ShuffleVector a b m => exact opDeepAids_shuffle a b m
  | OP_Freeze a => exact opDeepAids_freeze a
  | EXP_Splat a => exact opDeepAids_splat a
  | OP_Conversion cv t a t' => exact opDeepAids_conv cv t a t'
  | OP_GetElementPtr fl dt a idxs => exact opDeepAids_gep fl dt a idxs
  | OP_ExtractValue a idxs => exact opDeepAids_extractvalue a idxs
  | OP_InsertValue a b idxs => exact opDeepAids_insertvalue a b idxs
  | OP_ExtractElement a b => exact opDeepAids_extractelement a b
  | OP_InsertElement a b c => exact opDeepAids_insertelement a b c
  | _ =>
    refine opDeepAt_of_not_head fun id0 op0 ha hop hX => ?_
    cases op0 <;> simp [ft_exp] at hop
    all_goals cases id0 <;> simp [instrX, instrOk, opOk, opX, opF2, opF3, opF5, opF6, instrF3] at hX

end Arms

end Equiv.Whole.ArgvSealedF6
