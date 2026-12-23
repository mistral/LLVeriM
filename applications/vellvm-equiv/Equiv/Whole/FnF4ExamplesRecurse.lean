import Equiv.Whole.FnF4Examples

/-!
# Rule 6 for the per-call F4 statements on `recurse.ll`

The statements of the three theorems `runHyp_recurse_f3`, `agree_recurse_f3` and `mem_recurse_f3`
are unchanged.

`runHyp_recurse_f3 := runHypF4Call_quiet quietD_recurse i32 "f" argsV3 hP`. The five other
clauses come from `quietD_recurse`; the sixth, `BadPutsByte` (a reachable `puts` call site whose
argument is a pointer), is discharged here directly, without VNormRunner: `RecurseRH.reach_inv`
is an invariant over `Reach4Call recurseP i32 "f" argsV3` saying every frame's code is a suffix of
`@f`'s or `@main`'s blocks and that, at `bs`'s call, `%m` is bound to a non-pointer. The only call
heads are `call @f(i32 %m)` and `call @f(i32 1000)` (`RecurseRH.call_heads`), so no argument
evaluates to a pointer (`RecurseRH.not_badPutsByte`).
-/

section RecurseRHSec
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.EOU
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.GlueF4
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Equiv.Whole.FnF4Examples.RecurseRH
open Equiv.Whole.ExamplesRunF1Recurse Equiv.Whole.ExamplesRunF1 Equiv.Whole.FnF4 Vellvm.Syntax.RawIdMaps

theorem mblks : blks (df_instrs mDf) = [mb0] := rfl

/-- A tree that is a `Vis` whose answer type is empty. -/
def StuckV {A : Type} (t : MCFGbot A) : Prop :=
  ∃ (X : Type) (e : MCFGEbot X) (k : X → MCFGbot A), (X → False) ∧ t = Vis e k

theorem VRun_read_none (ctx : CallE ~> CFGtop) {R : Type} (x : raw_id) (k : dvalue → CFGtop R) (s : FusedS)
    (h : Maps.lookup x (locals s) = none) : StuckV (VRun ctx (Vis (lrE x) k) s) := by
  obtain ⟨m, ⟨f, stk⟩, g⟩ := s
  simp only [locals] at h
  simp only [VRun, lrE, interp_mcfg, interp_intrinsics, interp_mrec_vis_inr, interp_vis, interp_tau,
    interp_state_vis, interp_state_tau, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, fused_local, on_ls, handle_local_stack,
    ITree.bind_eq, ITree.pure_eq, bind_ret_l, bind_vis, bind_bind, unfold_trigger]
  simp only [handle_local_debug, update_locals_ref, handle_local, h, ITree.pure_eq, ITree.bind_eq, bind_ret_l,
    ITree.stateT_bind_app, ITree.stateT_pure_app]
  simp only [raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  refine ⟨_, _, _, ?_, rfl⟩; intro x; exact nomatch x

theorem VRun_raise (ctx : CallE ~> CFGtop) {T : Type} (m : string) (s : FusedS) :
    StuckV (VRun ctx (raise m : CFGtop T) s) := by
  simp only [VRun, raise, Vellvm.Utils.ITreeUtil.trigger_cast', interp_mcfg, interp_intrinsics, interp_mrec_vis_inr,
    interp_vis, interp_state_vis, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq, ITree.pure_eq, bind_ret_l,
    bind_vis, ITree.stateT_bind_app, ITree.stateT_pure_app, bind_bind, unfold_trigger, interp_mrec_bind,
    fused_trigger, ITree.trigger]
  refine ⟨_, _, _, ?_, rfl⟩; intro x; exact nomatch x

theorem VRun_raiseOOM (ctx : CallE ~> CFGtop) {T : Type} (m : string) (s : FusedS) :
    StuckV (VRun ctx (raiseOOM m : CFGtop T) s) := by
  simp only [VRun, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', interp_mcfg, interp_intrinsics, interp_mrec_vis_inr,
    interp_vis, interp_state_vis, subevent, ReSum.resum, interp_intrinsics_h, case_,
    Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq, ITree.pure_eq, bind_ret_l,
    bind_vis, ITree.stateT_bind_app, ITree.stateT_pure_app, bind_bind, unfold_trigger, interp_mrec_bind,
    fused_trigger, ITree.trigger]
  refine ⟨_, _, _, ?_, rfl⟩; intro x; exact nomatch x

theorem raiseUB_stuck {T : Type} (m : string) : StuckV (raiseUB m : MCFGbot T) := by
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  refine ⟨_, _, _, ?_, rfl⟩; intro x; exact nomatch x

theorem stuck_ne_io {A : Type} {t : MCFGbot A} (h : StuckV t) (bs : List Vellvm.Semantics.VellvmIntegers.int8)
    (k : Unit → MCFGbot A) : t ≠ Vis (.inl1 (IO_stdout bs)) k := by
  obtain ⟨X, e, k', hX, rfl⟩ := h
  intro he
  have := congrArg observe he
  simp at this
  obtain ⟨rfl, -⟩ := this
  exact hX ()


theorem bind_raiseOOM {A B : Type} (m : string) (k : A → CFGtop B) :
    ITree.bind (raiseOOM m : CFGtop A) k = raiseOOM m := by
  simp only [raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast']; exact bind_void _ _

theorem bind_raise {A B : Type} (m : string) (k : A → CFGtop B) :
    ITree.bind (raise m : CFGtop A) k = raise m := by
  simp only [raise, Vellvm.Utils.ITreeUtil.trigger_cast']; exact bind_void _ _

abbrev mI : raw_id := Name (string% "m")

/-- `%m` holds a value that is not a pointer. -/
def MOk (s : FusedS) : Prop :=
  ∃ v, Maps.lookup mI (locals s) = some v ∧ ∀ sp, v ≠ DVALUE_Base (DVALUE_Pointer sp)

/-- **`%m = sub i32 %n, 1` either returns with `%m` a non-pointer, or is stuck.** -/
theorem sub_run (ctx : CallE ~> CFGtop) (md : List (metadata dtyp)) (va : Option _) (s : FusedS) :
    (∃ s'', TauTo (VRun ctx (denote_instr ((IId mI, INSTR_Op (OP_IBinop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "n")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))))), md) va) s)
        (Ret (s'', ())) ∧ MOk s'') ∨
    (∃ t, StuckV t ∧ TauTo (VRun ctx (denote_instr ((IId mI, INSTR_Op (OP_IBinop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "n")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))))), md) va) s) t) := by
  cases hn : Maps.lookup (Name (string% "n")) (locals s) with
  | none =>
    right
    refine ⟨_, ?_, .refl _⟩
    rw [denote_instr_op, denote_exp'_ibinop, bind_bind, denote_exp'_local, bind_vis]
    exact VRun_read_none ctx _ _ s hn
  | some v1 =>
    have hop : opVal (locals s) (OP_IBinop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "n")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1)))) =
        some (eval_iop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 32)) v1 (vi 1)) := by
      have h1 := lit1 (locals s)
      simp only [opVal, atomVal, hn] at h1 ⊢
      rw [h1]; rfl
    cases hr : eval_iop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 32)) v1 (vi 1) with
    | raise_ret v =>
      left
      rw [hr] at hop
      refine ⟨withLocals s (Maps.add mI v (locals s)), ?_, v, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, ?_⟩
      · have := VRun_instr_op (VRunner ctx Unit) mI _ md va Ret s v hop
        simpa only [bind_ret_r, VRunner, VRun_ret] using this
      · cases v1 with
        | DVALUE_Base b1 =>
          simp only [eval_iop] at hr
          obtain ⟨r, hr', rfl⟩ := Equiv.Whole.RelF4.eou_map_ret hr
          intro sp h; cases h
          exact Equiv.Whole.RelF4.eval_iop_base_np _ _ _ _ hr' sp rfl
        | _ => simp [eval_iop] at hr
    | raise_ub m =>
      right
      rw [hr] at hop
      refine ⟨_, raiseUB_stuck m, ?_⟩
      have := VRun_instr_op_ub (VRunner ctx Unit) mI _ md va Ret s m hop
      simpa only [bind_ret_r, VRunner] using this
    | raise_oom m =>
      right
      rw [hr] at hop
      refine ⟨_, ?_, (by rw [denote_instr_op]; exact VRun_op (VRunner ctx Unit) _ _ s _ hop)⟩
      simp only [VRunner, EOU_to_itree, bind_raiseOOM]
      exact VRun_raiseOOM ctx m s
    | raise_error m =>
      right
      rw [hr] at hop
      refine ⟨_, ?_, (by rw [denote_instr_op]; exact VRun_op (VRunner ctx Unit) _ _ s _ hop)⟩
      simp only [VRunner, EOU_to_itree, bind_raise]
      exact VRun_raise ctx m s


/-! ## The invariant -/

/-- A frame of one of `recurse.ll`'s two functions: its block map, and its code a suffix of one of
its blocks. -/
def FrmOK (fr : VFrm) : Prop :=
  ∃ df ∈ [fDf, mDf], fr.bmap = ocfg_map (blks (df_instrs df)) ∧
    ∃ b ∈ blks (df_instrs df), ∃ k, fr.code = b.blk_code.drop k

/-- The invariant: every frame is `FrmOK`; no caller resumes at `bs`'s call `%r = call @f(%m)`; and
when the top frame is at that call, `%m` is not a pointer. -/
def Inv (x : VPos) : Prop :=
  FrmOK x.top ∧ (∀ c ∈ x.callers, FrmOK c.frm ∧ c.frm.code ≠ bs.blk_code.drop 1) ∧
    (x.top.code = bs.blk_code.drop 1 → MOk x.st)

theorem suf_bs {df : definition dtyp (cfg dtyp)} (hdf : df ∈ [fDf, mDf]) {b : block dtyp}
    (hb : b ∈ blks (df_instrs df)) (k : Nat) (h : b.blk_code.drop k = bs.blk_code.drop 1) : k = 1 := by
  obtain ⟨-, -, md1, md2, md3, md', -, hbs, -⟩ := bs_facts
  obtain ⟨-, -, mdb, mdb', hb0c, -⟩ := b0_facts
  obtain ⟨-, -, hbzc, -⟩ := bz_facts
  obtain ⟨-, -, -, m1, m2, m', -, hmc, -⟩ := mfacts
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl
  · rw [fblks] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · rw [hb0c, hbs] at h; rcases k with _ | _ | k <;> simp [List.drop] at h
    · rw [hbzc, hbs] at h; simp at h
    · rw [hbs] at h; rcases k with _ | _ | _ | _ | k <;> simp [List.drop] at h ⊢
  · rw [mblks] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl
    rw [hmc, hbs] at h; rcases k with _ | _ | _ | k <;> simp [List.drop] at h

theorem head_bs {df : definition dtyp (cfg dtyp)} (hdf : df ∈ [fDf, mDf]) {b : block dtyp}
    (hb : b ∈ blks (df_instrs df)) {k : Nat} {i : VInstrT} {c : code dtyp}
    (h : b.blk_code.drop k = i :: c) (hc : c = bs.blk_code.drop 1) : bs.blk_code = i :: c := by
  have h1 : b.blk_code.drop (k + 1) = bs.blk_code.drop 1 := by
    rw [List.drop_add_one_eq_tail_drop, h, ← hc]; rfl
  have hk := suf_bs hdf hb _ h1
  obtain rfl : k = 0 := by omega
  simp only [List.drop_zero] at h
  obtain ⟨-, -, md1, md2, md3, md', -, hbs, -⟩ := bs_facts
  obtain ⟨-, -, mdb, mdb', hb0c, -⟩ := b0_facts
  obtain ⟨-, -, hbzc, -⟩ := bz_facts
  obtain ⟨-, -, -, m1, m2, m', -, hmc, -⟩ := mfacts
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl
  · rw [fblks] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · rw [hb0c] at h; rw [hbs] at hc; simp at h; obtain ⟨-, rfl⟩ := h; simp at hc
    · rw [hbzc] at h; simp at h
    · exact h
  · rw [mblks] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl
    rw [hmc] at h; rw [hbs] at hc; simp at h; obtain ⟨-, rfl⟩ := h; simp at hc


theorem bs_head {i : VInstrT} {c : code dtyp} (h : bs.blk_code = i :: c) :
    ∃ md, i = ((IId mI, INSTR_Op (OP_IBinop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "n")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))))), md) := by
  obtain ⟨-, -, md1, md2, md3, md', -, hbs, -⟩ := bs_facts
  rw [hbs] at h; simp only [List.cons.injEq] at h
  exact ⟨md1, h.1.symm⟩

theorem defs_rec : (Equiv.Corr.lower recurseP).m_definitions = [fDf, mDf] := by
  rw [lower_recurse, rdefs]

theorem frmOK_entry {df : definition dtyp (cfg dtyp)} (hdf : df ∈ (Equiv.Corr.lower recurseP).m_definitions)
    {b0 : block dtyp} (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (va : Option _) : FrmOK (entryFrm df b0 va) ∧ (entryFrm df b0 va).code ≠ bs.blk_code.drop 1 := by
  rw [defs_rec] at hdf
  have hb := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hb0
  refine ⟨⟨df, hdf, rfl, b0, hb, 0, rfl⟩, fun h => ?_⟩
  have := suf_bs hdf hb 0 h
  omega

theorem frmOK_drop {fr : VFrm} {i : VInstrT} {c : code dtyp} (h : FrmOK fr) (hc : fr.code = i :: c) :
    FrmOK { fr with code := c } ∧ (c = bs.blk_code.drop 1 → bs.blk_code = i :: c) := by
  obtain ⟨df, hdf, hm, b, hb, k, hk⟩ := h
  refine ⟨⟨df, hdf, hm, b, hb, k + 1, ?_⟩, fun he => head_bs hdf hb (hk ▸ hc) he⟩
  show c = _
  rw [List.drop_add_one_eq_tail_drop, ← hk, hc]; rfl

theorem sub_ret {F : FTab} {md : List (metadata dtyp)} {va : Option _} {s s' : FusedS}
    (h : RunsTo F (denote_instr ((IId mI, INSTR_Op (OP_IBinop (ibinop.Sub false false) (DTYPE_Base (DTYPE_I 32))
        (EXP_Ident (ID_Local (Name (string% "n")))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))))), md) va) s () s') :
    MOk s' := by
  have hv := Equiv.Whole.RunHypF3Reach.RunsTo.vrun h
  rcases sub_run (mcfg_ctx F) md va s with ⟨s'', h1, hm⟩ | ⟨t, ⟨X, e, k, -, rfl⟩, h1⟩
  · have := Equiv.Whole.GlueExamples.TauTo_ret_det hv h1
    simp only [Prod.mk.injEq, and_true] at this
    exact this ▸ hm
  · exact (Equiv.Whole.GlueExamples.TauTo_ret_vis hv h1).elim

theorem inv_vstep {F : FTab} {x y : VPos} (hx : Inv x) (h : VStep (Equiv.Corr.lower recurseP) F x y) : Inv y := by
  obtain ⟨h0, hcs, hm⟩ := hx
  cases h with
  | instr fr i c cs s s' log log' hc _ hr _ =>
    obtain ⟨h1, h2⟩ := frmOK_drop h0 hc
    refine ⟨h1, hcs, fun he => ?_⟩
    obtain ⟨md, rfl⟩ := bs_head (h2 he)
    exact sub_ret hr
  | call fr i c cs s s1 log dt cc fv args kV dfg b0 hc hic _ _ hdf _ hb0 =>
    obtain ⟨h1, h2⟩ := frmOK_drop h0 hc
    obtain ⟨he1, he2⟩ := frmOK_entry hdf hb0 (some (callVa s1))
    refine ⟨he1, ?_, fun h => (he2 h).elim⟩
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · refine ⟨h1, fun he => ?_⟩
      obtain ⟨md, rfl⟩ := bs_head (h2 he)
      cases hic
    · exact hcs c' hc'
  | jump fr cs s s' s'' log tgt b _ _ hf _ =>
    obtain ⟨df, hdf, hmap, -⟩ := h0
    rw [hmap] at hf
    have hb := Equiv.Whole.RunHypF3NoMem.mem_of_find_ocfg_map hf
    refine ⟨⟨df, hdf, hmap, b, hb, 0, rfl⟩, hcs, fun h => ?_⟩
    have := suf_bs hdf hb 0 h
    omega
  | ret fr c cs s s2 s3 log v fm _ _ _ _ =>
    obtain ⟨hc1, hc2⟩ := hcs c List.mem_cons_self
    exact ⟨hc1, fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'), fun h => (hc2 h).elim⟩

theorem inv_lib {F : FTab} {x y : VPos} (hx : Inv x) (h : LibCallStep F x y) : Inv y := by
  obtain ⟨h0, hcs, hm⟩ := hx
  cases h with
  | intr fr i c cs s s' log log' n hc hn _ _ =>
    obtain ⟨h1, h2⟩ := frmOK_drop h0 hc
    refine ⟨h1, hcs, fun he => ?_⟩
    obtain ⟨md, rfl⟩ := bs_head (h2 he)
    cases hn
  | io fr i c cs s s1 s' log dt cc fv args kV ld bsx hc hr _ _ _ =>
    obtain ⟨h1, h2⟩ := frmOK_drop h0 hc
    refine ⟨h1, hcs, fun he => ?_⟩
    obtain ⟨md, rfl⟩ := bs_head (h2 he)
    exfalso
    obtain ⟨ha, k', hb, -⟩ := hr (VRunner (mcfg_ctx F) Unit) rfl
      (Equiv.Sim.VInstr.libCallLaw_VRunner _ _) Ret
    have hv := ha.trans hb
    simp only [bind_ret_r, VRunner] at hv
    rcases sub_run (mcfg_ctx F) md fr.va s with ⟨s'', h1, -⟩ | ⟨t, hst, h1⟩
    · exact Equiv.Whole.GlueExamples.TauTo_ret_vis h1 hv
    · obtain ⟨X, e, k, hX, rfl⟩ := hst
      have := Equiv.Whole.GlueExamples.TauTo_det h1 hv (Equiv.Whole.GlueExamples.vis_ne_tau _ _)
        (Equiv.Whole.GlueExamples.vis_ne_tau _ _)
      exact stuck_ne_io ⟨X, e, k, hX, rfl⟩ _ _ this

theorem inv_steps4 {F : FTab} {x y : VPos} (hx : Inv x) (h : VSteps4 (Equiv.Corr.lower recurseP) F x y) :
    Inv y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (h1.1.elim (fun h => inv_vstep hx h.1) (fun h => inv_lib hx h.1))

theorem reach_inv {F : FTab} {x : VPos} (h : Reach4Call recurseP i32 "f" argsV3 F x) : Inv x := by
  obtain ⟨fv, a', s0, x0, -, he, hst, -⟩ := h
  obtain ⟨df, b0, bs', vs, σ1, σ2, va, hdf, _, _, hb, _, _, _, hx0⟩ := he
  obtain ⟨h1, h2⟩ := frmOK_entry hdf hb (some va)
  refine inv_steps4 ?_ hst
  subst hx0
  exact ⟨h1, ⟨fun c hc => by simp only [List.not_mem_nil] at hc, fun h => (h2 h).elim⟩⟩


/-- The two calls of `recurse.ll`: `bs`'s `call @f(i32 %m)` (where the code is `bs`'s tail) and
`mb0`'s `call @f(i32 1000)`. -/
theorem call_heads {fr : VFrm} (h : FrmOK fr) {iid : instr_id} {dt : dtyp} {f : exp dtyp} {t : dtyp}
    {e : exp dtyp} {pa : List param_attr} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : fr.code = ((iid, INSTR_Call (dt, f) [((t, e), pa)] anns obs), md) :: c) :
    (fr.code = bs.blk_code.drop 1 ∧ t = i32 ∧ e = EXP_Ident (ID_Local mI)) ∨
      (t = i32 ∧ e = EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D0.D0.D0.D1)))) := by
  obtain ⟨df, hdf, -, b, hb, k, hk⟩ := h
  rw [hk] at hc ⊢
  obtain ⟨-, -, md1, md2, md3, md', -, hbs, -⟩ := bs_facts
  obtain ⟨-, -, mdb, mdb', hb0c, -⟩ := b0_facts
  obtain ⟨-, -, hbzc, -⟩ := bz_facts
  obtain ⟨-, -, -, m1, m2, m', -, hmc, -⟩ := mfacts
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  rcases hdf with rfl | rfl
  · rw [fblks] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · rw [hb0c] at hc; rcases k with _ | k <;> simp [List.drop] at hc
    · rw [hbzc] at hc; simp at hc
    · rw [hbs] at hc ⊢; rcases k with _ | _ | _ | k <;> simp [List.drop] at hc ⊢
      obtain ⟨⟨⟨-, -, ⟨⟨rfl, rfl⟩, -⟩, -⟩, -⟩, -⟩ := hc
      exact Or.inl ⟨rfl, rfl⟩
  · rw [mblks] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl
    rw [hmc] at hc ⊢; rcases k with _ | _ | k <;> simp [List.drop] at hc ⊢
    obtain ⟨⟨⟨-, -, ⟨⟨rfl, rfl⟩, -⟩, -⟩, -⟩, -⟩ := hc
    exact Or.inr ⟨rfl, rfl⟩

/-- **No call of `recurse.ll`'s `@f(i32 3)` run passes a pointer**, so `BadPutsByte` never holds. -/
theorem not_badPutsByte {F : FTab} {x : VPos} (h : Reach4Call recurseP i32 "f" argsV3 F x) :
    ¬ BadPutsByte F x := by
  rintro ⟨iid, dt, f, t, e, pa, anns, obs, md, c, fv, sp, k, d, hc, -, -, he, -⟩
  obtain ⟨h0, -, hm⟩ := reach_inv h
  rcases call_heads h0 hc with ⟨hbs, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨v, hv, hnp⟩ := hm hbs
    have he' : EvalTo F (some i32) (EXP_Ident (ID_Local mI)) x.st v :=
      fun r _ k => VRun_atom r _ _ k _ _ hv
    exact hnp sp (Equiv.Whole.RunHypF3Reach.EvalTo.det he' he)
  · have he' : EvalTo F (some i32) (EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.Nil.D0.D0.D0.D1)))) x.st
        (vi (BitVec.ofNat _ 1000)) :=
      fun r _ k => VRun_atom r _ _ k _ _ (lit1000 _)
    cases Equiv.Whole.RunHypF3Reach.EvalTo.det he' he

end Equiv.Whole.FnF4Examples.RecurseRH

end RecurseRHSec

namespace Equiv.Whole.FnF4Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Numeric
open Vellvm.Semantics.InterpretationStack (FusedS)
open Equiv.Whole Equiv.Whole.FnF4 Equiv.Whole.ExamplesRunF1
open Equiv.Bridge (PtrMap ValRel MemMap MemRel)
open Equiv.Whole.RelEntry (ArgsRel)
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false


/-- The call's run hypotheses hold for `@f(i32 3)`. -/
theorem runHyp_recurse_f3 : RunHypF4Call recurseP i32 "f" argsV3 :=
  Equiv.Whole.FnF4RunHypNoMem.runHypF4Call_quiet quietD_recurse i32 "f" argsV3
    (fun _ _ h => RecurseRH.not_badPutsByte h)

/-- **Instance**: LLVM2Lean's call `@f(i32 3)` agrees with Vellvm's `i32 3` at every `LibOk`
oracle (`equiv_F4_call` with the premises above). -/
theorem agree_recurse_f3 (o : FVM.Orc) (ho : LibOk recurseM "" o) :
    ∃ μ0, EntryMap recurseP recurseM o μ0 ∧ Agree (CallRet μ0 i32) (.fin {} (.ret vI32_3))
      (ObsL (LLVM2Lean.IR.runAt {} recurseM 0 argsL3 o)) := by
  obtain ⟨fn, hfn, hsc, hdt, -⟩ := scalarCall_recurse_f
  obtain ⟨fn', hfn', hA⟩ := argsRelEntry_recurse_f3
  rw [hfn] at hfn'; cases hfn'
  obtain ⟨g, hg, oV, hV, hL⟩ := equiv_F4_call recurseP recurseM inF4_recurse scalarParams_recurse
    corrP_recurse "f" 0 fn fnIdx_recurse_f hfn hsc i32 hdt argsV3 argsL3 hA runHyp_recurse_f3
  rw [fnIdx_recurse_f] at hg; cases hg
  cases ObsV.unique hV obs_recurse_f3
  exact hL o ho

/-- **Instance**: both calls of `@f(i32 3)` return (`VEndsAt`, `runAt` at `Orc.zero`), and
`equiv_F4_call_mem`'s conclusion holds there, with returned value `i32 3`. -/
theorem mem_recurse_f3 :
    ∃ (sV : FusedS) (l : List LLVM2Lean.IR.Event) (st : LLVM2Lean.IR.St),
      VEndsAt (runVCall recurseP i32 "f" argsV3) sV vI32_3 ∧
      LLVM2Lean.IR.runAt {} recurseM 0 argsL3 FVM.Orc.zero = .ret l (.ok (.ret (.int 32 (.val 3#32))), st) ∧
      ∃ μ0, EntryMap recurseP recurseM FVM.Orc.zero μ0 ∧
        ∃ μ : MemMap, MemMap.Le μ0 μ ∧ MemRel μ sV.1 st.mem ∧ ValRel μ.ι i32 vI32_3 (.int 32 (.val 3#32)) := by
  obtain ⟨fn, hfn, hsc, hdt, -⟩ := scalarCall_recurse_f
  obtain ⟨fn', hfn', hA⟩ := argsRelEntry_recurse_f3
  rw [hfn] at hfn'; cases hfn'
  obtain ⟨sV, hV⟩ := vEndsAt_of_obsV obs_recurse_f3
  obtain ⟨l, st, hL⟩ := run_recurse_f3_zero
  exact ⟨sV, l, st, hV, hL, equiv_F4_call_mem recurseP recurseM inF4_recurse scalarParams_recurse
    corrP_recurse "f" 0 fn fnIdx_recurse_f hfn hsc i32 hdt argsV3 argsL3 hA runHyp_recurse_f3
    FVM.Orc.zero (Equiv.Whole.libOk_zero _ _) hV hL⟩


end Equiv.Whole.FnF4Examples
