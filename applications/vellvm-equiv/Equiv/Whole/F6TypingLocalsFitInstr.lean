import Equiv.Whole.F6TypingLocalsFitStep
import Equiv.Whole.F6TypingOpFits
import Equiv.Whole.F6TypingLocalsFitCex
import Equiv.Whole.UBFreeF4VecPadOnlyMem

/-!
# A non-call instruction keeps the locals fitting

`instrStepFits : InstrStepFits` (statement in `F6TypingLocalsFitStep.lean`, unchanged here). The
head instruction `i` of the top frame is an instruction of a reachable block of the frame's live
definition `d` (`Reach4.codeSuffix`, as in `head_typed`), so F5's `instrOkD5` holds for it and
`TyOkD` gives `opTyOk` for its operands and `selectOk`. By its shape:

* `comment`: the state is kept (`RelF4.comment_run`);
* an operation `%id = op`: the run evaluates `op` from `x.st` (`WalkLeafF5.opState5`: the state is
  kept) and writes its value to `%id`. `CorrP` relates the instruction to an LLVM2Lean instruction
  (`InstRel`, through the definition's `FuncRel`), which gives `opTy op = some t`
  (`defTy_of_instRel`) and the element-type facts `opEltOk op`; `opResult_fits` then says the value
  fits `t`, and `envTy_code` (with `Corr`'s `defsNodup`) that `t` is `%id`'s type in `tyEnv`;
* `alloca`: the value written is a pointer (`RelF4.alloca_run_inv`, `AllocaAux.alloca_run`), and
  `%id`'s type is `ptr`;
* `load`: the premise `LoadFitsLeaf`;
* `store`: the locals are kept (`store_run5`, `UBFreeF4VecPadOnly.store_run` at F5 atoms);
* any other shape fails `instrOkD5`, and a call is excluded by `isCall i = false`.
-/

namespace Equiv.Whole.F6Typing

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.EOU
open Equiv.Sim.VInstr
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos EvalTo ptrOf RunsTo TauTo.ret_of TauTo.not_vis_ret
  TauTo.ret_ret TauTo.tau_inv VRun_mem_bind)
open Equiv.Whole.RelF4 (KeepS GlobPtrs vrun_bind_ret vrun_ret_ret vrun_eou_ret)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace InstrStep

/-- **Adding a binding at its static type keeps `EnvFits`.** -/
theorem envFits_add {env : List (raw_id × dtyp)} {l : Vellvm.Semantics.Handlers.Local.local_env}
    {x : raw_id} {v : dvalue} {t : dtyp} (hE : EnvFits env l) (ht : envTy env x = some t)
    (hv : fitsD t v = true) : EnvFits env (Maps.add x v l) := by
  intro y w u hw hu
  by_cases hxy : x = y
  · subst hxy
    rw [Equiv.Sim.RMLaw.lookup_add_eq] at hw
    cases hw
    rw [ht] at hu
    cases hu
    exact hv
  · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hxy] at hw
    exact hE y w u hw hu

/-- An F5 atom's run from `s` returns in `s` (`WalkLeafF5.KeepS.atom5`): the rest of the run
starts at `s` (`UBFreeF4VecPadOnly.atom_step` at `atomD5`). -/
theorem atom_step5 {F : FTab} (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (he : Equiv.Corr.atomD5 gl e = true) {X : Type} (k : dvalue → CFGtop X) (s s' : FusedS) (x : X)
    (h : TauTo ((VRunner (mcfg_ctx F) X).run (ITree.bind (denote_exp' (some dt) e) k) s) (Ret (s', x))) :
    ∃ a, TauTo ((VRunner (mcfg_ctx F) X).run (k a) s) (Ret (s', x)) := by
  obtain ⟨s1, a, h1, h2⟩ := vrun_bind_ret h
  cases Equiv.Whole.WalkLeafF5.KeepS.atom5 (mcfg_ctx F) gl dt e he s s1 a h1
  exact ⟨a, h2⟩

/-- **A returning `store` of F5 atoms** keeps the locals and globals (`s' = (σ', s.2)`):
`UBFreeF4VecPadOnly.store_run` with `atomD5` for `atomD4`. -/
theorem store_run5 (F : FTab) (gl : List global_id) (n : int_ast) (t pt : dtyp) (v p : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (s s' : FusedS)
    (hpt : Equiv.Corr.ptrD pt = true) (hv : Equiv.Corr.atomD5 gl v = true)
    (hp : Equiv.Corr.atomD5 gl p = true)
    (hrun : RunsTo F (denote_instr ((IVoid n, INSTR_Store (t, v) (pt, p) anns), md) va) s () s') :
    ∃ σ', s' = (σ', s.2) := by
  have hpt' : pt = .DTYPE_Base .DTYPE_Pointer := by
    cases pt <;> simp [Equiv.Corr.ptrD] at hpt
    rename_i b; cases b <;> simp at hpt ⊢
  subst hpt'
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  rw [Equiv.Sim.InstrF3.denote_instr_store n t v p anns md va, bind_bind] at h0
  obtain ⟨w, h1⟩ := atom_step5 gl t v hv _ s s' () (by simpa only [VRunner, VRun_ret] using h0)
  rw [bind_bind] at h1
  obtain ⟨a, h2⟩ := atom_step5 gl _ p hp _ s s' () h1
  rcases Equiv.Sim.InstrF3.assert_alignment_cases a anns (Equiv.Sim.InstrF3.storeAlignMsg md) with hal | hal <;>
    rw [hal, bind_bind] at h2
  · rw [VRun_EOU_ret] at h2
    simp only [VRunner] at h2
    by_cases hnp : a = DVALUE_Base DVALUE_Poison
    · subst hnp
      simp only [Equiv.Sim.InstrF3.storeV] at h2
      have e : ∀ {Y Z : Type} (k : Y → CFGtop Z),
          ITree.bind (raiseUB (Equiv.Sim.InstrF3.storePoisonMsg md) : CFGtop Y) k =
            raiseUB (Equiv.Sim.InstrF3.storePoisonMsg md) := fun k => bind_void _ k
      rw [e, e, VRun_raiseUB] at h2
      simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
      exact (TauTo.not_vis_ret h2).elim
    rw [bind_bind, Equiv.Sim.InstrF3.storeV_ne md t a w hnp, Equiv.Sim.InstrF3.store_eq, bind_vis,
      VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h2
    generalize hR : Equiv.Ops.runMemE (handle_memoryM (Store t a w)) s.1 = R at h2
    cases R with
    | raise_ret r =>
      obtain ⟨σ', u⟩ := r
      cases u
      simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, VRun_ret] at h2
      have := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h2)))
      cases this
      exact ⟨σ', rfl⟩
    | _ =>
      simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast',
        ITree.trigger, bind_vis, bind_bind] at h2
      exact (TauTo.not_vis_ret h2).elim
  · rw [VRun_EOU_ub] at h2
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
    exact (TauTo.not_vis_ret h2).elim

open LLVM2Lean.IR (Module Inst) in
open Equiv.Corr (InstRel) in
/-- **The element-type facts of an operation from `CorrP`** (`opEltOk`): `ExpInstRel.insertValue`
with `shapeOk`'s `t.path? is == some et`, `ExpInstRel.insertElement`'s vector type, and
`ExpInstRel.shuffleVector`'s single operand type. -/
theorem opEltOk_of_instRel {m : Module} {sc : Equiv.Corr.Scope} {x : raw_id} {op : exp dtyp}
    {md : List (metadata dtyp)} {i : Inst} (hI : InstRel m sc (IId x) (INSTR_Op op) md i)
    (hsh : i.shapeOk m = .ok ()) : opEltOk op := by
  cases hI with
  | op hE =>
    cases hE with
    | @insertValue dt det e v idxs t et a x is ht hte _ _ hidx =>
      simp only [opEltOk]
      simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.req] at hsh
      split at hsh
      · rename_i hsz
        simp only [Bool.and_eq_true, beq_iff_eq] at hsz
        obtain ⟨dt', hpd, hrt⟩ := pathTy_of_tyPath idxs is ht hidx hsz.2
        rw [hpd, Equiv.Sim.Instr.TyRel.inj hrt hte]
      · cases hsh
    | insertElement ht hte =>
      cases ht
      rename_i hu
      simp only [opEltOk, vecElt]
      rw [Equiv.Sim.Instr.TyRel.inj hu hte]
    | shuffleVector => rfl
    | _ => trivial

end InstrStep

open InstrStep in
/-- **`InstrStepFits`**: a non-call instruction keeps the top frame's locals fitting its
definition's static environment. -/
theorem instrStepFits : InstrStepFits := by
  intro hLF p m F x d i c s' hC hp hty hr hd hbm hlive hcur hE hcode hcall hrun
  have h4 := reach4_of_reach6 hr
  have hD : Equiv.Corr.f5frD? false (Equiv.Corr.lower p) = true :=
    Equiv.Corr.lower_F5 p (hp.elim Equiv.Fragment.InF4.inF5 id)
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  obtain ⟨b, pre, hb, hbc⟩ := (Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix h4).1
  rw [hbm, Equiv.Whole.CallGlue.findBlock_ocfg_map] at hb
  have hvb : b ∈ blks (df_instrs d) := List.mem_of_find?_eq_some hb
  have hi : ((iid, ins), md) ∈ b.blk_code := by rw [hbc, hcode]; simp
  have hok := (Equiv.Whole.InF5Facts.instrOkD5_of_f5frD hD hd hvb hi).1
  have hbR : b ∈ reachB (df_instrs d) := List.mem_filterMap.2 ⟨_, hcur, hb⟩
  have hdt : defTyOk (Equiv.Corr.lower p) d = true := by
    simp only [TyOkD, Bool.and_eq_true, List.all_eq_true] at hty
    simpa [hlive] using hty.1 d hd
  simp only [defTyOk, Bool.and_eq_true, List.all_eq_true] at hdt
  have hbi := (hdt.1 b hbR).1 _ hi
  have hN := Equiv.Whole.F6TypingLocalsFitCex.corr_defsNodup hC.1 d hd
  have hgp := Equiv.Whole.UBFreeF4VecPadOnly.Reach4.globPtrs h4
  cases ins with
  | INSTR_Comment str =>
    rw [Equiv.Whole.RelF4.comment_run F iid str md x.top.va x.st s' hrun]
    exact hE
  | INSTR_Call => simp [Equiv.Whole.RunHypF3.isCall] at hcall
  | INSTR_Op op =>
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD5] at hok
    | IId id =>
      -- `CorrP` relates the instruction to an LLVM2Lean instruction.
      obtain ⟨ws, hcw⟩ := hC.1
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hd
      obtain ⟨w, fn, -, -, hR, hW⟩ := fn_of_def hcw hk
      obtain ⟨l, hvbl⟩ := reachB_labelled hR b hbR
      obtain ⟨bl, hbl⟩ := block_of_vblockOf hR hvbl
      obtain ⟨vb', hvb', sc0, -, -, -, hCR, -⟩ := Equiv.Whole.Scope.blockRel_at hR hbl
      rw [hvbl] at hvb'
      cases hvb'
      have hFw := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hbl)
      obtain ⟨sc', ii, hI, hii⟩ := codeRel_mem hCR _ hi
      have hsh := Equiv.Corr.shapeOk_of_wfList hFw.insts ii hii
      have hva : ∀ cl, ii = .call cl → cl.fty.varargs = false := by
        intro cl hcl
        subst hcl
        cases hI with
        | op hE' => cases hE'
      obtain ⟨t, ht, -⟩ := defTy_of_instRel hI hsh hva
      have hel := opEltOk_of_instRel hI hsh
      -- The run: evaluate `op` from `x.st`, then write `%id`.
      have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
      simp only [VRunner, VRun_ret] at h0
      rw [denote_instr_op, bind_bind, VRun_bind] at h0
      obtain ⟨⟨s1, v⟩, hev, hk⟩ := Equiv.Whole.RelF4.tauTo_bind_ret_inv4 h0
      simp only [lwrite_eq, bind_vis, bind_ret_l, VRun_write, VRun_ret] at hk
      have hst := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv hk)))
      simp only [Prod.mk.injEq, and_true] at hst
      subst hst
      have hF : Equiv.Corr.opOkD5 false (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) op = true := by
        simpa [Equiv.Corr.instrOkD5] using hok
      have hs1 := Equiv.Whole.WalkLeafF5.opState5 (mcfg_ctx F) _ op x.st s1 v hF hev
      subst hs1
      simp only [locals_withLocals]
      exact envFits_add hE (envTy_code hN hvb hi ht)
        (opResult_fits (mcfg_ctx F) _ x hgp _ hE op t x.st v hF (fun o ho => hbi.1 o ho) hbi.2 hel
          ht hev)
  | INSTR_Alloca t anns =>
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD5] at hok
    | IId id =>
      have hok' : Equiv.Corr.memTyD5 t = true ∧ anns.all Equiv.Corr.allocaAnnD = true := by
        simpa only [Equiv.Corr.instrOkD5, Bool.and_eq_true] using hok
      have hne := Equiv.Corr.numElems_none hok'.2
      have hv := Equiv.Sim.MemF5Helpers.dtyp_eqb_void_of_memTyD5 hok'.1
      obtain ⟨σ', v, hR', rfl⟩ :=
        Equiv.Whole.RelF4.alloca_run_inv F id t anns md x.top.va x.st s' hne hv hrun
      rw [Equiv.Ops.AllocaAux.alloca_run t 1 _ x.st.1 hv] at hR'
      cases hR'
      simp only [locals_withLocals]
      exact envFits_add hE (envTy_code hN hvb hi rfl) rfl
  | INSTR_Load t pp anns =>
    obtain ⟨pt, pe⟩ := pp
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD5] at hok
    | IId id =>
      obtain ⟨v, hv, hl⟩ := hLF p m F x id t pt pe anns md c s' hC hp hty hr
        ⟨d, hd, hbm, hlive, hcur, hE⟩ hcode hrun
      rw [hl]
      exact envFits_add hE (envTy_code hN hvb hi rfl) hv
  | INSTR_Store tv pp anns =>
    obtain ⟨t, ev⟩ := tv
    obtain ⟨pt, pe⟩ := pp
    cases iid with
    | IId _ => simp [Equiv.Corr.instrOkD5] at hok
    | IVoid n =>
      simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hok
      obtain ⟨σ', rfl⟩ := store_run5 F _ n t pt ev pe anns md x.top.va x.st s' hok.1.1.2 hok.1.1.1.2
        hok.1.2 hrun
      exact hE
  | _ => cases iid <;> simp [Equiv.Corr.instrOkD5] at hok

end Equiv.Whole.F6Typing
