import Equiv.Sim.InstrF4Mem
import Equiv.Sim.CodeSim4X
import Equiv.Sim.NoFrag4Mem
import Equiv.Sim.MemIntrSite
import Equiv.Sim.HeapCallSim4

/-!
# F4's memory-intrinsic call site: `memIntr_sim4`

`llvm.memcpy`/`memmove`/`memset` at F4, as one `CodeSim4` step: a Vellvm intrinsic call related by
`InstRel.call` to LLVM2Lean's `Callee.intrinsic`. The proof dispatches to the site lemmas
(`MemIntrSite.memsetSite_sim3`, `_poison`, `memcpySite_sim3`, `memmoveSite_sim3`), lifted by
`CodeSim4.codeSim4_of_codeSim3`.

The statement has the following shape on the stub (`CodeSim4.memIntr_sim4`):
* `hok`: the call's shape, `Corr.memIntrCallOk` (`memIntrCallOk_parts`: argument/function/return
  attributes, tail kind), from `memIntrCallsOkD` under `InF4L`;
* `hbulk`: no bulk limit (the site lemmas' `memsetExec_run'`);
* `gs`, `hpad`: the pad map (`MemInv.memset`/`memcpy`);
* `hG`, `hgo`: a pointer operand may be `@g` (`InstrF4Mem.addr_opd4`);
* `hNF`: `InstrF4Mem.NoFrag4`, for the bytes `memcpy`/`memmove` read (the site lemmas' `hsrc`).
It lives here, not in `CodeSim4`, because `NoFrag4` is in `InstrF4Mem`, which imports `CodeSim4`.

An access the two sides treat differently is excused, `CodeSim4.MemIntrExcusedI` (a 4th
disjunct of `ExcusedI4`), and `GlueF4.IntrAccessOk` (a 5th conjunct of `RunHypF4`) excludes it on a
reachable position. The cases with no site lemma (a `null`/`poison` pointer
argument, a `0`-byte access through a pointer that is not an allocation's, and an access
`BlockExcused` excuses that `BadIntrAccess` does not, `IntrRestX`) have their own named
statements. The excuse `MemIntrExcusedI` is exactly `BadIntrAccess`'s three cases
(`CodeSim4.IntrAccessX`).

`memIntr_sim4` itself and these cases are in `MemIntrSim4Dispatch`, which imports these cases' site
lemmas (`MemIntrSiteNull`, built on this file's `memIntrSite_core4`).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomD4 isGlobalD)
open Equiv.Sim.InstrF4Mem (NoFrag4 GlobalOpd)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf instrMentionsD)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg)
open FVM (Orc)
set_option autoImplicit false

/-! ## `memIntrCallOk`'s shape and the call's relation (helpers for the dispatch) -/

namespace Equiv.Corr
section MemIntrShape
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
theorem volFalseArg_shape {a : (dtyp × exp dtyp) × List param_attr} (h : volFalseArg a = true) :
    ∃ e as, a = ((.DTYPE_Base (.DTYPE_I .xH), e), as) ∧ memIntrFalseLit e = true := by
  unfold volFalseArg at h
  split at h
  · rename_i e as
    simp only [Bool.and_eq_true] at h
    exact ⟨e, as, rfl, h.1⟩
  · cases h

theorem memIntrCallOk_shape {id : instr_id} {ins : instr dtyp}
    (h : memIntrCallOk (id, ins) = true) :
    ∃ n s i a0 a1 a2 e3 at3 anns, id = .IVoid n ∧
      ins = .INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name s)))
        [a0, a1, a2, ((.DTYPE_Base (.DTYPE_I .xH), e3), at3)] anns [] ∧
      memIntr? s = some i ∧ memIntrFalseLit e3 = true := by
  unfold memIntrCallOk at h
  split at h
  · rename_i n s args anns obs hm
    simp only [Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨⟨hs, rfl⟩, hl⟩, hv⟩, -⟩, -⟩ := h
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hs
    match args, hl, hv with
    | [a0, a1, a2, a3], _, hv =>
      simp only [List.getLast?, Option.map_some, Option.getD_some] at hv
      obtain ⟨e3, at3, rfl, he⟩ := volFalseArg_shape hv
      exact ⟨n, s, i, a0, a1, a2, e3, at3, anns, rfl, rfl, hi, he⟩
  · cases h

theorem pAttrRel_immarg {t : LLVM2Lean.IR.Ty} {l : List param_attr} {a : LLVM2Lean.IR.ParamAttrs}
    (hl : l.all memIntrAttrOk = true) (h : PAttrRel t l a) : a = {} := by
  cases l with
  | nil => exact h.nil_eq
  | cons x r =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    obtain ⟨hx, -⟩ := hl
    match x, hx with
    | .PARAMATTR_Immarg, _ =>
      simp [PAttrRel, pAttrs?, pAttr?] at h

theorem pSplitRel_immarg {t : LLVM2Lean.IR.Ty} {l : List param_attr} {a c : LLVM2Lean.IR.ParamAttrs}
    (hl : l.all memIntrAttrOk = true) (h : PSplitRel t l a c) : a = {} := by
  obtain ⟨s, c', rfl, hs, -⟩ := h
  simp only [List.all_append, Bool.and_eq_true] at hl
  exact pAttrRel_immarg hl.1 hs

theorem argsRel_immarg {m sc} : ∀ {cps : List LLVM2Lean.IR.ParamAttrs}
    {args : List ((dtyp × VExp) × List param_attr)} {las : List LLVM2Lean.IR.Arg},
    ArgsRel m sc cps args las → args.all (fun p => p.2.all memIntrAttrOk) = true →
    las.all (fun a => a.attrs == {}) = true
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons hp _ _ _ hr, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨by rw [pSplitRel_immarg h.1 hp]; rfl, argsRel_immarg hr h.2⟩


theorem callee_memIntr {m : LLVM2Lean.IR.Module} {s : string} {cl : LLVM2Lean.IR.Callee} {i : LLVM2Lean.IR.Intrinsic}
    (hi : memIntr? s = some i) (hn : callNameOk s cl = true) (hc : CalleeRel m s cl) :
    cl = .intrinsic i := by
  cases hc with
  | defined _ _ => rename_i f fn; have := callNameOk_defined hn; simp [memIntr?, this] at hi
  | external _ _ =>
    unfold callNameOk at hn
    unfold memIntr? at hi
    unfold heapFn? at hn
    split at hn <;> simp_all <;> split at hi <;> simp_all
  | intrinsic h => rw [hi] at h; cases h; rfl



theorem memIntr_sig {s i fty} (hi : memIntr? s = some i)
    (hs : LLVM2Lean.IR.Intrinsic.sigOk i fty = true) :
    fty.varargs = false ∧ fty.ret = .void ∧ ∃ w, 0 < w ∧
      ((i = .memset ∧ fty.params = [.ptr 0, .int 8, .int w, .int 1]) ∨
       ((i = .memcpy ∨ i = .memmove) ∧ fty.params = [.ptr 0, .ptr 0, .int w, .int 1])) := by
  unfold memIntr? at hi
  split at hi <;> cases hi <;>
    simp only [LLVM2Lean.IR.Intrinsic.sigOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hs <;>
    obtain ⟨hva, hr, hp⟩ := hs <;> refine ⟨hva, hr, ?_⟩ <;> split at hp <;>
    first | (rename_i w _; exact ⟨w, by simpa using hp, by simp_all⟩) | cases hp

theorem memIntrCall_parts {m : LLVM2Lean.IR.Module} {sc : Scope} {id : instr_id} {ins : instr dtyp}
    {md : VMd} {c : LLVM2Lean.IR.Call} {Γ : LLVM2Lean.IR.Ctx}
    (hI : InstRel m sc id ins md (.call c)) (hok : memIntrCallOk (id, ins) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ()) :
    ∃ n s i a0 a1 a2 e3 at3 anns fty largs tk, id = .IVoid n ∧
      ins = .INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name s)))
        [a0, a1, a2, ((.DTYPE_Base (.DTYPE_I .xH), e3), at3)] anns [] ∧
      memIntr? s = some i ∧ memIntrFalseLit e3 = true ∧
      c = ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, none⟩ ∧
      [a0, a1, a2, ((.DTYPE_Base (.DTYPE_I .xH), e3), at3)].all (fun p => p.2.all memIntrAttrOk) = true ∧
      ann_fun_attributes anns = [] ∧ (ann_ret_attributes anns).isEmpty = true ∧
      Vellvm.Syntax.LLVMAst.metadata_range md = none ∧
      largs.all (fun a => a.attrs == {}) = true ∧ (tk = .none ∨ tk = .notail) ∧
      largs.length = 4 ∧ fty.params = largs.map (·.ty) ∧ fty.ret = .void ∧
      (∃ w, 0 < w ∧
        ((i = .memset ∧ fty.params = [.ptr 0, .int 8, .int w, .int 1]) ∨
         ((i = .memcpy ∨ i = .memmove) ∧ fty.params = [.ptr 0, .ptr 0, .int w, .int 1]))) ∧
      ArgsRel m sc [] [a0, a1, a2, ((.DTYPE_Base (.DTYPE_I .xH), e3), at3)] largs := by
  obtain ⟨n, s, i, a0, a1, a2, e3, at3, anns, rfl, rfl, hi, he⟩ := memIntrCallOk_shape hok
  obtain ⟨hpa, hfa, hra, htk⟩ := memIntrCallOk_parts hok
  cases hI with
  | call hC =>
  obtain ⟨s', hf, hnm, hcal, hty, hA, -, hcc0, hcc, hfat, hrat, hmd, hmd', htl⟩ := hC
  cases hf
  have hcl := callee_memIntr hi hnm hcal
  obtain ⟨callee, fty, largs, attrs, rattrs, tk, md', cc⟩ := c
  simp only at hcl hcc hmd' htl hfat hrat hA hty ⊢
  subst hcl hcc hmd' htl
  rw [hfa] at hfat
  have hat0 := FnAttrRel.nil_call_eq hfat
  have hra0 : ann_ret_attributes anns = [] := List.isEmpty_iff.1 hra
  rw [hra0] at hrat
  have hr0 := (PSplitRel.nil_eq hrat).1
  subst hat0 hr0
  have hsig : LLVM2Lean.IR.Intrinsic.sigOk i fty = true := by
    have hs := (Equiv.Sim.Instr.Inst.wf_ok hw).2
    cases hn : LLVM2Lean.IR.Intrinsic.sigOk i fty
    · simp [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hn, Bind.bind, Except.bind,
        FVM.FrontendKit.req] at hs
    · rfl
  obtain ⟨hva, hret, hsg⟩ := memIntr_sig hi hsig
  simp only [CallTyRel, hva, Bool.false_eq_true, ↓reduceIte] at hty
  simp only [calleeAttrs] at hA
  have hlen : largs.length = 4 := by
    have := congrArg List.length hty.2; simp at this
    rcases hsg with ⟨w, -, ⟨-, hp⟩ | ⟨-, hp⟩⟩ <;> rw [hp] at this <;> simpa using this.symm
  exact ⟨n, s, i, a0, a1, a2, e3, at3, anns, fty, largs, _, rfl, rfl, hi, he, rfl, hpa, hfa, hra,
    hmd, argsRel_immarg hA hpa, htk, hlen, hty.2, hret, hsg, hA⟩

end MemIntrShape
end Equiv.Corr

namespace Equiv.Sim.MemIntrSim4


theorem atomD4_of_ptr {m sc e p} (h : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p) :
    Equiv.Sim.LocalsLive4.atomD4 e = true := by
  cases h with
  | loc _ => rfl
  | const hc => cases hc <;> rfl

theorem atomD2_of_int {m sc sz e p} (h : Equiv.Corr.OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e p) :
    Equiv.Corr.atomD2 e = true := by
  cases h with
  | loc _ => rfl
  | const hc => cases hc <;> rfl

theorem atomVal4_int {m sc sz e p} (h : Equiv.Corr.OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e p)
    (l genv t) : Equiv.Sim.LocalsLive4.atomVal4 l genv t e = Equiv.Sim.InstrF2.atomVal2 l t e := by
  cases h with
  | loc _ => rfl
  | const hc => cases hc <;> rfl

theorem run_of_evalsTo [Who] {ρ : Env} {p : LLVM2Lean.IR.Opd} {o : FVM.Orc} {s : St} {v : Val}
    (h : Equiv.Sim.InstrF4Mem.EvalsTo ρ p o s v) : (p.eval ρ : M Val).run o s = .ret [] (.ok v, s) := by
  have := h (fun x => (pure x : M Val)); simp only [bind_pure] at this; rw [this]; rfl



attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Block
variable [Who]

/-! ## Vellvm's side with F4 operands (`atomVal4`: a pointer argument may be `@g`) -/

section VRun4
open Equiv.Sim.VIntr Equiv.Sim.Call Equiv.Sim.MemIntrSite

omit [Who] in
/-- `VIntr.VRun_call_args_immarg` with the arguments F4 atoms (`InstrF4Mem.VRun_atom4`). -/
theorem VRun_call_args_immarg4 {R O : Type} (r : Runner R O) (msg : string)
    (args : List ((dtyp × exp dtyp) × List param_attr))
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true)
    (k : List (dtyp × dvalue) → CFGtop R) (st : FusedS) (dvs : List dvalue)
    (h : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
      some dvs) :
    TauTo (r.run (ITree.bind (denote_call_args args msg) k) st) (r.run (k (callArgs args dvs)) st) := by
  induction args generalizing dvs k with
  | nil =>
    simp only [List.mapM_nil] at h
    cases h
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, bind_ret_l]
    exact .refl _
  | cons a args ih =>
    obtain ⟨⟨t, e⟩, at'⟩ := a
    simp only [List.all_cons, Bool.and_eq_true] at hpa
    obtain ⟨ha, hpa⟩ := hpa
    simp only [List.mapM_cons] at h
    cases hv : Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some t) e with
    | none => rw [hv] at h; cases h
    | some v =>
    rw [hv] at h
    cases hvs : List.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st)
        (some p.fst.fst) p.fst.snd) args with
    | none => simp only [hvs] at h; cases h
    | some vs =>
    simp only [hvs] at h
    cases h
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      apply_attrs_immarg _ ha, bind_ret_l] at ih ⊢
    refine (InstrF4Mem.VRun_atom4 r (some t) e _ st v hv).trans ?_
    exact ih hpa _ vs hvs

omit [Who] in
/-- `VIntr.VRun_intr_to_event` with F4 arguments. -/
theorem VRun_intr_to_event4 {R O : Type} (r : Runner R O) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (dvs : List dvalue)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
      some dvs) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st)
      (r.run (Vis (intrE (Intrinsic dt s (callArgs args dvs) va))
        (fun y => ITree.bind (callPost id dt anns md y) k)) st) := by
  simp only [denote_instr, operand_bundles_nil, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint,
    ITree.bind_eq, bind_bind, bind_ret_l, hfa, check_call_return_args]
  refine (VRun_call_args_immarg4 r _ args hpa _ st dvs hdvs).trans ?_
  simp only [intrinsic, ITree.trigger, bind_vis, bind_ret_l]
  refine .of_eq ?_
  simp only [callPost, hfa, bind_bind, intrE]
  congr 2; funext y; congr 1; funext res
  cases res <;> cases id <;> rfl

omit [Who] in
/-- `MemIntrSite.VRun_memIntr` with F4 arguments. -/
theorem VRun_memIntr4 {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some fam) (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (k : Unit → CFGtop R) (st : FusedS) (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (σ' : VState) (u : Unit) (h : Equiv.Ops.runMemE (memHandler fam bs) st.1 = .raise_ret (σ', u)) :
    TauTo (r.run (ITree.bind (denote_instr ((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st) (r.run (k ()) (σ', st.2)) := by
  refine (VRun_intr_to_event4 r _ dt s args anns md va _ hint hpa hfa k st _ hdvs).trans ?_
  refine (r.intr _ _ _ va _ hint hfam.memFam _ st σ' (.inr Vellvm.Semantics.Implementations.Memory.NONE) ?_).trans ?_
  · rw [Equiv.Ops.memM_interp_eq_runMemE, callArgs,
      runMemE_intr_mem _ _ _ _ _ _ hint hfam (by simp [hl]), h]
    rfl
  · exact VRun_call_post r _ dt anns md hfa hra hmd k _ _

omit [Who] in
/-- `MemIntrSite.VRun_memIntr_ub` with F4 arguments. -/
theorem VRun_memIntr_ub4 {R O : Type} (r : Runner R O) (hlaw : IntrUbLaw r) (n : int_ast) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some fam) (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (msg : string) (h : Equiv.Ops.runMemE (memHandler fam bs) st.1 = .raise_ub msg) :
    TauTo (r.run (ITree.bind (denote_instr ((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st) (raiseUB msg) := by
  refine (VRun_intr_to_event4 r _ dt s args anns md va _ hint hpa hfa k st _ hdvs).trans ?_
  refine hlaw _ _ _ va _ hint hfam.memFam _ st msg ?_
  rw [Equiv.Ops.memM_interp_eq_runMemE, callArgs,
    runMemE_intr_mem _ _ _ _ _ _ hint hfam (by simp [hl]), h]
  rfl

end VRun4

/-! ## LLVM2Lean's call step with arguments checked at the call's state (`PlainVAt`)

`MemIntrSite.beginCall_intr`/`blockStep_intr` take `PlainV` (the empty attribute checks are the
identity in every state). A pointer argument's check reads its block's address
(`ValMd.applyLeaf_ptr_mem`), so it holds only at a state where the block is mapped:
`HeapCallSim4.PlainVAt o s`, which `plainVAt_of`/`plainVAt_ptr` give. -/

section LAt
open Equiv.Sim.MemIntrSite Equiv.Sim.HeapCallSim4
open LLVM2Lean.IR (FnTy Arg CallConv TailKind Intrinsic Call CallTarget beginCall callResult evalCallArgs
  abiMismatch abiMismatchReads_none argsRefusal? vaTailTag chargeCopies_zero)
variable {cfg : SemCfg} {m : Module} {o : Orc}

theorem beginCall_intrAt {caller : Func} {ρ : Env} {i : Intrinsic} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {s : St}
    (hat : args.all (fun a => a.attrs == {}) = true)
    (htk : tk = .none ∨ tk = .notail)
    (hlen : args.length = vs.length)
    (hev : ∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainVAt o s p.2) :
    (beginCall cfg m caller ρ ⟨.intrinsic i, fty, args, {}, {}, tk, {}, cc⟩ : M _).run o s =
      ((Intrinsic.exec i vs fty cfg : M Val) >>= fun v =>
        (callResult ⟨.intrinsic i, fty, args, {}, {}, tk, {}, cc⟩ {} vs v : M Val) >>= fun w =>
          pure (Sum.inr w)).run o s := by
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
  have hmis : abiMismatch (args.map (·.attrs)) {} [] {} fty.params.length = none := by
    simp only [abiMismatch]
    rw [abiMismatchArgs_plain 0 _ (by
      simp only [List.all_eq_true] at hsite ⊢
      exact fun x hx => hsite x (List.mem_of_mem_take hx))]
    rfl
  have hrd := abiMismatchReads_none hmis
  have href := argsRefusal_plain [] (fun _ => rfl) 0 args hat
  have hbv : args.any (·.attrs.byval.isSome) = false := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    exact List.any_eq_false.mpr fun a ha => by simp [hat a ha]
  have hR : (⟨.intrinsic i, fty, args, {}, {}, tk, {}, cc⟩ : Call).intrinsicRefusal? = none := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    have h1 : args.any (fun a => a.attrs.writable || a.attrs.byval.isSome) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    have h2 : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
      List.any_eq_false.mpr fun a ha => by simp [hat a ha]
    simp only [Call.intrinsicRefusal?, Call.intrinsicWriteRefusal?, Call.refusal?, h1, h2]
    rfl
  have hE : (evalCallArgs cfg 0 ρ [] 0 args none : M (List Val)).run o s = .ret [] (.ok vs, s) := by
    simp only [evalCallArgs, chargeCopies_zero]
    rw [LLVM2Lean.IR.run_bind_ret (run_checkCallArgs_at (fun _ => rfl) 0 args vs hlen hat hev)]
    simp only [L.checkStoreBacks_vals, L.raiseRefused_vals, L.makeCopies_vals, pure_bind]
    rfl
  simp only [beginCall, hrd, hmis, href, hbv, Bool.false_eq_true, ↓reduceIte, hR]
  rw [LLVM2Lean.IR.run_bind_ret hE]
  have htb : (tk == TailKind.tail || tk == TailKind.musttail) = false := by
    rcases htk with rfl | rfl <;> decide
  simp only [vaTailTag, htb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]

/-- `MemIntrSite.blockStep_intr` with the arguments' checks at `s` (`PlainVAt`). -/
theorem blockStep_intrAt {call : CallTarget → M Ret} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → LLVM2Lean.IR.BMl Ret} {i : Intrinsic} {fty : FnTy} {args : List Arg}
    {cc : Option CallConv} {vs : List Val} {s : St}
    (hat : args.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail)
    (hlen : args.length = vs.length)
    (hev : ∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainVAt o s p.2)
    (r : Except LLVM2Lean.IR.Outcome (Unit × LLVM2Lean.IR.Mem))
    (hx : (Intrinsic.exec i vs fty cfg : M Val).run o s = Equiv.Ops.memsetOut s r) :
    (FVM.blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k
        (.call ⟨.intrinsic i, fty, args, {}, {}, tk, {}, cc⟩))).run o s =
      match r with
      | .ok (_, m') => (FVM.blockStep (k .unit)).run o (s.setMem m')
      | .error e => .ret [] (.error e, s) := by
  have hb : (beginCall cfg m caller ρ ⟨.intrinsic i, fty, args, {}, {}, tk, {}, cc⟩ : M _).run o s =
      match r with
      | .ok (_, m') => .ret [] (.ok (Sum.inr .unit), s.setMem m')
      | .error e => .ret [] (.error e, s) := by
    rw [beginCall_intrAt hat htk hlen hev]
    cases r with
    | error e => exact FVM.SemM.run_bind_error hx
    | ok p =>
      obtain ⟨_, m'⟩ := p
      rw [LLVM2Lean.IR.run_bind_ret hx]
      simp only [callResult_unit hat, pure_bind]
      rfl
  simp only [LLVM2Lean.IR.stepI, FVM.blockStep_lift_bind]
  cases r with
  | error e => exact FVM.SemM.run_bind_error hb
  | ok p =>
    obtain ⟨_, m'⟩ := p
    exact LLVM2Lean.IR.run_bind_ret hb

end LAt

/-! ## The generic site at F4 -/

open Equiv.Sim.MemIntrSite in
open Equiv.Sim.InstrF2 (PlainV) in
open LLVM2Lean.IR (FnTy Arg CallConv TailKind Outcome) in
/-- **`MemIntrSite.memIntrSite_core` at F4**: the arguments are F4 atoms (`atomVal4` at `genv`, so a
pointer argument may be `@g`), the locals invariant is `LocalsLive4`, and the conclusion is
`CodeSim4`. The proof is the F3 core's. `CodeSim4X P`: the ok result is
`(μ, l, s.setMem m')` for LLVM2Lean's result memory `m'`, and `hP` gives `P` there. -/
theorem memIntrSite_core4X {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (i : LLVM2Lean.IR.Intrinsic) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (L : Except Outcome LLVM2Lean.IR.Mem)
    (hx : (LLVM2Lean.IR.Intrinsic.exec i vs fty cfg : M Val).run o s = Equiv.Ops.memsetOut s (L.map ((), ·)))
    (hS : Equiv.Ops.MemResultRel.Strict (fun (σ', _) (_, m') => Equiv.Ops.MemInv μ σ' m')
      (Equiv.Ops.runMemE (memHandler fam bs) σ) (L.map ((), ·)))
    (hV : (∃ σ', Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ', ()) ∧ VFrameStep σ σ') ∨
      ∃ e, Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ub e)
    (hLm : ∀ m', L = .ok m' → Equiv.Ops.MetaSame s.mem m' ∧ m'.frames = s.mem.frames)
    (hcanon : ∀ σ' u m', Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ', u) →
      L = .ok m' → Equiv.Ops.PtrFragCanon μ σ' m')
    (hF3 : ∀ σ' u m', Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ', u) → L = .ok m' →
      read_byte_raw_mem σ'.state_memory_stack.Memory_stack_memory (Z.ofInt 0) = none ∧
      ∀ b k, m'.meta? b = some k → k.kind = .stack → ∀ o q j as, m'.byteAt b o ≠ .frag q j as)
    (hP : ∀ m', L = .ok m' → P μ l (s.setMem m')) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] := by
  have hx' := hx
  have hdvs' : ∀ st : FusedS, locals st = l → globals st = genv →
      args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
        some (bs.map .DVALUE_Base) :=
    fun st h h' => by rw [h, h']; exact hdvs
  generalize hR : Equiv.Ops.runMemE (memHandler fam bs) σ = R at hS hcanon hV hF3
  generalize hL : L.map ((), ·) = LL at hS hx'
  cases hS with
  | ub msg why =>
    refine .inr (.inl ⟨msg, why, s, ?_, ?_⟩)
    · intro T O r _ hlaw va kv st hs1 hs2 hs3
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      exact VRun_memIntr_ub4 r hlaw n dt fname args anns md va fam hint hfam hpa hfa (fun _ => kv ()) st bs hl
        (hdvs' st hs2 hs3) msg (by rw [hs1]; exact hR)
    · intro call _ t rest
      simp only [List.singleton_append, LLVM2Lean.IR.instsB]
      exact blockStep_intrAt hat htk hlen hev _ hx'
  | oom e =>
    exfalso
    rcases hV with ⟨_, h, -⟩ | ⟨_, h⟩ <;> cases h
  | val a b hab =>
    obtain ⟨σ', u⟩ := a
    obtain ⟨u', m'⟩ := b
    obtain ⟨_, hL', he⟩ := Equiv.Ops.except_map_ok hL
    cases he
    have hVf : VFrameStep σ σ' := by
      rcases hV with ⟨_, h, hf⟩ | ⟨_, h⟩
      · cases h; exact hf
      · cases h
    obtain ⟨hms, hfr'⟩ := hLm m' hL'
    have hLf : LFrameStep s (s.setMem m') := by
      obtain ⟨fr, frs, hf⟩ : ∃ fr frs, s.mem.frames = fr :: frs := by
        cases h : s.mem.frames with
        | nil => exact absurd h hfr
        | cons fr frs => exact ⟨fr, frs, rfl⟩
      exact ⟨⟨fr, fr, frs, hf, by show m'.frames = _; rw [hfr', hf]⟩, rfl, rfl, rfl, rfl, rfl⟩
    have hms' : ∀ b k, s.mem.meta? b = some k → m'.meta? b = some k := fun b k h => (hms b).trans h
    obtain ⟨hz, hnf⟩ := hF3 σ' u m' rfl hL'
    refine .inl ⟨μ, l, ρ.push .unit, σ', s.setMem m', ⟨MemMap.Le.refl μ, ?_,
      ⟨hab, hM.sb.of_metaSame hms, hM.nc.of_metaSame hms, hcanon σ' u m' rfl hL',
        ⟨fun aid b base k h1 h2 => hM.vab.base aid b base k h1 ((hms b).symm.trans h2), hz⟩, hnf,
        fun b o hp => by obtain ⟨k, hk, hs⟩ := hM.padG b o hp; exact ⟨k, hms' b k hk, hs⟩⟩,
      (hL0.mono (MemMap.Le.refl μ) (Equiv.Sim.LocalsLive4.MetaKeep4.of_eq hms')
        (fun fr h b hb => ⟨fr, by show fr ∈ m'.frames; rw [hfr']; exact h, hb⟩)).push
        (by simp [Equiv.Whole.RelF3.valNoprov]),
      AllocaNew4.of3 (AllocaNew.refl _ _ _ _), AllocaFresh.single (fun _ _ h => by cases h),
      CodeKeep4.of3 (CodeKeep.same hms'
        (fun fr h b hb => ⟨fr, by show fr ∈ m'.frames.head?; rw [hfr']; exact h, hb⟩)
        (fun fr h b hb => ⟨fr, by rw [← hfr']; exact h, hb⟩)),
      hVf, hLf, ?_, ?_⟩, hP m' hL'⟩
    · have := EnvRel.push_none (t := LLVM2Lean.IR.Ty.void) (w := .unit) hE
      simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy, hret] using this
    · intro T O r va kv st hs1 hs2 hs3
      rw [denote_code_cons, bind_bind]
      simp only [denote_code_nil, bind_ret_l]
      have := VRun_memIntr4 r n dt fname args anns md va fam hint hfam hpa hfa hra hmd (fun _ => kv ()) st bs hl
        (hdvs' st hs2 hs3) σ' u (by rw [hs1]; exact hR)
      rw [← hs2]
      exact this
    · intro call _ t rest
      simp only [List.singleton_append, LLVM2Lean.IR.instsB]
      exact blockStep_intrAt hat htk hlen hev _ hx'


open Equiv.Sim.MemIntrSite in
open Equiv.Sim.InstrF2 (PlainV) in
open LLVM2Lean.IR (FnTy Arg CallConv TailKind Outcome) in
/-- `memIntrSite_core4X` at `P := True` (its `CodeSim4` statement). -/
theorem memIntrSite_core4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (i : LLVM2Lean.IR.Intrinsic) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (L : Except Outcome LLVM2Lean.IR.Mem)
    (hx : (LLVM2Lean.IR.Intrinsic.exec i vs fty cfg : M Val).run o s = Equiv.Ops.memsetOut s (L.map ((), ·)))
    (hS : Equiv.Ops.MemResultRel.Strict (fun (σ', _) (_, m') => Equiv.Ops.MemInv μ σ' m')
      (Equiv.Ops.runMemE (memHandler fam bs) σ) (L.map ((), ·)))
    (hV : (∃ σ', Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ', ()) ∧ VFrameStep σ σ') ∨
      ∃ e, Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ub e)
    (hLm : ∀ m', L = .ok m' → Equiv.Ops.MetaSame s.mem m' ∧ m'.frames = s.mem.frames)
    (hcanon : ∀ σ' u m', Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ', u) →
      L = .ok m' → Equiv.Ops.PtrFragCanon μ σ' m')
    (hF3 : ∀ σ' u m', Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ', u) → L = .ok m' →
      read_byte_raw_mem σ'.state_memory_stack.Memory_stack_memory (Z.ofInt 0) = none ∧
      ∀ b k, m'.meta? b = some k → k.kind = .stack → ∀ o q j as, m'.byteAt b o ≠ .frag q j as) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] :=
  (memIntrSite_core4X (P := fun _ _ _ => True) hE hM hL0 hfr n dt fname args anns md fam hint hfam hpa hfa hra hmd bs hl hdvs i fty largs cc vs hret hbulk hat htk hlen hev L hx hS hV hLm hcanon hF3 (fun _ _ => trivial)).to4

/-! ## The F4 site lemmas: `MemIntrSite`'s, with F4 arguments and `LocalsLive4` -/

section Sites
open Equiv.Sim.MemIntrSite
open Equiv.Sim.InstrF2 (PlainV)
open LLVM2Lean.IR (FnTy Arg CallConv TailKind Outcome Intrinsic)
open Equiv.Ops (MemInv blockPtr)

/-- **`memsetSite_core` at F4**, through `memIntrSite_core4`: Vellvm's `handle_memset bs` is
`write_bytes` of some bytes through `(addr, some [aid])` (`hwb`). -/
theorem memsetSite_core4E {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (dst : LLVM2Lean.IR.PPtr) (fill : LLVM2Lean.IR.PVal 8) (len : Nat)
    (hx : (Intrinsic.exec .memset vs fty cfg : M Val).run o s =
      Equiv.Ops.memsetOut s ((s.mem.memset dst fill len).map ((), ·)))
    (addr : Z) (aid : N) (bytes : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hwb : Equiv.Ops.runMemE (handle_memset bs) σ =
      Equiv.Ops.runMemE (write_bytes (addr, some [aid]) bytes) σ)
    (hS : Equiv.Ops.MemResultRel.Strict (fun (σ', _) (_, m') => MemInv μ σ' m')
      (Equiv.Ops.runMemE (handle_memset bs) σ) ((s.mem.memset dst fill len).map ((), ·)))
    (hcanon : ∀ σ' u m', Equiv.Ops.runMemE (handle_memset bs) σ = .raise_ret (σ', u) →
      s.mem.memset dst fill len = .ok m' → Equiv.Ops.PtrFragCanon μ σ' m')
    (hpos : 0 < addr.toInt)
    (hP : ∀ m', Equiv.Sim.NoFrag4Code.NoNewFrag s.mem m' → Equiv.Ops.MetaSame s.mem m' →
      P μ l (s.setMem m')) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] := by
  refine memIntrSite_core4X hE hM hL0 hfr n dt fname args anns md .Intr_memset hint (Or.inr (Or.inr rfl))
    hpa hfa hra hmd bs hl hdvs .memset fty largs cc vs hret hbulk hat htk hlen hev
    (s.mem.memset dst fill len) hx hS ?_ ?_ hcanon ?_ (fun m' hL' => hP m' (Equiv.Ops.memset_ok hL').2 (Equiv.Ops.memset_ok hL').1)
  · show (∃ σ', Equiv.Ops.runMemE (handle_memset bs) σ = _ ∧ _) ∨ ∃ e, Equiv.Ops.runMemE (handle_memset bs) σ = _
    rw [hwb]; exact writeBytes_cases hM.inv.rel addr aid bytes
  · intro m' hL'
    refine ⟨Equiv.Ops.metaSame_memset hL', ?_⟩
    rcases LLVM2Lean.IR.MemInst.memset_ok hL' with rfl | ⟨_, _, -, -, -, rfl⟩
    · rfl
    · simp
  · intro σ' u m' hr hL'
    change Equiv.Ops.runMemE (handle_memset bs) σ = _ at hr
    rw [hwb] at hr
    have hms := Equiv.Ops.metaSame_memset hL'
    exact ⟨(write_bytes_zeroS hM.inv.rel addr aid bytes hr hpos hM.vab.zero).2,
      fun b k hk hs o q j as h => hM.nofrag b k ((hms b).symm.trans hk) hs o q j as
        ((Equiv.Ops.memset_ok hL').2 b o q j as h)⟩

/-- `memsetSite_core4E` with `hP` not given the `MetaSame` fact (the earlier statement). -/
theorem memsetSite_core4X {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (dst : LLVM2Lean.IR.PPtr) (fill : LLVM2Lean.IR.PVal 8) (len : Nat)
    (hx : (Intrinsic.exec .memset vs fty cfg : M Val).run o s =
      Equiv.Ops.memsetOut s ((s.mem.memset dst fill len).map ((), ·)))
    (addr : Z) (aid : N) (bytes : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hwb : Equiv.Ops.runMemE (handle_memset bs) σ =
      Equiv.Ops.runMemE (write_bytes (addr, some [aid]) bytes) σ)
    (hS : Equiv.Ops.MemResultRel.Strict (fun (σ', _) (_, m') => MemInv μ σ' m')
      (Equiv.Ops.runMemE (handle_memset bs) σ) ((s.mem.memset dst fill len).map ((), ·)))
    (hcanon : ∀ σ' u m', Equiv.Ops.runMemE (handle_memset bs) σ = .raise_ret (σ', u) →
      s.mem.memset dst fill len = .ok m' → Equiv.Ops.PtrFragCanon μ σ' m')
    (hpos : 0 < addr.toInt)
    (hP : ∀ m', Equiv.Sim.NoFrag4Code.NoNewFrag s.mem m' → P μ l (s.setMem m')) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] :=
  memsetSite_core4E (P := P) hE hM hL0 hfr n dt fname args anns md hint hpa hfa hra hmd bs hl hdvs fty largs cc vs hret hbulk hat htk hlen hev dst fill len hx addr aid bytes hwb hS hcanon hpos (fun m' h _ => hP m' h)

/-- `memsetSite_core4X` at `P := True` (its `CodeSim4` statement). -/
theorem memsetSite_core4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (dst : LLVM2Lean.IR.PPtr) (fill : LLVM2Lean.IR.PVal 8) (len : Nat)
    (hx : (Intrinsic.exec .memset vs fty cfg : M Val).run o s =
      Equiv.Ops.memsetOut s ((s.mem.memset dst fill len).map ((), ·)))
    (addr : Z) (aid : N) (bytes : List Vellvm.Semantics.MemoryBytes.memory_byte)
    (hwb : Equiv.Ops.runMemE (handle_memset bs) σ =
      Equiv.Ops.runMemE (write_bytes (addr, some [aid]) bytes) σ)
    (hS : Equiv.Ops.MemResultRel.Strict (fun (σ', _) (_, m') => MemInv μ σ' m')
      (Equiv.Ops.runMemE (handle_memset bs) σ) ((s.mem.memset dst fill len).map ((), ·)))
    (hcanon : ∀ σ' u m', Equiv.Ops.runMemE (handle_memset bs) σ = .raise_ret (σ', u) →
      s.mem.memset dst fill len = .ok m' → Equiv.Ops.PtrFragCanon μ σ' m')
    (hpos : 0 < addr.toInt) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] :=
  (memsetSite_core4E (P := fun _ _ _ => True) hE hM hL0 hfr n dt fname args anns md hint hpa hfa hra hmd bs hl hdvs fty largs cc vs hret hbulk hat htk hlen hev dst fill len hx addr aid bytes hwb hS hcanon hpos (fun _ _ _ => trivial)).to4

/-- **The `llvm.memset` call site, `i8` fill value** (`CodeSim4`; F4 arguments, `LocalsLive4`): Vellvm's arguments are the
pointer `(addr, some [aid])`, `i8 v`, the length and the volatile flag; LLVM2Lean's are the
`PtrRel.alloc` image `blockPtr b addr base`, `Int.toBV 8 v`, `nb` (the same length) and `i1 0`.
The F4 side conditions (`hfree`: `accessFree`; `hbulk`: no bulk limit) and the access check `hacc`
for a non-empty range are premises. -/
theorem memsetSite_sim4E {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs)
    (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (v : Vellvm.Numeric.Integers.bit_int 8) (lsz : positive)
    (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, some [aid])), .DVALUE_Base (.DVALUE_I 8 v),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr b addr base)), .int 8 (.val (Equiv.Bridge.Int.toBV 8 v)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : ∀ m', Equiv.Sim.NoFrag4Code.NoNewFrag s.mem m' → Equiv.Ops.MetaSame s.mem m' →
      P μ l (s.setMem m')) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] :=
  memsetSite_core4E hE hM hL0 hfr n dt fname args anns md hint hpa hfa hra hmd
    [.DVALUE_Pointer (addr, some [aid]), .DVALUE_I 8 v, .DVALUE_I lsz len, .DVALUE_I vsz vol]
    hl hdvs fty largs cc [.ptr (.val (blockPtr b addr base)), .int 8 (.val (Equiv.Bridge.Int.toBV 8 v)),
        .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev _ _ _
    (by rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inl rfl) _ _ hbulk]
        exact Equiv.Ops.memsetExec_run' fty w ta tb td hp _ _ nb cfg.fp o s hfree) addr aid _
    (Equiv.Ops.runMemE_memset_i8 σ _ v lsz len vsz vol)
    (Equiv.Ops.MemInv.memset μ gs σ s.mem hM.inv hpad addr aid b base hι hlo hoff v lsz len vsz vol
      nb.toNat hn hacc)
    (fun _ _ _ hr hL => Equiv.Ops.PtrFragCanon.memset_i8 hM.inv.rel hM.canon addr aid v lsz len vsz vol hr hL)
    (addr_pos hM hι hlo) hP

/-- `memsetSite_sim4E` with `hP` not given the `MetaSame` fact (the earlier statement). -/
theorem memsetSite_sim4X {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs)
    (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (v : Vellvm.Numeric.Integers.bit_int 8) (lsz : positive)
    (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, some [aid])), .DVALUE_Base (.DVALUE_I 8 v),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr b addr base)), .int 8 (.val (Equiv.Bridge.Int.toBV 8 v)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : ∀ m', Equiv.Sim.NoFrag4Code.NoNewFrag s.mem m' → P μ l (s.setMem m')) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] :=
  memsetSite_sim4E (P := P) hE hM hL0 hfr gs hpad n dt fname args anns md hint hpa hfa hra hmd addr aid b base hι hlo hoff v lsz len vsz vol hl hdvs fty w ta tb td hp hret hbulk largs cc nb hn hacc hat htk hlen hev hfree (fun m' h _ => hP m' h)

/-- `memsetSite_sim4X` at `P := True` (its `CodeSim4` statement). -/
theorem memsetSite_sim4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs)
    (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (v : Vellvm.Numeric.Integers.bit_int 8) (lsz : positive)
    (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, some [aid])), .DVALUE_Base (.DVALUE_I 8 v),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr b addr base)), .int 8 (.val (Equiv.Bridge.Int.toBV 8 v)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] :=
  (memsetSite_sim4E (P := fun _ _ _ => True) hE hM hL0 hfr gs hpad n dt fname args anns md hint hpa hfa hra hmd addr aid b base hι hlo hoff v lsz len vsz vol hl hdvs fty w ta tb td hp hret hbulk largs cc nb hn hacc hat htk hlen hev hfree (fun _ _ _ => trivial)).to4

/-- **The `llvm.memset` call site, `poison` fill value** (`CodeSim4`; F4 arguments, `LocalsLive4`): as `memsetSite_sim3`, with
Vellvm's `poison` and LLVM2Lean's `.poison` byte value. -/
theorem memsetSite_sim4_poisonE {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs)
    (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, some [aid])), .DVALUE_Base .DVALUE_Poison,
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr b addr base)), .int 8 .poison,
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : ∀ m', Equiv.Sim.NoFrag4Code.NoNewFrag s.mem m' → Equiv.Ops.MetaSame s.mem m' →
      P μ l (s.setMem m')) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] :=
  memsetSite_core4E hE hM hL0 hfr n dt fname args anns md hint hpa hfa hra hmd
    [.DVALUE_Pointer (addr, some [aid]), .DVALUE_Poison, .DVALUE_I lsz len, .DVALUE_I vsz vol]
    hl hdvs fty largs cc [.ptr (.val (blockPtr b addr base)), .int 8 .poison,
        .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev _ _ _
    (by rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inl rfl) _ _ hbulk]
        exact Equiv.Ops.memsetExec_run' fty w ta tb td hp _ _ nb cfg.fp o s hfree) addr aid _
    (Equiv.Ops.runMemE_memset_poison σ _ lsz len vsz vol)
    (Equiv.Ops.MemInv.memset_poison μ gs σ s.mem hM.inv hpad addr aid b base hι hlo hoff lsz len vsz vol
      nb.toNat hn hacc)
    (fun _ _ _ hr hL => Equiv.Ops.PtrFragCanon.memset_poison hM.inv.rel hM.canon addr aid lsz len vsz vol hr hL)
    (addr_pos hM hι hlo) hP

/-- `memsetSite_sim4_poisonE` with `hP` not given the `MetaSame` fact (the earlier statement). -/
theorem memsetSite_sim4_poisonX {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs)
    (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, some [aid])), .DVALUE_Base .DVALUE_Poison,
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr b addr base)), .int 8 .poison,
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : ∀ m', Equiv.Sim.NoFrag4Code.NoNewFrag s.mem m' → P μ l (s.setMem m')) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] :=
  memsetSite_sim4_poisonE (P := P) hE hM hL0 hfr gs hpad n dt fname args anns md hint hpa hfa hra hmd addr aid b base hι hlo hoff lsz len vsz vol hl hdvs fty w ta tb td hp hret hbulk largs cc nb hn hacc hat htk hlen hev hfree (fun m' h _ => hP m' h)

/-- `memsetSite_sim4_poisonX` at `P := True` (its `CodeSim4` statement). -/
theorem memsetSite_sim4_poison {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs)
    (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, some [aid])), .DVALUE_Base .DVALUE_Poison,
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr b addr base)), .int 8 .poison,
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] :=
  (memsetSite_sim4_poisonE (P := fun _ _ _ => True) hE hM hL0 hfr gs hpad n dt fname args anns md hint hpa hfa hra hmd addr aid b base hι hlo hoff lsz len vsz vol hl hdvs fty w ta tb td hp hret hbulk largs cc nb hn hacc hat htk hlen hev hfree (fun _ _ _ => trivial)).to4

/-- **The `llvm.memcpy` call site** (`CodeSim4`; F4 arguments, `LocalsLive4`): Vellvm's arguments are the destination
`(da, some [daid])`, the source `(sa, some [said])`, the length and the volatile flag;
LLVM2Lean's are their `PtrRel.alloc` images, `nb` (the same length) and `i1 0`. Overlapping
ranges are UB on both sides (`MemInv.memcpy`, through `Mem.Wf`). The F4 side conditions (`hfree`:
`accessFree`; `hbulk`: no bulk limit), the access checks `hdacc`/`hsacc` for a non-empty range and
the source's padding `hnopad` are premises, as in `memcpyExec_agree`. -/
theorem memcpySite_sim4X {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs)
    (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memcpy)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (da, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sa, some [said])),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false)
    (hsrc : ∀ k, s.mem.meta? db = some k → k.kind = .stack → ∀ i < nb.toNat, ∀ q j as,
      s.mem.byteAt sb ((blockPtr sb sa sbase).off.toNat + i) ≠ .frag q j as)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : ∀ m', s.mem.memcpy (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) nb.toNat = .ok m' →
      P μ l (s.setMem m')) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memcpy, fty, largs, {}, {}, tk, {}, cc⟩] := by
  refine memIntrSite_core4X hE hM hL0 hfr n dt fname args anns md .Intr_memcpy hint (Or.inl rfl) hpa hfa hra hmd
    [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]), .DVALUE_I lsz len, .DVALUE_I vsz vol]
    hl hdvs .memcpy fty largs cc [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev
    (s.mem.memcpy (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) nb.toNat) ?_
    (Equiv.Ops.MemInv.memcpy μ gs σ s.mem hM.inv hpad da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
      hslo hsoff lsz len vsz vol nb.toNat hn hdacc hsacc hnopad) ?_ ?_
    (fun _ _ _ hr hL => Equiv.Ops.PtrFragCanon.memcpy hM.inv.rel hM.canon da daid db dbase hdι hdlo hdoff
      sa said sb sbase hsι hslo hsoff lsz len vsz vol nb.toNat hn hr hL) ?_ hP
  · rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inr (.inl rfl)) _ _ hbulk, Equiv.Ops.copyExec_run .memcpy (.inl rfl) fty w ta tb td hp _ _ nb cfg.fp o s hfree]
    simp only [show (Intrinsic.memcpy = Intrinsic.memmove) = False from by simp, ite_false]
  · have hMc := Equiv.Ops.runMemE_memcpy σ da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl
    show (∃ σ', Equiv.Ops.runMemE (handle_memcpy _) σ = _ ∧ _) ∨ ∃ e, Equiv.Ops.runMemE (handle_memcpy _) σ = _
    by_cases hc : da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1 ∧
        sa.toInt ≤ da.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1)
    · rw [hMc.1 hc]; exact readWrite_cases hM.inv.rel da sa daid said _
    · exact .inr (hMc.2 hc)
  · intro m' hL
    exact ⟨Equiv.Ops.metaSame_memcpy hL, copy_metaFrames ((Equiv.Ops.memcpy_okL hL).symm)⟩
  · intro σ' u m' hr hL
    refine ⟨?_, nofrag_copy hM.nofrag hsrc (Equiv.Ops.memcpy_okL hL).symm⟩
    have hMc := Equiv.Ops.runMemE_memcpy σ da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl
    change Equiv.Ops.runMemE (handle_memcpy _) σ = _ at hr
    by_cases hc : da.toInt = sa.toInt ∨ ¬ (da.toInt ≤ sa.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1 ∧
        sa.toInt ≤ da.toInt + ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat : Int) - 1)
    · rw [hMc.1 hc] at hr; exact readWrite_zero hM da sa daid said _ (addr_pos hM hdι hdlo) hr
    · obtain ⟨e, he⟩ := hMc.2 hc; rw [he] at hr; cases hr

/-- `memcpySite_sim4X` at `P := True` (its `CodeSim4` statement). -/
theorem memcpySite_sim4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs)
    (hpad : μ.PadOf gs)
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memcpy)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (da, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sa, some [said])),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false)
    (hsrc : ∀ k, s.mem.meta? db = some k → k.kind = .stack → ∀ i < nb.toNat, ∀ q j as,
      s.mem.byteAt sb ((blockPtr sb sa sbase).off.toNat + i) ≠ .frag q j as)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memcpy, fty, largs, {}, {}, tk, {}, cc⟩] :=
  (memcpySite_sim4X (P := fun _ _ _ => True) hE hM hL0 hfr gs hpad n dt fname args anns md hint hpa hfa hra hmd da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo hsoff lsz len vsz vol hl hdvs fty w ta tb td hp hret hbulk largs cc nb hn hdacc hsacc hnopad hsrc hat htk hlen hev hfree (fun _ _ => trivial)).to4

/-- **The `llvm.memmove` call site** (`CodeSim4`; F4 arguments, `LocalsLive4`): as `memcpySite_sim3`, with `llvm.memmove`;
overlapping ranges are defined on both sides (`MemInv.memmove`). -/
theorem memmoveSite_sim4X {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memmove)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (da, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sa, some [said])),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false)
    (hsrc : ∀ k, s.mem.meta? db = some k → k.kind = .stack → ∀ i < nb.toNat, ∀ q j as,
      s.mem.byteAt sb ((blockPtr sb sa sbase).off.toNat + i) ≠ .frag q j as)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : ∀ m', s.mem.memmove (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) nb.toNat = .ok m' →
      P μ l (s.setMem m')) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memmove, fty, largs, {}, {}, tk, {}, cc⟩] := by
  refine memIntrSite_core4X hE hM hL0 hfr n dt fname args anns md .Intr_memmove hint (Or.inr (Or.inl rfl)) hpa hfa hra hmd
    [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]), .DVALUE_I lsz len, .DVALUE_I vsz vol]
    hl hdvs .memmove fty largs cc [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev
    (s.mem.memmove (.val (blockPtr db da dbase)) (.val (blockPtr sb sa sbase)) nb.toNat) ?_
    (Equiv.Ops.MemInv.memmove μ σ s.mem hM.inv da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
      hslo hsoff lsz len vsz vol nb.toNat hn hdacc hsacc hnopad) ?_ ?_
    (fun _ _ _ hr hL => Equiv.Ops.PtrFragCanon.memmove hM.inv.rel hM.canon da daid db dbase hdι hdlo hdoff
      sa said sb sbase hsι hslo hsoff lsz len vsz vol nb.toNat hn hr hL) ?_ hP
  · rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inr (.inr rfl)) _ _ hbulk, Equiv.Ops.copyExec_run .memmove (.inr rfl) fty w ta tb td hp _ _ nb cfg.fp o s hfree]
    simp only [ite_true]
  · show (∃ σ', Equiv.Ops.runMemE (handle_memmove _) σ = _ ∧ _) ∨ ∃ e, Equiv.Ops.runMemE (handle_memmove _) σ = _
    rw [Equiv.Ops.runMemE_memmove σ da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl]
    exact readWrite_cases hM.inv.rel da sa daid said _
  · intro m' hL
    exact ⟨Equiv.Ops.metaSame_memmove hL, copy_metaFrames ((Equiv.Ops.memmove_okL hL).symm)⟩
  · intro σ' u m' hr hL
    refine ⟨?_, nofrag_copy hM.nofrag hsrc (Equiv.Ops.memmove_okL hL).symm⟩
    change Equiv.Ops.runMemE (handle_memmove _) σ = _ at hr
    rw [Equiv.Ops.runMemE_memmove σ da sa (some [daid]) (some [said]) lsz len vsz vol _ rfl] at hr
    exact readWrite_zero hM da sa daid said _ (addr_pos hM hdι hdlo) hr


/-- `memmoveSite_sim4X` at `P := True` (its `CodeSim4` statement). -/
theorem memmoveSite_sim4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env} {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memmove)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da : Z) (daid : N) (db : LLVM2Lean.IR.BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : LLVM2Lean.IR.BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (da, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sa, some [said])),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat → Equiv.Ops.AccessOk s.mem (blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false)
    (hsrc : ∀ k, s.mem.meta? db = some k → k.kind = .stack → ∀ i < nb.toNat, ∀ q j as,
      s.mem.byteAt sb ((blockPtr sb sa sbase).off.toNat + i) ≠ .frag q j as)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memmove, fty, largs, {}, {}, tk, {}, cc⟩] :=
  (memmoveSite_sim4X (P := fun _ _ _ => True) hE hM hL0 hfr n dt fname args anns md hint hpa hfa hra hmd da daid db dbase hdι hdlo hdoff sa said sb sbase hsι hslo hsoff lsz len vsz vol hl hdvs fty w ta tb td hp hret hbulk largs cc nb hn hdacc hsacc hnopad hsrc hat htk hlen hev hfree (fun _ _ => trivial)).to4

end Sites


/-! ## Operand helpers for `memIntr_sim4`'s dispatch -/

theorem plainVAt_int1_0 (ι : PtrMap) (o : Orc) (s : St) :
    Equiv.Sim.HeapCallSim4.PlainVAt o s (.int 1 (.val 0)) := by
  have h := InstrF2.plainV_of_tyD2' (ι := ι) (ValRel.int 1 (Vellvm.Numeric.Integers.repr 1 0)) rfl
  have : Equiv.Bridge.Int.toBV 1 (Vellvm.Numeric.Integers.repr 1 0) = 0 := by decide
  rw [this] at h
  exact HeapCallSim4.plainVAt_of h o s

theorem volArg {m : Module} {sc : Equiv.Corr.Scope} {e : exp dtyp} {p : LLVM2Lean.IR.Opd}
    (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base (.DTYPE_I .xH)) e p)
    (he : Equiv.Corr.memIntrFalseLit e = true) (l : local_env)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (ρ : Env) (o : Orc) (s : St) (μι : PtrMap) :
    ∃ vsz vol, Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base (.DTYPE_I .xH))) e =
        some (.DVALUE_Base (.DVALUE_I vsz vol)) ∧
      (p.eval ρ : M Val).run o s = .ret [] (.ok (.int 1 (.val 0)), s) ∧
      Equiv.Sim.HeapCallSim4.PlainVAt o s (.int 1 (.val 0)) := by
  cases hO with
  | loc _ => simp [Equiv.Corr.memIntrFalseLit] at he
  | const hc =>
    cases hc with
    | bool =>
      rename_i b
      cases b <;> simp [Equiv.Corr.memIntrFalseLit] at he
      exact ⟨_, _, rfl, rfl, plainVAt_int1_0 μι o s⟩
    | int =>
      rename_i x
      refine ⟨_, _, rfl, ?_, plainVAt_int1_0 μι o s⟩
      simp [Equiv.Corr.memIntrFalseLit] at he
      have hx : Equiv.Corr.litBV (positive.xH).toNat x = 0 := by
        simp only [Equiv.Corr.litBV]; rw [show (Z.of_num_int x).toInt = Equiv.FragX.litInt x from rfl, he]; rfl
      rw [hx]
      simp [LLVM2Lean.IR.Opd.eval, LLVM2Lean.IR.Const.eval]
    | _ => simp [Equiv.Corr.memIntrFalseLit] at he

omit [Who] in
theorem tyRel_ptr_inv {dt : dtyp} {t : LLVM2Lean.IR.Ty} (h : TyRel dt t) (ht : t = .ptr 0) :
    dt = .DTYPE_Base .DTYPE_Pointer := by
  cases h <;> first | rfl | cases ht

omit [Who] in
theorem tyRel_int_inv {dt : dtyp} {t : LLVM2Lean.IR.Ty} {w : Nat} (h : TyRel dt t) (ht : t = .int w) :
    ∃ sz : positive, dt = .DTYPE_Base (.DTYPE_I sz) ∧ sz.toNat = w := by
  cases h <;> first | (cases ht; exact ⟨_, rfl, rfl⟩) | cases ht

theorem ptrArg {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e p)
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → Equiv.Corr.mentionsD y e = false)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.ptr 0) = .ok ()) :
    ∃ (a : dvalue) (w : LLVM2Lean.IR.PPtr),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base .DTYPE_Pointer)) e = some a ∧
      (p.eval ρ : M Val).run o s = .ret [] (.ok (.ptr w), s) ∧
      ((a = .DVALUE_Base .DVALUE_Poison ∨ ∃ addr : Z, a = Equiv.Ops.vptr (addr, some [])) ∨
       ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (k : LLVM2Lean.IR.BlockMeta),
         a = Equiv.Ops.vptr (addr, some [aid]) ∧ μ.ι.blockOf aid = some (b, base) ∧
         w = .val (Equiv.Ops.blockPtr b addr base) ∧ InstrF4Mem.LivePtrB μ s.mem (addr, some [aid]) ∧
         s.mem.meta? b = some k ∧ (∀ o, μ.pad b o = false) ∧
         HeapCallSim4.PlainVAt o s (.ptr w) ∧
         (NoFrag4 μ s ex l → ∀ off q j as, s.mem.byteAt b off ≠ .frag q j as)) := by
  obtain ⟨a, w, hav, hev, hcase, hnf⟩ := InstrF4Mem.addr_opd4 o hE hO (atomD4_of_ptr hO) hL
    (InstrF3.NotArgv.of_not_mentions hxa) hG hgo hc
  refine ⟨a, w, hav, run_of_evalsTo hev, ?_⟩
  rcases hcase with ⟨ha, -⟩ | ⟨addr, ha, -⟩ | ⟨addr, aid, b, base, ha, hι, hw, hlp⟩
  · exact .inl (.inl ha)
  · exact .inl (.inr ⟨addr, ha⟩)
  · obtain ⟨k, hk, hp⟩ := hlp.meta hι
    refine .inr ⟨addr, aid, b, base, k, ha, hι, hw, hlp, hk, hp, ?_, hnf addr aid b base ha hι⟩
    subst hw
    exact HeapCallSim4.plainVAt_ptr (by simp [LLVM2Lean.IR.Mem.addrOf, hk])

theorem intArg {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {sz : positive} {e : exp dtyp} {p : LLVM2Lean.IR.Opd} (o : Orc) (s : St)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base (.DTYPE_I sz)) e p)
    (hc : LLVM2Lean.IR.Opd.check m Γ p (.int sz.toNat) = .ok ()) :
    ∃ (dv : dvalue) (w : Val),
      Equiv.Sim.LocalsLive4.atomVal4 l genv (some (.DTYPE_Base (.DTYPE_I sz))) e = some dv ∧
      Equiv.Sim.InstrF4Mem.EvalsTo ρ p o s w ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s w ∧
      ((∃ x, dv = .DVALUE_Base (.DVALUE_I sz x) ∧ w = .int sz.toNat (.val (Equiv.Bridge.Int.toBV sz x))) ∨
       (dv = .DVALUE_Base .DVALUE_Poison ∧ w = LLVM2Lean.IR.Val.poisonOf (.int sz.toNat))) := by
  obtain ⟨dv, w, h1, h2, h3⟩ := InstrF2.opd_sim2 (H := LLVM2Lean.IR.Mem) hE hO (atomD2_of_int hO) rfl (.int sz) hc
  refine ⟨dv, w, by rw [atomVal4_int hO]; exact h1, InstrF4Mem.EvalsTo.of_pure h2,
    HeapCallSim4.plainVAt_of (InstrF2.plainV_of_tyD2' h3 rfl) o s, ?_⟩
  cases h3 with
  | int _ x => exact .inl ⟨x, rfl, rfl⟩
  | poison _ t ht => cases ht; exact .inr ⟨rfl, rfl⟩


end Block

end Equiv.Sim.MemIntrSim4
