import Equiv.Sim.Instr
import Equiv.Sim.VCall

/-!
# Calls across `Corr` (`call_sim`)

**Status: proved**. Corpus instances
and mutations: `Equiv/Sim/CallExamples.lean`.

`call_sim` is the instruction-level fact of an F1 call (`InstRel.call`, `callOkD`) that the F1
glue's call alternative (`StepF1` alternative 4, `Equiv/Whole/GlueF1.lean`)
needs. It does not take the callee's behaviour as a premise: it splits each side's call
instruction at the callee's run, so that the glue supplies the callee's result (by induction on
the run's depth, or by divergence).

* **Vellvm** (any `Runner` `r`, so any call depth): `VRun_call_instr`. From a state whose current
  local environment is `l` and in which the callee's global `@s` is bound to `fv`
  (`Runner.gread`), `denote_instr` of the call reaches, after `Tau`s, the call event
  `Call dt cc fv args'` with the argument values `dvs` (`atomVal`), and a continuation `post`.
  `VRun_call_resume`: `post (.inr v)` writes `v` to the call's local (nothing for `IVoid`)
  and goes on with the rest. `check_call_return` with no attribute and no `!range` passes
  (`check_call_return_ok`).
* **LLVM2Lean** (every oracle `o`, state `s`, configuration `cfg`): `blockStep_call_F1`. The block
  step of the call instruction is the callee's run `Module.call cfg m ⟨.fn g, ws, tys, {}⟩` from
  `s`, bound to a continuation `kL` (the `StepF1` shape). `kL (.ret w) s₂` for an integer or `unit`
  result `w` is the rest of the block `k w` from `s₂`: `beginCall_F1` before, `resumeI_F1` after.
  **`tail` calls** (`blockStep_call_F1_tail`, kept by F1 and `lower`) run the callee from the
  hidden state `s.setMem (s.hideMem true)`, and the rest of the block resumes from the revealed
  state `s₂.setMem (s₂.hideMem false)` (`run_hideFrame`, `resumeI_F1_tail`). `musttail` is outside
  F1 (`callOkD`).
* **Across** (`call_sim`): under `EnvRel`, the callee is the same defined function on both sides
  (`call_site_sim`), the arguments are related pointwise (`ValRel`), and the two splits above hold
  with those arguments. After a related return (`ValRel ι dt v w`), `call_resume_env` (`Instr.lean`)
  gives `EnvRel` at the extended scope.

The module hypothesis `hM` (every function of `m` has no parameter or return attribute) is
`funcL`'s, from `InF1L m` (`Equiv/Corr/Fragment.lean`; `hM_of_InF1L`). The caller's frame has no `byval`
parameter for the same reason (`hcb`, `hcb_of_InF1L`).

Axioms: propext, Classical.choice, Quot.sound only.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap TyRel ValRel)
open LLVM2Lean.IR (Env Ctx Val Opd Inst Func Module FnId Label Ret Outcome Who SemCfg CallTarget M St
  Event)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.Call

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Vellvm: a call instruction up to its call event, and back -/

/-- The arguments of Vellvm's call event: the call's argument types with their values. -/
def callArgs (args : List ((dtyp × exp dtyp) × List param_attr)) (dvs : List dvalue) :
    List (dtyp × dvalue) :=
  List.zip (args.map (fun p => p.1.1)) dvs

/-- The state after a call `id` returned `v`: `v` written to `id`'s local, nothing for `IVoid`. -/
def callWrite (id : instr_id) (v : dvalue) (st : FusedS) : FusedS :=
  match id with
  | .IId x => withLocals st (Maps.add x v (locals st))
  | .IVoid _ => st

/-! ### Pieces of `denote_instr` at a call -/

theorem denote_exp'_global (t : Option dtyp) (x : raw_id) :
    denote_exp' t (EXP_Ident (ID_Global x)) = Vis (glE (GlobalRead x)) Ret := by
  simp only [denote_exp', denote_exp, lookup_id, withCall, gread, ITree.trigger, translate_vis, translate_ret, subevent, ReSum.resum]; rfl

theorem call_eq (dt : dtyp) (cc : cconv) (fv : dvalue) (vs : List (dtyp × dvalue)) :
    (call dt cc fv vs : CFGtop _) = Vis (.inl1 (Call dt cc fv vs)) Ret := rfl

theorem operand_bundles_nil (loc : string) (f : exp dtyp) :
    denote_operand_bundles loc f [] = Ret () := by
  simp only [denote_operand_bundles, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, ITree.bind_eq, bind_ret_l]

theorem VRun_call_args {R O : Type} (r : Runner R O) (msg : string)
    (args : List ((dtyp × exp dtyp) × List param_attr))
    (hpa : args.all (fun p => p.2.isEmpty) = true) (k : List (dtyp × dvalue) → CFGtop R) (st : FusedS)
    (dvs : List dvalue)
    (h : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some dvs) :
    TauTo (r.run (ITree.bind (denote_call_args args msg) k) st) (r.run (k (callArgs args dvs)) st) := by
  induction args generalizing dvs k with
  | nil =>
    simp only [List.mapM_nil] at h
    cases h
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq, bind_ret_l]
    exact .refl _
  | cons a args ih =>
    obtain ⟨⟨t, e⟩, at'⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at hpa
    obtain ⟨rfl, hpa⟩ := hpa
    simp only [List.mapM_cons] at h
    cases hv : atomVal (locals st) (some t) e with
    | none => rw [hv] at h; cases h
    | some v =>
    rw [hv] at h
    cases hvs : List.mapM (fun p => atomVal (locals st) (some p.fst.fst) p.fst.snd) args with
    | none => simp only [hvs] at h; cases h
    | some vs =>
    simp only [hvs] at h
    cases h
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, apply_attrs_nil, bind_ret_l] at ih ⊢
    refine (VRun_atom r (some t) e _ st v hv).trans ?_
    exact ih hpa _ vs hvs

theorem check_call_return_args {E : Type → Type} [UBE -< E] [FailureE -< E] [MemoryE -< E] [OOME -< E]
    (ra : List param_attr) (rng : Option (List (int_syntax × int_syntax))) (loc : string) (dt : dtyp)
    (args : List dvalue) (y : exc ⊕ dvalue) :
    (Vellvm.Semantics.Attributes.check_call_return [] ra rng loc dt args y : itree E _) =
      Vellvm.Semantics.Attributes.check_call_return [] ra rng loc dt [] y := by
  cases y <;> simp only [Vellvm.Semantics.Attributes.check_call_return, Vellvm.Semantics.Attributes.check_call_result, List.any_nil,
    Bool.false_eq_true, ite_false, Bool.false_and]

/-- The rest of a call instruction after its call event (`denote_instr`'s own continuation). -/
def callPost (id : instr_id) (dt : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
    (y : exc ⊕ dvalue) : CFGtop Unit :=
  ITree.bind (Vellvm.Semantics.Attributes.check_call_return (ann_fun_attributes anns) (ann_ret_attributes anns)
      (metadata_range md)
      (set_loc (Vellvm.Syntax.AstLib.get_file_info md) ++ Vellvm.Syntax.AstLib.location_error_string md ++ string% ": Call")
      dt [] y) fun res =>
    match res with
    | .inl exc => ITree.bind (raiseLLVM exc) fun rv => match id with
      | IVoid _ => pure ()
      | IId x => lwrite x rv
    | .inr dv => ITree.bind (pure dv) fun rv => match id with
      | IVoid _ => pure ()
      | IId x => lwrite x rv

/-- `VRun_call_instr`'s first half, at `post := callPost id dt anns md`. -/
theorem VRun_call_to_event {R O : Type} (r : Runner R O) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none)
    (hpa : args.all (fun p => p.2.isEmpty) = true) (hfa : ann_fun_attributes anns = [])
    (k : Unit → CFGtop R) (st : FusedS) (dvs : List dvalue) (fv : dvalue)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some dvs)
    (hfv : Maps.lookup (Name s) (globals st) = some fv) :
    TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st)
      (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv (callArgs args dvs)))
        (fun y => ITree.bind (callPost id dt anns md y) k)) st) := by
  simp only [denote_instr, operand_bundles_nil, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint,
    denote_exp'_global, call_eq, ITree.bind_eq, bind_bind, bind_ret_l, hfa, check_call_return_args]
  refine (VRun_call_args r _ args hpa _ st dvs hdvs).trans ?_
  simp only [bind_vis, bind_ret_l]
  refine (r.gread _ _ st fv hfv).trans ?_
  refine .of_eq ?_
  simp only [callPost, hfa, bind_bind]
  congr 2; funext y; congr 1; funext res
  cases res <;> cases id <;> rfl

/-- `VRun_call_instr`'s second half, at `post := callPost id dt anns md`. -/
theorem VRun_call_post {R O : Type} (r : Runner R O) (id : instr_id) (dt : dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp))
    (hfa : ann_fun_attributes anns = []) (hra : (ann_ret_attributes anns).isEmpty = true)
    (hmd : metadata_range md = none) (k : Unit → CFGtop R) (st : FusedS) (v : dvalue) :
    TauTo (r.run (ITree.bind (callPost id dt anns md (.inr v)) k) st) (r.run (k ()) (callWrite id v st)) := by
  have hra' : ann_ret_attributes anns = [] := List.isEmpty_iff.mp hra
  simp only [callPost, hfa, hra', hmd, check_call_return_ok [] rfl, bind_ret_l, ITree.pure_eq]
  cases id with
  | IVoid n => simp only [bind_ret_l, callWrite]; exact .refl _
  | IId x => simp only [lwrite_eq, bind_vis, bind_ret_l, callWrite]; exact r.write x v k st

/-- **A direct call instruction up to its call event** (any runner `r`). A call of `@s`, not an
intrinsic, without argument or function attribute, return attribute, operand bundle or `!range`:
from a state `st` whose local environment gives the arguments the values `dvs` (`atomVal`) and in
which `@s` is bound to `fv`, the instruction reaches the call event with the arguments
`callArgs args dvs`, then `post`. `post (.inr v)` writes `v` (`VRun_call_resume`). -/
theorem VRun_call_instr (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none)
    (hpa : args.all (fun p => p.2.isEmpty) = true)
    (hfa : ann_fun_attributes anns = []) (hra : (ann_ret_attributes anns).isEmpty = true)
    (hmd : metadata_range md = none) :
    ∃ post : exc ⊕ dvalue → CFGtop Unit,
      (∀ {R O : Type} (r : Runner R O) (k : Unit → CFGtop R) (st : FusedS) (dvs : List dvalue)
          (fv : dvalue),
        args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some dvs →
        Maps.lookup (Name s) (globals st) = some fv →
        TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
            args anns []), md) va) k) st)
          (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv (callArgs args dvs)))
            (fun y => ITree.bind (post y) k)) st)) ∧
      (∀ {R O : Type} (r : Runner R O) (k : Unit → CFGtop R) (st : FusedS) (v : dvalue),
        TauTo (r.run (ITree.bind (post (.inr v)) k) st) (r.run (k ()) (callWrite id v st))) := by
  exact ⟨callPost id dt anns md,
    fun r k st dvs fv hdvs hfv => VRun_call_to_event r id dt s args anns md va hint hpa hfa k st dvs fv hdvs hfv,
    fun r k st v => VRun_call_post r id dt anns md hfa hra hmd k st v⟩

/-! ## LLVM2Lean: a call instruction around the callee's run -/

section L
open LLVM2Lean.IR Equiv.Sim.L
variable [Who]

/-- The `StepF1` shape of a run that goes through the callee's run `x`: its result `r` and state
`s₂` go to `kL`, an error stops. -/
def thenK {α : Type} (x : FVM.T Event (Except Outcome Ret × St))
    (kL : Ret → St → FVM.T Event (Except Outcome α × St)) : FVM.T Event (Except Outcome α × St) :=
  x >>= fun p => match p with
    | (.ok r, s₂) => kL r s₂
    | (.error e, s₂) => .ret [] (.error e, s₂)

/-- The F1 hypotheses on a call instruction `c` of LLVM2Lean (`CallRel` and `Inst.wf`'s
`Call.shapeOk`), with the callee `g` (`fn`) and the argument values `ws` (`Opd.eval` in `ρ`,
integers). -/
structure CallF1 (m : Module) (ρ : Env) (c : LLVM2Lean.IR.Call) (g : FnId) (fn : Func)
    (ws : List Val) : Prop where
  callee : c.callee = .defined g
  func : m.funcs[g]? = some fn
  fty : fn.ty = c.fty
  varargs : c.fty.varargs = false
  argAttrs : c.args.all (fun a => a.attrs == {}) = true
  attrs : c.attrs = {}
  retAttrs : c.retAttrs = {}
  md : c.md = {}
  cc : c.cc = none
  fnParams : fn.paramAttrs.all (· == {}) = true
  fnRet : fn.retAttrs = {}
  len : ws.length = c.args.length
  eval : ∀ (j : Nat) (a : LLVM2Lean.IR.Arg) (w : Val), c.args[j]? = some a → ws[j]? = some w →
    (Opd.eval ρ a.val : M Val) = pure w
  int : ∀ w ∈ ws, ∃ n x, w = Val.int n x

/-! ### F1 attributes: no refusal, no claim -/

omit [Who] in
theorem getD_nil_attrs {ps : List ParamAttrs} (h : ps.all (· == {}) = true) (i : Nat) :
    ps.getD i {} = {} := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : ps[i]? with
  | none => rfl
  | some a =>
    have := List.all_eq_true.1 h a (List.mem_of_getElem? hi)
    simpa using this

omit [Who] in
theorem abiMismatchArgs_nil {ps : List ParamAttrs} (h : ps.all (· == {}) = true) :
    ∀ (i : Nat) (site : List ParamAttrs), site.all (· == {}) = true → abiMismatchArgs ps i site = none
  | _, [], _ => rfl
  | i, a :: site, hs => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨rfl, hs⟩ := hs
    simp only [abiMismatchArgs, getD_nil_attrs h i]
    exact abiMismatchArgs_nil h (i + 1) site (by simpa using hs)

omit [Who] in
theorem argsRefusal_nil {ps : List ParamAttrs} (h : ps.all (· == {}) = true) :
    ∀ (i : Nat) (args : List Arg), args.all (fun a => a.attrs == {}) = true → argsRefusal? ps i args = none
  | _, [], _ => rfl
  | i, ⟨t, op, a⟩ :: as, hs => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨rfl, hs⟩ := hs
    simp only [argsRefusal?, getD_nil_attrs h i]
    exact argsRefusal_nil h (i + 1) as hs

omit [Who] in
theorem siteAddrRefusal_nil :
    ∀ (i : Nat) (args : List Arg), args.all (fun a => a.attrs == {}) = true → siteAddrRefusal? i args = none
  | _, [], _ => rfl
  | i, ⟨t, op, a⟩ :: as, hs => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨rfl, hs⟩ := hs
    simp only [siteAddrRefusal?]
    exact siteAddrRefusal_nil (i + 1) as hs

omit [Who] in
/-- No argument with plain attributes carries a call-site `dead_on_*` extent, so
`siteDeadRefusal?` (v0.3.1 `Sem/Frame.lean:1284`, a new conjunct of `directOK`) refuses none. -/
theorem siteDeadRefusal_nil (ps : List ParamAttrs) :
    ∀ (i : Nat) (args : List Arg), args.all (fun a => a.attrs == {}) = true →
      siteDeadRefusal? true false ps i args = none
  | _, [], _ => rfl
  | i, ⟨t, op, a⟩ :: as, hs => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨rfl, hs⟩ := hs
    rw [siteDeadRefusal?]
    have h1 : ((({} : ParamAttrs).byval.isNone && (!deadCovered {} (ps.getD i {}) false ||
        (!deadCovered {} (ps.getD i {}) true && true))) = true) = False := by
      simp [deadCovered, ParamAttrs.deadExtent]
    simp only [h1, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
    exact siteDeadRefusal_nil ps (i + 1) as hs

omit [Who] in
theorem directOK_nil {m : Module} {g : FnId} {fn : Func} {fty : FnTy} {args : List Arg}
    (hg : m.funcs[g]? = some fn) (hty : fn.ty = fty) (hva : fty.varargs = false)
    (hat : args.all (fun a => a.attrs == {}) = true) (hp : fn.paramAttrs.all (· == {}) = true)
    (hr : fn.retAttrs = {}) : directOK m g fty args {} = true := by
  have hp' : (fn.paramAttrs.map ParamAttrs.valueChecks).all (· == {}) = true := by
    rw [List.all_map]; refine List.all_eq_true.2 fun a ha => ?_
    have := List.all_eq_true.1 hp a ha; simp only [beq_iff_eq] at this; subst this; rfl
  have hsite : ((args.map (·.attrs)).take fty.params.length).all (· == {}) = true := by
    refine List.all_eq_true.2 fun a ha => ?_
    have ha := List.mem_of_mem_take ha
    simp only [List.mem_map] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    exact List.all_eq_true.1 hat x hx
  simp only [directOK, hg, hty, hva, hr, beq_self_eq_true, abiMismatch,
    abiMismatchArgs_nil hp' 0 _ hsite, argsRefusal_nil hp' 0 args hat, siteAddrRefusal_nil 0 args hat,
    siteDeadRefusal_nil fn.paramAttrs 0 args hat]
  have hini : args.all (fun a => a.attrs.initializes.isEmpty) = true := by
    refine List.all_eq_true.2 fun a ha => ?_
    have := List.all_eq_true.1 hat a ha; simp only [beq_iff_eq] at this; rw [this]; rfl
  simp only [hini]; decide


omit [Who] in
theorem returnedParams_nil {t : FnTy} {args : List Val} :
    ∀ (ps : List ParamAttrs) (i : Nat), ps.all (· == {}) = true → returnedParams t args ps i = []
  | [], _, _ => rfl
  | a :: as, i, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [returnedParams]
    exact returnedParams_nil as (i + 1) h

omit [Who] in
theorem calleeLate_nil {m : Module} {g : FnId} {fn : Func} {ws : List Val}
    (hg : m.funcs[g]? = some fn) (hp : fn.paramAttrs.all (· == {}) = true) (hr : fn.retAttrs = {}) :
    CalleeLate.of m ws false (.fn g) = {} := by
  simp only [CalleeLate.of, hg, returnedParams_nil _ 0 hp, hr, CalleeLate.norm]
  rfl

theorem checkAttrsAll_nil_unit (what : String) :
    (checkAttrsAll what [({} : ParamAttrs), {}] {} .unit : M Val) = pure .unit := by
  unfold checkAttrsAll
  simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl, ValMd.applyLeaf]
  intro h; exact absurd rfl h

/-- `resumeI` at an F1 call site on an integer or `unit` result, not `tail`: the result, quietly. -/
theorem resumeI_F1_ret {caller : Func} {ρ : Env} {g : FnId} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {w : Val} {cfg : SemCfg}
    (hat : args.all (fun a => a.attrs == {}) = true) (hw : (∃ n x, w = Val.int n x) ∨ w = .unit) :
    (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ {} vs {}
      false (Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg)
      (.ret w) : M _) = pure (.inl w) := by
  have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  simp only [resumeI, callResult, hch, releaseCopies_zero, checkReturnedArgs_plain _ _ hat,
    returnedArgsBad_plain _ _ hat, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rcases hw with ⟨n, x, rfl⟩ | rfl
  · rw [checkAttrsAll_int_eq _ (by rfl) x]; simp; rfl
  · rw [checkAttrsAll_nil_unit]; simp; rfl

/-- `resumeI` at an F1 call site on an integer or `unit` result, `tail`: the caller's frame
revealed, then the result, quietly. -/
theorem resumeI_F1_ret_tail {caller : Func} {ρ : Env} {g : FnId} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {w : Val} {cfg : SemCfg} {o : Orc}
    (hbv : caller.paramAttrs.all (·.byval.isNone) = true)
    (hat : args.all (fun a => a.attrs == {}) = true) (hw : (∃ n x, w = Val.int n x) ∨ w = .unit)
    (s : St) :
    (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ {} vs {}
      true (Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg)
      (.ret w) : M _).run o s = .ret [] (.ok (.inl w), s.setMem (s.hideMem false)) := by
  have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  have h0 := resumeI_F1_ret (caller := caller) (ρ := ρ) (g := g) (fty := fty) (tk := tk) (cc := cc)
    (vs := vs) (cfg := cfg) hat hw
  simp only [resumeI, hch, releaseCopies_zero, ↓reduceIte, Bool.false_eq_true, pure_bind] at h0 ⊢
  rw [run_bind_ret (run_hideFrame hbv s)]
  rw [h0]; rfl

theorem CallF1.hev {m : Module} {ρ : Env} {c : Call} {g : FnId} {fn : Func} {ws : List Val}
    (hC : CallF1 m ρ c g fn ws) (o : Orc) (s : St) :
    ∀ p ∈ c.args.zip ws, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      ∃ w x, p.2 = Val.int w x := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
  have hj' := hj
  simp only [List.length_zip] at hj'
  simp only [List.getElem_zip]
  refine ⟨?_, hC.int _ (List.getElem_mem _)⟩
  rw [hC.eval j _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem (by omega))]
  rfl

/-- **A call instruction, not `tail`, around the callee's run** (every oracle `o`, state `s`):
the block step is the callee's run from `s` then `kL`; the callee's meaning `call` is arbitrary
(`Module.call cfg m`, or an approximant of it for fixpoint induction: the proof does not unfold it); `kL` on an integer or `unit` result `w`
in state `s₂` is the rest of the block `k w` from `s₂` (`beginCall_F1`, `resumeI_F1`). -/
theorem blockStep_call_F1 {cfg : SemCfg} {call : CallTarget → M Ret} {m : Module} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → LLVM2Lean.IR.BMl Ret} {c : LLVM2Lean.IR.Call} {g : FnId} {fn : Func}
    {ws : List Val} (hC : CallF1 m ρ c g fn ws) (htl : c.tail ≠ .tail) (hmt : c.tail ≠ .musttail)
    (o : Orc) (s : St) :
    ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
      (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s =
        thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o s) kL ∧
      ∀ (w : Val) (s₂ : St), ((∃ n x, w = Val.int n x) ∨ w = .unit) →
        kL (.ret w) s₂ = (blockStep (k w)).run o s₂ := by
  have hev := CallF1.hev hC o s
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨hce, hg, hfty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, hlen, _, _⟩ := hC
  simp only at hce hfty hva hat hattrs hra hmd hcc hlen htl hmt hev
  subst hce hattrs hra hmd hcc
  have hdir := directOK_nil hg hfty hva hat hfp hfr
  have hpa : (m.funcs[g]?.map (·.paramAttrs.all (· == {}))) = some true := by simp [hg, hfp]
  have hb := beginCall_F1 (cfg := cfg) (o := o) (caller := caller) (ρ := ρ) (tk := tk) (cc := none)
    hdir hat hpa hlen.symm hev
  have htlb : (tk == .tail || tk == .musttail) = false := by
    cases tk <;> simp_all
  simp only [LLVM2Lean.IR.stepI, FVM.blockStep_lift_bind, htlb, Bool.false_eq_true, ↓reduceIte]
  rw [run_bind_ret hb]
  simp only [FVM.blockStep_lift_bind]
  have hra' : (CallTarget.retAttrs m ⟨.fn g, ws, args.map (·.ty), {}⟩ : M _) = pure {} := by
    simp only [CallTarget.retAttrs, Code.retAttrs, func?_of hg, hfr, pure_bind]
  rw [hra', pure_bind]
  refine ⟨fun r s₂ => (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, none⟩ {} ws
      (CalleeLate.of m ws false (.fn g)) false (Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, none⟩ cfg) r
      >>= fun a => blockStep (match a with | .inl v => k v | .inr r => pure r)).run o s₂, ?_, ?_⟩
  · rw [FVM.SemM.run_bind]; unfold thenK; congr 1; funext p; rcases p with ⟨_ | _, _⟩ <;> rfl
  · intro w s₂ hw
    show FVM.SemM.run (_ >>= _) o s₂ = _
    rw [calleeLate_nil hg hfp hfr, resumeI_F1_ret hat hw, pure_bind]

/-- **A `tail` call instruction around the callee's run**: as `blockStep_call_F1`, the callee run
from the hidden state `s.setMem (s.hideMem true)` and the rest of the block from the revealed state
`s₂.setMem (s₂.hideMem false)` (`run_hideFrame`, `resumeI_F1_tail`). The caller has no `byval`
parameter (`hcb`). -/
theorem blockStep_call_F1_tail {cfg : SemCfg} {call : CallTarget → M Ret} {m : Module} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → LLVM2Lean.IR.BMl Ret} {c : LLVM2Lean.IR.Call} {g : FnId} {fn : Func}
    {ws : List Val} (hC : CallF1 m ρ c g fn ws) (htl : c.tail = .tail)
    (hcb : caller.paramAttrs.all (·.byval.isNone) = true) (o : Orc) (s : St) :
    ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
      (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s =
        thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o
          (s.setMem (s.hideMem true))) kL ∧
      ∀ (w : Val) (s₂ : St), ((∃ n x, w = Val.int n x) ∨ w = .unit) →
        kL (.ret w) s₂ = (blockStep (k w)).run o (s₂.setMem (s₂.hideMem false)) := by
  have hev := CallF1.hev hC o s
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨hce, hg, hfty, hva, hat, hattrs, hra, hmd, hcc, hfp, hfr, hlen, _, _⟩ := hC
  simp only at hce hfty hva hat hattrs hra hmd hcc hlen htl hev
  subst hce hattrs hra hmd hcc htl
  have hdir := directOK_nil hg hfty hva hat hfp hfr
  have hpa : (m.funcs[g]?.map (·.paramAttrs.all (· == {}))) = some true := by simp [hg, hfp]
  have hb := beginCall_F1 (cfg := cfg) (o := o) (caller := caller) (ρ := ρ) (tk := .tail) (cc := none)
    hdir hat hpa hlen.symm hev
  have htlb : (TailKind.tail == .tail || TailKind.tail == .musttail) = true := rfl
  simp only [LLVM2Lean.IR.stepI, FVM.blockStep_lift_bind, htlb, ↓reduceIte]
  rw [run_bind_ret hb]
  simp only [FVM.blockStep_lift_bind]
  rw [run_bind_ret (run_hideFrame hcb s)]
  have hra' : (CallTarget.retAttrs m ⟨.fn g, ws, args.map (·.ty), {}⟩ : M _) = pure {} := by
    simp only [CallTarget.retAttrs, Code.retAttrs, func?_of hg, hfr, pure_bind]
  rw [hra', pure_bind]
  refine ⟨fun r s₂ => (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, .tail, {}, none⟩ {} ws
      (CalleeLate.of m ws false (.fn g)) true (Call.copyCharge ⟨.defined g, fty, args, {}, {}, .tail, {}, none⟩ cfg) r
      >>= fun a => blockStep (match a with | .inl v => k v | .inr r => pure r)).run o s₂, ?_, ?_⟩
  · rw [FVM.SemM.run_bind]; unfold thenK; congr 1; funext p; rcases p with ⟨_ | _, _⟩ <;> rfl
  · intro w s₂ hw
    show FVM.SemM.run (_ >>= _) o s₂ = _
    rw [calleeLate_nil hg hfp hfr, FVM.SemM.run_bind, resumeI_F1_ret_tail hcb hat hw]
    simp only [FVM.T.ret_bind, FVM.T.prepend_nil]

end L

/-! ## Across `Corr` -/

section Across
variable [Who]

omit [Who] in
/-- The tail marker of an F1 call (`callOkD`: `tail`, `notail` or none) is not `musttail`. -/
theorem tailTr_ne_musttail (anns : List (annotation dtyp))
    (h : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true) :
    Equiv.Corr.tailTr (Vellvm.Utils.ListUtil.find_option ann_tail anns) ≠ .musttail := by
  induction anns with
  | nil => simp [Vellvm.Utils.ListUtil.find_option, Equiv.Corr.tailTr]
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    cases a
    case ANN_tail t => cases t <;> simp_all [Vellvm.Utils.ListUtil.find_option, ann_tail, Equiv.Corr.tailTr]
    all_goals simp at ha

omit [Who] in
/-- The annotations of an F1 call (`callOkD`: tail markers only) carry no return attribute. -/
theorem ann_ret_attributes_tail (anns : List (annotation dtyp))
    (h : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true) :
    ann_ret_attributes anns = [] := by
  induction anns with
  | nil => rfl
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    have := ih h
    simp only [ann_ret_attributes, List.flatMap_cons] at this ⊢
    rw [this]
    cases a <;> simp_all [ann_ret_attribute]

omit [Who] in
/-- The annotations of an F1 call (`callOkD`: tail markers only) carry no function attribute. -/
theorem ann_fun_attributes_tail (anns : List (annotation dtyp))
    (h : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true) :
    ann_fun_attributes anns = [] := by
  induction anns with
  | nil => rfl
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ha, h⟩ := h
    have := ih h
    simp only [ann_fun_attributes, List.flatMap_cons] at this ⊢
    rw [this]
    cases a <;> simp_all [ann_fun_attribute]

omit [Who] in
/-- The arguments of a related call have no attribute on either side, and LLVM2Lean's count is
Vellvm's. Vellvm's side (`hpa`, from `callOkD`) gives LLVM2Lean's (`PSplitRel.nil_eq`). -/
theorem ArgsRel.attrs {m : Module} {sc : Equiv.Corr.Scope} :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg},
    Equiv.Corr.ArgsRel m sc cps args as → args.all (fun p => p.2.isEmpty) = true →
    args.all (fun p => p.2.isEmpty) = true ∧ as.all (fun a => a.attrs == {}) = true ∧
      as.length = args.length
  | _, _, _, .nil, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, .cons hp _ _ _ h, hpa => by
    simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at hpa
    obtain ⟨hp0, hpa⟩ := hpa
    obtain ⟨h1, h2, h3⟩ := ArgsRel.attrs h hpa
    simp only [hp0] at hp
    simp [h1, h2, h3, hp0, hp.nil_eq.1]

/-- The result types of an F1 call: `iN` or `void`. -/
def retOkD : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I _) => true
  | .DTYPE_Base .DTYPE_Void => true
  | _ => false

omit [Who] in
/-- A value related at `iN` or `void` is an integer or `unit`. -/
theorem ValRel.int_or_unit {ι : PtrMap} {dt : dtyp} {v : dvalue} {w : Val}
    (hd : retOkD dt = true) (h : ValRel ι dt v w) : (∃ n x, w = Val.int n x) ∨ w = .unit := by
  rcases dt with ⟨⟩ | _ | _
  all_goals first | (simp [retOkD] at hd; done) | skip
  rename_i b
  cases b <;> simp [retOkD] at hd
  · obtain ⟨p, rfl⟩ := Equiv.Sim.Instr.ValRel.int_shape h; exact .inl ⟨_, _, rfl⟩
  · cases h with
    | none => exact .inr rfl
    | poison _ t ht =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht
      subst ht; exact .inr rfl

omit [Who] in
/-- `call_sim`'s module hypothesis `hM` from `InF1L` (`funcL`: no parameter or return attribute). -/
theorem hM_of_InF1L {m : Module} (h : Equiv.Corr.InF1L m) : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := by
  intro g fn hg
  obtain ⟨hb, -⟩ := h
  simp only [Equiv.Corr.bodyF1L, Equiv.Corr.bodyL?, Bool.and_eq_true] at hb
  have := Array.all_eq_true.mp hb.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  simp only [Equiv.Corr.funcL, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨-, hr⟩, hp⟩, -⟩ := this
  refine ⟨?_, hr⟩
  simpa using hp
omit [Who] in
/-- The tail conjunct's `hcb` (no `byval` parameter in the caller) from `InF1L`. -/
theorem hcb_of_InF1L {m : Module} (h : Equiv.Corr.InF1L m) {f : FnId} {caller : Func}
    (hf : m.funcs[f]? = some caller) : caller.paramAttrs.all (·.byval.isNone) = true := by
  have hp := (hM_of_InF1L h f caller hf).1
  rw [List.all_eq_true] at hp ⊢
  intro a ha
  have := hp a ha
  simp only [beq_iff_eq] at this
  subst this; rfl

omit [Who] in
/-- Main's `CallTyRel` at a call of a defined function: the variadic alternative needs an
external callee, so the call is not variadic, the return types are related and the parameter types
are the arguments'. -/
theorem callTyRel_defined {dt : dtyp} {c : LLVM2Lean.IR.Call} {g : FnId}
    (h : Equiv.Corr.CallTyRel dt c) (hc : c.callee = .defined g) :
    c.fty.varargs = false ∧ TyRel dt c.fty.ret ∧ c.fty.params = c.args.map (·.ty) := by
  unfold Equiv.Corr.CallTyRel at h
  split at h
  · obtain ⟨⟨d, hd⟩, -⟩ := h; rw [hc] at hd; cases hd
  · next hv => exact ⟨by simpa using hv, h.1, h.2⟩

/-- **A related F1 call instruction** (`InstRel.call`, `callOkD`, `Inst.wf`) in agreeing
environments (`EnvRel`), in a module whose functions have no parameter or return attribute (`hM`,
`funcL`), from a caller without `byval` parameter (`hcb`): the callee is `@s` on Vellvm's side and
the defined `g` (`fn`, named `s`) on LLVM2Lean's, the result types are related, the argument values
`dvs` and `ws` are related pointwise, and

* Vellvm's instruction reaches the call event with `callArgs args dvs` and resumes through `post`
  (`VRun_call_instr`, any runner);
* LLVM2Lean's block step is the callee's run then `kL`, from `s` (not `tail`) or from the hidden
  state (`tail`), and `kL` on a result related to some `v` is the rest of the block
  (`blockStep_call_F1`, `blockStep_call_F1_tail`, every oracle and state).

With `call_resume_env` after the return, the glue (`StepF1` alternative 4) relates the two
continuations. -/

theorem call_sim {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {id : instr_id} {dt : dtyp} {fe : exp dtyp}
    {args : List ((dtyp × exp dtyp) × List param_attr)} {anns : List (annotation dtyp)}
    {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    {defs : List function_id}
    (hE : Equiv.Sim.Instr.EnvRel ι sc Γ l ρ)
    (hI : Equiv.Corr.InstRel m sc id (.INSTR_Call (dt, fe) args anns obs) md (.call c))
    (hF : Equiv.Corr.callOkD defs id (.INSTR_Call (dt, fe) args anns obs) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    (hM : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
      fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {}) (hnd : m.decls.size = 0) :
    ∃ (s : string) (g : FnId) (fn : Func) (dvs : List dvalue) (ws : List Val)
      (post : exc ⊕ dvalue → CFGtop Unit),
      fe = .EXP_Ident (.ID_Global (.Name s)) ∧ obs = [] ∧
      c.callee = .defined g ∧ m.funcs[g]? = some fn ∧ string.ofString fn.name = s ∧
      TyRel dt c.fty.ret ∧ c.tail ≠ .musttail ∧
      args.mapM (fun p => atomVal l (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = c.args.length ∧
      fn.ty = c.fty ∧ c.fty.params = c.args.map (·.ty) ∧ c.fty.varargs = false ∧
      (∀ w ∈ ws, ∃ n x, w = Val.int n x) ∧
      (∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue)
          (w : Val),
        args[j]? = some p → c.args[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        TyRel p.1.1 a.ty ∧ ValRel ι p.1.1 dv w) ∧
      -- Vellvm: up to the call event, and back
      (∀ {R O : Type} (r : Runner R O) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
          (k : Unit → CFGtop R) (st : FusedS) (fv : dvalue),
        locals st = l → Maps.lookup (Name s) (globals st) = some fv →
        TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, fe) args anns obs), md) va) k) st)
          (r.run (Vis (.inl1 (Call dt (anns_cconv anns) fv (callArgs args dvs)))
            (fun y => ITree.bind (post y) k)) st)) ∧
      (∀ {R O : Type} (r : Runner R O) (k : Unit → CFGtop R) (st : FusedS) (v : dvalue),
        TauTo (r.run (ITree.bind (post (.inr v)) k) st) (r.run (k ()) (callWrite id v st))) ∧
      -- LLVM2Lean: around the callee's run, not `tail`
      (c.tail ≠ .tail → ∀ (cfg : SemCfg) (call : CallTarget → M Ret) (f : FnId) (caller : Func)
          (lb : Label) (k : Val → LLVM2Lean.IR.BMl Ret) (o : Orc) (s₀ : St),
        ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
          (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s₀ =
            thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o s₀) kL ∧
          ∀ (v : dvalue) (w : Val) (s₂ : St), ValRel ι dt v w →
            kL (.ret w) s₂ = (blockStep (k w)).run o s₂) ∧
      -- LLVM2Lean: `tail`
      (c.tail = .tail → ∀ (cfg : SemCfg) (call : CallTarget → M Ret) (f : FnId) (caller : Func)
          (lb : Label) (k : Val → LLVM2Lean.IR.BMl Ret) (o : Orc) (s₀ : St),
        caller.paramAttrs.all (·.byval.isNone) = true →
        ∃ kL : Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St),
          (blockStep (LLVM2Lean.IR.stepI cfg m call f caller lb ρ k (.call c))).run o s₀ =
            thenK ((call ⟨.fn g, ws, c.args.map (·.ty), {}⟩).run o
              (s₀.setMem (s₀.hideMem true))) kL ∧
          ∀ (v : dvalue) (w : Val) (s₂ : St), ValRel ι dt v w →
            kL (.ret w) s₂ = (blockStep (k w)).run o (s₂.setMem (s₂.hideMem false))) := by
  have hI' := hI
  cases hI' with
  | call hC =>
  obtain ⟨s, hfe, hint, -, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  obtain ⟨s', g, fn, dvs, ws, hfe', -, hcal, hg, hnm, -, hvs, hl1, hl2, hp⟩ :=
    Equiv.Sim.Instr.call_site_sim (H := LLVM2Lean.IR.Mem) hE hI hF hw hnd
  -- main's `CallTyRel`: a call of a defined function is not variadic
  obtain ⟨hva, hret, hpar⟩ := callTyRel_defined hty hcal
  subst hfe
  cases hfe'
  subst hobs
  -- `callOkD`: no argument attribute, the annotations are tail markers, the result type is `iN` or `void`
  simp only [Equiv.Corr.callOkD, Bool.and_eq_true] at hF
  obtain ⟨⟨⟨⟨-, -⟩, hFa⟩, hann⟩, hrt⟩ := hF
  have hpa0 : args.all (fun p => p.2.isEmpty) = true := by
    rw [List.all_eq_true] at hFa ⊢
    intro p hp'
    have := hFa p hp'
    simp only [Bool.and_eq_true] at this
    exact this.2
  rw [hcal] at hA hrs hint
  have hint := Equiv.Corr.callNameOk_defined hint
  obtain ⟨hpa, hat, hlen⟩ := ArgsRel.attrs hA hpa0
  have hra0 : ann_ret_attributes anns = [] := ann_ret_attributes_tail anns hann
  have hfa : ann_fun_attributes anns = [] := ann_fun_attributes_tail anns hann
  have hattrs : c.attrs = {} := by
    rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  have hra : (ann_ret_attributes anns).isEmpty = true := by simp [hra0]
  rw [hra0] at hrs
  have hrattrs : c.retAttrs = {} := hrs.nil_eq.1
  have hmt : c.tail ≠ .musttail := htail ▸ tailTr_ne_musttail anns hann
  have hdt : retOkD dt = true := by
    clear hI hret
    revert hrt; rcases id with _ | _ <;> rcases dt with ⟨⟩ | _ | _ <;> simp [retOkD]
    all_goals (rename_i b; cases b <;> simp)
  -- `Inst.wf`: the call's type is the callee's
  obtain ⟨-, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hfty : fn.ty = c.fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hcal, hg, FVM.FrontendKit.req] at hsh
    cases hne : (fn.ty == c.fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  obtain ⟨hfp, hfr⟩ := hM g fn hg
  -- the argument values are integers
  have hFa' : ∀ p ∈ args, Equiv.Corr.intTyD p.1.1 = true := by
    intro p hp'
    have := List.all_eq_true.1 hFa p hp'
    simp only [Equiv.Corr.intAtomD, Bool.and_eq_true] at this
    exact this.1.1
  have hint' : ∀ w ∈ ws, ∃ n x, w = Val.int n x := by
    intro w hw'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw'
    have hja : j < args.length := by omega
    have hjc : j < c.args.length := by omega
    have hjd : j < dvs.length := by omega
    obtain ⟨-, -, hv⟩ := hp j _ _ _ _ (List.getElem?_eq_getElem hja) (List.getElem?_eq_getElem hjc)
      (List.getElem?_eq_getElem hjd) (List.getElem?_eq_getElem hj)
    have hi := hFa' _ (List.getElem_mem hja)
    revert hv hi
    generalize args[j].1.1 = t
    intro hv hi
    rcases t with ⟨⟩ | _ | _ <;> simp [Equiv.Corr.intTyD] at hi
    rename_i b; cases b <;> simp at hi
    obtain ⟨q, hq⟩ := Equiv.Sim.Instr.ValRel.int_shape hv
    exact ⟨_, _, hq⟩
  have hCF : CallF1 m ρ c g fn ws :=
    { callee := hcal, func := hg, fty := hfty, varargs := hva, argAttrs := hat, attrs := hattrs,
      retAttrs := hrattrs, md := hmd, cc := hcc, fnParams := hfp, fnRet := hfr, len := hl2,
      eval := fun j a w ha hw' => by
        have hja : j < c.args.length := (List.getElem?_eq_some_iff.1 ha).1
        have hjd : j < dvs.length := by omega
        have hjv : j < args.length := by omega
        exact (hp j _ a _ w (List.getElem?_eq_getElem hjv) ha (List.getElem?_eq_getElem hjd) hw').1,
      int := hint' }
  refine ⟨s, g, fn, dvs, ws, callPost id dt anns md, rfl, rfl, hcal, hg, hnm, hret, hmt, hvs, hl1, hl2,
    hfty, hpar, hva, hint', fun j p a dv w h1 h2 h3 h4 => (hp j p a dv w h1 h2 h3 h4).2, ?_, ?_, ?_, ?_⟩
  · intro R O r va k st fv hl hfv
    subst hl
    exact VRun_call_to_event r id dt s args anns md va hint hpa hfa k st dvs fv hvs hfv
  · intro R O r k st v
    exact VRun_call_post r id dt anns md hfa hra hmdv k st v
  · intro htl cfg call f caller lb k o s₀
    obtain ⟨kL, h1, h2⟩ := blockStep_call_F1 (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb) (k := k)
      hCF htl hmt o s₀
    exact ⟨kL, h1, fun v w s₂ hv => h2 w s₂ (ValRel.int_or_unit hdt hv)⟩
  · intro htl cfg call f caller lb k o s₀ hcb
    obtain ⟨kL, h1, h2⟩ := blockStep_call_F1_tail (cfg := cfg) (call := call) (f := f) (caller := caller) (lb := lb)
      (k := k) hCF htl hcb o s₀
    exact ⟨kL, h1, fun v w s₂ hv => h2 w s₂ (ValRel.int_or_unit hdt hv)⟩

end Across

end Equiv.Sim.Call
