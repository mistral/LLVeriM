import Equiv.Whole.RelF1
import Equiv.Whole.F1fr
import Equiv.Sim.CodeCallFr

/-!
# `R_F1` closed under `StepF1Fr`, the F1fr locks and `equiv_F1fr'`

**Status: proved** (no `sorry`). The premise `hni` of `GlueF1.e1_main0_F1` (no definition is named
as a Vellvm intrinsic) comes from F1fr's D-0046 clause by `Equiv.Whole.hni_of_f1frD`
(`EntryF1.lean`), the same proof as F1's `hni_of_F1`.

The relation is `RelF1.R_F1`, unchanged: `R_F1` reads LLVM2Lean's state through `FramesF1` and the
run `cl.run`, never its ticks, so the `freeze` ticks are tolerated. The proof is `RelF1`'s code-step
spine, stated once over a runner property `P` and the fragment flag `fr`: `RelF1.R_F1_callee_entryG`,
`atTerm_retG`, `atTerm_retVoidG`, `atTerm_stepG`, `mid_stepG` and `blockLockF1G_of_sim`. `RelF1`'s
theorems are their instances at `ctxEq` and `fr = false`; this file's are their instances at
`F1fr.goodP` (`StepF1Fr`'s `Good` runners) and `fr = true`, at `Orc.zero`. The flag decides three
points:
* the code prefix up to a call or the terminator is `CodeCallFr.prefix_simG` /
  `code_call_simG` (at `fr = true`, `freeze` allowed, at `Orc.zero`; LLVM2Lean's state after it is
  `s.setTicks tk`), whose Vellvm facts need the draw law, which `Good` runners give;
* the terminator meeting point is `AtTermF1G P`: `AtTermF1Fr` is it at `goodP` (`atTermF1Fr_iff`);
* the fragment facts come from `f1frD? fr`/`bodyL? fr true` (`RelF1.f1frD_*`, `RelF1.bodyL1_*`), of
  which `InF1frD`/`InF1frL`'s below are instances.

Duplication: none left. `atTerm_*_fr`, `mid_step_fr`, `blockLockF1fr_of_sim` and
`R_F1_callee_entry_fr` are one-line instances of `RelF1`'s spine, with their names and statements
unchanged.

`lock_main0_F1fr` / `lock_main_argc_F1fr` are `RelF1.lock_main0_F1` / `RelF1.lock_main_argc_F1` with
`blockLockF1fr_of_sim`. `equiv_F1fr'` assembles `F1fr`'s glue, entry and these locks.
-/

namespace Equiv.Whole.RelF1fr

open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock findBlock phiIds codeSlots blockOkD CodeRel InF1D InF1L)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.Scope (vblockOf)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
open Equiv.Corr (defOkD defNamesD instrOkD)
open Equiv.Whole.RelF1
open Equiv.Corr (InF1frD InF1frL)

/-! ## Facts of the fragments (instances of `RelF1`'s, at `fr = true`) -/

theorem inF1frD_def {q : mcfg dtyp} (hD : InF1frD q) {d : VDef} (hd : d ∈ q.m_definitions) :
    defOkD true (some (defNamesD q)) d = true := f1frD_def hD hd

theorem inF1frD_hA {q : mcfg dtyp} (hD : InF1frD q) : ∀ d ∈ q.m_definitions,
    (dc_param_attrs (df_prototype d)).1 = [] ∧ (dc_param_attrs (df_prototype d)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype d)).all Equiv.Fragment.inertFnAttr = true := f1frD_hA hD

theorem inF1frD_block {q : mcfg dtyp} (hD : InF1frD q) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) : blockOkD true (some (defNamesD q)) vb = true :=
  f1frD_block hD hd hvb

theorem inF1frD_code {q : mcfg dtyp} (hD : InF1frD q) {d : VDef} (hd : d ∈ q.m_definitions)
    {vb : VBlock} (hvb : vb ∈ d.df_instrs.blks) :
    vb.blk_code.all (fun p => instrOkD true (some (defNamesD q)) p.1) = true := f1frD_code hD hd hvb

theorem inF1frL_decls {m : Module} (hL : InF1frL m) : m.decls.size = 0 := Equiv.Corr.bodyL?_decls hL.1

theorem inF1frL_funcL {m : Module} (hL : InF1frL m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    Equiv.Corr.funcL true true fn = true := bodyL1_funcL hL.1 hg

theorem inF1frL_attrs {m : Module} (hL : InF1frL m) {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) :
    Equiv.Corr.inertAttrsL fn.attrs = true := bodyL1_attrs hL.1 hg

theorem inF1frL_norec {m : Module} (hL : InF1frL m) :
    m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := bodyL1_norec hL.1

theorem hM_of_InF1frL {m : Module} (hL : InF1frL m) : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
    fn.paramAttrs.all (· == {}) = true ∧ fn.retAttrs = {} := bodyL1_hM hL.1

theorem hcb_of_InF1frL {m : Module} (hL : InF1frL m) {f : FnId} {caller : Func}
    (hf : m.funcs[f]? = some caller) : caller.paramAttrs.all (·.byval.isNone) = true := bodyL1_hcb hL.1 hf

/-! ## The terminator -/

/-- **At a block's terminator, F1fr**: `RelF1.AtTermF1` with Vellvm's fact for `Good` runners. (RelF1:) the
code is done, the environments agree at the block's full scope, Vellvm's segment reaches the
terminator and LLVM2Lean's run is `termB`. -/
def AtTermF1Fr (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    EnvRel ι (sc0 ++ codeSlots vb.blk_code) (cl.fn.endCtx lb) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (denote_terminator vb.blk_term) k) st)) ∧
    FramesV genv cv.s0 st ∧ FramesF1 m cl.f cl.s0 s ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (termB {} m X cl.f cl.fn ρ b.term)).run o s)


/-- `AtTermF1Fr` is `RelF1.AtTermF1G` at `F1fr.goodP` (definitionally). -/
theorem atTermF1Fr_iff (ι : PtrMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL) :
    AtTermF1Fr ι F m o genv w d cv cl ↔ AtTermF1G F1fr.goodP ι F m o genv w d cv cl := Iff.rfl

/-- **The callee's entries are related** (`RelF1.R_F1_callee_entry` without its unused fragment
premises, so that it applies in F1fr): the premise `∃ n, R (entryV …) (entryL …)` of
`StepF1`'s call alternative, for a callee `g` of `m` (definition `dfg` of `q`) called at return
type `dt` with Vellvm arguments `args` and LLVM2Lean arguments `vs` (pointwise related), from
caller states `st1` (globals `genv`) and `s1` (every active function in `m`). -/
theorem R_F1_callee_entry_fr (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hlen : args.length = vs.length)
    (hpl : vs.length = fng.ty.params.length)
    (hargs : ∀ (j : Nat) (a : dtyp × dvalue) (v : Val) (t : Ty), args[j]? = some a →
      vs[j]? = some v → fng.ty.params[j]? = some t → TyRel a.1 t ∧ ValRel ι a.1 a.2 v)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1) :
    ∃ n, R_F1 ι q ws m F genv o (entryV dfg b0 dt args st1) (entryL m o g fng vs s1 n) :=
  R_F1_callee_entryG ι q ws m F genv o hC hT hg hd hb0 dt hty args vs hlen hpl hargs st1 hgl s1 ha

/-! ## The frame lemmas -/

/-- **`ret`**: a block that returns `x` on LLVM2Lean's side (`leaveB`) and `v` on
Vellvm's, related at a type of the function's return type, makes `StepF1Fr`'s alternative 1. (`RelF1.atTerm_retG` at `goodP`) -/
theorem atTerm_ret_fr (ι : PtrMap) {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {genv : rmap dvalue} {R : SegV → SegL → Prop} {cv : SegV} {cl : SegL}
    {st : FusedS} {ρ : Env} {s : St} {dt : dtyp} {v : dvalue} {x : Val}
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hty : TyRel dt cl.fn.ty.ret) (hv : ValRel ι dt v x)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st))
    (hFV : FramesV genv cv.s0 st) (hFL : FramesF1 m cl.f cl.s0 s)
    (hL : ∀ X, cl.run X = (haveI : Who := Who.main; blockStep (leaveB cl.fn ρ (.ret x))).run o s) :
    F1fr.StepF1Fr ι F m o R cv cl :=
  atTerm_retG F1fr.goodP ι hTy hty hv hva hnr hpa hra hV hFV hFL hL

/-- **`ret void`**, F1 only: Vellvm's terminator `vt` is `ret void` and LLVM2Lean's
`ret` with no operand, in a function returning `void`; `StepF1Fr`'s alternative 1 (`ValRel.none`). (`RelF1.atTerm_retVoidG` at `goodP`) -/
theorem atTerm_retVoid_fr (ι : PtrMap) {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {R : SegV → SegL → Prop} {cv : SegV} {cl : SegL}
    {st : FusedS} {ρ : Env} {s : St} (vt : (instr_id × terminator dtyp) × List (metadata dtyp))
    (hvt : vt.1.2 = .TERM_Ret_void)
    (hTy : TyRel cv.dt cl.fn.ty.ret) (hvoid : cl.fn.ty.ret = .void)
    (hva : cl.fn.ty.varargs = false) (hnr : cl.fn.attrs.noreturn = false)
    (hpa : cl.fn.paramAttrs.all (· == {}) = true) (hra : cl.fn.retAttrs = {})
    (hV : ∀ {T O : Type} (r : Runner T O), F1fr.Good F r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (ITree.bind (denote_terminator vt) k) st))
    (hFV : FramesV genv cv.s0 st) (hFL : FramesF1 m cl.f cl.s0 s)
    (hL : ∀ X, cl.run X =
      (haveI : Who := Who.main; blockStep (termB {} m X cl.f cl.fn ρ (.ret none))).run o s) :
    F1fr.StepF1Fr ι F m o R cv cl :=
  atTerm_retVoidG F1fr.goodP ι vt hvt hTy hvoid hva hnr hpa hra hV hFV hFL hL

/-- **At the terminator, one step**: `ret` (alternative 1, `term_sim_edge` then `atTerm_ret`),
`ret void` (alternative 1, F1 only: `atTerm_retVoid`), UB (alternative 2) or a jump (alternative 3,
to an `AtBlockF1` pair: `Edge.wf_ok`, `jump_scope`, `jump_nodup`, `jump_ctx`, fuel `nCalls` of the
target block). The F1 analogue of F0's `Rel.blockLock_of_sim` after `code_sim`. (`RelF1.atTerm_stepG` at `goodP`, `fr = true`) -/
theorem atTerm_step_fr (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (hC : CorrWith ws q m) (hD : InF1frD q) {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtTermF1Fr ι F m o genv w d cv cl) :
    F1fr.StepF1Fr ι F m o (R_F1 ι q ws m F genv o) cv cl :=
  atTerm_stepG F1fr.goodP true ι q ws m F genv o hC hD hH hA


/-! ## The code -/

/-- **In the middle of a block, one step, F1fr** (`RelF1.mid_step` with `CodeCallFr`; LLVM2Lean at
`Orc.zero`, its state after the code prefix `s.setTicks tk`): with no call left, `code_sim` to `AtTermF1` (then
`atTerm_step`) or UB; with a call left, `code_call_sim` to it, then UB or `StepF1Fr`'s alternative 4
(`call_sim`, `callee_of_site`, `R_F1_callee_entry`, the resume into `MidBlockF1` by
`call_resume_env`, `framesF1_resume`, `framesV_resume` and `nCalls_call`). (`RelF1.mid_stepG` at `goodP`, `fr = true`) -/
theorem mid_step_fr (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc) (ho : o = Orc.zero)
    (hC : CorrWith ws q m) (hD : InF1frD q) (hL : InF1frL m) {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) (hM : MidBlockF1 ι F m o genv w d cv cl) :
    F1fr.StepF1Fr ι F m o (R_F1 ι q ws m F genv o) cv cl :=
  mid_stepG F1fr.goodP true (fun _ {_ _} _ hr => ⟨hr.1, fun _ => hr.2⟩) ι q ws m F genv o (fun _ => ho) hC hD hL.1 hH hM


/-! ## The lock -/

/-- **`R_F1` is closed under `StepF1Fr` at `Orc.zero`**, for `q` and `m` related by `CorrWith` and
in F1fr on both sides: `RelF1.blockLockF1_of_sim` with `mid_step_fr`. (`RelF1.blockLockF1G_of_sim` at `goodP`, `fr = true`) -/
theorem blockLockF1fr_of_sim (ι : PtrMap) (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue)
    (hC : CorrWith ws q m) (hD : InF1frD q) (hL : InF1frL m) :
    ∀ cv cl, R_F1 ι q ws m F genv Orc.zero cv cl →
      F1fr.StepF1Fr ι F m Orc.zero (R_F1 ι q ws m F genv Orc.zero) cv cl :=
  blockLockF1G_of_sim F1fr.goodP true (fun _ {_ _} _ hr => ⟨hr.1, fun _ => hr.2⟩) ι q ws m F genv Orc.zero (fun _ => rfl) hC hD hL.1

end Equiv.Whole.RelF1fr

/-! ## The locks and the theorem (in `F1fr`'s namespace, after `R_F1`'s closure) -/

namespace Equiv.Whole.F1fr

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Whole.GlueF1
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel)
open Equiv.Corr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The block lock of `i32 main()`, F1fr**: from `InF1fr p` and `CorrP p m`, the relation `R_F1`,
closed under `StepF1Fr` at `Orc.zero` (`RelF1fr.blockLockF1fr_of_sim`); the entry is
`RelF1.R_F1_main_entry0`. -/
theorem lock_main0_F1fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF1fr p) (hc : CorrP p m) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hmain : df ∈ (lower p).m_definitions) (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (f : FnId) (fn : Func) (hdf : (lower p).m_definitions[f]? = some df)
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[], .int 32, false⟩) :
    LockF1fr0 ι (lower p) m df b0 f fn := by
  intro F s0 σ2 va f' s1 hT _ _ _ hact hσ
  obtain ⟨ws, hC⟩ := hc.1
  have hD := Equiv.Corr.lower_F1fr p hp
  have hL : InF1frL m := ⟨bodyF1frL_of_corr ⟨ws, hC⟩ hD, sigF1L_of_protoRel_fr hp hc.2⟩
  exact ⟨RelF1.R_F1 ι (lower p) ws m F s0.2.2 Orc.zero,
    RelF1.R_F1_main_entry0 ι (lower p) ws m hC df b0 f fn hdf hf hb0 hargs hty Orc.zero F s0 σ2 va
      f' s1 hT hact hσ,
    RelF1fr.blockLockF1fr_of_sim ι (lower p) ws m F s0.2.2 hC hD hL⟩

/-- **The block lock of `i32 main(i32, ptr)`, F1fr**: as `lock_main0_F1fr`, at the map
`ι' = Rel.argvMap aid a pl` relating `argv`, as `RelF1.lock_main_argc_F1`. -/
theorem lock_main_argc_F1fr (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF1fr p) (hc : CorrP p m) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hmain : df ∈ (lower p).m_definitions) (hlen : (df_args df).length = 2)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (f : FnId) (fn : Func) (hdf : (lower p).m_definitions[f]? = some df)
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) :
    LockF1frArgc ι (lower p) m df b0 f fn := by
  intro F s0 pv pl s1 hT _ _ _ hact _ ⟨a, aid, hpv⟩ hpl
  obtain ⟨ws, hC⟩ := hc.1
  have hD := Equiv.Corr.lower_F1fr p hp
  have hL : InF1frL m := ⟨bodyF1frL_of_corr ⟨ws, hC⟩ hD, sigF1L_of_protoRel_fr hp hc.2⟩
  let ι' := Equiv.Whole.Rel.argvMap aid a pl
  have hret : Equiv.Bridge.TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by
    rw [hty]; exact Equiv.Bridge.TyRel.int 32
  refine ⟨ι', RelF1.R_F1 ι' (lower p) ws m F s0.2.2 Orc.zero, ?_,
    RelF1fr.blockLockF1fr_of_sim ι' (lower p) ws m F s0.2.2 hC hD hL⟩
  refine RelF1fr.R_F1_callee_entry_fr ι' (lower p) ws m F s0.2.2 Orc.zero hC hT hf hdf hb0 _ hret _ _
    rfl (by rw [hty]; rfl) ?_ s0 rfl s1 ?_
  · intro j x v t hx hv ht
    rw [hty] at ht
    match j, hx, hv, ht with
    | 0, hx, hv, ht =>
      simp [Equiv.Sim.VInstr.mainArgs] at hx hv ht
      subst hx hv ht
      exact ⟨Equiv.Bridge.TyRel.int 32, Equiv.Whole.RelInit.valRel_argc ι'⟩
    | 1, hx, hv, ht =>
      simp [Equiv.Sim.VInstr.mainArgs] at hx hv ht
      subst hx hv ht
      refine ⟨Equiv.Bridge.TyRel.ptr, ?_⟩
      rw [hpv]; exact .ptr _ _ (Equiv.Whole.Rel.ptrRel_argv a aid pl hpl)
    | n+2, _, _, ht => simp at ht
  · intro x hx; rw [hact] at hx; exact absurd hx List.not_mem_nil

/-! ## The theorem -/

/-- **`equiv_F1fr`, from the parts above**: F1 with `freeze`, E2 at `Orc.zero`. The statement is
`Equiv.Whole.equiv_F1fr`'s (`Equiv/Whole/F0.lean`). -/
theorem equiv_F1fr' (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String)
    (hp : Equiv.Fragment.InF1fr p) (hc : CorrP p m) (hfile : FileOk file) : E2 ι p m file := by
  obtain ⟨df, f, fn, hg, hd, hdf, hmain, hnd, hn, hba, hcc, hra, hpa, hfa, hmi, hf, hgl, hk, -, har⟩ :=
    entry_of_F1fr p m hp hc (lower_F1fr p hp)
  obtain ⟨b0, hb0⟩ := main_b0 p m hc df f fn hdf hf
  have hni := Equiv.Whole.hni_of_f1frD (lower_F1fr p hp)
  rcases har with ⟨hargs, hty, hok⟩ | ⟨hlen, hty, hlpa, hnr, hsp, hmem⟩
  · exact e2_main0_F1fr ι p m file _ df b0 rfl hg hd hmain hn hba hni hnd hcc hra hpa hfa hargs hb0 f fn hmi hf
      hty hok hgl hk (lock_main0_F1fr ι p m hp hc df b0 hmain hargs hb0 f fn hdf hmi hf hty)
  · exact e2_main_argc_F1fr ι p m file _ df b0 rfl hg hd hmain hn hba hni hnd hcc hra hpa hfa hlen hb0 f fn
      hfile hmi hf hty hlpa hnr hsp hmem hgl hk
      (lock_main_argc_F1fr ι p m hp hc df b0 hmain hlen hb0 f fn hdf hmi hf hty)

end Equiv.Whole.F1fr
