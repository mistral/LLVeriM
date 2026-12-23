import Equiv.Whole.PrefixLockCallPostLocals
import Equiv.Whole.PrefixLockLibBodyTail
import Equiv.Whole.UBFreeF4LibIoPin

/-!
# hio part B: the `puts`/`putchar` call head (`libIo_head_of_pin`)

Part B of `libIoTop_stmt`: an `io` step (`GlueF4.LibCallStep.io`) runs, from the call event on,
the library body `ld cc dt args` from the step's state, and the step's end state is
`callWrite id v s''` for the body's returned value `v` and end state `s''`.

The step is split in two at the call event. `libIo_pin` pins the
real call event of the head instruction, `Vis (Call dt cc fv args) (callPost id dt anns md)` from
`x.st`, with an output run of it to `Ret (x'.st, ())`. This file does the rest, with no runner and
no position argument: the call event is `mcfg_ctx`'s internal call (`lookup_defn fv F = some ld`),
`check_callee` keeps the state, the `.inl` (unwind) result of the body raises and never returns
(`callPost_inl_eq`), and the `.inr v` result writes `v` (`VRun_call_post`).
-/

namespace Equiv.Whole.PrefixLockLibIoHead

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.TopLevel
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Sim Equiv.Sim.VInstr Equiv.Sim.Call
open Equiv.Whole.RunHypF3 (FTab)
open Equiv.Whole.GlueF4 (OutTo)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-- An `UBE` event is not a step of `OutTo`: no output run from it reaches a `Ret`. -/
theorem not_outTo_ub {X : Type} (u : Unit) (k : Empty → MCFGbot X) {w : Equiv.Out} {a : X} :
    ¬ OutTo (Vis (.inr1 (.inr1 (.inr1 (.inl1 (ThrowUB u))))) k : MCFGbot X) w (Ret a) := by
  intro h
  generalize ht : (Vis (.inr1 (.inr1 (.inr1 (.inl1 (ThrowUB u))))) k : MCFGbot X) = t at h
  cases h with
  | refl => exact Equiv.Whole.GlueExamples.ret_ne_vis _ _ _ ht.symm
  | tau => exact Equiv.Whole.GlueExamples.vis_ne_tau _ _ _ ht
  | out =>
    have := congrArg ITree.observe ht
    simp at this
    exact (cast this.1.symm ()).elim

/-- `check_callee` keeps the state on every output run that returns. -/
theorem checkCallee_keep (ctx : CallE ~> CFGtop) (fv : dvalue) {s s1 : FusedS} {u : Unit} {w : Equiv.Out}
    (h : OutTo (VRun ctx (EOU_to_itree (Vellvm.Semantics.Attributes.check_callee fv) : CFGtop Unit) s) w
      (Ret (s1, u))) : s1 = s := by
  generalize hr : Vellvm.Semantics.Attributes.check_callee fv = r at h
  cases r with
  | raise_ret x =>
    have e : (EOU_to_itree (Vellvm.Semantics.EOU.raise_ret x) : CFGtop Unit) = Ret x := rfl
    rw [e, VRun_ret] at h
    exact (congrArg Prod.fst (Equiv.Whole.PrefixLockLibBodyTail.OutTo.ret_ret h)).symm
  | raise_ub m =>
    have e : (EOU_to_itree (Vellvm.Semantics.EOU.raise_ub m) : CFGtop Unit) = raiseUB m := rfl
    rw [e, VRun_raiseUB] at h
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h
    exact (not_outTo_ub _ _ h).elim
  | _ =>
    simp only [EOU_to_itree, raise, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', VRun, interp_mcfg,
      Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_mrec_vis_inr, interp_mrec_bind, interp_vis,
      interp_state_vis, interp_bind, interp_state_bind, subevent, ReSum.resum,
      Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics_h, case_,
      Vellvm.Semantics.Handlers.Intrinsics.F_trigger, interp_vellvm_h, ITree.bind_eq, ITree.pure_eq,
      bind_ret_l, bind_vis, bind_bind, fused_trigger, ITree.trigger] at h
    exfalso
    generalize ht : (Vis _ _ : MCFGbot (FusedS × Unit)) = t at h
    cases h with
    | refl => exact Equiv.Whole.GlueExamples.ret_ne_vis _ _ _ ht.symm
    | tau => exact Equiv.Whole.GlueExamples.vis_ne_tau _ _ _ ht
    | out =>
      have := congrArg ITree.observe ht
      simp at this
      exact (cast this.1.symm ()).elim

/-- **hio part B, after the call event** (`libIo_head_of_pin`). An output run to `Ret (s', ())` of
the real call event of a `puts`/`putchar` call instruction, `Vis (Call dt cc fv args)` followed by
`callPost id dt anns md`, from `s`, is the library body `ld cc dt args` run from `s` to some
`Ret (s'', .inr v)`, followed by the write `s' = callWrite id v s''`. -/
theorem libIo_head_of_pin {F : FTab} {id : instr_id} {dt : dtyp} {anns : List (annotation dtyp)}
    {md : List (metadata dtyp)} {cc : cconv} {fv : dvalue} {args : List (dtyp × dvalue)}
    {ld : function_denotation} {w : Equiv.Out} {s s' : FusedS}
    (hfa : ann_fun_attributes anns = []) (hra : (ann_ret_attributes anns).isEmpty = true)
    (hmd : metadata_range md = none) (hld : lookup_defn fv F = some ld)
    (h : OutTo (VRun (mcfg_ctx F) (Vis (.inl1 (Call dt cc fv args)) (callPost id dt anns md)) s) w
      (Ret (s', ()))) :
    ∃ (w' : Equiv.Out) (s'' : FusedS) (v : dvalue),
      OutTo (VRun (mcfg_ctx F) (ld cc dt args) s) w' (Ret (s'', .inr v)) ∧ s' = callWrite id v s'' := by
  rw [VRun_call_event] at h
  have h := Equiv.Whole.PrefixLockLibBodyTail.OutTo.tau_ret_inv h
  rw [mcfg_ctx_internal F dt cc fv args ld hld, VRun_bind, VRun_bind] at h
  obtain ⟨⟨s2, y⟩, w1, w2, h1, h2⟩ := Equiv.Whole.PrefixLockLibBodyTail.OutTo.bind_ret_inv h
  obtain ⟨⟨s0, u⟩, w3, w4, h3, h4⟩ := Equiv.Whole.PrefixLockLibBodyTail.OutTo.bind_ret_inv h1
  have e0 : s0 = s := checkCallee_keep _ fv h3
  subst e0
  cases y with
  | inl e =>
    exfalso
    have e' := Equiv.Whole.PrefixLockCallPostLocals.callPost_inl_eq id dt anns md hfa e (T := Unit) Ret
    rw [bind_ret_r] at e'
    simp only at h2
    rw [e'] at h2
    obtain ⟨k, hk⟩ := Equiv.Whole.PrefixLockCallPostLocals.VRun_raiseLLVM_eq (mcfg_ctx F) (T := Unit) e s2
    rw [hk] at h2
    exact Equiv.Whole.PrefixLockCallPostLocals.not_outTo_exc e k h2
  | inr v =>
    refine ⟨w4, s2, v, h4, ?_⟩
    have hp := VRun_call_post (VRunner (mcfg_ctx F) Unit) id dt anns md hfa hra hmd Ret s2 v
    simp only [VRunner, bind_ret_r, VRun_ret] at hp
    have hp' : OutTo (VRun (mcfg_ctx F) (callPost id dt anns md (.inr v)) s2) {}
        (Ret (callWrite id v s2, ())) := Equiv.Whole.GlueF4.OutTo.of_TauTo hp
    have := Equiv.Whole.PrefixLockRetSpec.OutTo_ret_det h2 hp'
    exact congrArg Prod.fst this

/-- **hio part B** (`libIo_head`): `libIo_pin` followed by
`libIo_head_of_pin`. The conclusion is that of `LibIoHead`; the premises are
`libIo_pin`'s n5spec-side components of `VPOCtx` (`InF4D`, `FrmSuffix`, the top frame's
definition). -/
theorem libIo_head {q : mcfg dtyp} {F : FTab} {x x' : Equiv.Whole.RunHypF3.VPos}
    (hD : Equiv.Corr.InF4D q) (hsuf : Equiv.Whole.PrefixLockCodeSuffix.FrmSuffix x.top)
    (hbm : ∃ d ∈ q.m_definitions, x.top.bmap = ocfg_map (blks (df_instrs d)))
    (hS : Equiv.Whole.GlueF4.LibCallStep F x x')
    (hni : ∀ i c, x.top.code = i :: c → Equiv.Whole.GlueF4.libIntr? i = none) :
    ∃ (id : instr_id) (ld : function_denotation) (cc : cconv) (dt : dtyp) (args : List (dtyp × dvalue))
      (w : Equiv.Out) (s'' : FusedS) (v : dvalue),
      (ld = Vellvm.Semantics.Libraries.puts_denotation ∨ ld = Vellvm.Semantics.Libraries.putchar_denotation) ∧
      OutTo (VRun (mcfg_ctx F) (ld cc dt args) x.st) w (Ret (s'', .inr v)) ∧
      x'.st = callWrite id v s'' := by
  obtain ⟨id, dt, anns, md, cc, fv, args, ld, w, hfa, hra, hmd, hld, hlib, hO⟩ :=
    Equiv.Whole.UBFreeF4LibIoPin.libIo_pin hD hsuf hbm hS hni
  obtain ⟨w', s'', v, hB, hx'⟩ := libIo_head_of_pin hfa hra hmd hld hO
  exact ⟨id, ld, cc, dt, args, w', s'', v, hlib, hB, hx'⟩

end Equiv.Whole.PrefixLockLibIoHead
