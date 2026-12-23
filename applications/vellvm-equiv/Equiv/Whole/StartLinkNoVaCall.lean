import Equiv.Whole.StartLinkNoVaKit
import Equiv.Whole.ArgvStrAccessFreeCall

/-!
# `StartActNoVa_stmt`: the call arm (for the `allNoVa` walk)

The `KeepsPV` twin of `PlainActs.keepsPF_fnStep_call` (`PlainActsCall`): at a `call` with
`CallPlain c`, `fnStep` keeps `PV` (`PF` and no activation has a `va_start` area, `noVaB`). The pieces
are `PlainActsCall`'s `p_*` lemmas redone over `KeepsPV` (`v_*`, with the `pv_ih`/`pvx_leaf` twins of
`pf_ih`/`pfx_leaf`): each is `checkEffect` (a no-op on the fast path, `keepsPV_checkEffect`) and
`Fixes afProj` steps, which keep `PV` since `PV` reads only `tagged`, the activations and the `errno`
object.

The one writer of the activations `beginCall` reaches is `vaNoteCall`, which writes only `vaCall` of
the innermost activation (`keepsPV_vaNoteCall`, the kit's). The only writer of `Act.va` is
`vaStartExec` (`va_start`), which `CallPlain.intr` excludes: the intrinsic arm runs
`memcpy`/`memmove`/`memset` only.

Nothing is assumed beyond `CallPlain c`; no `sorry`.
-/
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
namespace Equiv.Whole.StartLinkNoVa
open Equiv.Whole.ArgvStrEq
set_option autoImplicit false
variable [Who]

syntax "pvx_leaf" : tactic
macro_rules | `(tactic| pvx_leaf) => `(tactic| assumption)
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact keepsPV_checkEffect)

syntax "pv_ih" : tactic
macro_rules
  | `(tactic| pv_ih) => `(tactic| repeat' (first
    | pvx_leaf
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | with_reducible refine KeepsPV.map ?_
    | with_reducible refine KeepsPV.seq_right ?_ ?_
    | with_reducible refine KeepsPV.discard ?_
    | (dsimp only; done)
    | (dsimp only)
    | split
    | (refine KeepsPV.of_afProj ?_; af_fixes; done)))

omit [Who] in
theorem v_checkStoreBacks : ∀ pre : List ArgPre, KeepsPV (checkStoreBacks pre : M Unit)
  | [] => by unfold checkStoreBacks; pv_steps
  | x :: xs => by
    have ih := v_checkStoreBacks xs
    cases x <;> unfold checkStoreBacks <;> pv_ih

omit [Who] in
theorem v_raiseRefused (pend : Option String) :
    ∀ pre : List ArgPre, KeepsPV (raiseRefused pend pre : M Unit)
  | [] => by unfold raiseRefused; pv_steps
  | x :: xs => by
    have ih := v_raiseRefused pend xs
    cases x <;> unfold raiseRefused <;> pv_ih

omit [Who] in
theorem v_chargeCopies (cfg : SemCfg) (n : Nat) : KeepsPV (chargeCopies cfg n : M Unit) := by
  unfold chargeCopies; pv_steps

theorem v_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) : KeepsPV (checkR p n a acc : M _) := by
  refine KeepsPV.of_afProj ?_; unfold checkR; af_fixes
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_checkR _ _ _ _)

omit [Who] in
theorem v_poisonInits (z : Option InitPz) : KeepsPV (poisonInits z : M Unit) := by
  unfold poisonInits; pv_ih
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_poisonInits _)

omit [Who] in
theorem v_checkRead (p : PPtr) (n : Nat) : KeepsPV (checkRead p n : M _) := by
  unfold checkRead; pv_ih
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_checkRead _ _)

theorem v_copyOverlapUB (d s : PPtr) (n : Nat) : KeepsPV (copyOverlapUB d s n : M Unit) := by
  unfold copyOverlapUB; pv_ih
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_copyOverlapUB _ _ _)

theorem v_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    KeepsPV (checkInlineRanges i d s n : M Unit) := by
  unfold checkInlineRanges; pv_ih
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_checkInlineRanges _ _ _ _)

omit [Who] in
theorem v_memLen (w : Nat) (v : Val) : KeepsPV (memLen w v : M Nat) := by
  unfold memLen PVal.getDefined; pv_ih
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_memLen _ _)

omit [Who] in
theorem v_immBool (v : Val) : KeepsPV (immBool v : M Bool) := by
  unfold immBool; pv_ih
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_immBool _)

omit [Who] in
theorem v_volatileAfter (b : Bool) : KeepsPV (volatileAfter b : M Unit) := by
  unfold volatileAfter; pv_ih
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_volatileAfter _)

theorem v_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, KeepsPV (makeCopies pre xs : M (List Val))
  | [] => by unfold makeCopies; pv_steps
  | x :: xs => by
    have ih := v_makeCopies pre xs
    have hp := v_poisonInits
    cases x <;> unfold makeCopies <;> pv_ih

theorem v_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    KeepsPV (vaTailTag fn ρ tl i args : M Unit) := by
  unfold vaTailTag
  pv_steps
  all_goals first | exact keepsPV_nh (fixes_hideFrame _ _ _) | skip
  all_goals try unfold checkR
  all_goals pv_steps

omit [Who] in
theorem v_checkAtomicWrite (p : PPtr) (n : Nat) : KeepsPV (checkAtomicWrite p n : M _) := by
  unfold checkAtomicWrite checkWrite; pv_ih
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_checkAtomicWrite _ _)

-- Heartbeats: `pv_ih` walks the unfolded `volatileBulk`, a nested `if` tree on state reads
-- (`volatileReaches`, `kindExcluded?`, `unmarkedInits`) with a walk per branch; same budget as its twin `t_volatileBulk` (ArgvStrAccessFreeCall.lean:128).
set_option maxHeartbeats 2000000 in
theorem v_volatileBulk (vb : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    KeepsPV (volatileBulk vb i d s n : M Unit) := by
  unfold volatileBulk; pv_ih
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_volatileBulk _ _ _ _ _)

-- Heartbeats: three intrinsic bodies (memcpy/memmove/memset) are unfolded and walked in full;
-- same budget as its twin `t_exec` (ArgvStrAccessFreeCall.lean:134).
set_option maxHeartbeats 4000000 in
theorem v_exec (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset) (args : List Val)
    (fty : FnTy) (cfg : SemCfg) (hb : cfg.bulkLimit = none) :
    KeepsPV (Intrinsic.exec i args fty cfg : M Val) := by
  rcases hi with rfl | rfl | rfl
  all_goals
    match args with
    | [d, s, n, vol] =>
      simp only [Intrinsic.exec, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
      pv_ih
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [Intrinsic.exec]; pv_ih

theorem v_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    KeepsPV (checkAbi what as v : M ArgPre) := by
  unfold checkAbi
  pv_steps
  all_goals try unfold abiCheck
  all_goals try unfold byvalForbidden
  all_goals try unfold checkR
  all_goals try unfold checkForeign
  all_goals try unfold checkRead
  all_goals try unfold storeBackRead
  all_goals pv_steps
  all_goals try (refine KeepsPV.of_afProj (Fixes.forIn_list fun _ _ => ?_); af_fixes)

/-! ## `checkArg`, the argument passes, the callee, `beginCall` and the call arm -/

theorem v_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    KeepsPV (checkArg what as v : M ArgPre) := by
  unfold checkArg
  exact FixesFrom.bind (keepsPV_nh (fixes_checkAttrsAll _ _ _ _ _)) fun _ => v_checkAbi _ _ _

theorem v_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), ArgsPlain as →
      KeepsPV (checkCallArgs ρ ps i as : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact FixesFrom.of_fixes (Fixes.pure' _)
  | i, ⟨t, o, a⟩ :: as, h => by
    unfold checkCallArgs
    have ho : OpdPlain o := h _ List.mem_cons_self
    have ih := v_checkCallArgs ρ ps (i + 1) as fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact FixesFrom.bind (keepsPV_opdEval ρ ho) fun _ =>
      FixesFrom.bind (v_checkArg _ _ _) fun _ =>
      FixesFrom.bind ih fun _ => FixesFrom.of_fixes (Fixes.pure' _)

theorem v_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) (h : ArgsPlain as) :
    KeepsPV (evalCallArgs cfg n ρ ps i as pend : M (List Val)) := by
  unfold evalCallArgs
  exact FixesFrom.bind (v_checkCallArgs ρ ps i as h) fun pre =>
    FixesFrom.bind (v_checkStoreBacks pre) fun _ =>
    FixesFrom.bind (v_raiseRefused pend pre) fun _ =>
    FixesFrom.bind (v_chargeCopies cfg n) fun _ => v_makeCopies pre pre

omit [Who] in
theorem v_func? (m : Module) (f : FnId) : KeepsPV (m.func? f : M Func) := by
  unfold Module.func?; split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact KeepsPV.of_afProj (by af_fixes)
omit [Who] in
theorem v_decl? (m : Module) (d : DeclId) : KeepsPV (m.decl? d : M Decl) := by
  unfold Module.decl?; split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact KeepsPV.of_afProj (by af_fixes)
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_func? _ _)
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_decl? _ _)

omit [Who] in
theorem v_codeTy (m : Module) (c : Code) : KeepsPV (codeTy m c : M FnTy) := by
  unfold codeTy; pv_ih
omit [Who] in
theorem v_paramAttrs (m : Module) (c : Code) :
    KeepsPV (c.paramAttrs m : M (List ParamAttrs)) := by
  unfold Code.paramAttrs; pv_ih
omit [Who] in
theorem v_retAttrs (m : Module) (c : Code) : KeepsPV (c.retAttrs m : M ParamAttrs) := by
  unfold Code.retAttrs; pv_ih
theorem v_resolve (m : Module) (ρ : Env) (c : Call) (callee : Callee)
    (h : ∀ q, callee ≠ .indirect q) : KeepsPV (callee.resolve m ρ c : M (Code ⊕ String)) := by
  unfold Callee.resolve
  cases callee with
  | indirect q => exact absurd rfl (h q)
  | _ => simp only; pv_steps; all_goals first | exact v_codeTy _ _ | skip
         all_goals pv_steps

macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_codeTy _ _)
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_exec _ (by assumption) _ _ _ rfl)
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_checkStoreBacks _)
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_checkCallArgs _ _ _ _ (by assumption))
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_evalCallArgs _ _ _ _ _ _ _ (by assumption))
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_resolve _ _ _ _ (by assumption))
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_paramAttrs _ _)
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_retAttrs _ _)
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact keepsPV_nh (fixes_hideFrame _ _ _))
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact keepsPV_nh (fixes_callResult _ _ _ _ _))
macro_rules | `(tactic| pvx_leaf) => `(tactic| exact v_vaTailTag _ _ _ _ _)

macro_rules | `(tactic| pvx_leaf) => `(tactic| exact keepsPV_vaNoteCall _ _ _)

-- Heartbeats: `beginCall` unfolds to the intrinsic/external/defined-callee split with the argument
-- and attribute checks walked per branch; same budget as its twin `t_beginCall`
-- (ArgvStrAccessFreeCall.lean:238).
set_option maxHeartbeats 4000000 in
theorem v_beginCall (m : Module) (fn : Func) (ρ : Env) (c : Call)
    (h : CallPlain c) : KeepsPV (beginCall {} m fn ρ c : M (CallTarget ⊕ Val)) := by
  have hA := h.args
  unfold beginCall
  split
  · rename_i i hci
    have hI := h.intr i hci
    pv_ih
  · rename_i callee hni
    have hd := h.direct
    pv_ih

/-- **The call arm of `PVArms.fnStep`** under `CallPlain c`, with no other premise. -/
theorem keepsPV_fnStep_call {m : Module} {fr : FnFrame} {fn : Func}
    {b : Block} {c : Call}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) (h : CallPlain c) :
    KeepsPV (IR.fnStep (H := Mem) {} m fr : M StepRes) := by
  simp only [fnStep, Module.func?, hfn, pure_bind, Func.block?, hb, hi]
  refine FixesFrom.bind (v_beginCall m fn _ c h) fun r => ?_
  cases r with
  | inr v => exact FixesFrom.of_fixes (Fixes.pure' _)
  | inl t =>
    dsimp only
    split
    · exact FixesFrom.bind (keepsPV_nh (fixes_hideFrame _ _ _)) fun _ =>
        FixesFrom.bind (v_retAttrs _ _) fun _ => FixesFrom.of_fixes (Fixes.pure' _)
    · exact FixesFrom.bind (v_retAttrs _ _) fun _ => FixesFrom.of_fixes (Fixes.pure' _)

omit [Who] in
/-- **`keepsPV_fnStep_call` in the shape of `pv_reachLm_of`'s `hCall`** (any module, `Who.main`). -/
theorem keepsPV_fnStep_call_main : ∀ {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {c : Call},
    m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b →
    b.insts[fr.pc]? = some (.call c) → CallPlain c →
    (letI : Who := Who.main; KeepsPV (IR.fnStep (H := Mem) {} m fr : M StepRes)) :=
  fun hfn hb hi h => @keepsPV_fnStep_call Who.main _ _ _ _ _ hfn hb hi h

end Equiv.Whole.StartLinkNoVa
