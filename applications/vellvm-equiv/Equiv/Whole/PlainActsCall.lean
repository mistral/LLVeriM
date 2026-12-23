import Equiv.Whole.PlainActsInst
import Equiv.Whole.PlainActsTerm
import Equiv.Whole.ArgvStrAccessFreeCall
import Equiv.Ops.PlainActsF4Leaves

/-!
# `PlainActs`: the call arm

The `KeepsPF` twin of `ArgvStrAccessFreeCall.keepsFree_fnStep_call`: at a `call` with `CallPlain c`
(`callFacts_of_corrP`), `fnStep` keeps `PF`. The pieces are `ArgvStrAccessFreeCall`'s `t_*` lemmas
redone over `KeepsPF` (`p_*`, with the `pf_ih`/`pfx_leaf` twins of `kf_ih`/`kfx_leaf`): each is
`checkEffect` (a no-op on the fast path, `keepsPF_checkEffect`) and `Fixes afProj` steps.

The one writer of the activations `beginCall` reaches is `vaNoteCall` (it notes a variadic call on
the innermost activation): `keepsPF_vaNoteCall` (`PlainActsF4Leaves`).

**`keepsPF_fnStep`**, the field `PFArms.fnStep` at an F6 module in `CorrP`, cases `fnStep` on the
frame's function, block and instruction (as `ArgvStrAccessFreeAsm.freeFnStep_of_ctxI`): the call
arm here, `keepsPF_fnStep_alloca`, `keepsPF_fnStep_inst` and `keepsPF_fnStep_term_corrP`.
Nothing is assumed beyond `InF6 p` and `CorrP p m`.
-/
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
namespace Equiv.Whole.PlainActs
open Equiv.Ops (KeepsPF PF afProj keepsPF_nh keepsPF_checkEffect)
open Equiv.Whole.ArgvStrEq
variable [Who]

syntax "pfx_leaf" : tactic
macro_rules | `(tactic| pfx_leaf) => `(tactic| assumption)
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact keepsPF_checkEffect)

syntax "pf_ih" : tactic
macro_rules
  | `(tactic| pf_ih) => `(tactic| repeat' (first
    | pfx_leaf
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | with_reducible refine Equiv.Ops.KeepsPF.map ?_
    | with_reducible refine Equiv.Ops.KeepsPF.seq_right ?_ ?_
    | with_reducible refine Equiv.Ops.KeepsPF.discard ?_
    | (dsimp only; done)
    | (dsimp only)
    | split
    | (refine Equiv.Ops.KeepsPF.of_afProj ?_; af_fixes; done)))

theorem p_checkStoreBacks : ∀ pre : List ArgPre, KeepsPF (checkStoreBacks pre : M Unit)
  | [] => by unfold checkStoreBacks; pf_steps
  | x :: xs => by
    have ih := p_checkStoreBacks xs
    cases x <;> unfold checkStoreBacks <;> pf_ih

theorem p_raiseRefused (pend : Option String) :
    ∀ pre : List ArgPre, KeepsPF (raiseRefused pend pre : M Unit)
  | [] => by unfold raiseRefused; pf_steps
  | x :: xs => by
    have ih := p_raiseRefused pend xs
    cases x <;> unfold raiseRefused <;> pf_ih

theorem p_chargeCopies (cfg : SemCfg) (n : Nat) : KeepsPF (chargeCopies cfg n : M Unit) := by
  unfold chargeCopies; pf_steps

theorem p_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) : KeepsPF (checkR p n a acc : M _) := by
  refine Equiv.Ops.KeepsPF.of_afProj ?_; unfold checkR; af_fixes
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_checkR _ _ _ _)

theorem p_poisonInits (z : Option InitPz) : KeepsPF (poisonInits z : M Unit) := by
  unfold poisonInits; pf_ih
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_poisonInits _)

theorem p_checkRead (p : PPtr) (n : Nat) : KeepsPF (checkRead p n : M _) := by
  unfold checkRead; pf_ih
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_checkRead _ _)

theorem p_copyOverlapUB (d s : PPtr) (n : Nat) : KeepsPF (copyOverlapUB d s n : M Unit) := by
  unfold copyOverlapUB; pf_ih
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_copyOverlapUB _ _ _)

theorem p_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    KeepsPF (checkInlineRanges i d s n : M Unit) := by
  unfold checkInlineRanges; pf_ih
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_checkInlineRanges _ _ _ _)

theorem p_memLen (w : Nat) (v : Val) : KeepsPF (memLen w v : M Nat) := by
  unfold memLen PVal.getDefined; pf_ih
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_memLen _ _)

theorem p_immBool (v : Val) : KeepsPF (immBool v : M Bool) := by
  unfold immBool; pf_ih
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_immBool _)

theorem p_volatileAfter (b : Bool) : KeepsPF (volatileAfter b : M Unit) := by
  unfold volatileAfter; pf_ih
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_volatileAfter _)

theorem p_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, KeepsPF (makeCopies pre xs : M (List Val))
  | [] => by unfold makeCopies; pf_steps
  | x :: xs => by
    have ih := p_makeCopies pre xs
    have hp := p_poisonInits
    cases x <;> unfold makeCopies <;> pf_ih

theorem p_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    KeepsPF (vaTailTag fn ρ tl i args : M Unit) := by
  unfold vaTailTag
  pf_steps
  all_goals first | exact keepsPF_nh (fixes_hideFrame _ _ _) | skip
  all_goals try unfold checkR
  all_goals pf_steps

theorem p_checkAtomicWrite (p : PPtr) (n : Nat) : KeepsPF (checkAtomicWrite p n : M _) := by
  unfold checkAtomicWrite checkWrite; pf_ih
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_checkAtomicWrite _ _)

-- Heartbeats: `pf_ih` walks the unfolded `volatileBulk`, a nested `if` tree on state reads
-- (`volatileReaches`, `kindExcluded?`, `unmarkedInits`) with a walk per branch; same budget as its twin `t_volatileBulk` (ArgvStrAccessFreeCall.lean:128).
set_option maxHeartbeats 2000000 in
theorem p_volatileBulk (vb : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    KeepsPF (volatileBulk vb i d s n : M Unit) := by
  unfold volatileBulk; pf_ih
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_volatileBulk _ _ _ _ _)

-- Heartbeats: three intrinsic bodies (memcpy/memmove/memset) are unfolded and walked in full;
-- same budget as its twin `t_exec` (ArgvStrAccessFreeCall.lean:134).
set_option maxHeartbeats 4000000 in
theorem p_exec (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset) (args : List Val)
    (fty : FnTy) (cfg : SemCfg) (hb : cfg.bulkLimit = none) :
    KeepsPF (Intrinsic.exec i args fty cfg : M Val) := by
  rcases hi with rfl | rfl | rfl
  all_goals
    match args with
    | [d, s, n, vol] =>
      simp only [Intrinsic.exec, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
      pf_ih
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [Intrinsic.exec]; pf_ih

theorem p_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    KeepsPF (checkAbi what as v : M ArgPre) := by
  unfold checkAbi
  pf_steps
  all_goals try unfold abiCheck
  all_goals try unfold byvalForbidden
  all_goals try unfold checkR
  all_goals try unfold checkForeign
  all_goals try unfold checkRead
  all_goals try unfold storeBackRead
  all_goals pf_steps
  all_goals try (refine Equiv.Ops.KeepsPF.of_afProj (Fixes.forIn_list fun _ _ => ?_); af_fixes)

/-! ## `checkArg`, the argument passes, the callee, `beginCall` and the call arm -/

theorem p_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    KeepsPF (checkArg what as v : M ArgPre) := by
  unfold checkArg
  exact FixesFrom.bind (keepsPF_nh (fixes_checkAttrsAll _ _ _ _ _)) fun _ => p_checkAbi _ _ _

theorem p_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), ArgsPlain as →
      KeepsPF (checkCallArgs ρ ps i as : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact FixesFrom.of_fixes (Fixes.pure' _)
  | i, ⟨t, o, a⟩ :: as, h => by
    unfold checkCallArgs
    have ho : OpdPlain o := h _ List.mem_cons_self
    have ih := p_checkCallArgs ρ ps (i + 1) as fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact FixesFrom.bind (keepsPF_opdEval ρ ho) fun _ =>
      FixesFrom.bind (p_checkArg _ _ _) fun _ =>
      FixesFrom.bind ih fun _ => FixesFrom.of_fixes (Fixes.pure' _)

theorem p_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) (h : ArgsPlain as) :
    KeepsPF (evalCallArgs cfg n ρ ps i as pend : M (List Val)) := by
  unfold evalCallArgs
  exact FixesFrom.bind (p_checkCallArgs ρ ps i as h) fun pre =>
    FixesFrom.bind (p_checkStoreBacks pre) fun _ =>
    FixesFrom.bind (p_raiseRefused pend pre) fun _ =>
    FixesFrom.bind (p_chargeCopies cfg n) fun _ => p_makeCopies pre pre

omit [Who] in
theorem p_func? (m : Module) (f : FnId) : KeepsPF (m.func? f : M Func) := by
  unfold Module.func?; split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact Equiv.Ops.KeepsPF.of_afProj (by af_fixes)
omit [Who] in
theorem p_decl? (m : Module) (d : DeclId) : KeepsPF (m.decl? d : M Decl) := by
  unfold Module.decl?; split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact Equiv.Ops.KeepsPF.of_afProj (by af_fixes)
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_func? _ _)
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_decl? _ _)

theorem p_codeTy (m : Module) (c : Code) : KeepsPF (codeTy m c : M FnTy) := by
  unfold codeTy; pf_ih
theorem p_paramAttrs (m : Module) (c : Code) :
    KeepsPF (c.paramAttrs m : M (List ParamAttrs)) := by
  unfold Code.paramAttrs; pf_ih
theorem p_retAttrs (m : Module) (c : Code) : KeepsPF (c.retAttrs m : M ParamAttrs) := by
  unfold Code.retAttrs; pf_ih
theorem p_resolve (m : Module) (ρ : Env) (c : Call) (callee : Callee)
    (h : ∀ q, callee ≠ .indirect q) : KeepsPF (callee.resolve m ρ c : M (Code ⊕ String)) := by
  unfold Callee.resolve
  cases callee with
  | indirect q => exact absurd rfl (h q)
  | _ => simp only; pf_steps; all_goals first | exact p_codeTy _ _ | skip
         all_goals pf_steps

macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_codeTy _ _)
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_exec _ (by assumption) _ _ _ rfl)
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_checkStoreBacks _)
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_checkCallArgs _ _ _ _ (by assumption))
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_evalCallArgs _ _ _ _ _ _ _ (by assumption))
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_resolve _ _ _ _ (by assumption))
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_paramAttrs _ _)
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_retAttrs _ _)
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact keepsPF_nh (fixes_hideFrame _ _ _))
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact keepsPF_nh (fixes_callResult _ _ _ _ _))
macro_rules | `(tactic| pfx_leaf) => `(tactic| exact p_vaTailTag _ _ _ _ _)

macro_rules | `(tactic| pfx_leaf) => `(tactic| exact Equiv.Ops.keepsPF_vaNoteCall _ _ _)

-- Heartbeats: `beginCall` unfolds to the intrinsic/external/defined-callee split with the argument
-- and attribute checks walked per branch; same budget as its twin `t_beginCall`
-- (ArgvStrAccessFreeCall.lean:238).
set_option maxHeartbeats 4000000 in
theorem p_beginCall (m : Module) (fn : Func) (ρ : Env) (c : Call)
    (h : CallPlain c) : KeepsPF (beginCall {} m fn ρ c : M (CallTarget ⊕ Val)) := by
  have hA := h.args
  unfold beginCall
  split
  · rename_i i hci
    have hI := h.intr i hci
    pf_ih
  · rename_i callee hni
    have hd := h.direct
    pf_ih

/-- **The call arm of `PFArms.fnStep`** under `CallPlain c`, with no other premise. -/
theorem keepsPF_fnStep_call {m : Module} {fr : FnFrame} {fn : Func}
    {b : Block} {c : Call}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) (h : CallPlain c) :
    KeepsPF (IR.fnStep (H := Mem) {} m fr : M StepRes) := by
  simp only [fnStep, Module.func?, hfn, pure_bind, Func.block?, hb, hi]
  refine FixesFrom.bind (p_beginCall m fn _ c h) fun r => ?_
  cases r with
  | inr v => exact FixesFrom.of_fixes (Fixes.pure' _)
  | inl t =>
    dsimp only
    split
    · exact FixesFrom.bind (keepsPF_nh (fixes_hideFrame _ _ _)) fun _ =>
        FixesFrom.bind (p_retAttrs _ _) fun _ => FixesFrom.of_fixes (Fixes.pure' _)
    · exact FixesFrom.bind (p_retAttrs _ _) fun _ => FixesFrom.of_fixes (Fixes.pure' _)

omit [Who] in
/-- **The call arm of `PFArms.fnStep`** at an F6 module in `CorrP`. -/
theorem keepsPF_fnStep_call_corrP {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m) {fr : FnFrame} {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    {c : Call} (hi : b.insts[fr.pc]? = some (.call c)) :
    (letI : Who := Who.main; KeepsPF (IR.fnStep (H := Mem) {} m fr : M StepRes)) :=
  letI : Who := Who.main
  keepsPF_fnStep_call hfn hb hi (Equiv.Whole.ArgvStrEq.callFacts_of_corrP hp hc hfn hb hi).1

omit [Who] in
/-- A missing function or block: `fnStep` throws before touching the state. -/
private theorem pf_throw_bind {β : Type} (e : Outcome) (g : β → M StepRes) :
    (letI : Who := Who.main; KeepsPF ((throwThe Outcome e : M β) >>= g)) := by
  letI : Who := Who.main
  have h : ((throwThe Outcome e : M β) >>= g) = (throwThe Outcome e : M StepRes) := rfl
  rw [h]
  exact FixesFrom.of_fixes (Fixes.throwThe' _)

omit [Who] in
/-- **`PFArms.fnStep` at an F6 module in `CorrP`.** -/
theorem keepsPF_fnStep {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (fr : FnFrame) :
    (letI : Who := Who.main; KeepsPF (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  cases hfn : m.funcs[fr.fn]? with
  | none =>
    unfold fnStep Module.func?
    rw [hfn]
    exact pf_throw_bind _ _
  | some fn =>
    cases hb : fn.blocks[fr.blk]? with
    | none =>
      unfold fnStep Module.func?
      rw [hfn]
      simp only [pure_bind, Func.block?, hb]
      exact pf_throw_bind _ _
    | some b =>
      cases hi : b.insts[fr.pc]? with
      | none => exact keepsPF_fnStep_term_corrP hc hfn hb hi
      | some i =>
        by_cases hcall : ∃ c, i = .call c
        · obtain ⟨c, rfl⟩ := hcall
          exact keepsPF_fnStep_call_corrP hp hc hfn hb hi
        · by_cases hal : ∃ t cw count al sd, i = .alloca t cw count al sd
          · obtain ⟨t, cw, count, al, sd, rfl⟩ := hal
            exact keepsPF_fnStep_alloca hc hfn hb hi
          · exact keepsPF_fnStep_inst hp hc hfn hb hi (fun c h => hcall ⟨c, h⟩)
              (fun t cw count al sd h => hal ⟨t, cw, count, al, sd, h⟩)

end Equiv.Whole.PlainActs
