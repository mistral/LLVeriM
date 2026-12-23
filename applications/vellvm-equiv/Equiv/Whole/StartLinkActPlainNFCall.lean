import Equiv.Whole.StartLinkActPlainNFKit
import Equiv.Whole.ArgvStrAccessFreeCall

/-!
# `StartActPlain_stmt`'s depth half: the call arm

The `KeepsPNF` twin of `PlainActs.keepsPF_fnStep_call` (`PlainActsCall`): at a `call` with
`CallPlain c`, `fnStep` keeps `PF` and the activations' `nofree` flags (`PNF v`, at any `v`). The
pieces are `PlainActsCall`'s `p_*` lemmas redone over `KeepsPNF v` (`n_*`, with the
`nf_ih`/`nfx_leaf` twins of `pf_ih`/`pfx_leaf`), as `StartLinkNoVaCall` did over `KeepsPV`: each is
`checkEffect` (a no-op under `PF`, `keepsPNF_checkEffect`) and `Fixes afProj` steps, which keep the
activations, so `PF` and `NF` (`KeepsPNF.of_afProj`).

The one writer of the activations `beginCall` reaches is `vaNoteCall`, which writes only `vaCall` of
the innermost activation (`keepsPNF_vaNoteCall`, the kit's). The call arm returns `.inl _` or
`.inr (.inr _)`, never a return (`.inr (.inl _)`), so the flags it must keep are unchanged
(`NFStep`).

Nothing is assumed beyond `CallPlain c`; no `sorry`.
-/
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
namespace Equiv.Whole.StartLinkActPlainNF
open Equiv.Ops
open Equiv.Whole.ArgvStrEq
set_option autoImplicit false

section
variable [Who] {nfv : List Bool}

theorem n_opdEval (ρ : Env) {a : Opd} (h : OpdPlain a) : KeepsPNF nfv (a.eval ρ : M Val) :=
  FixesFrom.of_fixes (fixes_of_memFree (MemFree.opdEval ρ h))

syntax "nfx_leaf" : tactic
macro_rules | `(tactic| nfx_leaf) => `(tactic| assumption)
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact keepsPNF_checkEffect)

syntax "nf_ih" : tactic
macro_rules
  | `(tactic| nf_ih) => `(tactic| repeat' (first
    | nfx_leaf
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | with_reducible refine KeepsPNF.map ?_
    | with_reducible refine KeepsPNF.seq_right ?_ ?_
    | with_reducible refine KeepsPNF.discard ?_
    | (dsimp only; done)
    | (dsimp only)
    | split
    | (refine KeepsPNF.of_afProj ?_; af_fixes; done)))

omit [Who] in
theorem n_checkStoreBacks : ∀ pre : List ArgPre, KeepsPNF nfv (checkStoreBacks pre : M Unit)
  | [] => by unfold checkStoreBacks; pnf_steps
  | x :: xs => by
    have ih := n_checkStoreBacks xs
    cases x <;> unfold checkStoreBacks <;> nf_ih

omit [Who] in
theorem n_raiseRefused (pend : Option String) :
    ∀ pre : List ArgPre, KeepsPNF nfv (raiseRefused pend pre : M Unit)
  | [] => by unfold raiseRefused; pnf_steps
  | x :: xs => by
    have ih := n_raiseRefused pend xs
    cases x <;> unfold raiseRefused <;> nf_ih

omit [Who] in
theorem n_chargeCopies (cfg : SemCfg) (n : Nat) : KeepsPNF nfv (chargeCopies cfg n : M Unit) := by
  unfold chargeCopies; pnf_steps

theorem n_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) : KeepsPNF nfv (checkR p n a acc : M _) := by
  refine KeepsPNF.of_afProj ?_; unfold checkR; af_fixes
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_checkR _ _ _ _)

omit [Who] in
theorem n_poisonInits (z : Option InitPz) : KeepsPNF nfv (poisonInits z : M Unit) := by
  unfold poisonInits; nf_ih
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_poisonInits _)

omit [Who] in
theorem n_checkRead (p : PPtr) (n : Nat) : KeepsPNF nfv (checkRead p n : M _) := by
  unfold checkRead; nf_ih
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_checkRead _ _)

theorem n_copyOverlapUB (d s : PPtr) (n : Nat) : KeepsPNF nfv (copyOverlapUB d s n : M Unit) := by
  unfold copyOverlapUB; nf_ih
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_copyOverlapUB _ _ _)

theorem n_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    KeepsPNF nfv (checkInlineRanges i d s n : M Unit) := by
  unfold checkInlineRanges; nf_ih
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_checkInlineRanges _ _ _ _)

omit [Who] in
theorem n_memLen (w : Nat) (v : Val) : KeepsPNF nfv (memLen w v : M Nat) := by
  unfold memLen PVal.getDefined; nf_ih
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_memLen _ _)

omit [Who] in
theorem n_immBool (v : Val) : KeepsPNF nfv (immBool v : M Bool) := by
  unfold immBool; nf_ih
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_immBool _)

omit [Who] in
theorem n_volatileAfter (b : Bool) : KeepsPNF nfv (volatileAfter b : M Unit) := by
  unfold volatileAfter; nf_ih
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_volatileAfter _)

theorem n_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, KeepsPNF nfv (makeCopies pre xs : M (List Val))
  | [] => by unfold makeCopies; pnf_steps
  | x :: xs => by
    have ih := n_makeCopies pre xs
    have hp : ∀ z, KeepsPNF nfv (poisonInits z : M Unit) := fun z => n_poisonInits z
    cases x <;> unfold makeCopies <;> nf_ih

theorem n_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    KeepsPNF nfv (vaTailTag fn ρ tl i args : M Unit) := by
  unfold vaTailTag
  pnf_steps
  all_goals first | exact keepsPNF_nh (fixes_hideFrame _ _ _) | skip
  all_goals try unfold checkR
  all_goals pnf_steps

omit [Who] in
theorem n_checkAtomicWrite (p : PPtr) (n : Nat) : KeepsPNF nfv (checkAtomicWrite p n : M _) := by
  unfold checkAtomicWrite checkWrite; nf_ih
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_checkAtomicWrite _ _)

-- Heartbeats: `nf_ih` walks the unfolded `volatileBulk`, a nested `if` tree on state reads
-- (`volatileReaches`, `kindExcluded?`, `unmarkedInits`) with a walk per branch; same budget as its twin `t_volatileBulk` (ArgvStrAccessFreeCall.lean:128).
set_option maxHeartbeats 2000000 in
theorem n_volatileBulk (vb : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    KeepsPNF nfv (volatileBulk vb i d s n : M Unit) := by
  unfold volatileBulk; nf_ih
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_volatileBulk _ _ _ _ _)

-- Heartbeats: three intrinsic bodies (memcpy/memmove/memset) are unfolded and walked in full;
-- same budget as its twin `t_exec` (ArgvStrAccessFreeCall.lean:134).
set_option maxHeartbeats 4000000 in
theorem n_exec (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset) (args : List Val)
    (fty : FnTy) (cfg : SemCfg) (hb : cfg.bulkLimit = none) :
    KeepsPNF nfv (Intrinsic.exec i args fty cfg : M Val) := by
  rcases hi with rfl | rfl | rfl
  all_goals
    match args with
    | [d, s, n, vol] =>
      simp only [Intrinsic.exec, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
      nf_ih
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [Intrinsic.exec]; nf_ih

theorem n_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    KeepsPNF nfv (checkAbi what as v : M ArgPre) := by
  unfold checkAbi
  pnf_steps
  all_goals try unfold abiCheck
  all_goals try unfold byvalForbidden
  all_goals try unfold checkR
  all_goals try unfold checkForeign
  all_goals try unfold checkRead
  all_goals try unfold storeBackRead
  all_goals pnf_steps
  all_goals try (refine KeepsPNF.of_afProj (Fixes.forIn_list fun _ _ => ?_); af_fixes)

/-! ## `checkArg`, the argument passes, the callee, `beginCall` and the call arm -/

theorem n_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    KeepsPNF nfv (checkArg what as v : M ArgPre) := by
  unfold checkArg
  exact FixesFrom.bind (keepsPNF_nh (fixes_checkAttrsAll _ _ _ _ _)) fun _ => n_checkAbi _ _ _

theorem n_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), ArgsPlain as →
      KeepsPNF nfv (checkCallArgs ρ ps i as : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact FixesFrom.of_fixes (Fixes.pure' _)
  | i, ⟨t, o, a⟩ :: as, h => by
    unfold checkCallArgs
    have ho : OpdPlain o := h _ List.mem_cons_self
    have ih := n_checkCallArgs ρ ps (i + 1) as fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact FixesFrom.bind (n_opdEval ρ ho) fun _ =>
      FixesFrom.bind (n_checkArg _ _ _) fun _ =>
      FixesFrom.bind ih fun _ => FixesFrom.of_fixes (Fixes.pure' _)

theorem n_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) (h : ArgsPlain as) :
    KeepsPNF nfv (evalCallArgs cfg n ρ ps i as pend : M (List Val)) := by
  unfold evalCallArgs
  exact FixesFrom.bind (n_checkCallArgs ρ ps i as h) fun pre =>
    FixesFrom.bind (n_checkStoreBacks pre) fun _ =>
    FixesFrom.bind (n_raiseRefused pend pre) fun _ =>
    FixesFrom.bind (n_chargeCopies cfg n) fun _ => n_makeCopies pre pre

omit [Who] in
theorem n_func? (m : Module) (f : FnId) : KeepsPNF nfv (m.func? f : M Func) := by
  unfold Module.func?; split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact KeepsPNF.of_afProj (by af_fixes)
omit [Who] in
theorem n_decl? (m : Module) (d : DeclId) : KeepsPNF nfv (m.decl? d : M Decl) := by
  unfold Module.decl?; split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact KeepsPNF.of_afProj (by af_fixes)
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_func? _ _)
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_decl? _ _)

omit [Who] in
theorem n_codeTy (m : Module) (c : Code) : KeepsPNF nfv (codeTy m c : M FnTy) := by
  unfold codeTy; nf_ih
omit [Who] in
theorem n_paramAttrs (m : Module) (c : Code) :
    KeepsPNF nfv (c.paramAttrs m : M (List ParamAttrs)) := by
  unfold Code.paramAttrs; nf_ih
omit [Who] in
theorem n_retAttrs (m : Module) (c : Code) : KeepsPNF nfv (c.retAttrs m : M ParamAttrs) := by
  unfold Code.retAttrs; nf_ih
theorem n_resolve (m : Module) (ρ : Env) (c : Call) (callee : Callee)
    (h : ∀ q, callee ≠ .indirect q) : KeepsPNF nfv (callee.resolve m ρ c : M (Code ⊕ String)) := by
  unfold Callee.resolve
  cases callee with
  | indirect q => exact absurd rfl (h q)
  | _ => simp only; pnf_steps; all_goals first | exact n_codeTy _ _ | skip
         all_goals pnf_steps

macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_codeTy _ _)
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_exec _ (by assumption) _ _ _ rfl)
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_checkStoreBacks _)
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_checkCallArgs _ _ _ _ (by assumption))
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_evalCallArgs _ _ _ _ _ _ _ (by assumption))
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_resolve _ _ _ _ (by assumption))
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_paramAttrs _ _)
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_retAttrs _ _)
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact keepsPNF_nh (fixes_hideFrame _ _ _))
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact keepsPNF_nh (fixes_callResult _ _ _ _ _))
macro_rules | `(tactic| nfx_leaf) => `(tactic| exact n_vaTailTag _ _ _ _ _)

macro_rules | `(tactic| nfx_leaf) => `(tactic| exact keepsPNF_vaNoteCall _ _ _)

-- Heartbeats: `beginCall` unfolds to the intrinsic/external/defined-callee split with the argument
-- and attribute checks walked per branch; same budget as its twin `t_beginCall`
-- (ArgvStrAccessFreeCall.lean:238).
set_option maxHeartbeats 4000000 in
theorem n_beginCall (m : Module) (fn : Func) (ρ : Env) (c : Call)
    (h : CallPlain c) : KeepsPNF nfv (beginCall {} m fn ρ c : M (CallTarget ⊕ Val)) := by
  have hA := h.args
  unfold beginCall
  split
  · rename_i i hci
    have hI := h.intr i hci
    nf_ih
  · rename_i callee hni
    have hd := h.direct
    nf_ih

/-- The call arm under any `[Who]` (`keepsPNF_fnStep_call` instantiates it at `Who.main`). -/
theorem n_fnStep_call {m : Module} {fr : FnFrame} {fn : Func}
    {b : Block} {c : Call}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) (h : CallPlain c) :
    KeepsPNF nfv (IR.fnStep (H := Mem) {} m fr : M StepRes) := by
  simp only [fnStep, Module.func?, hfn, pure_bind, Func.block?, hb, hi]
  refine FixesFrom.bind (n_beginCall m fn _ c h) fun r => ?_
  cases r with
  | inr _ => exact FixesFrom.of_fixes (Fixes.pure' _)
  | inl t =>
    dsimp only
    split
    · exact FixesFrom.bind (keepsPNF_nh (fixes_hideFrame _ _ _)) fun _ =>
        FixesFrom.bind (n_retAttrs _ _) fun _ => FixesFrom.of_fixes (Fixes.pure' _)
    · exact FixesFrom.bind (n_retAttrs _ _) fun _ => FixesFrom.of_fixes (Fixes.pure' _)

end

/-- **The call arm of `nf_fnStep_lm`** under `CallPlain c`, with no other premise: `fnStep` at a
plain call keeps `PF` and the activations' `nofree` flags at any `v`. -/
theorem keepsPNF_fnStep_call {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {c : Call}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) (h : CallPlain c) (v : List Bool) :
    (letI : Who := Who.main; KeepsPNF v (IR.fnStep (H := Mem) {} m fr : M StepRes)) :=
  @n_fnStep_call Who.main v m fr fn b c hfn hb hi h

end Equiv.Whole.StartLinkActPlainNF
