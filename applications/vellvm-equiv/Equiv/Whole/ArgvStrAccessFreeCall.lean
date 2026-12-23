import Equiv.Whole.ArgvStrAccessFreeEnter
import Equiv.Whole.ArgvStrAccessFreeOpd
import Equiv.Whole.ArgvStrAccessFreeLeave
import Equiv.Whole.ArgvStrBundles
import Equiv.Whole.CallStepF6
import Equiv.Whole.InF5Facts
import Equiv.Sim.CallF3

/-!
# `FreeArms.fnStep`'s call arm (`freeFnStep_call`)

At a `call` of an F6 module (`hi : b.insts[fr.pc]?
= some (.call c)`), `fnStep` keeps the fast path (`KeepsFree`) and returns a `StepResOk` result: a
continuing function frame (an intrinsic's value) or a call target with no site attributes and its
caller suspended at `k = .inst`.

* **The kit**: `KeepsFree` of every piece `beginCall` runs:
  `checkArg` (`checkAttrsAll`, then `checkAbi`), `checkCallArgs` (each argument's operand is plain,
  `ArgsPlain`), `checkStoreBacks`, `raiseRefused`, `chargeCopies`, `makeCopies`, so
  `evalCallArgs`; `Callee.resolve` at a direct callee, `codeTy`, `Code.paramAttrs`/`retAttrs`;
  `vaTailTag`, `hideFrame` and `Intrinsic.exec` at memcpy/memmove/memset (`bulkLimit = none`, which
  `{}` has); `callResult`; `vaNoteCall` (`ArgvStrAccessFreeLeave`). A walk tactic (`kf_ih`) goes
  through the binds and splits, and a leaf tactic (`kfx_leaf`) takes these lemmas.
* **`CallPlain c`**: plain arguments, a direct callee (no `.indirect`), and a memory intrinsic if
  any. `t_beginCall` needs it, and `keepsFree_fnStep_call` too. `rets_beginCall` (`SiteOf`: a call
  target carries `c.attrs`) needs `DeclsBuiltin m`: `beginCall` sets the target's site to
  `Code.siteAttrs m c.attrs c.retAttrs`, which adds a `siteRet` at a `noalias` call of a declaration
  the environment runs (`Decl.isEnvFrame`), and a built-in declaration is not one
  (`siteAttrs_of_builtin`). `rets_fnStep_call` needs `DeclsBuiltin m` and `c.attrs = {}`.
* **From `CorrP` + `InF6`** (`callFacts_of_corrP`; `DeclsBuiltin m` by `declsBuiltin_of_corr5`):
  `InstRel.call`'s `CallRel` gives `ArgsRel`
  (operands `OpdRel`, so plain), `CalleeRel` (defined, external or `memIntr?`, so not indirect and
  a memory intrinsic), and `FnAttrRel` of the call's function annotations; `InF6`'s
  `callOkD5_of_inF6` makes those annotations tail markers only, so `c.attrs = {}`
  (`FnAttrRel.nil_call_eq`, the route of `CallLibF6`).

Rule 6 is in `ArgvStrAccessFreeCallExamples`.
-/
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
namespace Equiv.Whole.ArgvStrEq
open Equiv.Ops
variable [Who]

syntax "kfx_leaf" : tactic
macro_rules | `(tactic| kfx_leaf) => `(tactic| assumption)
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact keepsFree_checkEffect)

syntax "kf_ih" : tactic
macro_rules
  | `(tactic| kf_ih) => `(tactic| repeat' (first
    | kfx_leaf
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | with_reducible refine KeepsFree.map ?_
    | with_reducible refine KeepsFree.seq_right ?_ ?_
    | with_reducible refine KeepsFree.discard ?_
    | (dsimp only; done)
    | (dsimp only)
    | split
    | (refine KeepsFree.of_afProj ?_; af_fixes; done)))

theorem t_checkStoreBacks : ∀ pre : List ArgPre, KeepsFree (checkStoreBacks pre : M Unit)
  | [] => by unfold checkStoreBacks; kf_steps
  | x :: xs => by
    have ih := t_checkStoreBacks xs
    cases x <;> unfold checkStoreBacks <;> kf_ih

theorem t_raiseRefused (pend : Option String) : ∀ pre : List ArgPre, KeepsFree (raiseRefused pend pre : M Unit)
  | [] => by unfold raiseRefused; kf_steps
  | x :: xs => by
    have ih := t_raiseRefused pend xs
    cases x <;> unfold raiseRefused <;> kf_ih

theorem t_chargeCopies (cfg : SemCfg) (n : Nat) : KeepsFree (chargeCopies cfg n : M Unit) := by
  unfold chargeCopies; kf_steps

theorem t_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) : KeepsFree (checkR p n a acc : M _) := by
  refine KeepsFree.of_afProj ?_; unfold checkR; af_fixes
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_checkR _ _ _ _)

theorem t_poisonInits (z : Option InitPz) : KeepsFree (poisonInits z : M Unit) := by
  unfold poisonInits; kf_ih
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_poisonInits _)

theorem t_checkRead (p : PPtr) (n : Nat) : KeepsFree (checkRead p n : M _) := by
  unfold checkRead; kf_ih
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_checkRead _ _)

theorem t_copyOverlapUB (d s : PPtr) (n : Nat) : KeepsFree (copyOverlapUB d s n : M Unit) := by
  unfold copyOverlapUB; kf_ih
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_copyOverlapUB _ _ _)

theorem t_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    KeepsFree (checkInlineRanges i d s n : M Unit) := by
  unfold checkInlineRanges; kf_ih
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_checkInlineRanges _ _ _ _)

theorem t_memLen (w : Nat) (v : Val) : KeepsFree (memLen w v : M Nat) := by
  unfold memLen PVal.getDefined; kf_ih
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_memLen _ _)

theorem t_immBool (v : Val) : KeepsFree (immBool v : M Bool) := by
  unfold immBool; kf_ih
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_immBool _)

theorem t_volatileAfter (b : Bool) : KeepsFree (volatileAfter b : M Unit) := by
  unfold volatileAfter; kf_ih
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_volatileAfter _)

theorem t_makeCopies (pre : List ArgPre) : ∀ xs : List ArgPre, KeepsFree (makeCopies pre xs : M (List Val))
  | [] => by unfold makeCopies; kf_steps
  | x :: xs => by
    have ih := t_makeCopies pre xs
    have hp := t_poisonInits
    cases x <;> unfold makeCopies <;> kf_ih

theorem t_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    KeepsFree (vaTailTag fn ρ tl i args : M Unit) := by
  unfold vaTailTag
  kf_steps
  all_goals first | exact keepsFree_nh (fixes_hideFrame _ _ _) | skip
  all_goals try unfold checkR
  all_goals kf_steps

theorem t_checkAtomicWrite (p : PPtr) (n : Nat) : KeepsFree (checkAtomicWrite p n : M _) := by
  unfold checkAtomicWrite checkWrite; kf_ih
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_checkAtomicWrite _ _)

set_option maxHeartbeats 2000000 in
theorem t_volatileBulk (vb : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    KeepsFree (volatileBulk vb i d s n : M Unit) := by
  unfold volatileBulk; kf_ih
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_volatileBulk _ _ _ _ _)

set_option maxHeartbeats 4000000 in
theorem t_exec (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove ∨ i = .memset) (args : List Val)
    (fty : FnTy) (cfg : SemCfg) (hb : cfg.bulkLimit = none) :
    KeepsFree (Intrinsic.exec i args fty cfg : M Val) := by
  rcases hi with rfl | rfl | rfl
  all_goals
    match args with
    | [d, s, n, vol] =>
      simp only [Intrinsic.exec, hb, Option.any_none, Bool.false_eq_true, ↓reduceIte]
      kf_ih
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [Intrinsic.exec]; kf_ih

theorem t_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    KeepsFree (checkAbi what as v : M ArgPre) := by
  unfold checkAbi
  kf_steps
  all_goals try unfold abiCheck
  all_goals try unfold byvalForbidden
  all_goals try unfold checkR
  all_goals try unfold checkForeign
  all_goals try unfold checkRead
  all_goals try unfold storeBackRead
  all_goals kf_steps
  all_goals try (refine KeepsFree.of_afProj (Fixes.forIn_list fun _ _ => ?_); af_fixes)


/-! ## `checkArg`, the argument passes, the callee, `beginCall` and the call arm -/

theorem t_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    KeepsFree (checkArg what as v : M ArgPre) := by
  unfold checkArg
  exact FixesFrom.bind (keepsFree_nh (fixes_checkAttrsAll _ _ _ _ _)) fun _ => t_checkAbi _ _ _

def ArgsPlain (as : List Arg) : Prop := ∀ a ∈ as, OpdPlain a.val

theorem t_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), ArgsPlain as → KeepsFree (checkCallArgs ρ ps i as : M (List ArgPre))
  | _, [], _ => by unfold checkCallArgs; exact FixesFrom.of_fixes (Fixes.pure' _)
  | i, ⟨t, o, a⟩ :: as, h => by
    unfold checkCallArgs
    have ho : OpdPlain o := h _ List.mem_cons_self
    have ih := t_checkCallArgs ρ ps (i + 1) as fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact FixesFrom.bind (keepsFree_opdEval ρ ho) fun _ =>
      FixesFrom.bind (t_checkArg _ _ _) fun _ =>
      FixesFrom.bind ih fun _ => FixesFrom.of_fixes (Fixes.pure' _)

theorem t_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) (h : ArgsPlain as) :
    KeepsFree (evalCallArgs cfg n ρ ps i as pend : M (List Val)) := by
  unfold evalCallArgs
  exact FixesFrom.bind (t_checkCallArgs ρ ps i as h) fun pre =>
    FixesFrom.bind (t_checkStoreBacks pre) fun _ =>
    FixesFrom.bind (t_raiseRefused pend pre) fun _ =>
    FixesFrom.bind (t_chargeCopies cfg n) fun _ => t_makeCopies pre pre


omit [Who] in
theorem t_func? (m : Module) (f : FnId) : KeepsFree (m.func? f : M Func) := by
  unfold Module.func?; split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact KeepsFree.of_afProj (by af_fixes)
omit [Who] in
theorem t_decl? (m : Module) (d : DeclId) : KeepsFree (m.decl? d : M Decl) := by
  unfold Module.decl?; split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact KeepsFree.of_afProj (by af_fixes)
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_func? _ _)
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_decl? _ _)

theorem t_codeTy (m : Module) (c : Code) : KeepsFree (codeTy m c : M FnTy) := by
  unfold codeTy; kf_ih
theorem t_paramAttrs (m : Module) (c : Code) : KeepsFree (c.paramAttrs m : M (List ParamAttrs)) := by
  unfold Code.paramAttrs; kf_ih
theorem t_retAttrs (m : Module) (c : Code) : KeepsFree (c.retAttrs m : M ParamAttrs) := by
  unfold Code.retAttrs; kf_ih
theorem t_resolve (m : Module) (ρ : Env) (c : Call) (callee : Callee)
    (h : ∀ q, callee ≠ .indirect q) : KeepsFree (callee.resolve m ρ c : M (Code ⊕ String)) := by
  unfold Callee.resolve
  cases callee with
  | indirect q => exact absurd rfl (h q)
  | _ => simp only; kf_steps; all_goals first | exact t_codeTy _ _ | skip
         all_goals kf_steps

macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_codeTy _ _)
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_exec _ (by assumption) _ _ _ rfl)
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_checkStoreBacks _)
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_checkCallArgs _ _ _ _ (by assumption))
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_evalCallArgs _ _ _ _ _ _ _ (by assumption))
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_resolve _ _ _ _ (by assumption))
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_paramAttrs _ _)
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_retAttrs _ _)
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact keepsFree_nh (fixes_hideFrame _ _ _))
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact keepsFree_nh (fixes_callResult _ _ _ _ _))
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact t_vaTailTag _ _ _ _ _)
macro_rules | `(tactic| kfx_leaf) => `(tactic| exact keepsFree_vaNoteCall _ _ _)

/-- A call `fnStep` runs on the fast path: plain arguments, a direct callee, and a memory
intrinsic if any. -/
structure CallPlain (c : Call) : Prop where
  args : ArgsPlain c.args
  direct : ∀ q, c.callee ≠ .indirect q
  intr : ∀ i, c.callee = .intrinsic i → i = .memcpy ∨ i = .memmove ∨ i = .memset

set_option maxHeartbeats 4000000 in
theorem t_beginCall (m : Module) (fn : Func) (ρ : Env) (c : Call) (h : CallPlain c) :
    KeepsFree (beginCall {} m fn ρ c : M (CallTarget ⊕ Val)) := by
  have hA := h.args
  unfold beginCall
  split
  · rename_i i hci
    have hI := h.intr i hci
    kf_ih
  · rename_i callee hni
    have hd := h.direct
    kf_ih


/-- What `beginCall` returns: a call target carries the call's own site attributes. -/
def SiteOf (c : Call) : CallTarget ⊕ Val → Prop
  | .inl t => t.site = c.attrs
  | .inr _ => True

omit [Who] in
/-- Under `DeclsBuiltin m`, every declaration is a built-in (`builtin? = some f`), so none is an
environment frame (`Decl.isEnvFrame` needs `builtin?.isNone`) and `Code.siteAttrs` adds no
`siteRet`: a call target carries the call's own site attributes. -/
theorem siteAttrs_of_builtin {m : Module} (hd : Equiv.Corr.DeclsBuiltin m) (a : FnAttrs)
    (r : ParamAttrs) (code : Code) : code.siteAttrs m a r = a := by
  cases code with
  | decl d =>
    simp only [Code.siteAttrs]
    split
    · split
      · rename_i dc hdc
        obtain ⟨f, hb, -⟩ := hd d dc hdc
        simp [Decl.isEnvFrame, hb]
      · rfl
    · rfl
  | _ => rfl

omit [Who] in
theorem rets_beginCall [Who] (m : Module) (hd : Equiv.Corr.DeclsBuiltin m) (fn : Func) (ρ : Env)
    (c : Call) :
    Rets (SiteOf c) (beginCall {} m fn ρ c : M (CallTarget ⊕ Val)) := by
  unfold beginCall
  simp only [siteAttrs_of_builtin hd]
  repeat' (first
    | (with_reducible refine Rets.pure ?_); first | exact trivial | rfl
    | exact Rets.throw _
    | exact Rets.bind_of (Q := fun _ => False) (fun _ _ _ _ _ h => by cases h) fun _ h => h.elim
    | with_reducible refine Rets.bind fun _ => ?_
    | split
    | (dsimp only; done)
    | (dsimp only))

theorem keepsFree_fnStep_call {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {c : Call}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) (h : CallPlain c) :
    KeepsFree (IR.fnStep (H := Mem) {} m fr : M StepRes) := by
  simp only [fnStep, Module.func?, hfn, pure_bind, Func.block?, hb, hi]
  refine FixesFrom.bind (t_beginCall m fn _ c h) fun r => ?_
  cases r with
  | inr v => exact FixesFrom.of_fixes (Fixes.pure' _)
  | inl t =>
    dsimp only
    split
    · exact FixesFrom.bind (keepsFree_nh (fixes_hideFrame _ _ _)) fun _ =>
        FixesFrom.bind (t_retAttrs _ _) fun _ => FixesFrom.of_fixes (Fixes.pure' _)
    · exact FixesFrom.bind (t_retAttrs _ _) fun _ => FixesFrom.of_fixes (Fixes.pure' _)

theorem rets_fnStep_call {m : Module} (hd : Equiv.Corr.DeclsBuiltin m) {fr : FnFrame} {fn : Func}
    {b : Block} {c : Call} (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) (ha : c.attrs = {}) :
    Rets StepResOk (IR.fnStep (H := Mem) {} m fr : M StepRes) := by
  simp only [fnStep, Module.func?, hfn, pure_bind, Func.block?, hb, hi]
  refine Rets.bind_of (rets_beginCall m hd fn _ c) fun r hr => ?_
  cases r with
  | inr v => exact Rets.pure trivial
  | inl t =>
    have hs : t.site = {} := (show t.site = c.attrs from hr).trans ha
    dsimp only
    split
    · exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure (show StepResOk _ from ⟨hs, rfl⟩)
    · exact Rets.bind fun _ => Rets.pure (show StepResOk _ from ⟨hs, rfl⟩)


section Corr
open Equiv.Corr (InstRel CodeRel ArgsRel CalleeRel)

omit [Who] in
/-- `codeRel_get` with the Vellvm instruction's membership in the code. Private, with its own name:
where the two meet, `ArgvStrStepTriv.codeRel_get_mem` is public and reaches this
file through ArgvStrBundles, and Lean rejects a private declaration that reuses an imported public
name. -/
private theorem codeRel_get_memC {m : Module} : ∀ {sc code} {is : List Inst}, CodeRel m sc code is →
    ∀ {pc : Nat} {i : Inst}, is[pc]? = some i →
      ∃ sc' id ins md, ((id, ins), md) ∈ code ∧ InstRel m sc' id ins md i
  | _, _, _, .nil, _, _, h => by simp at h
  | _, _, _, .cons hI _ _, 0, _, h => by
    simp at h; subst h; exact ⟨_, _, _, _, List.mem_cons_self, hI⟩
  | _, _, _, .cons _ _ hs, pc + 1, _, h => by
    obtain ⟨sc', id, ins, md, hm, hI⟩ := codeRel_get_memC hs (pc := pc) (by simpa using h)
    exact ⟨sc', id, ins, md, List.mem_cons_of_mem _ hm, hI⟩

omit [Who] in
theorem argsPlain_of_argsRel {m : Module} {sc} : ∀ {cps args} {as : List Arg},
    ArgsRel m sc cps args as → ArgsPlain as
  | _, _, _, .nil => fun _ h => by simp at h
  | _, _, _, .cons _ _ _ ho hs => by
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact opdPlain_of_opdRel ho
    · exact argsPlain_of_argsRel hs a ha

omit [Who] in
theorem memIntr_cases {s} {i : Intrinsic} (h : Equiv.Corr.memIntr? s = some i) :
    i = .memcpy ∨ i = .memmove ∨ i = .memset := by
  unfold Equiv.Corr.memIntr? at h; split at h <;> simp_all

omit [Who] in
/-- **A call of an F6 module** is plain (`CallPlain`) and has no site attributes. -/
theorem callFacts_of_corrP {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {f : FnId} {fn : Func} {l : Label} {b : Block} {pc : Nat} {c : Call}
    (hfn : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b)
    (hi : b.insts[pc]? = some (.call c)) : CallPlain c ∧ c.attrs = {} := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR⟩ := Equiv.Whole.CallGlue.Forall3.get hw.funcs (by simpa using hfn)
  obtain ⟨bid, vb, -, hvb, sc0, -, -, -, hC, -⟩ := hR.blocks l b hb
  obtain ⟨sc', id, ins, md, hmem, hI⟩ := codeRel_get_memC hC hi
  cases hI with
  | op h => nomatch h
  | @call _ dt fv args anns obs _ _ hCRel =>
  obtain ⟨s, hfe, -, hcal, -, hAR, hobs, -, -, hfaR, -⟩ := hCRel
  subst hfe
  have hdm : d ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hd
  have hvbm : vb ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hvb
  have hcall := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hvbm hmem ⟨_, _, _, _, rfl⟩
  have hparts := Equiv.Whole.InF5Facts.callOkD5_parts hcall
  have hann' := Equiv.Sim.CallF3.anns_tail_of_D3 anns hparts.annsOk
  have hfa := Equiv.Sim.Call.ann_fun_attributes_tail anns hann'
  refine ⟨⟨argsPlain_of_argsRel hAR, ?_, ?_⟩, ?_⟩
  · intro q hq; rw [hq] at hcal; cases hcal
  · intro i hci; rw [hci] at hcal; cases hcal with | intrinsic h => exact memIntr_cases h
  · rw [hfa] at hfaR; exact Equiv.Corr.FnAttrRel.nil_call_eq hfaR

end Corr


omit [Who] in
/-- **The call arm of `FreeArms.fnStep`** at F6. -/
theorem freeFnStep_call {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {fr : FnFrame} {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    {c : Call} (hi : b.insts[fr.pc]? = some (.call c)) :
    (letI : Who := Who.main; KeepsFree (IR.fnStep (H := Mem) {} m fr : M StepRes)) ∧
    (letI : Who := Who.main; Rets StepResOk (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  letI : Who := Who.main
  obtain ⟨hP, ha⟩ := callFacts_of_corrP hp hc hfn hb hi
  have hd : Equiv.Corr.DeclsBuiltin m :=
    Equiv.Corr.declsBuiltin_of_corr5 hc.1 (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp)
  exact ⟨keepsFree_fnStep_call hfn hb hi hP, rets_fnStep_call hd hfn hb hi ha⟩

end Equiv.Whole.ArgvStrEq
