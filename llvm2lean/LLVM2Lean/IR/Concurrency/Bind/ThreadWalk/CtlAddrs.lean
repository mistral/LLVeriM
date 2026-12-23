import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlRest

/-!
# The address table kept at the remaining kinds, and `beginCall`'s create argument

`ctl_answer_addrs`, `ctl_join_addrs`, `ctl_inst_addrs`: the address table is kept by a
thread-library answer, `pthread_join`'s frame and a function frame at a load, store, `atomicrmw`,
`alloca` or call of the fragment; `beginCallArgs_of_noByval`: with no `byval` parameter, `beginCall`
passes a `pthread_create`'s constant start routine as its address or poison (`BeginCallArgs`).
The exit handlers' frame fact is not proved: as `WinSigs.atexit_keep` states it, it is false at a
set-up that registers a handler (see the note at the end).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

set_option linter.unusedSectionVars false

namespace LLVM2Lean.IR.ThreadWalk

/-! ## The address table, kept (`Fixes StG.addrs`) -/

section FA
variable {pick : Pick} {α β : Type}

theorem fa_of_nonHeap {x : MG (GMem pick) α} (h : Fixes StG.nonHeap x) :
    Fixes (StG.addrs (H := GMem pick)) x := h.comp StG.addrs

theorem fa_of_ops {x : MG (GMem pick) α} (h : ∀ s, OpsAt StateKeep x s) :
    Fixes (StG.addrs (H := GMem pick)) x :=
  Fixes.of_run fun o s l r s' hr => by
    obtain ⟨_, _, _, hk⟩ := h s o l r s' hr
    exact hk.1

theorem ht_fa {x : MG (GMem pick) α} (h : Fixes (StG.addrs (H := GMem pick)) x) (A : Addrs) :
    HT (fun s : StG (GMem pick) => s.addrs = A) x (fun _ s => s.addrs = A) :=
  fun _ _ _ _ _ hp hr => (h.run hr).trans hp

@[semwalk] theorem fa_access (w : Who) (r : CReq β) :
    Fixes (StG.addrs (H := GMem pick)) (LHeap.access (H := GMem pick) w r) :=
  fa_of_nonHeap (LHeapFrame.access w r)

@[semwalk] theorem fa_ub (w : String) :
    Fixes (StG.addrs (H := GMem pick)) (ub (H := GMem pick) (α := α) w) := Fixes.throw' _
@[semwalk] theorem fa_unsupported (w : String) :
    Fixes (StG.addrs (H := GMem pick)) (unsupported (H := GMem pick) (α := α) w) := Fixes.throw' _
@[semwalk] theorem fa_throwIllFormed (w : String) :
    Fixes (StG.addrs (H := GMem pick)) (throwIllFormed w : MG (GMem pick) α) := Fixes.throwThe' _

macro "fa_walk" : tactic => `(tactic| semwalk (disch := first | rfl | (intros; rfl) | apply_assumption))

variable [Who]

@[semwalk] theorem fa_decl (m : Module) (d : DeclId) :
    Fixes (StG.addrs (H := GMem pick)) (m.decl? (H := GMem pick) d) := by
  unfold Module.decl?; fa_walk

@[semwalk] theorem fa_asPtr (v : Val) :
    Fixes (StG.addrs (H := GMem pick)) (Val.asPtr (m := MG (GMem pick)) v) := by
  unfold Val.asPtr; fa_walk

@[semwalk] theorem fa_asInt (w : Nat) (v : Val) :
    Fixes (StG.addrs (H := GMem pick)) (Val.asInt (m := MG (GMem pick)) w v) := by
  unfold Val.asInt; fa_walk

@[semwalk] theorem fa_checkForeign (s : StG (GMem pick)) (b : BlockId) (x : Nat)
    (cands : List (List Root)) (n : Nat) (w now : Bool) :
    Fixes (StG.addrs (H := GMem pick)) (checkForeign (H := GMem pick) s b x cands n w now) := by
  unfold checkForeign; fa_walk

@[semwalk] theorem fa_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes (StG.addrs (H := GMem pick)) (checkEffect (H := GMem pick) p n w d) := by
  unfold checkEffect; fa_walk

@[semwalk] theorem fa_storeArg (p : Val) (t : Ty) (v : Val) (al : Nat) :
    Fixes (StG.addrs (H := GMem pick)) (storeArg (H := GMem pick) p t v al) := by
  unfold storeArg; fa_walk

@[semwalk] theorem fa_exitLimits (b : Bool) :
    Fixes (StG.addrs (H := GMem pick)) (exitLimits (H := GMem pick) b) := by
  unfold exitLimits; fa_walk

@[semwalk] theorem fa_withLimits (e : EnvFrame) {x : MG (GMem pick) α} (st : α → Bool)
    (hx : Fixes (StG.addrs (H := GMem pick)) x) :
    Fixes (StG.addrs (H := GMem pick)) (withLimits (H := GMem pick) e x st) := by
  unfold withLimits; fa_walk

@[semwalk] theorem fa_threadId (t : Tid) :
    Fixes (StG.addrs (H := GMem pick)) (threadId? (H := GMem pick) t) := by
  unfold threadId?; fa_walk

@[semwalk] theorem fa_failedStore (e : EnvFrame) (dc : Decl) (p : Val) :
    Fixes (StG.addrs (H := GMem pick)) (failedStore (H := GMem pick) e dc p) := by
  unfold failedStore; fa_walk

@[semwalk] theorem fa_joinDone (t : Tid) :
    Fixes (StG.addrs (H := GMem pick)) (joinDone (H := GMem pick) t) := by
  unfold joinDone; fa_walk

@[semwalk] theorem fa_joinedChecks (e : EnvFrame) (dc : Decl) (p : Val) :
    Fixes (StG.addrs (H := GMem pick)) (joinedChecks (H := GMem pick) e dc p) := by
  unfold joinedChecks; fa_walk

@[semwalk] theorem fa_checkFinalize (pr : ParamShadow) (x : Option Val) :
    Fixes (StG.addrs (H := GMem pick)) (checkFinalize (H := GMem pick) pr x) := by
  unfold checkFinalize; fa_walk

@[semwalk] theorem fa_finalizeInit (i : Nat) (x : Option Val) :
    Fixes (StG.addrs (H := GMem pick)) (finalizeInit (H := GMem pick) i x) := by
  unfold finalizeInit; fa_walk

@[semwalk] theorem fa_poisonRecorded (i : Nat) (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes (StG.addrs (H := GMem pick)) (poisonRecorded (H := GMem pick) i a u x) :=
  fa_of_ops fun _ => CS.poisonRecorded_ops _ _ _ _

@[semwalk] theorem fa_poisonParam (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes (StG.addrs (H := GMem pick)) (poisonParam (H := GMem pick) a u x) :=
  fa_of_ops fun _ => CS.poisonParam_ops _ _ _

@[semwalk] theorem fa_exitParams (fin unwind : Bool) (arg : Nat → Option Val) (ps : List ParamAttrs) :
    ∀ i, Fixes (StG.addrs (H := GMem pick)) (exitParams (H := GMem pick) fin unwind arg ps i) := by
  induction ps with
  | nil => intro i; simp only [exitParams]; fa_walk
  | cons a as ih => intro i; simp only [exitParams]; fa_walk

@[semwalk] theorem fa_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    Fixes (StG.addrs (H := GMem pick)) (builtinResult (H := GMem pick) e dc args v) := by
  unfold builtinResult; fa_walk

@[semwalk] theorem fa_answerStep (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame) :
    Fixes (StG.addrs (H := GMem pick)) (answerStep (H := GMem pick) m a e st) := by
  unfold answerStep; fa_walk

@[semwalk] theorem fa_joinNote (t u : Tid) :
    Fixes (StG.addrs (H := GMem pick)) (joinNote (H := GMem pick) t u) := by
  unfold joinNote; fa_walk

@[semwalk] theorem fa_joinChecks (t u : Tid) (e : EnvFrame) (args : List Val) :
    Fixes (StG.addrs (H := GMem pick)) (joinChecks (H := GMem pick) t u e args) := by
  unfold joinChecks; fa_walk

theorem fa_threadCall_join (m : Module) (t : Tid) (dc : Decl) (e : EnvFrame) (st : List CallFrame) :
    Fixes (StG.addrs (H := GMem pick)) (threadCall (H := GMem pick) m t .join dc e st) := by
  unfold threadCall
  refine Fixes.bind (fa_of_nonHeap (fixes_threadPrelude _ _ _)) fun args => ?_
  rcases args with _ | ⟨v, _ | ⟨v2, _ | ⟨v3, rest⟩⟩⟩ <;> dsimp only <;> fa_walk

/-! ### Leaves from the closed walk (`CS`, `OpsAt StateKeep`) and the frame facts -/

@[semwalk] theorem fa_opdEval (ρ : Env) (x : Opd) :
    Fixes (StG.addrs (H := GMem pick)) (Opd.eval (H := GMem pick) ρ x) := fa_of_ops fun _ => CS.Opd.eval_ops _ _
@[semwalk] theorem fa_opdEvalList (ρ : Env) (os : List Opd) :
    Fixes (StG.addrs (H := GMem pick)) (Opd.evalList (H := GMem pick) ρ os) :=
  fa_of_ops fun _ => CS.Opd.evalList_ops _ _
@[semwalk] theorem fa_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Fixes (StG.addrs (H := GMem pick)) (p.resolveR (H := GMem pick) n al c) :=
  fa_of_nonHeap (fixes_resolveR _ _ _ _)
@[semwalk] theorem fa_resolveP (p : PPtr) (n : Nat) (c : Bool) :
    Fixes (StG.addrs (H := GMem pick)) (p.resolveP (H := GMem pick) n c) :=
  fa_of_nonHeap (fixes_resolveP _ _ _)
@[semwalk] theorem fa_mdApply (md : ValMd) (v : Val) :
    Fixes (StG.addrs (H := GMem pick)) (md.apply (H := GMem pick) v) := fa_of_ops fun _ => CS.ValMd.apply_ops _ _
@[semwalk] theorem fa_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes (StG.addrs (H := GMem pick)) (checkAttrs (H := GMem pick) what a v) :=
  fa_of_ops fun _ => CS.checkAttrs_ops _ _ _
@[semwalk] theorem fa_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) :
    Fixes (StG.addrs (H := GMem pick)) (checkAttrsAll (H := GMem pick) what as md v pend) :=
  fa_of_ops fun _ => CS.checkAttrsAll_ops _ _ _ _ _
@[semwalk] theorem fa_calleeResolve (m : Module) (ρ : Env) (c : Call) (callee : Callee) :
    Fixes (StG.addrs (H := GMem pick)) (callee.resolve (H := GMem pick) m ρ c) :=
  fa_of_ops fun _ => CS.Callee.resolve_ops _ _ _ _
@[semwalk] theorem fa_codeTy (m : Module) (x : Code) :
    Fixes (StG.addrs (H := GMem pick)) (codeTy (H := GMem pick) m x) := fa_of_ops fun _ => CS.codeTy_ops _ _
@[semwalk] theorem fa_paramAttrs (m : Module) (x : Code) :
    Fixes (StG.addrs (H := GMem pick)) (x.paramAttrs (H := GMem pick) m) :=
  fa_of_ops fun _ => CS.Code.paramAttrs_ops _ _
@[semwalk] theorem fa_retAttrs (m : Module) (x : Code) :
    Fixes (StG.addrs (H := GMem pick)) (x.retAttrs (H := GMem pick) m) :=
  fa_of_ops fun _ => CS.Code.retAttrs_ops _ _
@[semwalk] theorem fa_ctRetAttrs (m : Module) (t : CallTarget) :
    Fixes (StG.addrs (H := GMem pick)) (t.retAttrs (H := GMem pick) m) :=
  fa_of_ops fun _ => CS.CallTarget.retAttrs_ops _ _
@[semwalk] theorem fa_raiseRefused (pend : Option String) (xs : List ArgPre) :
    Fixes (StG.addrs (H := GMem pick)) (raiseRefused (H := GMem pick) pend xs) :=
  fa_of_ops fun _ => CS.raiseRefused_ops _ _
@[semwalk] theorem fa_chargeCopies (cfg : SemCfg) (n : Nat) :
    Fixes (StG.addrs (H := GMem pick)) (chargeCopies (H := GMem pick) cfg n) :=
  fa_of_ops fun _ => CS.chargeCopies_ops _ _
@[semwalk] theorem fa_hideFrame (fn : Func) (ρ : Env) (h : Bool) :
    Fixes (StG.addrs (H := GMem pick)) (hideFrame (H := GMem pick) fn ρ h) :=
  fa_of_ops fun _ => CS.hideFrame_ops _ _ _
@[semwalk] theorem fa_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    Fixes (StG.addrs (H := GMem pick)) (vaNoteCall (H := GMem pick) fty code args) :=
  fa_of_ops fun _ => CS.vaNoteCall_ops _ _ _
@[semwalk] theorem fa_poisonInits (z : Option InitPz) :
    Fixes (StG.addrs (H := GMem pick)) (poisonInits (H := GMem pick) z) :=
  fa_of_ops fun _ => CS.poisonInits_ops _
@[semwalk] theorem fa_liftExcept (x : Except Outcome α) :
    Fixes (StG.addrs (H := GMem pick)) (liftExcept x : MG (GMem pick) α) :=
  fa_of_ops fun _ => OpsAt.liftExcept _
@[semwalk] theorem fa_chooseInt :
    Fixes (StG.addrs (H := GMem pick)) (chooseInt : MG (GMem pick) Nat) :=
  fa_of_nonHeap fixes_chooseInt

/-! ### The instructions of the fragment -/

@[semwalk] theorem fa_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes (StG.addrs (H := GMem pick)) (checkR (H := GMem pick) p n a acc) :=
  fa_of_ops fun _ => CS.checkR_ops _ _ _ _
@[semwalk] theorem fa_fixedR (p : PPtr) :
    Fixes (StG.addrs (H := GMem pick)) (p.fixedR (H := GMem pick)) :=
  fa_of_ops fun _ => CS.PPtr.fixedR_ops _
@[semwalk] theorem fa_syncCheck (a : Atomic) :
    Fixes (StG.addrs (H := GMem pick)) (syncCheck (H := GMem pick) a) := by
  unfold syncCheck; fa_walk
@[semwalk] theorem fa_volatilePre (ok : Bool) (what : String) (p : PPtr) (n a : Nat) (acc : Mem.Access) :
    Fixes (StG.addrs (H := GMem pick)) (volatilePre (H := GMem pick) ok what p n a acc) := by
  unfold volatilePre; fa_walk

@[semwalk] theorem fa_checkRead (p : PPtr) (n : Nat) :
    Fixes (StG.addrs (H := GMem pick)) (checkRead (H := GMem pick) p n) := by
  unfold checkRead; fa_walk
@[semwalk] theorem fa_checkWrite (p : PPtr) (n : Nat) :
    Fixes (StG.addrs (H := GMem pick)) (checkWrite (H := GMem pick) p n) := by
  unfold checkWrite; fa_walk
@[semwalk] theorem fa_checkAtomicWrite (p : PPtr) (n : Nat) :
    Fixes (StG.addrs (H := GMem pick)) (checkAtomicWrite (H := GMem pick) p n) := by
  unfold checkAtomicWrite; fa_walk
@[semwalk] theorem fa_checkRmw (p : PPtr) (n : Nat) :
    Fixes (StG.addrs (H := GMem pick)) (checkRmw (H := GMem pick) p n) := by
  unfold checkRmw; fa_walk
@[semwalk] theorem fa_checkAtomicRmw (p : PPtr) (n : Nat) :
    Fixes (StG.addrs (H := GMem pick)) (checkAtomicRmw (H := GMem pick) p n) := by
  unfold checkAtomicRmw; fa_walk

theorem fa_effect_load (ρ : Env) (t : Ty) (p : Opd) (al : Nat) (vol : Bool) (md : ValMd)
    (ao : Option Atomic) (sp : AccSpace) :
    Fixes (StG.addrs (H := GMem pick)) (checkInstEffect (H := GMem pick) ρ (.load t p al vol md ao sp)) := by
  unfold checkInstEffect; fa_walk
theorem fa_effect_store (ρ : Env) (t : Ty) (v p : Opd) (al : Nat) (vol : Bool)
    (ao : Option Atomic) (sp : AccSpace) :
    Fixes (StG.addrs (H := GMem pick)) (checkInstEffect (H := GMem pick) ρ (.store t v p al vol ao sp)) := by
  unfold checkInstEffect; fa_walk
theorem fa_effect_rmw (ρ : Env) (op : RmwOp) (t : Ty) (p v : Opd) (al : Nat) (vol : Bool)
    (a : Atomic) (sp : AccSpace) :
    Fixes (StG.addrs (H := GMem pick)) (checkInstEffect (H := GMem pick) ρ (.atomicrmw op t p v al vol a sp)) := by
  unfold checkInstEffect; fa_walk

theorem fa_exec_load (ρ : Env) (t : Ty) (p : Opd) (al : Nat) (vol : Bool) (md : ValMd)
    (ao : Option Atomic) (sp : AccSpace) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    Fixes (StG.addrs (H := GMem pick)) (Inst.exec (H := GMem pick) ρ
      (.load t p al vol md ao sp) ur fp sl tgt) := by
  simp only [Inst.exec]; fa_walk
theorem fa_exec_store (ρ : Env) (t : Ty) (v p : Opd) (al : Nat) (vol : Bool)
    (ao : Option Atomic) (sp : AccSpace) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) :
    Fixes (StG.addrs (H := GMem pick)) (Inst.exec (H := GMem pick) ρ
      (.store t v p al vol ao sp) ur fp sl tgt) := by
  unfold Inst.exec; fa_walk
set_option maxHeartbeats 400000 in
theorem fa_exec_rmw (ρ : Env) (op : RmwOp) (t : Ty) (p v : Opd) (al : Nat) (vol : Bool)
    (a : Atomic) (sp : AccSpace) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice) (tgt : Target) :
    Fixes (StG.addrs (H := GMem pick)) (Inst.exec (H := GMem pick) ρ
      (.atomicrmw op t p v al vol a sp) ur fp sl tgt) := by
  simp only [Inst.exec]
  refine Fixes.bind (fa_opdEval _ _) fun _ => Fixes.bind (fa_asPtr _) fun _ =>
    Fixes.bind (fa_resolveR _ _ _ _) fun x => ?_
  refine Fixes.ite' (fun _ => Fixes.bind (fa_volatilePre _ _ _ _ _ _) fun _ => ?_) (fun _ => ?_) <;>
  refine Fixes.ite' (fun _ => Fixes.bind (fa_opdEval _ _) fun v => ?_) (fun _ =>
    Fixes.bind (fa_liftExcept _) fun q => Fixes.bind (Fixes.discard (fa_checkR _ _ _ _)) fun _ =>
      Fixes.bind (fa_unsupported _) fun _ => Fixes.bind (fa_opdEval _ _) fun v => ?_) <;>
  split <;>
  first
    | with_reducible exact fa_access _ _
    | with_reducible exact Fixes.bind fa_chooseInt fun _ => fa_access _ _

@[semwalk] theorem fa_nosyncLate (m : Module) (i : Inst) :
    Fixes (StG.addrs (H := GMem pick)) (nosyncLate (H := GMem pick) m i) := by
  unfold nosyncLate; fa_walk

@[semwalk] theorem fa_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    Fixes (StG.addrs (H := GMem pick)) (checkCasWrite (H := GMem pick) ρ i v) := by
  unfold checkCasWrite; fa_walk

attribute [semwalk] fa_effect_load fa_effect_store fa_effect_rmw fa_exec_load fa_exec_store
  fa_exec_rmw

/-! ### `alloca` and the calls of the fragment -/

@[semwalk] theorem fa_stackWrite (f : Stack → Except Outcome Stack) :
    Fixes (StG.addrs (H := GMem pick)) (stackWrite (H := GMem pick) f) :=
  fa_of_ops fun _ => CS.stackWrite_ops _
@[semwalk] theorem fa_getDefined (why : String) (w : Nat) (x : PVal w) :
    Fixes (StG.addrs (H := GMem pick)) (PVal.getDefined (m := MG (GMem pick)) why x) :=
  fa_of_ops fun _ => CS.PVal.getDefined_ops _ _ _

@[semwalk] theorem fa_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat)
    (count : Opd) (al : Nat) :
    Fixes (StG.addrs (H := GMem pick)) (allocaStep (H := GMem pick) cfg ρ st sd t cw count al) := by
  unfold allocaStep; fa_walk

@[semwalk] theorem fa_byvalForbidden (p : Ptr) (n al : Nat) :
    Fixes (StG.addrs (H := GMem pick)) (byvalForbidden (H := GMem pick) p n al) := by
  unfold byvalForbidden; fa_walk
@[semwalk] theorem fa_storeBackRead (p : Ptr) (n : Nat) :
    Fixes (StG.addrs (H := GMem pick)) (storeBackRead (H := GMem pick) p n) := by
  unfold storeBackRead; fa_walk
@[semwalk] theorem fa_abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Fixes (StG.addrs (H := GMem pick)) (abiCheck (H := GMem pick) what as need p) := by
  unfold abiCheck; fa_walk
@[semwalk] theorem fa_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes (StG.addrs (H := GMem pick)) (checkArg (H := GMem pick) what as v) := by
  unfold checkArg checkAbi; fa_walk

@[semwalk] theorem fa_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (args : List Arg) (i : Nat), Fixes (StG.addrs (H := GMem pick)) (checkCallArgs (H := GMem pick) ρ ps i args)
  | [], i => by simp only [checkCallArgs]; fa_walk
  | ⟨_, o, a⟩ :: as, i => by
    have ih := fa_checkCallArgs ρ ps as
    simp only [checkCallArgs]; fa_walk

@[semwalk] theorem fa_checkStoreBacks :
    ∀ xs : List ArgPre, Fixes (StG.addrs (H := GMem pick)) (checkStoreBacks (H := GMem pick) xs)
  | [] => by simp only [checkStoreBacks]; fa_walk
  | x :: xs => by
    have ih := fa_checkStoreBacks xs
    cases x <;> simp only [checkStoreBacks] <;> fa_walk

@[semwalk] theorem fa_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, Fixes (StG.addrs (H := GMem pick)) (makeCopies (H := GMem pick) pre xs)
  | [] => by simp only [makeCopies]; fa_walk
  | x :: xs => by
    have ih := fa_makeCopies pre xs
    cases x <;> simp only [makeCopies] <;> fa_walk

@[semwalk] theorem fa_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (args : List Arg) (pend : Option String) :
    Fixes (StG.addrs (H := GMem pick)) (evalCallArgs (H := GMem pick) cfg n ρ ps i args pend) := by
  unfold evalCallArgs; fa_walk

theorem fa_beginCall (m : Module) (fn : Func) (ρ : Env) {c : Call}
    (hc : ∀ i, c.callee ≠ .intrinsic i) :
    Fixes (StG.addrs (H := GMem pick)) (beginCall (H := GMem pick) {} m fn ρ c) := by
  unfold beginCall
  split
  · rename_i i h; exact absurd h (hc i)
  · fa_walk

/-! ### A frame's step at an instruction of the fragment -/

theorem fa_fnStep_inst {m : Module} {fr : FnFrame} {ins : Inst} (hi : InstAt m fr ins)
    (hin : ins.inFrag = true) (hb : ∀ op fl w a b ln, ins ≠ .bin op fl w a b ln)
    (hc : ∀ pr ss t a b, ins ≠ .icmp pr ss t a b) :
    Fixes (StG.addrs (H := GMem pick)) (fnStep (H := GMem pick) {} m fr) := by
  obtain ⟨fn, bk, hf, hbk, hi⟩ := hi
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure bk := by simp only [Func.block?, hbk]
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  cases ins with
  | call c =>
    have hcc : ∀ i, c.callee ≠ .intrinsic i := by
      intro i h
      simp only [Inst.inFrag, Call.inFrag, h, Bool.false_and] at hin
      exact absurd hin (by decide)
    simp only [hi]
    exact Fixes.bind (fa_beginCall _ _ _ hcc) fun r => by fa_walk
  | bin op fl w a b ln => exact absurd rfl (hb op fl w a b ln)
  | icmp pr ss t a b => exact absurd rfl (hc pr ss t a b)
  | alloca => simp only [hi]; fa_walk
  | load => simp only [hi]; fa_walk
  | store => simp only [hi]; fa_walk
  | atomicrmw => simp only [hi]; fa_walk
  | _ => simp only [Inst.inFrag] at hin; exact absurd hin (by decide)

end FA

section Bridge
variable {pick : Pick} {α : Type}

@[semwalk] theorem fa_raiseDeferred [Who] (v : α) :
    Fixes (StG.addrs (H := GMem pick)) (raiseDeferred (H := GMem pick) v) := by
  unfold raiseDeferred fnNofreeAfter; fa_walk

@[semwalk] theorem fa_oneThreadNext (n : NxC pick) :
    Fixes (StG.addrs (H := GMem pick)) (oneThreadNext (H := GMem pick) n) := by
  unfold oneThreadNext; fa_walk

/-- **A step that keeps the address table on every run** (both the pool's and the sequential
step). -/
theorem stepCtl_fa {m : Module} {i : Tid} {c : TCtlG (GMem pick)} {st₀ : StG (GMem pick)}
    (h : Fixes (StG.addrs (H := GMem pick)) (tstep (H := GMem pick) {} m i c)) :
    StepCtl pick m i c st₀ fun _ s₁ => s₁.addrs = st₀.addrs := by
  intro o x l nx s₁ hr
  have h' := Fixes.run (s := (Pg pick m).L.set x st₀) h hr
  exact h'

end Bridge

/-! ## The fields -/

theorem ctl_answer_addrs {pick : Pick} {m : Module} {i : Tid} {a : ThreadAnswer} {e : EnvFrame}
    {st : List CallFrame} {st₀ : StG (GMem pick)} :
    StepCtl pick m i (.answer a e st) st₀ fun _ s₁ => s₁.addrs = st₀.addrs := by
  refine stepCtl_fa ?_
  unfold tstep
  split
  · letI : Who := Who.ofTid i
    refine Fixes.bind ?_ fun _ => fa_raiseDeferred _
    unfold tstepT
    refine Fixes.bind (Fixes.modify' fun _ => rfl) fun _ => ?_
    exact fa_answerStep _ _ _ _
  · letI : Who := Who.main
    refine Fixes.map ?_
    unfold sstep
    exact Fixes.bind (fa_answerStep _ _ _ _) fun _ => fa_oneThreadNext _

theorem ctl_join_addrs {pick : Pick} {m : Module} {i : Tid} {e : EnvFrame} {dc : Decl}
    {st : List CallFrame} {st₀ : StG (GMem pick)}
    (hf : threadCallAt? m (.exec (.env e) st) = some (.join, dc, e, st)) :
    StepCtl pick m i (.mach (.exec (.env e) st)) st₀ fun _ s₁ => s₁.addrs = st₀.addrs := by
  refine stepCtl_fa ?_
  unfold tstep
  split
  · letI : Who := Who.ofTid i
    refine Fixes.bind ?_ fun _ => fa_raiseDeferred _
    unfold tstepT
    refine Fixes.bind (Fixes.modify' fun _ => rfl) fun _ => ?_
    dsimp only
    rw [hf]
    exact fa_threadCall_join _ _ _ _ _
  · letI : Who := Who.main
    refine Fixes.map ?_
    unfold sstep
    dsimp only
    rw [hf]
    exact Fixes.bind (fa_threadCall_join _ _ _ _ _) fun _ => fa_oneThreadNext _

end LLVM2Lean.IR.ThreadWalk

namespace LLVM2Lean.IR.ThreadWalk

theorem closed_addrs {pick : Pick} (A : Addrs) : SClosed fun s : StG (GMem pick) => s.addrs = A :=
  fun _ _ h k => k.1.trans h

/-- **A machine step away from the thread library that keeps the address table** on every run
(both the pool's thread step and the sequential step). -/
theorem stepCtl_mach_fa {pick : Pick} {m : Module} {i : Tid} {ms : MState CallTarget CallFrame Ret}
    {st₀ : StG (GMem pick)} (hn : threadCallAt? m ms = none)
    (h : ∀ _ : Who, Fixes (StG.addrs (H := GMem pick)) (mstep (sem (H := GMem pick) {} m) ms)) :
    StepCtl pick m i (.mach ms) st₀ fun _ s₁ => s₁.addrs = st₀.addrs := by
  intro o x l nx s₁ hr
  change (tstep (H := GMem pick) {} m i (.mach ms)).run o _ = _ at hr
  unfold tstep at hr
  split at hr
  · letI : Who := Who.ofTid i
    exact HT.bind (P := fun s : StG (GMem pick) => s.addrs = st₀.addrs)
      (Q := fun _ s => s.addrs = st₀.addrs)
      (tstepT_mach_ht hn (closed_addrs _) (closed_addrs _) (ht_fa (h _) st₀.addrs))
      (fun a => ht_raiseDeferred (pick := pick) (Q := fun _ s => s.addrs = st₀.addrs) a) o
      ((Pg pick m).L.set x st₀) l nx s₁ rfl hr
  · letI : Who := Who.main
    have hs : Fixes (StG.addrs (H := GMem pick)) (sstep (H := GMem pick) {} m (.mach ms)) := by
      unfold sstep
      dsimp only
      rw [hn]
      exact Fixes.map (h _)
    exact (Fixes.map hs).run (s := (Pg pick m).L.set x st₀) hr

theorem ctl_inst_addrs {pick : Pick} {m : Module} {i : Tid} {fr : FnFrame} {st : List CallFrame}
    {st₀ : StG (GMem pick)} {ins : Inst}
    (hi : InstAt m fr ins) (hin : ins.inFrag = true) (hb : ∀ op fl w a b ln, ins ≠ .bin op fl w a b ln)
    (hc : ∀ pr ss t a b, ins ≠ .icmp pr ss t a b) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) st₀ fun _ s₁ => s₁.addrs = st₀.addrs :=
  stepCtl_mach_fa rfl fun _ => by
    rw [mstep_exec, map_eq_pure_bind]
    exact Fixes.bind (fa_fnStep_inst hi hin hb hc) fun _ => Fixes.pure' _

/-! ## `beginCall`'s third argument (`BeginCallArgs`) -/

section Begin
variable {pick : Pick} [Who]

local macro "rsteps" : tactic => `(tactic| repeat' (first
  | with_reducible exact Rets.throw _
  | (unfold ub; exact Rets.throw _)
  | (unfold unsupported; exact Rets.throw _)
  | (unfold throwIllFormed; exact Rets.throw _)
  | with_reducible refine Rets.bind fun _ => ?_
  | with_reducible refine Rets.pure ?_
  | split
  | dsimp only))

/-- What the check pass leaves for an argument whose value `ArgOk` admits. -/
def PreOk (A : Addrs) (h : FnId) : ArgPre → Prop
  | .val v => ArgOk A h (some v)
  | .storeBack p _ _ => ArgOk A h (some (.ptr (.val p)))
  | .refused _ => True
  | .copy .. => False

theorem rets_makeCopies (A : Addrs) (h : FnId) (pre : List ArgPre) :
    ∀ (xs : List ArgPre) (k : Nat) (x : ArgPre), xs[k]? = some x → PreOk A h x →
      Rets (fun vs => ArgOk A h vs[k]?) (makeCopies (H := GMem pick) pre xs)
  | [], _, _, hx, _ => by simp at hx
  | y :: ys, 0, x, hx, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    cases y with
    | val v => simp only [makeCopies]; exact Rets.bind fun _ => Rets.pure (by simpa [PreOk] using hp)
    | copy => exact (hp : False).elim
    | storeBack p n mk =>
      simp only [makeCopies]; exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure (by simpa [PreOk] using hp)
    | refused w => simp only [makeCopies]; rsteps
  | y :: ys, k + 1, x, hx, hp => by
    simp only [List.getElem?_cons_succ] at hx
    have ih := rets_makeCopies A h pre ys k x hx hp
    cases y <;> simp only [makeCopies] <;>
      repeat' (first
        | exact Rets.bind_of ih fun vs hvs => Rets.pure (by simpa using hvs)
        | with_reducible exact Rets.throw _
        | (unfold unsupported; exact Rets.throw _)
        | with_reducible refine Rets.bind fun _ => ?_
        | split
        | dsimp only)

theorem rets_checkDeref (what : String) (d o : Nat) (v : Val) (as : List ParamAttrs) (pend : Bool) :
    Rets (· = v) (checkDeref (H := GMem pick) what d o v as pend) := by
  unfold checkDeref; rsteps
  all_goals rfl

/-- A pointer, or poison. -/
def PtrI (p : PPtr) (v : Val) : Prop := v = .ptr p ∨ v = .ptr .poison

theorem rets_foldlM_inv {β α : Type} {f : β → α → MG (GMem pick) β} {I : β → Prop}
    (hf : ∀ b a, I b → Rets I (f b a)) : ∀ (l : List α) (b : β), I b → Rets I (l.foldlM f b)
  | [], b, hb => by simp only [List.foldlM_nil]; exact Rets.pure hb
  | a :: l, b, hb => by
    simp only [List.foldlM_cons]
    exact Rets.bind_of (hf b a hb) fun b' hb' => rets_foldlM_inv hf l b' hb'

theorem ptrI_applyPoison (md : ValMd) {p : PPtr} {v : Val} (hv : PtrI p v) :
    Rets (PtrI p) (md.applyPoison (H := GMem pick) v) := by
  rcases hv with rfl | rfl
  · exact rets_mono (rets_applyPoison_ptr md p) fun r hr => hr.1 p rfl
  · exact rets_mono (rets_applyPoison_ptr md .poison) fun r hr =>
      .inr (by rcases hr.1 _ rfl with h | h <;> exact h)

theorem ptr_inner (a : ParamAttrs) (p : PPtr) :
    Val.noFPClass a.nofpclass (if a.rangeEmpty = true then (Val.ptr p).poisonInts else Val.ptr p) =
      .ptr p := by
  split <;> simp [Val.poisonInts]

theorem rets_checkAttrsAll_ptr (what : String) (as : List ParamAttrs) (md : ValMd) (p : PPtr)
    (pend : Bool) : Rets (PtrI p) (checkAttrsAll (H := GMem pick) what as md (.ptr p) pend) := by
  unfold checkAttrsAll
  refine Rets.bind fun _ => ?_
  refine Rets.bind_of (rets_foldlM_inv (I := PtrI p) (fun b a hb => ?_) as _ (.inl rfl))
    fun va hva => ?_
  · try dsimp only
    rcases hb with rfl | rfl <;> rw [ptr_inner] <;>
      exact ptrI_applyPoison _ (by first | exact .inl rfl | exact .inr rfl)
  refine Rets.bind_of (ptrI_applyPoison md hva) fun vm hvm => ?_
  repeat' (first
    | exact rets_mono (rets_checkDeref _ _ _ _ _ _) fun r hr => hr ▸ hvm
    | with_reducible exact Rets.throw _
    | (unfold ub; exact Rets.throw _)
    | with_reducible refine Rets.bind fun _ => ?_
    | split
    | dsimp only)

theorem rets_checkAbi (A : Addrs) (h : FnId) {q : Ptr} (hq : A.funcs[h]? = some q) (what : String)
    (as : List ParamAttrs) (hnb : ∀ a ∈ as, a.byval = none) {v : Val} (hv : PtrI (.val q) v) :
    Rets (PreOk A h) (checkAbi (H := GMem pick) what as v) := by
  have hfs : as.findSome? (·.byval) = none := List.findSome?_eq_none_iff.mpr fun a ha => hnb a ha
  have hok : PreOk A h (.val (.ptr (.val q))) := .inr (.inr ⟨q, hq, rfl⟩)
  unfold checkAbi
  rcases hv with rfl | rfl
  · split
    · dsimp only
      split
      · unfold abiCheck
        refine Rets.bind fun _ => ?_
        rw [hfs]
        dsimp only
        rsteps
        all_goals first
          | (show ArgOk A h (some (.ptr (.val q))); exact .inr (.inr ⟨q, hq, rfl⟩))
          | exact hok
      · exact Rets.pure hok
    · exact Rets.pure hok
  · split
    · exact Rets.pure (.inr (.inl rfl))
    · exact Rets.pure (.inr (.inl rfl))

theorem rets_checkArg (A : Addrs) (h : FnId) {q : Ptr} (hq : A.funcs[h]? = some q) (what : String)
    (as : List ParamAttrs) (hnb : ∀ a ∈ as, a.byval = none) :
    Rets (PreOk A h) (checkArg (H := GMem pick) what as (.ptr (.val q))) := by
  unfold checkArg
  exact Rets.bind_of (rets_checkAttrsAll_ptr _ _ _ _ _) fun v hv => rets_checkAbi A h hq _ _ hnb hv

theorem ht_evalFunc (ρ : Env) (A : Addrs) (h : FnId) :
    HT (fun s : StG (GMem pick) => s.addrs = A) (Opd.eval (H := GMem pick) ρ (.const (.func h)))
      (fun v s => s.addrs = A ∧ ∃ q, A.funcs[h]? = some q ∧ v = .ptr (.val q)) := by
  simp only [Opd.eval, Const.eval, getAddrs, bind_assoc, pure_bind]
  refine HT.get_bind fun s hs => ?_
  unfold addrOf
  split
  · rename_i p hp
    exact HT.pure' fun s' h' => ⟨h'.1, p, hs ▸ hp, rfl⟩
  · exact fun _ _ _ _ _ _ hr => by cases hr

theorem ht_checkCallArgs (A : Addrs) (h : FnId) (ρ : Env) (ps : List ParamAttrs) :
    ∀ (args : List Arg) (i k : Nat) (ty : Ty) (aa : ParamAttrs),
      args[k]? = some ⟨ty, .const (.func h), aa⟩ → aa.byval = none →
      (ps.getD (i + k) {}).byval = none →
      HT (fun s : StG (GMem pick) => s.addrs = A) (checkCallArgs (H := GMem pick) ρ ps i args)
        (fun pre _ => ∃ x, pre[k]? = some x ∧ PreOk A h x)
  | [], _, _, _, _, hk, _, _ => by simp at hk
  | ⟨ty', o, a⟩ :: as, i, 0, ty, aa, hk, ha, hp => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Arg.mk.injEq] at hk
    obtain ⟨-, rfl, rfl⟩ := hk
    simp only [Nat.add_zero] at hp
    simp only [checkCallArgs]
    refine HT.bind (ht_evalFunc ρ A h) fun v => ?_
    refine HT.bind (Q := fun x _ => PreOk A h x) ?_ fun x => ?_
    · intro o s l x s₁ hs hr
      obtain ⟨-, q, hq, rfl⟩ := hs
      refine rets_checkArg A h hq _ _ (fun b hb => ?_) o s l x s₁ hr
      cases hb with
      | head => exact ha
      | tail _ hb =>
        cases hb with
        | head => exact hp
        | tail _ hb => cases hb
    · exact HT.of_rets_pre fun hx => Rets.bind fun xs => Rets.pure ⟨x, rfl, hx⟩
  | ⟨ty', o, a⟩ :: as, i, k + 1, ty, aa, hk, ha, hp => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [checkCallArgs]
    refine HT.bind (ht_fa (fa_opdEval _ _) A) fun v => ?_
    refine HT.bind (ht_fa (fa_checkArg _ _ _) A) fun x => ?_
    have hp' : (ps.getD (i + 1 + k) {}).byval = none := by
      rw [show i + 1 + k = i + (k + 1) by omega]; exact hp
    refine HT.bind (ht_checkCallArgs A h ρ ps as (i + 1) k ty aa hk ha hp') fun xs => ?_
    exact HT.pure' fun _ hx => by simpa using hx

theorem ht_evalCallArgs (A : Addrs) (h : FnId) (cfg : SemCfg) (n : Nat) (ρ : Env)
    (ps : List ParamAttrs) (pend : Option String) (args : List Arg) (ty : Ty) (aa : ParamAttrs)
    (hk : args[2]? = some ⟨ty, .const (.func h), aa⟩) (ha : aa.byval = none)
    (hp : (ps.getD 2 {}).byval = none) :
    HT (fun s : StG (GMem pick) => s.addrs = A) (evalCallArgs (H := GMem pick) cfg n ρ ps 0 args pend)
      (fun vs _ => ArgOk A h vs[2]?) := by
  unfold evalCallArgs
  refine HT.bind (ht_checkCallArgs A h ρ ps args 0 2 ty aa hk ha (by simpa using hp)) fun pre => ?_
  refine HT.of_rets_pre fun ⟨x, hx, hpx⟩ => ?_
  exact Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => rets_makeCopies A h pre pre 2 x hx hpx

/-- **No parameter of the module is `byval`** (the hypothesis `beginCallArgs_of_noByval` adds: a `byval` on the
callee's side of `pthread_create`'s third parameter, past the parameters `abiMismatchReads`
compares, would make the argument a copy). -/
def NoByval (m : Module) : Prop :=
  (∀ (f : FnId) (fn : Func), m.funcs[f]? = some fn → ∀ a ∈ fn.paramAttrs, a.byval = none) ∧
    (∀ (d : DeclId) (dc : Decl), m.decls[d]? = some dc → ∀ a ∈ dc.paramAttrs, a.byval = none)

theorem rets_paramAttrs {m : Module} (hbv : NoByval m) (code : Code) :
    Rets (fun ps : List ParamAttrs => ∀ a ∈ ps, a.byval = none)
      (code.paramAttrs (H := GMem pick) m) := by
  cases code with
  | fn f =>
    simp only [Code.paramAttrs, Module.func?]
    split
    · rename_i fn hf
      simp only [pure_bind]
      exact Rets.pure fun a ha => by
        simp only [List.mem_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        exact hbv.1 f fn hf b hb
    · exact Rets.bind_of (Q := fun _ => False) (fun _ _ _ _ _ hr => by cases hr) fun _ h => h.elim
  | decl d =>
    simp only [Code.paramAttrs, Module.decl?]
    split
    · rename_i dc hd
      simp only [pure_bind]
      exact Rets.pure fun a ha => by
        simp only [List.mem_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        exact hbv.2 d dc hd b hb
    · exact Rets.bind_of (Q := fun _ => False) (fun _ _ _ _ _ hr => by cases hr) fun _ h => h.elim
  | block => exact Rets.pure fun a ha => by cases ha

omit [Who] in
theorem nb_getD {ps : List ParamAttrs} (h : ∀ a ∈ ps, a.byval = none) (k : Nat) :
    (ps.getD k {}).byval = none := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : ps[k]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? hk)

omit [Who] in
theorem nb_varargSources {ps : List ParamAttrs} (h : ∀ a ∈ ps, a.byval = none) (n : Nat)
    {args : List Arg} (hargs : ∀ a ∈ args, a.attrs.byval = none) :
    ∀ a ∈ varargSources n ps args, a.byval = none := by
  intro a ha
  simp only [varargSources, List.mem_append, List.mem_replicate, List.mem_map] at ha
  rcases ha with (ha | ⟨-, rfl⟩) | ⟨b, hb, rfl⟩
  · exact h a ha
  · rfl
  · exact hargs b (List.mem_of_mem_drop hb)

omit [Who] in
/-- **`BeginCallArgs`**, in a module with no `byval` parameter (`NoByval`). -/
theorem beginCallArgs_of_noByval {m : Module} (hbv : NoByval m) : BeginCallArgs pick m := by
  intro _ A fn ρ c h hcr hin
  -- the call: of a declaration, with `@h` as its third argument, which carries no attribute
  unfold Module.createdFn? at hcr
  split at hcr
  case isFalse => cases hcr
  rename_i hic
  obtain ⟨d, hcal⟩ : ∃ d, c.callee = .external d := by
    unfold Module.isCreate at hic
    split at hic
    · exact ⟨_, by assumption⟩
    · cases hic
  have hall : ∀ a ∈ c.args, a.attrs.byval = none := by
    intro a ha
    simp only [Call.inFrag, Bool.and_eq_true] at hin
    have := List.all_eq_true.mp hin.1.2 a ha
    simp only [ParamAttrs.inFrag, Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    exact this.1
  obtain ⟨ty, aa, hk, haa⟩ : ∃ ty aa, c.args[2]? = some ⟨ty, .const (.func h), aa⟩ ∧
      aa.byval = none := by
    cases h2 : c.args[2]? with
    | none => rw [h2] at hcr; cases hcr
    | some arg =>
      rw [h2] at hcr
      simp only [Option.map_some] at hcr
      split at hcr
      · rename_i h' hv
        cases hcr
        obtain ⟨t, v, at'⟩ := arg
        have := hall _ (List.mem_of_getElem? h2)
        simp only at hv this
        injection hv with hv
        subst hv
        exact ⟨t, at', rfl, this⟩
      · cases hcr
  unfold beginCall
  rw [hcal]
  dsimp only
  refine HT.bind (ht_fa (fa_calleeResolve _ _ _ _) A) fun r => ?_
  rcases r with code | why
  · refine HT.bind (ht_fa (fa_codeTy _ _) A) fun fty => ?_
    refine HT.bind (Q := fun ps s => s.addrs = A ∧ ∀ a ∈ ps, a.byval = none)
      (HT.and' (ht_fa (fa_paramAttrs _ _) A) (HT.of_rets (rets_paramAttrs hbv code))) fun ps => ?_
    intro o s l a s₁ ⟨hsA, hps⟩ hr
    revert o s l a s₁ hsA hr
    show HT (fun s : StG (GMem pick) => s.addrs = A) _ _
    have hps1 : ∀ a ∈ (if fty.varargs = true then varargSources fty.params.length ps c.args else ps),
        a.byval = none := by
      split
      · exact nb_varargSources hps _ hall
      · exact hps
    refine HT.bind (ht_fa (fa_retAttrs _ _) A) fun r => ?_
    split
    · refine HT.bind (Q := fun _ _ => False) (fun _ _ _ _ _ _ hr => by unfold unsupported at hr; cases hr)
        fun _ => HT.of_false
    · split
      · refine HT.bind HT.any fun _ => HT.bind HT.any fun _ => ?_
        exact fun _ _ _ _ _ _ hr => by unfold unsupported at hr; cases hr
      · refine HT.bind (ht_evalCallArgs A h _ _ _ _ _ _ ty aa hk haa ?_) fun args => ?_
        · split
          · obtain ⟨al, hal⟩ := byvalSiteAligns_getD (List.map (fun x => x.attrs) c.args)
              (if fty.varargs = true then varargSources fty.params.length ps c.args else ps) 2
            rw [hal]
            exact nb_getD hps1 2
          · exact nb_getD hps1 2
        · exact HT.of_rets_pre fun hok => Rets.bind fun _ => Rets.pure fun t ht => by
            cases ht; exact hok
  · refine HT.bind HT.any fun _ => HT.bind HT.any fun _ => ?_
    exact fun _ _ _ _ _ _ hr => by unfold unsupported at hr; cases hr

end Begin

/-! ## Why `atexit_keep` is not stated for every set-up

`CtlKind m (.init su)` holds for every set-up `su`, and the step at `.init su` runs `su` itself
(`initStep`, in `tstepT` and in `sstep`). The set-up
`do modify fun s => { s with atexit := { s.atexit with handlers := [x] } }; pure ct` registers a
handler and the step ends without a fault (`raiseDeferred` from a state with `deferWhy = none`), so
`s₁.atexit.handlers ≠ []`. The statement that holds (what `kind_init` and `atOk_keep`'s callers
use):
`CtlKind m c → (∀ su, c = .init su → ∃ f args, su = entrySetup m f args) →
  st₀.atexit.handlers = [] → StepCtl pick m i c st₀ fun _ s₁ => s₁.atexit.handlers = []`
(not proved here). -/


end LLVM2Lean.IR.ThreadWalk
