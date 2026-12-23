import LLVM2Lean.IR.Spec.Inst
import FVM.Core.Logic.Jumps
import FVM.Core.Machine.Compress

/-!
# The block view of a function (docs: program logic, "The block view")

**`Module.call_fn`**: the semantics' call of a defined function, `callBig (sem cfg m)`, is the
jumps-as-exceptions loop of `FVM.Core.Logic.Jumps` over its blocks:

```
Module.call cfg m ⟨.fn f, args, tys, site⟩ =
  enterFn cfg m f args site >>= fun ρ => runBM (fnBody cfg m (Module.call cfg m) f fn) (0, ρ)
```

`fnBody … (l, ρ) : BM Label Env M Ret` runs block `l` from its entry in the environment `ρ`,
direct style: its instructions (`stepI`; calls inline through the given meaning of calls), then its
terminator (`termB`), where a jump throws `(target, target environment)` and `ret` returns. This is
the block-by-block big step, jumps as exceptions, on the real `sem` (with frame ownership in `Mem`,
the jump payload is `(label, env)`). `init_iter_fn` states it at any
approximant of the meaning of calls, the step of fixpoint induction (`Own/CallOfBody.lean`).

The proof: compression of the per-instruction frame loop `iter (bigStep (sem cfg m) call)` past
mid-block frames (`iter_comp`) is the block body (`comp_insts`, one case per instruction kind, and
`comp_term`, one per terminator); block entries embed into frames (`iter_embed`). A running frame
has `site = default` (`takeJump` and the resumption after a `call` reset it), so a block entry is
the frame `entry f (l, ρ)`.

**Specs for `vcgen`.** The body's definitions unfold by their equations (`attribute [spec]`), with
every instruction constructor listed (`stepI`) so the equations are unconditional, and the syntax
read off constructors (`Spec.blockB_mk` on `Block.mk`, `Spec.jumpB_mk` on `Jump.mk`, the call's
fields in `stepI`): a spec matches a literal, never a projection of one. A function proof is one
cut map over block entries, one walk per block, and the Core's `SemM.runBM_partial_entry`.
The ends of a call and of a function (`byval` copies, `dead_on_*` memory: `argAtExit`, `exitParams`,
the one rule of `Sem/Frame.lean`) are guarded by tests the LLVM simplification set decides on a
literal (`ParamAttrs.plain`, `retBad`), so they vanish on attributes without them
(`Spec.checkReturnedArgs_cons`, `Spec.leaveU_ret`).
-/

open Lean.Order Std.WP

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-! ## The block monad of a function

`BMl := BM Label Env M`: a block returns the function's result (`Ret`) or jumps to a label with
the target's whole environment. The body below is `fnStep`/`fnResume` written direct style for
one function `fn`, with calls inline through `call`. -/

section
variable [Who]

/-- The LLVM block monad. -/
abbrev BMl := BM Label Env M

end

section Body

section
variable [Who]

/-- A jump from scope `ρ` (`takeJump`): the target's environment, thrown. -/
def jumpB {α : Type} (fn : Func) (ρ : Env) (vis push : List Val) (j : Jump) : BMl α := do
  let tgt ← liftM (fn.block? j.target)
  let args ← liftM (Opd.evalList (ρ ++ vis.toArray) j.args)
  jump j.target (Env.jump ρ tgt.inherit (push ++ args))

/-- `leave`'s checks and the frame pop, without the step result. -/
def leaveU (fn : Func) (ρ : Env) (r : Ret) : M Unit := do
  vaExit fn
  match r with
  | .unwind _ =>
    if fn.attrs.nounwind then ub "unwinding out of a nounwind function"
    exitParams true true (ρ[·]?) fn.paramAttrs 0
    popFrame
  | .ret v =>
    if fn.attrs.noreturn then ub "return from a noreturn function"
    exitParams true false (ρ[·]?) fn.paramAttrs 0
    (if capRestr fn.paramAttrs && v.argRooted then (do
      if (← get).retCaptured v then ub retCapturedWhy) else pure () : M Unit)
    popFrame
    (if (fn.outerWhy? ρ v).isSome then (do
      if (← get).active.isEmpty then unsupported ((fn.outerWhy? ρ v).getD "")) else pure () :
      M Unit)

end

section
variable {w : Who}

theorem leave_eq (fn : Func) (ρ : Env) (r : Ret) :
    leave fn ρ r = leaveU fn ρ r >>= fun _ => pure (.inr (.inl r)) := by
  cases r with
  | unwind e => simp only [leave, leaveU]; split <;> simp
  | ret v => simp only [leave, leaveU]; split <;> simp

end

section
variable [Who]

/-- Leave the function with `r`. -/
def leaveB (fn : Func) (ρ : Env) (r : Ret) : BMl Ret := do
  liftM (leaveU fn ρ r)
  pure r

/-- A callee's result back into the calling block (`fnResume` on a `call` instruction `c` with
checked arguments `vs`, whose callee's return attributes are `cra` and its claims about its result
`late`, in a frame whose scope is `ρ`, the call's `byval` copies charged `n` bytes): the charge
given back, then the value to bind, after the result's checks and the callee's claims
(`callResult`), or the function's own result when the callee unwinds. -/
def resumeI (fn : Func) (ρ : Env) (c : Call) (cra : ParamAttrs) (vs : List Val)
    (late : CalleeLate) (tl : Bool) (n : Nat) (r : Ret) : M (Val ⊕ Ret) := do
  releaseCopies n
  if tl then hideFrame fn ρ false
  match r with
  | .ret v => do return .inl (← callResult c cra vs v late)
  | .unwind e => do
    if c.attrs.nounwind then ub "a nounwind call unwound"
    unwindArgs c.args vs
    unwindCopies c.args vs
    vaExit fn
    if fn.attrs.nounwind then ub "unwinding out of a nounwind function"
    exitParams true true (ρ[·]?) fn.paramAttrs 0
    popFrame
    return .inr (.unwind e)

/-- A callee's result into an `invoke` whose `byval` copies were charged `n` bytes: the charge
given back, then the normal edge after the result's checks and the callee's claims (`late`), or the landing pad the personality selects (`padFor`), or
unwinding on past the frame. -/
def resumeInvoke (m : Module) (fn : Func) (ρ : Env) (c : Call) (cra : ParamAttrs)
    (vs : List Val) (late : CalleeLate) (normal unwind : Jump) (n : Nat) (r : Ret) : BMl Ret := do
  liftM (releaseCopies n : M Unit)
  match r with
  | .ret v => do
    let w ← liftM (callResult c cra vs v late)
    jumpB fn ρ [w] [] normal
  | .unwind e => do
    if c.attrs.nounwind then liftM (ub "a nounwind call unwound" : M Unit)
    liftM (unwindArgs c.args vs)
    let pad ← liftM (padFor m fn (.invoke normal unwind) e)
    liftM (unwindCopies c.args vs)
    match pad with
    | some (j, e') => jumpB fn ρ [] [e'] j
    | none => do
      liftM (vaExit fn : M Unit)
      if fn.attrs.nounwind then liftM (ub "unwinding out of a nounwind function" : M Unit)
      liftM (do
        exitParams true true (ρ[·]?) fn.paramAttrs 0
        popFrame : M Unit)
      pure (.unwind e)

/-- A terminator, direct style. -/
def termB (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (ρ : Env) : Term → BMl Ret
  | .br j => jumpB fn ρ [] [] j
  | .condBr c t e => do
    let cv ← liftM (do (← c.eval ρ).asCond 1 "br on poison" : M (BitVec 1))
    if cv == 1#1 then jumpB fn ρ [] [] t else jumpB fn ρ [] [] e
  | .switch w c dflt cases => do
    let cv ← liftM (do (← c.eval ρ).asCond w "switch on poison" : M (BitVec w))
    match cases.find? (·.1 == cv) with
    | some p => jumpB fn ρ [] [] p.2
    | none => jumpB fn ρ [] [] dflt
  | .ret none => leaveB fn ρ (.ret .unit)
  | .ret (some o) => do
    let v ← liftM (do checkAttrs s!"return value of @{fn.name}" fn.retAttrs (← o.eval ρ) : M Val)
    leaveB fn ρ (.ret v)
  | .unreachable => liftM (ub "unreachable")
  | .resume e => do
    let e ← liftM (e.eval ρ)
    liftM (Eh.checkResume e)
    leaveB fn ρ (.unwind e)
  | .indirectbr a targets => do
    match ← liftM (do (← a.eval ρ).asPtr : M PPtr) with
    | .val q =>
      match (← liftM getAddrs).codeAt q with
      | some (.block f' l') =>
        if f' ≠ f then liftM (ub "indirectbr to a block of another function") else
        match targets.find? (·.target == l') with
        | some j => jumpB fn ρ [] [] j
        | none => liftM (ub "indirectbr to a block not in its target list")
      | _ => liftM (ub "indirectbr through a pointer that is not a block address")
    | .noprov x .. =>
      match (← liftM (get : M St)).codePtrsAt x with
      | some [] => liftM (ub "indirectbr on a pointer without provenance at no block address")
      | some [p'] =>
        match (← liftM getAddrs).codeAt p' with
        | some (.block f' l') =>
          if f' ≠ f then liftM (ub "indirectbr to a block of another function") else
          match targets.find? (·.target == l') with
          | some j => jumpB fn ρ [] [] j
          | none => liftM (ub "indirectbr to a block not in its target list")
        | _ => liftM (ub "indirectbr through a pointer that is not a block address")
      | some _ => liftM (unsupported "indirectbr on a pointer without provenance at the address of \
          two blocks of code")
      | none => liftM (unsupported "indirectbr on a pointer without provenance where the state does \
          not see every block")
    | .poison => liftM (ub "indirectbr on a poison pointer")
  | .invoke c normal unwind => do
    match ← liftM (beginCall cfg m fn ρ c) with
    | .inr v => jumpB fn ρ [v] [] normal
    | .inl ⟨code, vs, tys, site⟩ => do
      let cra ← liftM (CallTarget.retAttrs m ⟨code, vs, tys, site⟩)
      let r ← liftM (call ⟨code, vs, tys, site⟩)
      resumeInvoke m fn ρ c cra vs (CalleeLate.of m vs c.retAttrs.noalias code) normal unwind
        (c.copyCharge cfg) r

/-- A non-call, non-`alloca` instruction, then the continuation; `fp` is `SemCfg.fp`, `sl` the
instruction's slice (`Inst.i2pSlice`: nothing but for an `inttoptr`). -/
def execK (fp : FpCfg) (tgt : Target) (ρ : Env) (i : Inst) (k : Val → BMl Ret)
    (sl : I2PSlice := {}) : BMl Ret := do
  let v ← liftM (i.exec ρ [] fp sl tgt)
  k v

/-- A `load` or `store`: the effect check against the active functions' `memory(...)`
(`checkInstEffect`), then the instruction under the check's mask (the bytes a `load` reads as
poison, the unmarked `initializes` bytes included), `poisonInits` of those bytes (nothing written),
the `nosync` check of module `m` (`nosyncLate`), and the continuation. -/
def execMemK (fp : FpCfg) (m : Module) (ρ : Env) (i : Inst) (k : Val → BMl Ret) : BMl Ret := do
  let (ur, pz) ← liftM (checkInstEffect ρ i)
  let v ← liftM (i.exec ρ ur fp {} m.target)
  liftM (poisonInits pz)
  liftM (nosyncLate m i : M Unit)
  k v

/-- A `cmpxchg`: as `execMemK`, with the effect check of its write after the instruction, when it
succeeded (`checkCasWrite`), before `poisonInits`. -/
def execCasK (fp : FpCfg) (m : Module) (ρ : Env) (i : Inst) (k : Val → BMl Ret) : BMl Ret := do
  let (ur, pz) ← liftM (checkInstEffect ρ i)
  let v ← liftM (i.exec ρ ur fp {} m.target)
  liftM (checkCasWrite ρ i v)
  liftM (poisonInits pz)
  liftM (nosyncLate m i : M Unit)
  k v

/-- One instruction of function `f` (`fn`), block `l`, in scope `ρ`, then the continuation `k`
with its value: a call runs inline through `call` (an unwinding callee ends the function), an
`alloca` charges the stack. Every constructor is listed, so each has an unconditional equation
(`vcgen` unfolds it on a literal instruction). -/
def stepI (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (_f : FnId) (fn : Func)
    (l : Label) (ρ : Env) (k : Val → BMl Ret) : Inst → BMl Ret
  | .call ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ => do
    match ← liftM (beginCall cfg m fn ρ ⟨callee, fty, args, attrs, ra, tk, md, cc⟩) with
    | .inr v => k v
    | .inl ⟨code, vs, tys, site⟩ => do
      let tl := tk == .tail || tk == .musttail
      if tl then liftM (hideFrame fn ρ true)
      let cra ← liftM (CallTarget.retAttrs m ⟨code, vs, tys, site⟩)
      let r ← liftM (call ⟨code, vs, tys, site⟩)
      match ← liftM (resumeI fn ρ ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cra vs
          (CalleeLate.of m vs ra.noalias code) tl
          (Call.copyCharge ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cfg)
          r) with
      | .inl v => k v
      | .inr r => pure r
  | .alloca ty cw count al sd => do
    let v ← liftM (allocaStep cfg ρ (allocaStatic l count) sd ty cw count al)
    k v
  | .bin op fl w a b n => execK cfg.fp m.target ρ (.bin op fl w a b n) k
  | .icmp p ss t a b => execK cfg.fp m.target ρ (.icmp p ss t a b) k
  | .cast op fl src dst a =>
    execK cfg.fp m.target ρ (.cast op fl src dst a) k ((Inst.cast op fl src dst a).i2pSlice fn l)
  | .fbin op fl f a b cs => execK cfg.fp m.target ρ (.fbin op fl f a b cs) k
  | .fneg fl f a => execK cfg.fp m.target ρ (.fneg fl f a) k
  | .fcmp p fl f a b => execK cfg.fp m.target ρ (.fcmp p fl f a b) k
  | .fcast op fl nn src dst a => execK cfg.fp m.target ρ (.fcast op fl nn src dst a) k
  | .select ct t c a b => execK cfg.fp m.target ρ (.select ct t c a b) k
  | .freeze t a => execK cfg.fp m.target ρ (.freeze t a) k
  | .extractValue t a is => execK cfg.fp m.target ρ (.extractValue t a is) k
  | .insertValue t a et v is => execK cfg.fp m.target ρ (.insertValue t a et v is) k
  | .extractElement t v iw idx => execK cfg.fp m.target ρ (.extractElement t v iw idx) k
  | .insertElement t v e iw idx => execK cfg.fp m.target ρ (.insertElement t v e iw idx) k
  | .shuffleVector t a b mask => execK cfg.fp m.target ρ (.shuffleVector t a b mask) k
  | .bitextract t bt s o => execK cfg.fp m.target ρ (.bitextract t bt s o) k
  | .bitinsert bt t b v o => execK cfg.fp m.target ρ (.bitinsert bt t b v o) k
  | .load t p al vol md ao sp => execMemK cfg.fp m ρ (.load t p al vol md ao sp) k
  | .store t v p al vol ao sp => execMemK cfg.fp m ρ (.store t v p al vol ao sp) k
  | .cmpxchg t p c n al w vol s f sc sp =>
    execCasK cfg.fp m ρ (.cmpxchg t p c n al w vol s f sc sp) k
  | .atomicrmw op t p v al vol ao sp => execMemK cfg.fp m ρ (.atomicrmw op t p v al vol ao sp) k
  | .fence ao => execMemK cfg.fp m ρ (.fence ao) k
  | .gep fl t base idxs as => execK cfg.fp m.target ρ (.gep fl t base idxs as) k

/-- The rest of a block (label `l`, terminator `t`) of function `f` (`fn`) from the instructions
`is`, in scope `ρ`, direct style: calls inline through `call`, then the terminator. -/
def instsB (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (l : Label) (t : Term) : Env → List Inst → BMl Ret
  | ρ, [] => termB cfg m call f fn ρ t
  | ρ, i :: is => stepI cfg m call f fn l ρ (fun v => instsB cfg m call f fn l t (ρ.push v) is) i

/-- Block `b` (label `l`) of function `f`, from its entry in scope `ρ`. -/
def blockB (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (l : Label) (b : Block) (ρ : Env) : BMl Ret :=
  instsB cfg m call f fn l b.term ρ b.insts

/-- **The body of function `f`** as a block function for `runBM`: the block at the jump's label,
run from its entry in the jump's environment. -/
def fnBody (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func) :
    Label × Env → BMl Ret
  | (l, ρ) => do
    let b ← liftM (fn.block? l)
    blockB cfg m call f fn l b ρ

end

end Body

/-! ## The compressed frame step is the block body -/

section
variable [Who]

/-- Mid-block frames: the frames compression runs past (a block is entered at
`pc = 0`; docs: semantics, "A jump enters its basic block at the start"). -/
def Mid : CallFrame → Bool
  | .fn fr => fr.pc != 0
  | .env _ => false

end

section
variable {w : Who}

@[simp] theorem Mid_fn (fr : FnFrame) : Mid (.fn fr) = (fr.pc != 0) := rfl
@[simp] theorem Mid_env (e : EnvFrame) : Mid (.env e) = false := rfl

end

section
variable [Who]

/-- The frame a jump enters: function `f`, block `j.1`, environment `j.2`, at `pc = 0`. -/
def entry (f : FnId) (j : Label × Env) : CallFrame :=
  .fn { fn := f, blk := j.1, pc := 0, env := j.2 }

/-- A block result as a frame-loop result: a jump enters its target, a return returns. -/
def toStep (f : FnId) (x : (Label × Env) ⊕ Ret) : CallFrame ⊕ Ret := Sum.map (entry f) id x

end

section Compress
variable {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}

section
variable {w : Who}

theorem func?_of (hf : m.funcs[f]? = some fn) : m.func? f = pure fn := by
  simp [Module.func?, hf]

theorem block?_of {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) : fn.block? l = pure b := by
  simp [Func.block?, hb]

/-- A jump: `takeJump` from a running frame of `f` is the thrown jump entered. -/
theorem jumpB_step (fr : FnFrame) (hfr : fr.fn = f) (ρ : Env) (vis push : List Val) (j : Jump) :
    (blockStep (jumpB fn ρ vis push j : BMl Ret) >>= fun x => pure (toStep f x)) =
      (takeJump fn fr ρ vis push j >>= fun c => pure (.inl c)) := by
  simp only [jumpB, takeJump, blockStep_lift_bind, blockStep_jump, bind_assoc, pure_bind]
  congr 1; funext tgt; congr 1; funext args
  subst hfr; rfl

theorem leaveB_step (ρ : Env) (r : Ret) :
    (blockStep (leaveB fn ρ r) >>= fun x => pure (toStep f x)) =
      (leaveU fn ρ r >>= fun _ => pure (.inr r)) := by
  simp only [leaveB, blockStep_lift_bind, blockStep_pure, bind_assoc, pure_bind]
  rfl

@[simp] theorem blockStep_map_lift {α R : Type} (g : α → R) (x : M α) :
    blockStep (g <$> liftM x : BMl R) = (fun a => .inr (g a)) <$> x := by
  simp [blockStep, liftM, monadLift, MonadLift.monadLift, ExceptT.run_map, Except.map, jumpOrRet]

@[simp] theorem padFor_inst (m : Module) (fn : Func) (e : Val) :
    padFor m fn .inst e = pure none := rfl

@[simp] theorem sem_resume_fn (cfg : SemCfg) (m : Module) (fr : FnFrame) (r : Ret) :
    (sem cfg m).resume (.fn fr) r = fnResume m fr r := rfl

end

section
variable [Who]

/-- The frame of `f` at block `l`, instruction `pc`, scope `ρ`, running. -/
abbrev runFr (f : FnId) (l : Label) (pc : Nat) (ρ : Env) : FnFrame :=
  { fn := f, blk := l, pc, env := ρ }

end

section
variable {w : Who}

/-- **A terminator**: the frame step at the end of a block stops compression and is
the terminator's block body. -/
theorem comp_term (hf : m.funcs[f]? = some fn) {l : Label} {b : Block} (hb : fn.blocks[l]? = some b)
    {pc : Nat} (ρ : Env) (hpc : b.insts[pc]? = none) (K : CallFrame → M (CallFrame ⊕ Ret)) :
    (bigStep (sem cfg m) call (.fn (runFr f l pc ρ)) >>= compK Mid K) =
      (blockStep (termB cfg m call f fn ρ b.term) >>= fun x => pure (toStep f x)) := by
  simp only [bigStep]
  show (fnStep cfg m (runFr f l pc ρ) >>= _) >>= _ = _
  simp only [fnStep, func?_of hf, block?_of hb, pure_bind, hpc]
  cases ht : b.term with
  | ret v => cases v <;> simp [termB, bigK, compK, toStep, leave_eq, leaveB]
  | condBr c t e =>
    simp only [termB, blockStep_lift_bind, bind_assoc]
    congr 1; funext x; congr 1; funext cv
    split <;> simp [jumpB, takeJump, bigK, compK, toStep, entry, *]
  | switch w c dflt cases =>
    simp only [termB, blockStep_lift_bind, bind_assoc]
    congr 1; funext x; congr 1; funext cv
    cases hfind : cases.find? (·.1 == cv) <;> simp [jumpB, takeJump, bigK, compK, toStep, entry]
  | invoke c n u =>
    simp [termB, jumpB, takeJump, bigK, toStep]
    congr 1; funext x
    cases x with
    | inr v => simp [entry]
    | inl tgt =>
      simp [resumeInvoke, sem, fnResume, func?_of hf]
      congr 1; funext cra
      congr 1; funext r
      cases r with
      | ret v => simp [jumpB, takeJump, entry]
      | unwind e =>
        simp only
        split
        · simp
        · simp only [blockStep_lift_bind, bind_assoc, map_bind]
          congr 1; funext u₀
          congr 1; funext u₁
          congr 1; funext pe
          congr 1; funext u
          cases pe with
          | some p =>
            obtain ⟨j, e'⟩ := p
            simp [jumpB, takeJump, entry]
          | none => dsimp only; split <;> simp
  | indirectbr a targets =>
    simp [termB]
    congr 1; funext x; congr 1; funext p
    cases p with
    | val q =>
      simp only [blockStep_lift_bind, bind_assoc, map_bind]
      congr 1; funext A
      cases hc : A.codeAt q with
      | none => simp
      | some code =>
        cases code with
        | block f' l' =>
          by_cases hf' : f' = f
          · cases hfind : targets.find? (·.target == l') <;>
              simp [hf', hfind, jumpB, takeJump, compK, toStep, entry]
          · simp [hf']
        | _ => simp
    | noprov x r sl =>
      simp only [blockStep_lift_bind, bind_assoc, map_bind]
      congr 1; funext st
      rcases hps : st.codePtrsAt x with _ | _ | ⟨p', _ | ⟨p'', ps⟩⟩
      · rfl
      · simp
      · simp only [blockStep_lift_bind, bind_assoc, map_bind]
        congr 1; funext A
        cases hc : A.codeAt p' with
        | none => simp
        | some code =>
          cases code with
          | block f' l' =>
            by_cases hf' : f' = f
            · cases hfind : targets.find? (·.target == l') <;>
                simp [hf', hfind, jumpB, takeJump, compK, toStep, entry]
            · simp [hf']
          | _ => simp
      · rfl
    | poison => simp
  | _ => simp [termB, jumpB, takeJump, bigK, compK, toStep, entry, leave_eq, leaveB]

/-- **The rest of a block**: compression of the frame loop from a running frame at
`pc` is the block body of the instructions from `pc` on (one case per
instruction kind, induction on the remaining instructions; docs: semantics, "A jump enters its basic
block at the start"). -/
theorem comp_insts (hf : m.funcs[f]? = some fn) {l : Label} {b : Block}
    (hb : fn.blocks[l]? = some b) :
    ∀ (is : List Inst) (pc : Nat) (ρ : Env), b.insts.drop pc = is →
      comp Mid (bigStep (sem cfg m) call) (.fn (runFr f l pc ρ)) =
        (blockStep (instsB cfg m call f fn l b.term ρ is) >>= fun x => pure (toStep f x)) := by
  intro is
  induction is with
  | nil =>
    intro pc ρ hd
    have hpc : b.insts[pc]? = none := by
      rw [List.getElem?_eq_none_iff]; exact List.drop_eq_nil_iff.mp hd
    rw [comp_unfold, comp_term hf hb ρ hpc]
    rfl
  | cons i is ih =>
    intro pc ρ hd
    have hlt : pc < b.insts.length := by
      have := congrArg List.length hd; simp at this; omega
    have hpc : b.insts[pc]? = some i := by
      rw [← List.getElem_cons_drop hlt] at hd
      rw [List.getElem?_eq_getElem hlt]; exact congrArg some (List.cons.inj hd).1
    have hd' : b.insts.drop (pc + 1) = is := by
      rw [← List.getElem_cons_drop hlt] at hd; exact (List.cons.inj hd).2
    have ih' := fun ρ => ih (pc + 1) ρ hd'
    rw [comp_unfold]
    simp only [bigStep]
    show (fnStep cfg m (runFr f l pc ρ) >>= _) >>= _ = _
    simp only [fnStep, func?_of hf, block?_of hb, pure_bind, hpc]
    cases i with
    | call c =>
      obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
      simp [instsB, stepI, bigK, toStep]
      congr 1; funext x
      cases x with
      | inr v => simp [ih', toStep]
      | inl tgt =>
        by_cases htl : (tk = .tail ∨ tk = .musttail)
        all_goals simp [htl, fnResume, resumeI, func?_of hf]
        · congr 1; funext u; congr 1; funext cra; congr 1; funext r; congr 1; funext u'
          cases r with
          | ret v => simp [ih', toStep]
          | unwind e => dsimp only; split <;> (try split) <;> simp
        · congr 1; funext cra; congr 1; funext r
          cases r with
          | ret v => simp [ih', toStep]
          | unwind e => dsimp only; split <;> (try split) <;> simp
    | alloca t cw count al sd => simp [instsB, stepI, bigK, compK, toStep, ih']
    | load | store | atomicrmw | fence =>
      simp [instsB, stepI, execMemK, checkCasWrite, bigK, compK, toStep, ih', Inst.i2pSlice]
    | cmpxchg => simp [instsB, stepI, execCasK, bigK, compK, toStep, ih', Inst.i2pSlice]
    | _ => simp [instsB, stepI, execK, checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?,
        bigK, compK, toStep, ih', Inst.i2pSlice]

/-- **A block entry**: one compressed step from a jump's target frame is the function body at
that jump, its jumps entered. -/
theorem comp_entry (hf : m.funcs[f]? = some fn) (j : Label × Env) :
    comp Mid (bigStep (sem cfg m) call) (entry f j) =
      (blockStep (fnBody cfg m call f fn j) >>= fun x => pure (Sum.map (entry f) id x)) := by
  obtain ⟨l, ρ⟩ := j
  cases hb : fn.blocks[l]? with
  | some b =>
    have h := comp_insts (w := w) (cfg := cfg) (call := call) hf hb b.insts 0 ρ rfl
    simp only [fnBody, blockB, block?_of hb, blockStep_lift_bind, pure_bind]
    exact h
  | none =>
    rw [comp_unfold]
    simp only [bigStep, entry]
    show (fnStep cfg m (runFr f l 0 ρ) >>= _) >>= _ = _
    have hb' : fn.block? l = throwIllFormed "jump: no such block" := by simp [Func.block?, hb]
    simp [fnStep, func?_of hf, hb', fnBody]

/-- **The function's frame loop is the `runBM` of its body**, from any block entry, for every
meaning `call` of calls: path compression (`iter_comp`), then the embedding of jumps into
frames (`iter_embed`). -/
theorem iter_entry (hf : m.funcs[f]? = some fn) (j : Label × Env) :
    iter (bigStep (sem cfg m) call) (entry f j) = runBM (fnBody cfg m call f fn) j := by
  rw [← iter_comp Mid (bigStep (sem cfg m) call)]
  exact iter_embed (entry f) _ (fun j => blockStep (fnBody cfg m call f fn j))
    (fun j => comp_entry hf j) j

end

end Compress

/-! ## The big-step call of a defined function -/

section
variable [Who]

/-- `initFn`'s setup of function `f` with `args` from a call site with attributes `site`: the
argument checks, the `norecurse` stack, the activation's limits and roots, the frame push, then the
entry block's environment. -/
def enterFn0 (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    M Env := do
  let fn ← m.func? f
  unless args.length = fn.ty.params.length do throwIllFormed "call: argument count"
  let args ← (args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs))).mapM
    fun (v, a) => checkAttrs "parameter" a.forEntry v
  enterActive m f
  pushAct (fn.attrs.meet site)
  let args ← bindRoots cfg (fn.attrs.meet site).mem fn.paramAttrs args
  memWrite (·.pushFrameB cfg f)
  return Env.jump #[] 0 args

/-- `vaInit`'s entry of the variadic function `f` (docs: calls, "Variable arguments"): the call's
extra arguments taken from the caller's activation, the areas' images prepared (a refused layout
when no call noted extra arguments), `enterFn0` on the fixed arguments, then the layout recorded. -/
def enterVa (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    M Env := do
  let fn ← m.func? f
  let pr ← match ← vaTakeCall with
    | none => pure (VaPrep.refused "llvm.va_start in a variadic definition entered without a call \
        instruction (from the environment): its variable arguments are not known")
    | some ins => vaPrep fn args ins
  let ρ ← enterFn0 cfg m f (args.take fn.ty.params.length) site
  modify fun s => s.setActs (Act.vaSetPrep pr s.acts)
  return ρ

/-- Entering function `f` from a call site with attributes `site` (`init`): the call-site
`norecurse` check, then `enterFn0`, or `enterVa` for a variadic function. -/
def enterFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    M Env := do
  if site.norecurse && !(← m.func? f).attrs.norecurse then
    unsupported "call-site norecurse on a call to a function that is not norecurse"
  if (← m.func? f).ty.varargs then enterVa cfg m f args site else enterFn0 cfg m f args site

end

section
variable {w : Who}

theorem initFn_eq (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    initFn cfg m f args site = (fun ρ => runFr f 0 0 ρ) <$> enterFn0 cfg m f args site := by
  simp only [initFn, enterFn0, map_bind]
  congr 1; funext fn
  split <;> simp

/-- A branch, then `k`: `k` after each arm. -/
theorem ite_bind_M {α β : Type} {c : Prop} [Decidable c] (x y : M α) (k : α → M β) :
    ((if c then x else y) >>= k) = if c then x >>= k else y >>= k := by
  split <;> rfl

theorem vaInit_eq (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    vaInit cfg m f args site = (fun ρ => runFr f 0 0 ρ) <$> enterVa cfg m f args site := by
  simp only [vaInit, enterVa, initFn_eq, map_eq_pure_bind, bind_assoc]
  congr 1; funext fn; congr 1; funext x
  split <;> simp only [bind_assoc, pure_bind]

theorem init_eq (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (tys : List Ty)
    (site : FnAttrs) :
    init cfg m ⟨.fn f, args, tys, site⟩ =
      (enterFn cfg m f args site >>= fun ρ => pure (.fn (runFr f 0 0 ρ))) := by
  simp only [init, enterFn, initFn_eq, vaInit_eq, map_eq_pure_bind, bind_assoc, pure_bind,
    ite_bind_M]

/-- **A call of a defined function, at any meaning of calls, is the `runBM` of its body** from
block 0 in the entry environment. With `call := Module.call cfg m` this is `Module.call_fn`;
with an approximant it is the step of `callBig`'s fixpoint induction (`rec_partial`). -/
theorem init_iter_fn (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) {f : FnId}
    {fn : Func} (hf : m.funcs[f]? = some fn) (args : List Val) (tys : List Ty) (site : FnAttrs) :
    ((sem cfg m).init ⟨.fn f, args, tys, site⟩ >>= iter (bigStep (sem cfg m) call)) =
      (enterFn cfg m f args site >>= fun ρ => runBM (fnBody cfg m call f fn) (0, ρ)) := by
  show (init cfg m ⟨.fn f, args, tys, site⟩ >>= _) = _
  rw [init_eq, bind_assoc]
  congr 1; funext ρ
  rw [pure_bind]
  exact iter_entry hf (0, ρ)

/-- **The block-by-block big step on the real semantics** (docs: program logic, "The block view"):
the semantics' call of a defined function is the jumps-as-exceptions loop over its blocks, callees
by `Module.call`. -/
theorem Module.call_fn (cfg : SemCfg) (m : Module) {f : FnId} {fn : Func}
    (hf : m.funcs[f]? = some fn) (args : List Val) (tys : List Ty) (site : FnAttrs) :
    Module.call cfg m ⟨.fn f, args, tys, site⟩ =
      (enterFn cfg m f args site >>= fun ρ =>
        runBM (fnBody cfg m (Module.call cfg m) f fn) (0, ρ)) := by
  rw [Module.call, callBig_unfold]
  exact init_iter_fn cfg m _ hf args tys site

end

end LLVM2Lean.IR

/-! ## Specs for `vcgen` on a block body

The body definitions unfold by their equations (`@[spec]` on a definition registers them), one per
instruction kind and one per terminator, so `vcgen` walks a literal block with no pre-pass. -/

namespace LLVM2Lean.IR
open FVM

attribute [spec] fnBody instsB stepI execK execMemK execCasK termB leaveB resumeI resumeInvoke
  Func.block? CalleeLate.why? CalleeLate.retdBad CalleeLate.of CalleeLate.norm returnedParams
  returnedArgsBad nosyncLate Inst.syncAtomic?
attribute [spec] poisonInits
  allocaStep allocaStatic

/-! ### The charge of a call's `byval` copies

A call charges its copies' bytes (`Call.copyCharge`) before it places them (`chargeCopies`, in
`evalCallArgs`) and gives them back when it ends (`releaseCopies`, first in `resumeI` and
`resumeInvoke`). The two specs below are keyed on the literal call, as `vcgen` meets them: each
tests whether a call-site argument is `byval` (`anyByval`, whose `cons` equation is stated on the
record's fields, so that the LLVM simplification set evaluates it on a literal call).
Without a copy the charging branch closes, so a call without `byval` gets no VC from them. -/

/-- Whether an argument of `as` is `byval` at the call site. -/
def anyByval : List Arg → Bool
  | [] => false
  | ⟨_, _, a⟩ :: as => a.byval.isSome || anyByval as

theorem anyByval_nil : anyByval [] = false := rfl

theorem anyByval_cons (t : Ty) (o : Opd) (nu nn wr na ro wo rn nf nfo ret dou dor : Bool)
    (al : Option Nat) (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool)
    (sr by_ : Option Ty) (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs)
    (nfc : Option (FTy × BitVec 10)) (as : List Arg) :
    anyByval (⟨t, o, ParamAttrs.mk nu nn wr na ro wo rn nf nfo ret dou dor al de dn cp cra r re sr by_
        ini dbn ab nfc⟩ :: as) = (by_.isSome || anyByval as) := rfl

theorem byvalBytes_foldl_of_anyByval (cost : FrameCost) : ∀ (as : List Arg) (k : Nat),
    anyByval as = false →
      (as.map (·.attrs)).foldl
        (fun n a => n + (a.byval.map fun t => cost.alloca true t.allocSize).getD 0) k = k
  | [], _, _ => rfl
  | ⟨_, _, a⟩ :: as, k, h => by
    cases hb : a.byval with
    | some _ => simp [anyByval, hb] at h
    | none =>
      simp only [anyByval, hb, Option.isSome_none, Bool.false_or] at h
      simp only [List.map_cons, List.foldl_cons, hb, Option.map_none, Option.getD_none,
        Nat.add_zero]
      exact byvalBytes_foldl_of_anyByval cost as k h

/-- A call none of whose call-site arguments is `byval` charges nothing. -/
theorem Call.copyCharge_of_anyByval {c : Call} (cfg : SemCfg) (h : anyByval c.args = false) :
    c.copyCharge cfg = 0 :=
  byvalBytes_foldl_of_anyByval cfg.cost c.args 0 h

section
variable {w : Who}

/-- Giving stack bytes back (`releaseCopies`): at `Mem` the memory's `uncharge`
(`stackWrite_uncharge`), as `Spec.memWriteM` gives it. -/
@[spec] theorem Spec.stackWriteUnchargeM (n : Nat) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (stackWrite (Stack.uncharge n))
      (fun o s h => wp (liftExcept (s.mem.uncharge n) >>= setMem) Q E o s h) Q E := by
  rw [stackWrite_uncharge]; exact Spec.memWriteM E _ Q

/-- No charge (an intrinsic's arguments). -/
@[spec high] theorem Spec.chargeCopies_zero (cfg : SemCfg) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) : Triple (chargeCopies cfg 0 : M Unit) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit)) rfl fun o s h hq => by rw [M.wp_pure]; exact hq

/-- Nothing to give back. -/
@[spec high] theorem Spec.releaseCopies_zero (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) : Triple (releaseCopies 0 : M Unit) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit)) rfl fun o s h hq => by rw [M.wp_pure]; exact hq

/-- **The charge of a literal call's copies**: none without a `byval` argument. -/
@[spec high] theorem Spec.chargeCopies_call (cfg : SemCfg) (callee : Callee) (fty : FnTy)
    (args : List Arg) (attrs : FnAttrs) (ra : ParamAttrs) (tk : TailKind) (md : ValMd)
    (cc : Option CallConv) (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (chargeCopies cfg (Call.copyCharge ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cfg))
      (wp (do
          if anyByval args then
            unless Call.copyCharge ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cfg = 0 do
              stackWrite (Stack.charge cfg.budget
                (Call.copyCharge ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cfg)) : M Unit) Q E)
      Q E := by
  apply triple_of_eq
  cases h : anyByval args
  · rw [Call.copyCharge_of_anyByval (c := ⟨callee, fty, args, attrs, ra, tk, md, cc⟩) cfg h]
    rfl
  · rfl

/-- **Giving back the charge of a literal call's copies**: nothing without a `byval` argument. -/
@[spec high] theorem Spec.releaseCopies_call (cfg : SemCfg) (callee : Callee) (fty : FnTy)
    (args : List Arg) (attrs : FnAttrs) (ra : ParamAttrs) (tk : TailKind) (md : ValMd)
    (cc : Option CallConv) (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (releaseCopies (Call.copyCharge ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cfg))
      (wp (do
          if anyByval args then
            unless Call.copyCharge ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cfg = 0 do
              stackWrite (Stack.uncharge
                (Call.copyCharge ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cfg)) : M Unit) Q E)
      Q E := by
  apply triple_of_eq
  cases h : anyByval args
  · rw [Call.copyCharge_of_anyByval (c := ⟨callee, fty, args, attrs, ra, tk, md, cc⟩) cfg h]
    rfl
  · rfl

end

section
variable {w : Who}

/-- A jump to a literal edge: the target's block (for its inherited prefix), the edge's values,
then the jump. -/
@[spec] theorem Spec.jumpB_mk {α : Type} (fn : Func) (ρ : Env) (vis push : List Val) (t : Label)
    (as : List Opd) (Q : α → SemM.Assn St Event)
    (E : ((Label × Env) → SemM.Assn St Event) × SemM.EPost Outcome St Event) :
    Triple (jumpB fn ρ vis push (Jump.mk t as))
      (wp (do
        let tgt ← liftM (fn.block? t)
        let args ← liftM (Opd.evalList (ρ ++ vis.toArray) as)
        jump t (Env.jump ρ tgt.inherit (push ++ args)) : BMl α) Q E) Q E :=
  ⟨PartialOrder.rel_refl⟩

@[spec] theorem Spec.evalList_nil (ρ : Env) (Q : List Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) : Triple (Opd.evalList ρ []) (Q []) Q E :=
  triple_of_eq_wp (y := (pure [] : M (List Val))) rfl fun o s h hq => by rw [M.wp_pure]; exact hq

@[spec] theorem Spec.evalList_cons (ρ : Env) (o : Opd) (os : List Opd)
    (Q : List Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (Opd.evalList ρ (o :: os))
      (wp (do let v ← o.eval ρ; let vs ← Opd.evalList ρ os; pure (v :: vs)) Q E) Q E :=
  triple_of_eq (by simp [Opd.evalList, List.mapM_cons]) Q E

/-- **A `tail` call** (Clang's `-O1` marks a call in tail position `tail`): `stepI` with the call's
`tail` flag decided. The flag `tk == .tail || tk == .musttail` reduces to `true || …`, which the
LLVM simplification set does not close, so unfolding `stepI` split both of its tests
(hiding the caller's frame before the call, revealing it after, `resumeI`) into four paths, two of
them contradictory, each with its own exit VCs. Keyed on the literal `.tail`, above the unfolding
of `stepI`. -/
@[spec high] theorem Spec.stepI_call_tail (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret)
    (f : FnId) (fn : Func) (l : Label) (ρ : Env) (k : Val → BMl Ret) (callee : Callee) (fty : FnTy)
    (args : List Arg) (attrs : FnAttrs) (ra : ParamAttrs) (md : ValMd) (cc : Option CallConv)
    (Q : Ret → SemM.Assn St Event)
    (E : ((Label × Env) → SemM.Assn St Event) × SemM.EPost Outcome St Event) :
    Triple (stepI cfg m call f fn l ρ k (.call ⟨callee, fty, args, attrs, ra, .tail, md, cc⟩))
      (wp (do
        match ← liftM (beginCall cfg m fn ρ ⟨callee, fty, args, attrs, ra, .tail, md, cc⟩) with
        | .inr v => k v
        | .inl ⟨code, vs, tys, site⟩ => do
          liftM (hideFrame fn ρ true)
          let cra ← liftM (CallTarget.retAttrs m ⟨code, vs, tys, site⟩)
          let r ← liftM (call ⟨code, vs, tys, site⟩)
          match ← liftM (resumeI fn ρ ⟨callee, fty, args, attrs, ra, .tail, md, cc⟩ cra vs
              (CalleeLate.of m vs ra.noalias code) true
              (Call.copyCharge ⟨callee, fty, args, attrs, ra, .tail, md, cc⟩ cfg) r) with
          | .inl v => k v
          | .inr r => pure r : BMl Ret) Q E) Q E :=
  ⟨PartialOrder.rel_refl⟩

/-- A literal block: its instructions and terminator, read off the constructor. -/
@[spec] theorem Spec.blockB_mk (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId)
    (fn : Func) (l : Label) (d : Option Label) (k : Nat) (ps : List Ty) (is : List Inst) (t : Term)
    (lp : Option LandingPad) (ρ : Env) (Q : Ret → SemM.Assn St Event)
    (E : ((Label × Env) → SemM.Assn St Event) × SemM.EPost Outcome St Event) :
    Triple (blockB cfg m call f fn l (Block.mk d k ps is t lp) ρ)
      (wp (instsB cfg m call f fn l t ρ is) Q E) Q E :=
  ⟨PartialOrder.rel_refl⟩

end

section
variable [Who]

/- `retViol` is in `IR/Sem/Step.lean`, whose `leave` reads it. -/

end

section
variable {w : Who}

theorem retViol_cons (t : FnTy) (ρ : Env) (v : Val) (a : ParamAttrs) (as : List ParamAttrs)
    (i : Nat) :
    retViol t ρ v (a :: as) i =
      ((a.returned && !isReturned t.params[i]? t.ret ρ[i]? v) || retViol t ρ v as (i + 1)) := rfl

theorem retViol_nil (t : FnTy) (ρ : Env) (v : Val) (i : Nat) : retViol t ρ v [] i = false := rfl

/-- `retViol_cons` stated on the constructor's fields, so that `vcgen`'s simplifier evaluates the
`returned` check on a literal function (as `retBad_cons`). -/
theorem retViol_cons_mk (t : FnTy) (ρ : Env) (v : Val)
    (nu nn wr na ro wo rn nf nfo ret dou dor : Bool) (al : Option Nat) (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool)
    (sr by_ : Option Ty) (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs)
    (nfc : Option (FTy × BitVec 10)) (as : List ParamAttrs) (i : Nat) :
    retViol t ρ v
      (ParamAttrs.mk nu nn wr na ro wo rn nf nfo ret dou dor al de dn cp cra r re sr by_ ini dbn ab nfc ::
        as) i =
      ((ret && !isReturned t.params[i]? t.ret ρ[i]? v) || retViol t ρ v as (i + 1)) := rfl

end

section
variable [Who]

/-- Whether `leaveU` with result `v` takes its slow path: a `returned` parameter that is not `v`
(`retViol`), or a `dead_on_return`/`dead_on_unwind`/`initializes` parameter (`exitParams`). By
recursion on the parameter attributes, its `cons` equation (`retBad_cons`) stated on the
constructor's fields, so that `vcgen`'s simplifier evaluates it on a literal function. -/
def retBad (t : FnTy) (ρ : Env) (v : Val) : List ParamAttrs → Nat → Bool
  | [], _ => false
  | a :: as, i =>
    (a.returned && !isReturned t.params[i]? t.ret ρ[i]? v) || a.deadOnReturn || a.deadOnUnwind ||
      !a.initializes.isEmpty || retBad t ρ v as (i + 1)

end

section
variable {w : Who}

theorem retBad_nil (t : FnTy) (ρ : Env) (v : Val) (i : Nat) : retBad t ρ v [] i = false := rfl
theorem retBad_cons (t : FnTy) (ρ : Env) (v : Val) (nu nn wr na ro wo rn nf nfo ret dou dor : Bool)
    (al : Option Nat) (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool)
    (sr by_ : Option Ty) (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs)
    (nfc : Option (FTy × BitVec 10)) (as : List ParamAttrs) (i : Nat) :
    retBad t ρ v
      (ParamAttrs.mk nu nn wr na ro wo rn nf nfo ret dou dor al de dn cp cra r re sr by_ ini dbn ab nfc ::
        as) i =
      ((ret && !isReturned t.params[i]? t.ret ρ[i]? v) || dor || dou || !ini.isEmpty ||
        retBad t ρ v as (i + 1)) := rfl

end

attribute [spec] exitParams poisonParam

section
variable {w : Who}

/-- The exit check of a function that is not variadic is nothing (`vaExit`). -/
theorem vaExit_of_novar {fn : Func} (h : fn.ty.varargs = false) : (vaExit fn : M Unit) = pure () := by
  simp only [vaExit, h, Bool.false_eq_true, ↓reduceIte]

theorem leaveU_ret_eq (fn : Func) (ρ : Env) (v : Val) (hva : fn.ty.varargs = false) :
    leaveU fn ρ (.ret v) =
      (if fn.attrs.noreturn then ub "return from a noreturn function"
        else (exitParams true false (ρ[·]?) fn.paramAttrs 0 >>= fun _ =>
          (if capRestr fn.paramAttrs && v.argRooted then (do
            if (← get).retCaptured v then ub retCapturedWhy) else pure () : M Unit) >>= fun _ =>
          popFrame >>= fun _ =>
          (if (fn.outerWhy? ρ v).isSome then (do
            if (← get).active.isEmpty then unsupported ((fn.outerWhy? ρ v).getD "")) else pure () :
            M Unit)) : M Unit) := by
  simp only [leaveU, vaExit_of_novar hva, pure_bind]
  split <;> simp

/-- Whether a function's exit answers its claims (`Func.outerWhy?`), as one Boolean the walk's
literal set decides on a literal function (`retViol`, `ParamAttrs.noalias_mk`). -/
theorem Func.outerWhy?_isSome (fn : Func) (ρ : Env) (v : Val) :
    (fn.outerWhy? ρ v).isSome =
      (retViol fn.ty ρ v fn.paramAttrs 0 || (fn.retAttrs.noalias && v.nonNullPtr)) := by
  unfold Func.outerWhy?
  cases retViol fn.ty ρ v fn.paramAttrs 0 <;> cases fn.retAttrs.noalias && v.nonNullPtr <;> rfl

theorem ParamAttrs.noalias_mk (nu nn wr na ro wo rn nf nfo rt dou dor : Bool) (al : Option Nat)
    (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool) (sr by_ : Option Ty)
    (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs) (nfc : Option (FTy × BitVec 10)) :
    (ParamAttrs.mk nu nn wr na ro wo rn nf nfo rt dou dor al de dn cp cra r re sr by_ ini dbn ab nfc).noalias =
      na := rfl

theorem retViol_of_retBad {t : FnTy} {ρ : Env} {v : Val} :
    ∀ {as : List ParamAttrs} {i : Nat}, retBad t ρ v as i = false → retViol t ρ v as i = false
  | [], _, _ => rfl
  | a :: as, i, h => by
    simp only [retBad, Bool.or_eq_false_iff] at h
    rw [retViol_cons, h.1.1.1.1, retViol_of_retBad h.2]; rfl

theorem leaveU_unwind_eq (fn : Func) (ρ : Env) (e : Val) (hva : fn.ty.varargs = false) :
    leaveU fn ρ (.unwind e) =
      (if fn.attrs.nounwind then ub "unwinding out of a nounwind function"
        else (exitParams true true (ρ[·]?) fn.paramAttrs 0 >>= fun _ => popFrame) : M Unit) := by
  simp only [leaveU, vaExit_of_novar hva, pure_bind]
  split <;> simp

/-- `exitParams` is a no-op on parameters without `dead_on_*` and `initializes` (`retBad` false). -/
theorem exitParams_quiet {t : FnTy} {ρ : Env} {v : Val} (u : Bool) :
    ∀ {as : List ParamAttrs} {i : Nat}, retBad t ρ v as i = false →
      exitParams true u (ρ[·]?) as i = pure ()
  | [], _, _ => rfl
  | a :: as, i, h => by
    simp only [retBad, Bool.or_eq_false_iff] at h
    obtain ⟨⟨⟨⟨-, hr⟩, hu⟩, hi⟩, hs⟩ := h
    simp only [exitParams, hr, hu, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hi,
      Bool.and_false, exitParams_quiet u hs]

/-- **Leaving the function** (`ret`, `resume`) on a literal function: the attribute checks, then
the frame pop. On the slow path (`retBad`: a `returned` parameter whose value differs from the
result, `isReturned`, or a `dead_on_return`, `dead_on_unwind` or `initializes` parameter; or a
non-null result marked `noalias`, or a result with an `arg` root), the parameters' ends (`exitParams` on the literal parameter
list: `dead_on_*` memory poisoned, `initializes` shadows finalized), the check of a result that
carries an `arg` root (`Val.argRooted`) against the activation's `captures` (`StG.retCaptured`),
the pop, then the claims a caller outside the module does not judge (`Func.outerWhy?`, with no
defined function left below).
A `returned` parameter keeps the fast path unless it differs from the result. Stated on a function
that is not variadic, whose exit checks no `va_list` (`vaExit`). -/
@[spec] theorem Spec.leaveU_ret (n : String) (ps : List Ty) (rt : Ty) (pa : List ParamAttrs)
    (ra : ParamAttrs) (fa : FnAttrs) (cc : Option CallConv) (p : Option Const) (bs : Array Block)
    (dl : Nat) (ρ : Env) (v : Val) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (leaveU ⟨⟨n, ⟨ps, rt, false⟩, pa, ra, fa, cc⟩, p, bs, dl⟩ ρ (.ret v))
      (wp (if fa.noreturn then ub "return from a noreturn function"
        else if retBad ⟨ps, rt, false⟩ ρ v pa 0 || (ra.noalias && v.nonNullPtr) || (capRestr pa && v.argRooted) then
          (exitParams true false (ρ[·]?) pa 0 >>= fun _ =>
            (if capRestr pa && v.argRooted then (do
              if (← get).retCaptured v then ub retCapturedWhy) else pure () : M Unit) >>= fun _ =>
            popFrame >>= fun _ =>
            (if retViol ⟨ps, rt, false⟩ ρ v pa 0 || (ra.noalias && v.nonNullPtr) then (do
              if (← get).active.isEmpty then
                unsupported
                  ((Func.outerWhy? ⟨⟨n, ⟨ps, rt, false⟩, pa, ra, fa, cc⟩, p, bs, dl⟩ ρ v).getD ""))
              else pure () : M Unit))
        else popFrame : M Unit) Q E) Q E := by
  apply triple_of_eq
  rw [leaveU_ret_eq _ _ _ rfl]
  show _ = (if fa.noreturn then _ else _)
  split
  · rfl
  · rw [Func.outerWhy?_isSome]
    cases h : retBad ⟨ps, rt, false⟩ ρ v pa 0 || (ra.noalias && v.nonNullPtr) || (capRestr pa && v.argRooted)
    · simp only [Bool.or_eq_false_iff] at h
      simp only [exitParams_quiet false h.1.1, h.1.2, h.2, retViol_of_retBad h.1.1, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte, pure_bind, bind_pure_unit]
    · rfl

@[spec] theorem Spec.leaveU_unwind (n : String) (ps : List Ty) (rt : Ty) (pa : List ParamAttrs)
    (ra : ParamAttrs) (fa : FnAttrs) (cc : Option CallConv) (p : Option Const) (bs : Array Block)
    (dl : Nat) (ρ : Env) (e : Val) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (leaveU ⟨⟨n, ⟨ps, rt, false⟩, pa, ra, fa, cc⟩, p, bs, dl⟩ ρ (.unwind e))
      (wp (if fa.nounwind then ub "unwinding out of a nounwind function"
           else if retBad ⟨ps, rt, false⟩ ρ .unit pa 0 then
             (exitParams true true (ρ[·]?) pa 0 >>= fun _ => popFrame)
           else popFrame : M Unit)
        Q E) Q E := by
  apply triple_of_eq
  rw [leaveU_unwind_eq _ _ _ rfl]
  show _ = (if fa.nounwind then _ else _)
  split
  · rfl
  · cases h : retBad ⟨ps, rt, false⟩ ρ .unit pa 0
    · simp only [exitParams_quiet true h, Bool.false_eq_true, ↓reduceIte, pure_bind]
    · rfl

end

/-- **The exit check of a function that is not variadic** (`vaExit`): nothing, on a literal
function (`resumeI`'s and `resumeInvoke`'s unwinding past the frame). -/
@[spec] theorem Spec.vaExit_novar (n : String) (ps : List Ty) (rt : Ty) (pa : List ParamAttrs)
    (ra : ParamAttrs) (fa : FnAttrs) (cc : Option CallConv) (p : Option Const) (bs : Array Block)
    (dl : Nat) (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (vaExit ⟨⟨n, ⟨ps, rt, false⟩, pa, ra, fa, cc⟩, p, bs, dl⟩ : M Unit) (Q ()) Q E :=
  triple_of_eq_wp (vaExit_of_novar rfl) fun o s h hq => by rw [M.wp_pure]; exact hq

attribute [spec] poisonArg freeCopy argAtExit poisonDead

/-! ## Boundary checks on integers (`checkAttrsAll`, `evalCallArgs`) -/

section
variable {w : Who}

/-- A `plain` attribute record (`Spec/Inst.lean`) checks nothing but `noundef`. -/
theorem ParamAttrs.of_plain {a : ParamAttrs} (ha : a.plain = true) :
    a.unchecked = none ∧ a.deref = 0 ∧ a.derefOrNull = 0 ∧ a.range = none ∧ a.rangeEmpty = false ∧
      a.nonnull = false ∧ a.align = none := by
  obtain ⟨nu, nn, wr, na, ro, wo, rn, nf, nfo, ret, dou, dor, al, de, dn, cp, cra, r, re, sr, by_, ini, dbn,
    ab, nfc⟩ := a
  simp only [ParamAttrs.plain, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq, List.isEmpty_iff, Bool.or_eq_false_iff, and_assoc] at ha
  rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A `plain` record has no `nofpclass`, so the boundary check's `Val.noFPClass` is the value. -/
theorem ParamAttrs.nofpclass_of_plain {a : ParamAttrs} (ha : a.plain = true) :
    a.nofpclass = none := by
  simp only [ParamAttrs.plain, Bool.and_eq_true, Option.isNone_iff_eq_none] at ha
  exact ha.2

theorem ParamAttrs.byval_of_plain {a : ParamAttrs} (ha : a.plain = true) : a.byval = none := by
  obtain ⟨nu, nn, wr, na, ro, wo, rn, nf, nfo, ret, dou, dor, al, de, dn, cp, cra, r, re, sr, by_, ini, dbn⟩ := a
  simp only [ParamAttrs.plain, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq, List.isEmpty_iff, Bool.or_eq_false_iff, and_assoc] at ha
  exact ha.1

theorem forIn_plain_yield (f : ParamAttrs → PUnit → M (ForInStep PUnit))
    (hf : ∀ a, a.plain = true → f a PUnit.unit = pure (.yield PUnit.unit)) :
    ∀ (as : List ParamAttrs), as.all (·.plain) = true → forIn as PUnit.unit f = pure PUnit.unit
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.forIn_cons, hf a h.1, pure_bind]
    exact forIn_plain_yield f hf as h.2

theorem foldlM_poison_plain {w : Nat} (x : PVal w) : ∀ (as : List ParamAttrs), as.all (·.plain) = true →
    (as.foldlM (init := Val.int w x) fun v a =>
      ({ range := a.range.map ([·]), nonnull := a.nonnull, align := a.align } : ValMd).applyPoison
        ((if a.rangeEmpty then v.poisonInts else v).noFPClass a.nofpclass) : M Val) = pure (.int w x)
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨-, -, -, hr, hre, hnn, hal⟩ := ParamAttrs.of_plain h.1
    have hnf := ParamAttrs.nofpclass_of_plain h.1
    rw [List.foldlM_cons]
    have : (({ range := none, nonnull := false, align := none } : ValMd).applyPoison (Val.int w x) :
        M Val) = pure (.int w x) := by cases x <;> simp [ValMd.applyPoison, ValMd.applyLeaf]
    simp only [hr, hre, hnn, hal, hnf, Val.noFPClass_none, Option.map_none, Bool.false_eq_true,
      ↓reduceIte, this, pure_bind]
    exact foldlM_poison_plain x as h.2

/-- A `plain` attribute record makes no byte dereferenceable (`checkAttrsAll`'s fold). -/
theorem ParamAttrs.derefBytes_of_plain {a : ParamAttrs} (ha : a.plain = true) : a.derefBytes = 0 := by
  obtain ⟨nu, nn, wr, na, ro, wo, rn, nf, nfo, ret, dou, dor, al, de, dn, cp, cra, r, re, sr, by_, ini, dbn⟩ := a
  simp only [ParamAttrs.plain, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq, List.isEmpty_iff, Bool.or_eq_false_iff, and_assoc] at ha
  rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  rfl

theorem foldl_deref_plain : ∀ (as : List ParamAttrs) (k : Nat), as.all (·.plain) = true →
    as.foldl (fun n a => max n a.derefBytes) k = k ∧
      as.foldl (fun n a => max n a.derefOrNull) k = k
  | [], _, _ => ⟨rfl, rfl⟩
  | a :: as, k, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨-, -, hn, -⟩ := ParamAttrs.of_plain h.1
    simp only [List.foldl_cons, ParamAttrs.derefBytes_of_plain h.1, hn, Nat.max_zero]
    exact foldl_deref_plain as k h.2

/-- **One boundary check on an integer** with `plain` attribute sources and no metadata: the value,
UB on poison if some source is `noundef`. -/
theorem checkAttrsAll_int_eq (what : String) {as : List ParamAttrs} (ha : as.all (·.plain) = true)
    {w : Nat} (x : PVal w) {pend : Bool} :
    checkAttrsAll what as {} (.int w x) pend =
      (if as.any (·.noundef) && (Val.int w x).hasPoison then ub s!"{what} violates noundef"
        else pure (.int w x)) := by
  obtain ⟨hd, hn⟩ := foldl_deref_plain as 0 ha
  unfold checkAttrsAll
  rw [forIn_plain_yield _ (fun a h => by simp [(ParamAttrs.of_plain h).1]) as ha]
  have : (({} : ValMd).applyPoison (Val.int w x) : M Val) = pure (.int w x) := by
    cases x <;> simp [ValMd.applyPoison, ValMd.applyLeaf]
  have hb : as.any (fun a => a.byval.isSome) = false := List.any_eq_false.mpr fun a h => by
    simp [ParamAttrs.byval_of_plain (List.all_eq_true.mp ha a h)]
  simp only [foldlM_poison_plain x as ha, this, hd, hn, pure_bind]
  cases h1 : as.any (·.noundef) <;> cases h2 : (Val.int w x).hasPoison <;>
    simp [checkDeref, hb, show toString "" = "" from rfl]

/-- **Boundary attributes of several sources on an integer** (a call's arguments and result):
on `plain` sources, the value and the `noundef` check. That the sources are `plain` is a side
condition, decided on the literal module (by `rfl`): a callee's attributes come from a lookup in
it, which the simplification set does not unfold. -/
@[spec] theorem Spec.checkAttrsAll_int (what : String) (as : List ParamAttrs) {w : Nat} (x : PVal w)
    (ha : as.all (·.plain) = true) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) {pend : Bool} :
    Triple (checkAttrsAll what as {} (.int w x) pend)
      (wp (if as.any (·.noundef) && (Val.int w x).hasPoison then
            ub s!"{what} violates noundef" else pure (.int w x) : M Val) Q E) Q E :=
  triple_of_eq (checkAttrsAll_int_eq what ha x) Q E

/-! The same on a `void` result (a call of a `void` function). -/

theorem foldlM_poison_plain_unit : ∀ (as : List ParamAttrs), as.all (·.plain) = true →
    (as.foldlM (init := Val.unit) fun v a =>
      ({ range := a.range.map ([·]), nonnull := a.nonnull, align := a.align } : ValMd).applyPoison
        ((if a.rangeEmpty then v.poisonInts else v).noFPClass a.nofpclass) : M Val) = pure .unit
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨-, -, -, hr, hre, hnn, hal⟩ := ParamAttrs.of_plain h.1
    rw [List.foldlM_cons]
    have : (({ range := none, nonnull := false, align := none } : ValMd).applyPoison Val.unit :
        M Val) = pure .unit := by simp [ValMd.applyPoison, ValMd.applyLeaf]
    simp only [hr, hre, hnn, hal, Val.noFPClass_unit, Option.map_none, Bool.false_eq_true,
      ↓reduceIte, this, pure_bind]
    exact foldlM_poison_plain_unit as h.2

/-- **The boundary check of a `void` result** with `plain` attribute sources and no metadata: the
unit value, never UB (it holds no poison). -/
theorem checkAttrsAll_unit_eq (what : String) {as : List ParamAttrs}
    (ha : as.all (·.plain) = true) {pend : Bool} :
    checkAttrsAll what as {} .unit pend = pure .unit := by
  obtain ⟨hd, hn⟩ := foldl_deref_plain as 0 ha
  unfold checkAttrsAll
  rw [forIn_plain_yield _ (fun a h => by simp [(ParamAttrs.of_plain h).1]) as ha]
  have : (({} : ValMd).applyPoison Val.unit : M Val) = pure .unit := by
    simp [ValMd.applyPoison, ValMd.applyLeaf]
  have hb : as.any (fun a => a.byval.isSome) = false := List.any_eq_false.mpr fun a h => by
    simp [ParamAttrs.byval_of_plain (List.all_eq_true.mp ha a h)]
  simp only [foldlM_poison_plain_unit as ha, this, hd, hn, pure_bind]
  simp [checkDeref, hb, Val.hasPoison]

/-- **The result of a call of a `void` function** (`Spec.checkAttrsAll_int` for `void`): on
`plain` sources, the unit value. -/
@[spec] theorem Spec.checkAttrsAll_unit (what : String) (as : List ParamAttrs)
    (ha : as.all (·.plain) = true) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) {pend : Bool} :
    Triple (checkAttrsAll what as {} .unit pend) (Q .unit) Q E :=
  ⟨fun o s h hp => by rw [checkAttrsAll_unit_eq what ha, M.wp_pure]; exact hp⟩

end

attribute [spec] evalCallArgs checkCallArgs checkArg checkStoreBacks raiseRefused makeCopies


section
variable {w : Who}

/-- **An argument with no ABI attribute the call acts on** (`checkAbi`: no `byval`, `sret` or
`writable` source): its value (or its refusal, `argPre`), nothing left for the later passes. -/
theorem checkAbi_noAbi_eq (what : String) {as : List ParamAttrs} (ha : as.any (·.abiAction) = false)
    (v : Val) : checkAbi what as v = (pure (argPre what as v) : M ArgPre) := by
  unfold checkAbi
  simp [ha]

/-- **An argument that is not a pointer with provenance** (`checkAbi`): its value (or its refusal,
`argPre`), whatever its sources (only such a pointer is copied or stored back). -/
theorem checkAbi_nonptr_eq (what : String) (as : List ParamAttrs) {v : Val}
    (hv : ∀ p : Ptr, v ≠ .ptr (.val p)) :
    checkAbi what as v = (pure (argPre what as v) : M ArgPre) := by
  unfold checkAbi
  split
  · split
    · first | exact absurd rfl (hv _) | simp_all
    · rfl
  · rfl

/-- `checkAbi` on an integer, unconditionally (no side condition, so no VC). -/
@[spec] theorem Spec.checkAbi_int (what : String) (as : List ParamAttrs) {w : Nat} (x : PVal w)
    (Q : ArgPre → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkAbi what as (.int w x)) (Q (.val (.int w x))) Q E :=
  ⟨fun o s h hp => by
    rw [checkAbi_nonptr_eq what as (fun p h => by cases h), M.wp_pure]; exact hp⟩

/-- `checkAbi` on the unit value. -/
@[spec] theorem Spec.checkAbi_unit (what : String) (as : List ParamAttrs)
    (Q : ArgPre → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkAbi what as .unit) (Q (.val .unit)) Q E :=
  ⟨fun o s h hp => by
    rw [checkAbi_nonptr_eq what as (fun p h => by cases h), M.wp_pure]; exact hp⟩

/-- `checkAbi` on a vector. -/
@[spec] theorem Spec.checkAbi_vec (what : String) (as : List ParamAttrs) (vs : List Val)
    (Q : ArgPre → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkAbi what as (.vec vs)) (Q (.val (.vec vs))) Q E :=
  ⟨fun o s h hp => by
    rw [checkAbi_nonptr_eq what as (fun p h => by cases h), M.wp_pure]; exact hp⟩

/-- `checkAbi` on an aggregate. -/
@[spec] theorem Spec.checkAbi_agg (what : String) (as : List ParamAttrs) (vs : List Val)
    (Q : ArgPre → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkAbi what as (.agg vs)) (Q (.val (.agg vs))) Q E :=
  ⟨fun o s h hp => by
    rw [checkAbi_nonptr_eq what as (fun p h => by cases h), M.wp_pure]; exact hp⟩

/-- `checkAbi` on a pointer without provenance: its value, or its refusal when the sources ask
bytes of it at a nonzero address (`argPre`). -/
@[spec] theorem Spec.checkAbi_noprov (what : String) (as : List ParamAttrs) (a : BitVec 64)
    (Q : ArgPre → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkAbi what as (.ptr (.noprov a))) (Q (argPre what as (.ptr (.noprov a)))) Q E :=
  ⟨fun o s h hp => by
    rw [checkAbi_nonptr_eq what as (fun p h => by cases h), M.wp_pure]; exact hp⟩

/-- **A call's result back in the caller** (`callResult` on a literal call): the call site's
`noreturn` and `returned`, then one check against the callee's and the call site's return
attributes and the call's metadata, then the `returned` claims (UB), and the callee's other claims
(a non-null `noalias` result among them, `unsupported`). -/
@[spec] theorem Spec.callResult (callee : Callee) (fty : FnTy) (args : List Arg) (attrs : FnAttrs)
    (ra : ParamAttrs) (tk : TailKind) (md : ValMd) (cc : Option CallConv) (cra : ParamAttrs)
    (vs : List Val) (v : Val) (late : CalleeLate) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (callResult ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ cra vs v late)
      (wp (do
        if attrs.noreturn then ub "a noreturn call returned"
        checkReturnedArgs fty.ret v args vs
        let w ← checkAttrsAll "call result" [cra, ra] md v
        if returnedArgsBad fty.ret v args vs then
          ub "returned: the call's result is not its argument (LLVM replaces the result by it)"
        if late.retdBad v then
          ub "returned: the result is not the argument (LLVM replaces the call's result by it)"
        match late.why? v with
        | some why => unsupported why
        | none => return w : M Val) Q E) Q E :=
  triple_of_eq rfl Q E

/-- A `plain` attribute record has no `byval` and no `dead_on_*`: nothing to end after the call. -/
theorem ParamAttrs.abi_of_plain {a : ParamAttrs} (ha : a.plain = true) :
    a.byval = none ∧ a.deadOnReturn = false ∧ a.deadOnUnwind = false := by
  obtain ⟨nu, nn, wr, na, ro, wo, rn, nf, nfo, ret, dou, dor, al, de, dn, cp, cra, r, re, sr, by_, ini, dbn⟩ := a
  simp only [ParamAttrs.plain, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq, List.isEmpty_iff, Bool.or_eq_false_iff, and_assoc] at ha
  rcases ha with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

/-! `checkReturnedArgs`, `unwindArgs` and `unwindCopies` by their equations, the end of each
argument (`byval`, `dead_on_*`) guarded by `plain`, so that `vcgen` evaluates the guard on a literal call
(`ParamAttrs.plain_mk`) and the step vanishes. -/

@[spec] theorem Spec.checkReturnedArgs_nil (ret : Ty) (v : Val) (xs : List Val)
    (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkReturnedArgs ret v [] xs) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit)) rfl fun o s h hq => by rw [M.wp_pure]; exact hq

@[spec] theorem Spec.checkReturnedArgs_cons_nil (ret : Ty) (v : Val) (a : Arg) (as : List Arg)
    (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkReturnedArgs ret v (a :: as) []) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit)) rfl fun o s h hq => by rw [M.wp_pure]; exact hq

@[spec] theorem Spec.checkReturnedArgs_cons (ret : Ty) (v : Val) (t : Ty) (o : Opd)
    (a : ParamAttrs) (as : List Arg) (x : Val) (xs : List Val) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkReturnedArgs ret v (⟨t, o, a⟩ :: as) (x :: xs))
      (wp (do
        if !a.plain then argAtExit a false x
        checkReturnedArgs ret v as xs : M Unit) Q E) Q E := by
  apply triple_of_eq
  conv => lhs; unfold checkReturnedArgs
  cases hp : a.plain
  · simp
  · obtain ⟨hb, hr, hu⟩ := ParamAttrs.abi_of_plain hp
    simp [argAtExit, ParamAttrs.siteExtent, ParamAttrs.deadExtent, hb, hr, hu]

@[spec] theorem Spec.unwindArgs_nil (xs : List Val) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) : Triple (unwindArgs [] xs) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit)) rfl fun o s h hq => by rw [M.wp_pure]; exact hq

@[spec] theorem Spec.unwindArgs_cons_nil (a : Arg) (as : List Arg) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) : Triple (unwindArgs (a :: as) []) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit)) rfl fun o s h hq => by rw [M.wp_pure]; exact hq

@[spec] theorem Spec.unwindArgs_cons (t : Ty) (o : Opd) (a : ParamAttrs) (as : List Arg) (x : Val)
    (xs : List Val) (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (unwindArgs (⟨t, o, a⟩ :: as) (x :: xs))
      (wp (do
        if !a.plain then
          if a.byval.isNone then poisonDead a true x
        unwindArgs as xs : M Unit) Q E) Q E := by
  apply triple_of_eq
  conv => lhs; unfold unwindArgs
  cases hp : a.plain
  · simp
  · obtain ⟨hb, hr, hu⟩ := ParamAttrs.abi_of_plain hp
    simp [poisonDead, ParamAttrs.siteExtent, ParamAttrs.deadExtent, hb, hr, hu]

@[spec] theorem Spec.unwindCopies_nil (xs : List Val) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) : Triple (unwindCopies [] xs) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit)) rfl fun o s h hq => by rw [M.wp_pure]; exact hq

@[spec] theorem Spec.unwindCopies_cons_nil (a : Arg) (as : List Arg)
    (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (unwindCopies (a :: as) []) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit)) rfl fun o s h hq => by rw [M.wp_pure]; exact hq

@[spec] theorem Spec.unwindCopies_cons (t : Ty) (o : Opd) (a : ParamAttrs) (as : List Arg)
    (x : Val) (xs : List Val) (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (unwindCopies (⟨t, o, a⟩ :: as) (x :: xs))
      (wp (do
        if !a.plain then
          if a.byval.isSome then argAtExit a true x
        unwindCopies as xs : M Unit) Q E) Q E := by
  apply triple_of_eq
  conv => lhs; unfold unwindCopies
  cases hp : a.plain
  · simp
  · obtain ⟨hb, -, -⟩ := ParamAttrs.abi_of_plain hp
    simp [hb]

/-- The callee's return attributes of a literal call target. -/
@[spec] theorem Spec.callTarget_retAttrs (m : Module) (code : Code) (args : List Val)
    (tys : List Ty) (site : FnAttrs) (Q : ParamAttrs → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (CallTarget.retAttrs m ⟨code, args, tys, site⟩) (wp (code.retAttrs m) Q E) Q E :=
  triple_of_eq rfl Q E

/-- A defined callee's return attributes, read off the literal module (the side condition, that
the function exists, is decided on it). -/
@[spec] theorem Spec.code_retAttrs_fn (m : Module) (f : FnId) (h : (m.funcs[f]?).isSome = true)
    (Q : ParamAttrs → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (Code.retAttrs m (.fn f)) (Q ((m.funcs[f]?.map (·.retAttrs)).getD {})) Q E :=
  triple_of_eq_wp (y := (pure ((m.funcs[f]?.map (·.retAttrs)).getD {}) : M ParamAttrs))
    (by
      simp only [Code.retAttrs, Module.func?]
      cases hf : m.funcs[f]? with
      | none => simp [hf] at h
      | some fn => simp)
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- An external callee's return attributes, read off the literal module (the side condition, that
the declaration exists, is decided on it): checked on the result with the call site's
(`Code.retAttrs`). -/
@[spec] theorem Spec.code_retAttrs_decl (m : Module) (d : DeclId) (h : (m.decls[d]?).isSome = true)
    (Q : ParamAttrs → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (Code.retAttrs m (.decl d)) (Q ((m.decls[d]?.map (·.retAttrs)).getD {})) Q E :=
  triple_of_eq_wp (y := (pure ((m.decls[d]?.map (·.retAttrs)).getD {}) : M ParamAttrs))
    (by
      simp only [Code.retAttrs, Module.decl?]
      cases hd : m.decls[d]? with
      | none => simp [hd] at h
      | some dc => simp)
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- `get` then a continuation runs as the continuation at the current state. -/
theorem M.run_get_bind {α : Type} (f : St → M α) (o : Orc) (s : St) :
    (get >>= f).run o s = (f s).run o s := by
  rw [SemM.run_bind]
  show (T.ret [] (Except.ok s, s) >>= _) = _
  simp

/-- `get` then a continuation: the continuation at the current state. -/
theorem M.wp_get_bind {α : Type} (f : St → M α) (Q : α → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) (o : Orc) (s : St) (h : List Event) :
    wp (get >>= f) Q E o s h = wp (f s) Q E o s h := by
  obtain ⟨EU, D⟩ := E; rw [SemM.wp_eq, SemM.wp_eq, M.run_get_bind]

theorem checkInstEffect_load_free (ρ : Env) (t : Ty) (p : Opd) (al : Nat) (vol : Bool) (md : ValMd)
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) (hf : s.accessFree = true) (hq : Q ([], none) o s h) :
    wp (checkInstEffect ρ (.load t p al vol md)) Q E o s h := by
  simp only [checkInstEffect]
  rw [M.wp_get_bind]
  simp [hf, M.wp_pure, hq]

theorem checkInstEffect_store_free (ρ : Env) (t : Ty) (v p : Opd) (al : Nat) (vol : Bool)
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) (hf : s.accessFree = true) (hq : Q ([], none) o s h) :
    wp (checkInstEffect ρ (.store t v p al vol)) Q E o s h := by
  cases vol <;> (simp only [checkInstEffect]; rw [M.wp_get_bind]; simp [hf, M.wp_pure, hq])

/-- **The effect check of an access through an untagged pointer**: when the activations restrict no
access based on none of their parameters (`StG.untaggedFree`: `memory(readwrite)` outside `argmem`,
no exact `noalias` shadow), the check leaves the state unchanged and masks no byte, whether or not a
root exists elsewhere in the run (`St.tagged`, which `StG.accessFree` also requires false). The
local fact a spec for rooted runs can use instead of `StG.accessFree` (`accessVerdict_untagged`). -/
theorem checkEffect_untagged_run {q : Ptr} (hq : q.tags = []) (n : Nat) (w : Bool) (o : Orc)
    (s : St) (hf : s.untaggedFree = true) :
    (checkEffect (.val q) n w).run o s = .ret [] (.ok [], s) := by
  unfold checkEffect
  rw [M.run_get_bind]
  by_cases hA : s.accessFree = true
  · simp only [hA, ↓reduceIte]; rfl
  · simp only [hA, Bool.false_eq_true, ↓reduceIte]
    rcases accessVerdict_untagged hq n w true hf with h0 | ⟨k, hk⟩
    · simp only [h0]; rfl
    · simp only [hk, List.isEmpty_nil]; rfl

/-- `checkEffect_untagged_run` as a `wp`: the postcondition at the same state, with no byte
masked. -/
theorem wp_checkEffect_untagged {q : Ptr} (hq : q.tags = []) (n : Nat) (w : Bool)
    (Q : List Nat → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) (hf : s.untaggedFree = true) (hQ : Q [] o s h) :
    wp (checkEffect (.val q) n w) Q E o s h :=
  (M.wp_of_run (checkEffect_untagged_run hq n w o s hf) Q E h).symm ▸ hQ

/-- **The effect check of a `load`** when no active function restricts memory and no root exists
in the run (`StG.accessFree`, an obligation of the block's precondition): nothing, no byte masked.
`StG.accessFree` fails for the rest of the run once any root is made (`bindRoots`, an `inrange`
constant), even in functions with no attribute; then unfold `checkInstEffect` and use
`wp_checkEffect_untagged` (an untagged pointer, activations restricting nothing outside `argmem`)
or `checkEffect` itself. -/
@[spec] theorem Spec.checkInstEffect_load (ρ : Env) (t : Ty) (p : Opd) (al : Nat) (vol : Bool)
    (md : ValMd) (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.load t p al vol md))
      ((fun _ s _ => s.accessFree = true) ⊓ Q ([], none)) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact checkInstEffect_load_free ρ t p al vol md Q E o s h hp.1 hp.2⟩

/-- **The effect check of a `store`**, as for a `load` (`StG.accessFree`; see
`wp_checkEffect_untagged` for runs with roots). -/
@[spec] theorem Spec.checkInstEffect_store (ρ : Env) (t : Ty) (v p : Opd) (al : Nat) (vol : Bool)
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.store t v p al vol))
      ((fun _ s _ => s.accessFree = true) ⊓ Q ([], none)) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact checkInstEffect_store_free ρ t v p al vol Q E o s h hp.1 hp.2⟩

/-! ### The effect checks of atomics

(docs: memory model and atomic orderings, "Atomic accesses on one thread")

An atomic access or a fence first runs the `nosync` hook (`syncCheck`), which judges nothing:
`Spec.syncCheckM` asks the condition the step's end judges (`nosyncLate`, `Spec.nosyncLateM`), that
its ordering not synchronise while a `nosync` activation is live (the refused case is left out, as
`StG.accessFree` leaves out the restricted accesses). An atomic `load` is then checked as the
plain one, whose specs apply (`Spec.checkInstEffect_load`, `Spec.checkInstEffect_load_loc`, …); an
atomic `store` as its write, UB on an unmarked `initializes` byte (`checkAtomicWrite`), and a
read-modify-write as its read and its write, both specified under `StG.accessFree`. -/

/-- **The effect check's `nosync` hook** of an atomic access or fence (`syncCheck`): nothing. The
condition is the one the module's own `nosync` check reads at the step's end (`nosyncLate`). -/
@[spec] theorem Spec.syncCheckM (a : Atomic) (Q : Unit → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (syncCheck a) ((fun _ s _ => (a.maySync && s.acts.any (·.nosync)) = false) ⊓ Q ()) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    unfold syncCheck
    simp [M.wp_pure, hp.2]⟩

/-- **The effect check of an atomic `load`**: the `nosync` check, then the plain `load`'s. -/
@[spec] theorem Spec.checkInstEffect_load_atomic (ρ : Env) (t : Ty) (p : Opd) (al : Nat)
    (vol : Bool) (md : ValMd) (a : Atomic) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.load t p al vol md (some a)))
      (wp (do syncCheck a; checkInstEffect ρ (.load t p al vol md)) Q E) Q E :=
  triple_of_eq rfl Q E

/-- **The effect check of an atomic `store`** under `StG.accessFree`: its `nosync` check
(`Spec.syncCheckM`'s condition), then nothing (otherwise `checkAtomicWrite`); the two conditions
are the two the plain `store`'s spec adds after the `nosync` check (`Spec.checkInstEffect_store`). -/
@[spec] theorem Spec.checkInstEffect_store_atomic (ρ : Env) (t : Ty) (v p : Opd) (al : Nat)
    (vol : Bool) (a : Atomic) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.store t v p al vol (some a)))
      ((fun _ s _ => (a.maySync && s.acts.any (·.nosync)) = false) ⊓
        ((fun _ s _ => s.accessFree = true) ⊓ Q ([], none))) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    simp only [checkInstEffect, syncCheck, pure_bind]
    rw [M.wp_get_bind]
    simp [hp.2.1, M.wp_pure, hp.2.2]⟩

/-- A read-modify-write's effect check after its `nosync` check, under `StG.accessFree`: nothing,
whichever check `f` it runs otherwise (`checkRmw`, `checkAtomicRmw`). -/
theorem wp_syncCheck_free {f : PPtr → Nat → M (List Nat × Option InitPz)} (a : Atomic) (ρ : Env)
    (t : Ty) (p : Opd) (al : Nat)
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) (_hs : (a.maySync && s.acts.any (·.nosync)) = false)
    (hf : s.accessFree = true) (hq : Q ([], none) o s h) :
    wp (do
      syncCheck a
      if (← get).accessFree then pure ([], none) else
        f (← (← (← p.eval ρ).asPtr).resolveR t.storeSize al).1 t.storeSize) Q E o s h := by
  simp only [syncCheck, pure_bind]
  rw [M.wp_get_bind]
  simp [hf, M.wp_pure, hq]

/-- **The effect check of a `cmpxchg`** under `StG.accessFree`: its `nosync` check at both orderings
(`cmpxchgSync`), then nothing. -/
@[spec] theorem Spec.checkInstEffect_cmpxchg (ρ : Env) (t : Ty) (p c n : Opd) (al : Nat)
    (weak vol : Bool) (so fo : AtomicOrd) (sc : SyncScope) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.cmpxchg t p c n al weak vol so fo sc))
      ((fun _ s _ => ((cmpxchgSync so fo sc).maySync && s.acts.any (·.nosync)) = false ∧
        s.accessFree = true) ⊓ Q ([], none)) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact wp_syncCheck_free (f := fun q k => if vol = true then (do
        if (← get).volatileReaches q k then checkRmw q k else pure ([], none)) else checkRmw q k)
      _ ρ t p _ Q E o s h hp.1.1 hp.1.2 hp.2⟩

/-- **The effect check of a `cmpxchg`'s write** (`checkCasWrite`) under `StG.accessFree`: nothing,
whatever its result. -/
@[spec] theorem Spec.checkCasWrite_cmpxchg (ρ : Env) (t : Ty) (p c n : Opd) (al : Nat)
    (weak vol : Bool) (so fo : AtomicOrd) (sc : SyncScope) (v : Val)
    (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkCasWrite ρ (.cmpxchg t p c n al weak vol so fo sc) v)
      ((fun _ s _ => s.accessFree = true) ⊓ Q ()) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    simp only [checkCasWrite]
    split
    · rw [M.wp_get_bind]
      simp [hp.1, M.wp_pure, hp.2]
    · simp [M.wp_pure, hp.2]⟩

/-- **The effect check of an `atomicrmw`** under `StG.accessFree`: its `nosync` check, then
nothing. -/
@[spec] theorem Spec.checkInstEffect_atomicrmw (ρ : Env) (op : RmwOp) (t : Ty) (p v : Opd)
    (al : Nat) (vol : Bool) (a : Atomic) (Q : List Nat × Option InitPz → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.atomicrmw op t p v al vol a))
      ((fun _ s _ => (a.maySync && s.acts.any (·.nosync)) = false ∧ s.accessFree = true) ⊓ Q ([], none))
      Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact wp_syncCheck_free (f := fun q k => if vol = true then (do
        if (← get).volatileReaches q k then checkAtomicRmw q k else pure ([], none))
        else checkAtomicRmw q k) a ρ t p _ Q E o s h hp.1.1 hp.1.2 hp.2⟩

/-- **The effect check of a `fence`**: its `nosync` check only. -/
@[spec] theorem Spec.checkInstEffect_fence (ρ : Env) (a : Atomic)
    (Q : List Nat × Option InitPz → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkInstEffect ρ (.fence a)) (wp (do syncCheck a; pure ([], none)) Q E) Q E :=
  triple_of_eq rfl Q E

/-! `returnedArgsBad` by its equations, the `cons` one on the attribute record's fields, and a
callee without claims (`CalleeLate`): so that `vcgen`'s simplifier decides a literal call's
`returned` tests (`callResult`). -/

theorem returnedArgsBad_nil (ret : Ty) (v : Val) (xs : List Val) :
    returnedArgsBad ret v [] xs = false := rfl

theorem returnedArgsBad_cons_nil (ret : Ty) (v : Val) (a : Arg) (as : List Arg) :
    returnedArgsBad ret v (a :: as) [] = false := rfl

theorem returnedArgsBad_cons_mk (ret : Ty) (v : Val) (t : Ty) (o : Opd)
    (nu nn wr na ro wo rn nf nfo rt dou dor : Bool) (al : Option Nat) (de dn : Nat)
    (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool) (sr by_ : Option Ty)
    (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs) (nfc : Option (FTy × BitVec 10))
    (as : List Arg) (x : Val) (xs : List Val) :
    returnedArgsBad ret v
      (⟨t, o, ParamAttrs.mk nu nn wr na ro wo rn nf nfo rt dou dor al de dn cp cra r re sr by_ ini dbn ab
        nfc⟩ :: as) (x :: xs) =
      ((rt && !sameBits t ret x v) || returnedArgsBad ret v as xs) := rfl

theorem CalleeLate.why?_empty (v : Val) : ({} : CalleeLate).why? v = none := rfl

theorem CalleeLate.retdBad_empty (v : Val) : ({} : CalleeLate).retdBad v = false := rfl

theorem CalleeLate.of_fn (m : Module) (vs : List Val) (site : Bool) (f : FnId) :
    CalleeLate.of m vs site (.fn f) =
      ((m.funcs[f]?).map fun fn => CalleeLate.norm
        { retd := returnedParams fn.ty vs fn.paramAttrs 0, ret := fn.ty.ret,
          noalias := fn.retAttrs.noalias || site }).getD {} := by
  simp only [CalleeLate.of]; cases m.funcs[f]? <;> rfl

theorem CalleeLate.of_decl (m : Module) (vs : List Val) (site : Bool) (d : DeclId) :
    CalleeLate.of m vs site (.decl d) =
      ((m.decls[d]?).map fun dc =>
        if site && !(dc.retAttrs.noalias || dc.attrs.allocNew || dc.attrs.allocZeroed ||
            dc.builtin?.any Libc.Fn.freshResult) && !dc.isEnvFrame then
          { retd := if dc.isEnvFrame then [] else returnedParams dc.ty vs dc.paramAttrs 0,
            ret := dc.ty.ret, noalias := true, site := true }
        else if (returnedParams dc.ty vs dc.paramAttrs 0).isEmpty then {}
        else if dc.isEnvFrame then {}
        else { retd := returnedParams dc.ty vs dc.paramAttrs 0, ret := dc.ty.ret }).getD {} := by
  simp only [CalleeLate.of]; cases m.decls[d]? <;> rfl

theorem CalleeLate.norm_def (l : CalleeLate) :
    CalleeLate.norm l = if l.retd.isEmpty && !l.noalias then {} else l := rfl

theorem returnedParams_nil (t : FnTy) (vs : List Val) (i : Nat) : returnedParams t vs [] i = [] :=
  rfl

theorem returnedParams_cons_mk (t : FnTy) (vs : List Val)
    (nu nn wr na ro wo rn nf nfo rt dou dor : Bool) (al : Option Nat) (de dn : Nat)
    (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool) (sr by_ : Option Ty)
    (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs) (nfc : Option (FTy × BitVec 10))
    (as : List ParamAttrs) (i : Nat) :
    returnedParams t vs
      (ParamAttrs.mk nu nn wr na ro wo rn nf nfo rt dou dor al de dn cp cra r re sr by_ ini dbn ab nfc ::
        as) i =
      if rt then (t.params[i]?, vs[i]?) :: returnedParams t vs as (i + 1)
      else returnedParams t vs as (i + 1) := rfl

/-- Parameters none of which is `returned` claim nothing of the callee's result
(`returnedParams`). -/
theorem returnedParams_of_none (t : FnTy) (vs : List Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), ps.all (!·.returned) = true → returnedParams t vs ps i = []
  | [], _, _ => rfl
  | a :: ps, i, hp => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hp
    simp [returnedParams, hp.1, returnedParams_of_none t vs ps _ hp.2]

/-- **A call of a declaration without `returned` parameters claims nothing of its result**: the
callee's `CalleeLate` as the walk leaves it (`CalleeLate.of_decl`) is `{}`. The fact a body walk
takes at a call of `d` with the arguments `vs` (`using decl_late (m := …) (d := …) vs rfl`), with
the module's declarations left folded. -/
theorem decl_late {m : Module} {d : DeclId} (vs : List Val)
    (h : ((m.decls[d]?).map fun dc => dc.paramAttrs.all (!·.returned)).getD true = true) :
    ((m.decls[d]?).map fun dc =>
        if (returnedParams dc.ty vs dc.paramAttrs 0).isEmpty = true then ({} : CalleeLate)
        else if dc.isEnvFrame = true then {}
        else { retd := returnedParams dc.ty vs dc.paramAttrs 0, ret := dc.ty.ret }).getD {} =
      {} := by
  cases hd : m.decls[d]? with
  | none => rfl
  | some dc =>
    rw [hd] at h
    simp only [Option.map_some, Option.getD_some] at h ⊢
    rw [returnedParams_of_none _ _ _ 0 h]; rfl

/-- **A call of a defined function without `returned` parameters or a `noalias` result claims
nothing of its result**: the callee's `CalleeLate` as the walk leaves it (`CalleeLate.of_fn`,
`CalleeLate.norm_def`) is `{}` (`using fn_late (m := …) (f := …) vs rfl`). -/
theorem fn_late {m : Module} {f : FnId} (vs : List Val)
    (h : ((m.funcs[f]?).map fun fn =>
      (fn.paramAttrs.all (!·.returned)) && !fn.retAttrs.noalias).getD true = true) :
    ((m.funcs[f]?).map fun fn =>
        if ((returnedParams fn.ty vs fn.paramAttrs 0).isEmpty && !fn.retAttrs.noalias) = true
        then ({} : CalleeLate)
        else { retd := returnedParams fn.ty vs fn.paramAttrs 0, ret := fn.ty.ret,
               noalias := fn.retAttrs.noalias }).getD {} = {} := by
  cases hd : m.funcs[f]? with
  | none => rfl
  | some fn =>
    rw [hd] at h
    simp only [Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    rw [returnedParams_of_none _ _ _ 0 h.1, h.2]; rfl

/-- **The module's `nosync` check after a plain `load`** (`nosyncLate`): nothing. -/
@[spec] theorem Spec.nosyncLate_load (m : Module) (t : Ty) (p : Opd) (al : Nat) (vol : Bool)
    (md : ValMd) (sp : AccSpace) (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (nosyncLate m (.load t p al vol md none sp)) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit)) rfl fun o s h hq => by rw [M.wp_pure]; exact hq

/-- **The module's `nosync` check after a plain `store`** (`nosyncLate`): nothing. -/
@[spec] theorem Spec.nosyncLate_store (m : Module) (t : Ty) (v p : Opd) (al : Nat) (vol : Bool)
    (sp : AccSpace) (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (nosyncLate m (.store t v p al vol none sp)) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit)) rfl fun o s h hq => by rw [M.wp_pure]; exact hq

/-- **The module's `nosync` check after an atomic access or a fence** of ordering `a`
(`Inst.syncAtomic?`): nothing, when the ordering may not synchronise, no `nosync` activation is
live, or the module cannot run another thread. -/
theorem Spec.nosyncLateM (m : Module) (i : Inst) (a : Atomic) (hi : i.syncAtomic? = some a)
    (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (nosyncLate m i)
      ((fun _ s _ => (a.maySync && s.acts.any (·.nosync) && m.mayRunThreads) = false) ⊓ Q ()) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    unfold nosyncLate
    rw [hi]
    dsimp only
    by_cases hc : (a.maySync && m.mayRunThreads) = true
    · simp only [hc, ↓reduceIte]
      rw [M.wp_get_bind]
      have hn : s.acts.any (·.nosync) = false := by
        cases hx : s.acts.any (·.nosync) <;> simp_all
      simp [hn, M.wp_pure, hp.2]
    · simp only [Bool.not_eq_true] at hc
      simp [hc, M.wp_pure, hp.2]⟩

/-- Popping a function's activation from the `norecurse` stack. -/
theorem Spec.popActive (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (modify fun s => s.setActive s.active.tail : M Unit)
      (fun o s h => Q () o (s.setActive s.active.tail) h) Q E :=
  ⟨fun o s h hq => (M.wp_of_run (x := (modify fun s => s.setActive s.active.tail : M Unit))
    (o := o) (s := s) rfl Q E h).symm ▸ hq⟩

/-- Popping a function's activation from the `norecurse` stack and its limits (`St.acts`). -/
theorem Spec.popAct (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (modify fun s => (s.setActive s.active.tail).setActs s.acts.tail : M Unit)
      (fun o s h => Q () o ((s.setActive s.active.tail).setActs s.acts.tail) h) Q E :=
  ⟨fun o s h hq => (M.wp_of_run
    (x := (modify fun s => (s.setActive s.active.tail).setActs s.acts.tail : M Unit))
    (o := o) (s := s) rfl Q E h).symm ▸ hq⟩

/-- **The frame pop** at a function's exit: `Mem.popFrame` on the current memory (UB-free once a
frame is pushed), then the activation leaves the `norecurse` stack and its limits `St.acts`. -/
@[spec] theorem Spec.popFrame (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple popFrame
      (fun o s h => wp (liftExcept s.mem.popFrame >>= setMem)
        (fun _ o s h => Q () o ((s.setActive s.active.tail).setActs s.acts.tail) h) E o s h) Q E :=
  popFrame_mem ▸ Triple.bind (memWrite Mem.popFrame)
    (fun _ => (modify fun s : St => (s.setActive s.active.tail).setActs s.acts.tail : M Unit))
    (fun _ o s h => Q () o ((s.setActive s.active.tail).setActs s.acts.tail) h)
    (Spec.memWriteM E Mem.popFrame fun _ o s h =>
      Q () o ((s.setActive s.active.tail).setActs s.acts.tail) h)
    fun _ => Spec.popAct Q E

end

/-! ## Pointer arguments at a call site (`nonnull`, `align`, `dereferenceable(_or_null)`)

A call checks each argument once against the call site's attributes and the callee's value
conditions (`evalCallArgs`: `checkAttrsAll` over `[call site, ParamAttrs.valueChecks]`, "the
intersection of their implied semantics applies", `LangRef c46feed:1325-1326`), and its result
against the callee's and the call site's return attributes (`callResult`: `[callee, call site]`).
`Spec.checkAttrsAll_ptr` (`Spec/Call.lean`) covers `plain` sources only. Clang's default `-O1` puts
`nonnull` (and, for a C++ reference, `align`/`dereferenceable`) on pointer arguments it knows; a
callee declares them on its parameters (a C `__attribute__((nonnull))`, a `p[static n]`, a
reference) and on its pointer results (`nonnull` on `&g_arr[i & 7]`). The callee's record reaches
`vcgen` as a lookup in the module (`m.funcs[g]?`), not as a literal, so no spec can be keyed on its
`nonnull`: such a call stopped on the false VC `[…].all ParamAttrs.plain = true`.
`Spec.checkAttrsAll_ptrArgs` decides every source this logic models, with the memory condition as
the VC (`PtrArgsOK`, the multi-source form of the entry check's `PtrArgOK`), and is ranked above the
`plain` spec. On `plain` sources `PtrArgsOK` is the block's existence, the `plain` spec's VC
(`PtrArgsOK.plain_iff`, the sources decided by `decide`, which evaluates the lookup). -/

section
variable [Who]

/-- **The attribute sources of a pointer argument whose call-site check this logic decides**
(`Spec.checkAttrsAll_ptrArgs`): any of `noundef`, `nonnull`, `align`, `dereferenceable(_or_null)`,
and the attributes the check ignores (`noalias`, `returned`, `dead_on_*`, the ABI-only ones). Not
the attributes that make the check `unsupported` (`ParamAttrs.unchecked`: `readonly`/`writeonly`/
`readnone`, `nofree`, `captures`, `initializes` on a call site; a callee's `valueChecks` drop
them), not `range` (an integer's), and not the ABI attributes the call acts on (`checkAbi`: a
`byval` copy, the `sret` check, the `writable` store-back). Field by field, so that it is decided
on a literal (by `rfl`). -/
def ParamAttrs.ptrChecked (a : ParamAttrs) : Bool :=
  !(a.readonly || a.writeonly || a.readnone) && !(a.nofree || a.nofreeobj) && a.captures == .all &&
    a.initializes.isEmpty && a.range.isNone && !a.rangeEmpty && a.byval.isNone && a.sret.isNone &&
    !a.writable

end

section
variable {w : Who}

/-- What a `ptrChecked` record leaves out. -/
theorem ParamAttrs.of_ptrChecked {a : ParamAttrs} (ha : a.ptrChecked = true) :
    a.unchecked = none ∧ a.range = none ∧ a.rangeEmpty = false ∧ a.byval = none ∧ a.sret = none ∧
      a.writable = false := by
  simp only [ParamAttrs.ptrChecked, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq, List.isEmpty_iff, Bool.or_eq_false_iff, and_assoc] at ha
  simp [ParamAttrs.unchecked, ha]

/-- A `plain` record is `ptrChecked`: the new specs cover every call the old one did. -/
theorem ParamAttrs.ptrChecked_of_plain {a : ParamAttrs} (ha : a.plain = true) :
    a.ptrChecked = true := by
  simp only [ParamAttrs.plain, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq, List.isEmpty_iff, Bool.or_eq_false_iff, and_assoc] at ha
  simp [ParamAttrs.ptrChecked, ha]

end

section
variable [Who]

/-- The bytes the sources `as` make dereferenceable at the call (`checkAttrsAll`'s fold:
`dereferenceable(n)`, and the bytes `sret`/`byval` imply, `ParamAttrs.derefBytes`), the largest. -/
def ParamAttrs.derefAll (as : List ParamAttrs) : Nat := as.foldl (fun n a => max n a.derefBytes) 0

/-- The bytes a call checks at a pointer argument with sources `as`: the largest
`dereferenceable(_or_null)` (`checkDeref`'s `need`). -/
def ParamAttrs.derefNeed (as : List ParamAttrs) : Nat :=
  max (ParamAttrs.derefAll as) (as.foldl (fun n a => max n a.derefOrNull) 0)

/-- **The memory side of a pointer argument's call-site check** with sources `as`
(`checkAttrsAll`, the multi-source `PtrArgOK` of `Spec/Call.lean`): its block exists (else
the pointer has no address and the attribute fold makes it poison), its address is not 0 when some
source is `nonnull` ("if the parameter or return pointer is null, poison value is … passed
instead", `LangRef c46feed:1637-1640`), it meets the alignment rule `Mem.alignedAt` of every
source's `align` (`LangRef c46feed:1495-1499`; the rule loads and stores check, `ValMd.applyLeaf`),
and the first `ParamAttrs.derefNeed as` bytes are readable (`Mem.check`, `LangRef
c46feed:1650-1662`), unless the pointer is null (the null block at offset 0, whatever its roots) and
no source asks for `dereferenceable` (only `dereferenceable_or_null`, `LangRef c46feed:1672-1678`).
Under `noundef` (Clang's call sites carry it) the poison of a failed `nonnull`/`align` would be UB,
so this is also what the call needs to be defined. -/
def PtrArgsOK (m : Mem) (as : List ParamAttrs) (p : Ptr) : Prop :=
  (∃ ad, m.addrOf p = some ad ∧ (as.any (·.nonnull) = true → ad ≠ 0) ∧
    ∀ k ∈ as.filterMap (·.align), m.alignedAt (.val p) k = true) ∧
  (ParamAttrs.derefNeed as = 0 ∨ (ParamAttrs.derefAll as = 0 ∧ p.blk = 0 ∧ p.off = 0) ∨
    ∃ k, m.check p (ParamAttrs.derefNeed as) 1 .read = .ok k)

end

section
variable {w : Who}

/-- A `forIn` over attribute records whose body yields at once on every record that `P` accepts:
nothing. -/
theorem forIn_yield_of (P : ParamAttrs → Bool) (f : ParamAttrs → PUnit → M (ForInStep PUnit))
    (hf : ∀ a, P a = true → f a PUnit.unit = pure (.yield PUnit.unit)) :
    ∀ (as : List ParamAttrs), as.all P = true → forIn as PUnit.unit f = pure PUnit.unit
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.forIn_cons, hf a h.1, pure_bind]
    exact forIn_yield_of P f hf as h.2

/-- The attribute fold of `checkAttrsAll` on a pointer with provenance whose block has address
`ad`, under `ptrChecked` sources whose `nonnull` and `align` it meets: the pointer, the state
unchanged. -/
theorem wp_foldlM_ptrChecked {β : Type} (p : Ptr) {ad : BitVec 64} (k : Val → M β)
    (Q : β → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event) (had : s.mem.addrOf p = some ad) :
    ∀ as : List ParamAttrs, as.all (·.ptrChecked) = true → (as.any (·.nonnull) = true → ad ≠ 0) →
      (∀ k ∈ as.filterMap (·.align), s.mem.alignedAt (.val p) k = true) →
      wp ((as.foldlM (init := Val.ptr (.val p)) fun v a =>
        ({ range := a.range.map ([·]), nonnull := a.nonnull, align := a.align } : ValMd).applyPoison
          ((if a.rangeEmpty then v.poisonInts else v).noFPClass a.nofpclass)) >>= k) Q E o s h =
        wp (k (.ptr (.val p))) Q E o s h
  | [], _, _, _ => by simp
  | a :: as, ha, hnn, hal => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨-, -, hre, -, -, -⟩ := ParamAttrs.of_ptrChecked ha.1
    have c1 : (a.nonnull && ad == 0) = false := by
      cases hn : a.nonnull
      · rfl
      · simpa using hnn (by simp [hn])
    have c2 : Option.all (fun x => s.mem.alignedRun (.val p) x) a.align = true := by
      cases hk : a.align with
      | none => rfl
      | some k => simpa using Mem.alignedRun_of_alignedAt (hal k (by simp [hk]))
    simp only [List.foldlM_cons, bind_assoc, hre, Bool.false_eq_true, ↓reduceIte,
      Val.noFPClass_ptr, ValMd.applyPoison, ValMd.applyLeaf_ptr_mem, getMem_mem, pure_bind]
    rw [M.wp_get_bind]
    simp only [PPtr.addr?_val, had, c1, c2, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
      pure_bind]
    exact wp_foldlM_ptrChecked p k Q E o s h had as ha.2
      (fun h' => hnn (by simp [h'])) (fun k hk => hal k (by simp_all))

/-- `ptrChecked` sources have no ABI attribute the call acts on (`ParamAttrs.abiAction`). -/
theorem abiAction_ptrChecked {as : List ParamAttrs} (ha : as.all (·.ptrChecked) = true) :
    as.any (·.abiAction) = false :=
  List.any_eq_false.mpr fun a h => by
    obtain ⟨-, -, -, hb, hs, hw⟩ := ParamAttrs.of_ptrChecked (List.all_eq_true.mp ha a h)
    simp [ParamAttrs.abiAction, hb, hs, hw]

/-- `checkDeref` of a call's argument check on a pointer with provenance and `ptrChecked`
sources: the pointer, if no byte is needed, or it is null with no `dereferenceable` asked, or the
needed bytes are readable. -/
theorem wp_checkDeref_ptrChecked (what : String) {as : List ParamAttrs}
    (ha : as.all (·.ptrChecked) = true) (deref orNull : Nat) (p : Ptr)
    (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) (o : Orc) (s : St)
    (h : List Event)
    (hd : max deref orNull = 0 ∨ (deref = 0 ∧ p.blk = 0 ∧ p.off = 0) ∨
      ∃ k, s.mem.check p (max deref orNull) 1 .read = .ok k)
    (hq : Q (.ptr (.val p)) o s h) {pend : Bool} :
    wp (checkDeref what deref orNull (.ptr (.val p)) as pend) Q E o s h := by
  have hb : as.any (fun a => a.byval.isSome) = false := List.any_eq_false.mpr fun a h => by
    simp [(ParamAttrs.of_ptrChecked (List.all_eq_true.mp ha a h)).2.2.2.1]
  unfold checkDeref
  simp only [hb, Bool.or_false, Bool.not_false, Bool.and_true]
  by_cases hz : max deref orNull = 0
  · simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [M.wp_pure]; exact hq
  · simp only [hz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    split
    · rw [M.wp_pure]; exact hq
    · rename_i hn
      rcases hd with hd | ⟨hd0, hb0, ho0⟩ | ⟨k, hk⟩
      · exact absurd hd hz
      · exact absurd (by simp [hd0, hb0, ho0]) hn
      · simp only [checkDerefBytes_mem, memRead, getMem_mem, bind_assoc, pure_bind]
        rw [M.wp_get_bind]
        simp only [hk, Except.map, Except.mapError, liftExcept_ok, pure_bind]
        rw [M.wp_pure]; exact hq

/-- **One boundary check on a pointer** with provenance, `ptrChecked` sources and no metadata:
the pointer, the state unchanged, under `PtrArgsOK`. -/
theorem wp_checkAttrsAll_ptrArgs (what : String) {as : List ParamAttrs}
    (ha : as.all (·.ptrChecked) = true) (p : Ptr) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) (o : Orc) (s : St) (h : List Event)
    (hp : PtrArgsOK s.mem as p) (hq : Q (.ptr (.val p)) o s h) {pend : Bool} :
    wp (checkAttrsAll what as {} (.ptr (.val p)) pend) Q E o s h := by
  obtain ⟨⟨ad, had, hnn, hal⟩, hd⟩ := hp
  unfold checkAttrsAll
  rw [forIn_yield_of (·.ptrChecked) _ (fun a h => by simp [(ParamAttrs.of_ptrChecked h).1]) as ha,
    pure_bind, wp_foldlM_ptrChecked p _ Q E o s h had as ha hnn hal]
  simp only [ValMd.applyPoison, ValMd.applyLeaf_ptr_mem, getMem_mem, bind_assoc, pure_bind]
  rw [M.wp_get_bind]
  simp only [PPtr.addr?_val, had, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.all_none,
    Bool.not_true, pure_bind, Val.hasPoison, Bool.and_false]
  exact wp_checkDeref_ptrChecked what ha _ _ p Q E o s h hd hq

/-- **Boundary attributes of several sources on a pointer** (a call's pointer argument or a
pointer result, under `ptrChecked` sources: `noundef`, `nonnull`, `align`,
`dereferenceable(_or_null)`, from the call site or the callee): the pointer, with the memory
condition `PtrArgsOK` as the call's VC. Ranked above `Spec.checkAttrsAll_ptr` (`plain` sources, the
block's existence as the VC), which it replaces one VC for one: the side condition that the
sources are `ptrChecked` (decided on the literal module, by `rfl`, as `plain` was) and `PtrArgsOK`,
which on `plain` sources is that spec's VC (`PtrArgsOK.plain_iff`). Keyed on
the program alone, so a call site without attributes whose callee declares `nonnull`, `align` or
`dereferenceable`, and a call result whose callee returns `nonnull`, take it with nothing erased. -/
@[spec high] theorem Spec.checkAttrsAll_ptrArgs (what : String) (as : List ParamAttrs) (p : Ptr)
    (ha : as.all (·.ptrChecked) = true) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) {pend : Bool} :
    Triple (checkAttrsAll what as {} (.ptr (.val p)) pend)
      ((fun _ s _ => PtrArgsOK s.mem as p) ⊓ Q (.ptr (.val p))) Q E :=
  ⟨fun o s h hp => by
    simp only [meet_apply_3] at hp
    exact wp_checkAttrsAll_ptrArgs what ha p Q E o s h hp.1 hp.2⟩

/-- **One argument's check pass on a pointer** with provenance and `ptrChecked` sources
(`checkArg`): `Spec.checkAttrsAll_ptrArgs`'s condition, no ABI step (`abiAction_ptrChecked`), so
one VC per pointer argument, as before the passes. -/
@[spec high] theorem Spec.checkArg_ptrArgs (what : String) (as : List ParamAttrs) (p : Ptr)
    (ha : as.all (·.ptrChecked) = true) (Q : ArgPre → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (checkArg what as (.ptr (.val p)))
      ((fun _ s _ => PtrArgsOK s.mem as p) ⊓ Q (.val (.ptr (.val p)))) Q E := by
  unfold checkArg
  simp only [checkAbi_noAbi_eq what (abiAction_ptrChecked ha)]
  refine ⟨fun o s h hp => ?_⟩
  simp only [meet_apply_3] at hp
  refine (Triple.bind _ _ _ (Spec.checkAttrsAll_ptrArgs what as p ha _ E (pend := true))
    (fun v => (⟨fun _ _ _ hq => hq⟩ : Triple _ _ Q E))).le_wp o s h ?_
  simp only [meet_apply_3]
  exact ⟨hp.1, by rw [M.wp_pure]; exact hp.2⟩

/-- **The end of an argument whose call-site record has no `byval` and no `dead_on_*`**
(`argAtExit`, after the call): nothing. `Spec.checkReturnedArgs_cons` leaves `argAtExit` on a
record that is not `plain` (a `nonnull` argument), whose unfolding splits on `byval` and
`deadExtent`, projections of the literal the simplification set does not evaluate: one spurious
branch, and VC, per case. Keyed on the literal with `byval = none` and both `dead_on_*` false. -/
@[spec high] theorem Spec.argAtExit_kept (nu nn wr na ro wo rn nf nfo ret : Bool) (al : Option Nat)
    (de dn : Nat) (cp : Captures) (cra : Option CaptureAddress) (r : Option (Int × Int)) (re : Bool) (sr : Option Ty)
    (ini : List (Int × Int)) (dbn : Option Nat) (ab : AbiAttrs) (nfc : Option (FTy × BitVec 10))
    (unwind : Bool) (x : Val) (Q : Unit → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (argAtExit
        (ParamAttrs.mk nu nn wr na ro wo rn nf nfo ret false false al de dn cp cra r re sr none ini dbn ab
          nfc) unwind x) (Q ()) Q E :=
  triple_of_eq_wp (y := (pure () : M Unit)) (by simp [argAtExit, ParamAttrs.siteExtent, ParamAttrs.deadExtent])
    fun o s h hq => by rw [M.wp_pure]; exact hq

/-- A pointer argument whose sources ask no `align` and no byte (`noundef`, `nonnull` only, the
`-O1` call of a C pointer parameter) passes its call-site check when its block exists at a nonzero
address. The two side conditions are decided on the literal call (by `rfl`). -/
theorem PtrArgsOK.of_addr {m : Mem} {as : List ParamAttrs} {p : Ptr} {ad : BitVec 64}
    (hal : as.filterMap (·.align) = []) (hd : ParamAttrs.derefNeed as = 0)
    (had : m.addrOf p = some ad) (h0 : ad ≠ 0) : PtrArgsOK m as p :=
  ⟨⟨ad, had, fun _ => h0, by simp [hal]⟩, Or.inl hd⟩

/-- A pointer argument whose sources ask the alignments `ks` and `n > 0` bytes (a C++ reference
`nonnull align k dereferenceable(n)`) passes its call-site check when its block has a nonzero
address, it meets each alignment and its `n` bytes are readable. `hal` and `hn` are decided on
the literal call (by `rfl`). -/
theorem PtrArgsOK.of_check {m : Mem} {as : List ParamAttrs} {p : Ptr} {ad : BitVec 64}
    {ks : List Nat} {n : Nat} (hal : as.filterMap (·.align) = ks) (hn : ParamAttrs.derefNeed as = n)
    (had : m.addrOf p = some ad) (h0 : ad ≠ 0) (hks : ∀ k ∈ ks, m.alignedAt (.val p) k = true)
    {k : BlockMeta} (hk : m.check p n 1 .read = .ok k) : PtrArgsOK m as p :=
  ⟨⟨ad, had, fun _ => h0, hal ▸ hks⟩, Or.inr (Or.inr ⟨k, hn ▸ hk⟩)⟩

/-- **On `plain` sources `PtrArgsOK` is the block's existence** (no `nonnull`, no `align`, no byte
asked): the VC of `Spec.checkAttrsAll_ptr` (its side condition decided by `decide` on the literal
module). -/
theorem PtrArgsOK.plain_iff {m : Mem} {as : List ParamAttrs} {p : Ptr}
    (ha : as.all (·.plain) = true) : PtrArgsOK m as p ↔ ∃ ad, m.addrOf p = some ad := by
  refine ⟨fun ⟨⟨ad, had, _⟩, _⟩ => ⟨ad, had⟩, fun ⟨ad, had⟩ => ⟨⟨ad, had, fun h => ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨a, hm, hn⟩ := List.any_eq_true.mp h
    simp [(ParamAttrs.of_plain (List.all_eq_true.mp ha a hm)).2.2.2.2.2.1] at hn
  · intro k hk
    obtain ⟨a, hm, hal⟩ := List.mem_filterMap.mp hk
    simp [(ParamAttrs.of_plain (List.all_eq_true.mp ha a hm)).2.2.2.2.2.2] at hal
  · obtain ⟨hd, hn⟩ := foldl_deref_plain as 0 ha
    exact Or.inl (by simp [ParamAttrs.derefNeed, ParamAttrs.derefAll, hd, hn])

/-- `PtrArgsOK` reads only the block metadata: a store, an entry's `pushMem`, or anything else
that keeps `Mem.meta?` keeps it. -/
theorem PtrArgsOK.congr {m m' : Mem} {as : List ParamAttrs} {p : Ptr} (h : PtrArgsOK m as p)
    (hm : ∀ b, m'.meta? b = m.meta? b) : PtrArgsOK m' as p := by
  obtain ⟨⟨ad, had, hnn, hal⟩, hd⟩ := h
  refine ⟨⟨ad, by simpa [Mem.addrOf, hm] using had, hnn, fun k hk => ?_⟩, ?_⟩
  · have := hal k hk; simpa [Mem.alignedAt, hm] using this
  · rcases hd with hd | hd | ⟨k, hk⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr ⟨k, by
        rw [Mem.check_congr _ _ _ (hm p.blk) (Mem.occupied_congr hm)]; exact hk⟩)

/-- **A pointer into a block other than the null block has a nonzero address** when the memory's
layout invariant holds (`Mem.Placed`: such a block's base is admissible, nonzero and with the
block below the layout's bound, `Layout.Static`) and the offset is inside the block or one past it: the
`nonnull` side of `PtrArgsOK` for an `alloca`, a global or an `inbounds` address. -/
theorem Mem.addrOf_ne_zero_of_placed {m : Mem} (hp : m.Placed) {p : Ptr} {k : BlockMeta}
    (hk : m.meta? p.blk = some k) (hb : p.blk ≠ 0) (ho : p.off.toNat ≤ k.size) :
    ∃ ad, m.addrOf p = some ad ∧ ad ≠ 0 := by
  have ha := hp.base p.blk k hk hb
  refine ⟨k.addr + p.off, by simp [Mem.addrOf, hk], fun h0 => ?_⟩
  have h1 := congrArg BitVec.toNat h0
  have hf := ha.fits
  have hn := ha.nonnull
  have htop := Mem.layout_top_le
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)] at h1
  simp at h1
  omega

/-- `PtrArgsOK.of_addr` from the layout invariant: a `nonnull` pointer argument into a block other
than the null block (Clang's `-O1` `main` passing a global to `sum`). -/
theorem PtrArgsOK.of_placed {m : Mem} {as : List ParamAttrs} {p : Ptr} {k : BlockMeta}
    (hal : as.filterMap (·.align) = []) (hd : ParamAttrs.derefNeed as = 0) (hp : m.Placed)
    (hk : m.meta? p.blk = some k) (hb : p.blk ≠ 0) (ho : p.off.toNat ≤ k.size) :
    PtrArgsOK m as p :=
  have ⟨_, had, h0⟩ := Mem.addrOf_ne_zero_of_placed hp hk hb ho
  PtrArgsOK.of_addr hal hd had h0

/-! ## Integer values at a call under a `range` (call results of `-O1` callees)

Clang's `-O1` infers `range` on return values (a C++ `byref` returning `r + 1` under `nsw`:
`noundef range(i32 -2147483647, -2147483648)`). The call result is checked in the caller against
the callee's return attributes and the call site's (`callResult`, `checkAttrsAll`), where
`Spec.checkAttrsAll_int` needs `plain` sources: a call of such a callee stopped on the false VC
`[…].all ParamAttrs.plain = true`. -/

/-- What an integer source that is `plain` but for a `range` holding of `x` leaves. -/
theorem ParamAttrs.of_plain_range {a : ParamAttrs} {w : Nat} {x : BitVec w}
    (ha : (({ a with range := none } : ParamAttrs).plain &&
      a.range.all (fun r => inRange x r.1 r.2)) = true) :
    a.unchecked = none ∧ a.derefBytes = 0 ∧ a.derefOrNull = 0 ∧ a.rangeEmpty = false ∧
      a.byval = none ∧ a.range.all (fun r => inRange x r.1 r.2) = true := by
  obtain ⟨nu, nn, wr, na, ro, wo, rn, nf, nfo, ret, dou, dor, al, de, dn, cp, cra, r, re, sr, by_, ini, dbn,
    ab, nfc⟩ := a
  simp only [Bool.and_eq_true] at ha
  obtain ⟨hp, hr⟩ := ha
  simp only [ParamAttrs.plain, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none,
    beq_iff_eq, List.isEmpty_iff, Bool.or_eq_false_iff, and_assoc] at hp
  rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, hr⟩

/-- The attribute fold of `checkAttrsAll` on a defined integer under such sources: the value. -/
theorem foldlM_poison_range {w : Nat} (x : BitVec w) : ∀ (as : List ParamAttrs),
    as.all (fun a => ({ a with range := none } : ParamAttrs).plain &&
      a.range.all (fun r => inRange x r.1 r.2)) = true →
    (as.foldlM (init := Val.int w (.val x)) fun v a =>
      ({ range := a.range.map ([·]), nonnull := a.nonnull, align := a.align } : ValMd).applyPoison
        ((if a.rangeEmpty then v.poisonInts else v).noFPClass a.nofpclass) : M Val) = pure (.int w (.val x))
  | [], _ => rfl
  | a :: as, h => by
    rw [List.all_cons] at h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨-, -, -, hre, -, hr⟩ := ParamAttrs.of_plain_range h1
    have hnf : a.nofpclass = none :=
      ParamAttrs.nofpclass_of_plain (a := { a with range := none }) (Bool.and_eq_true_iff.mp h1).1
    rw [List.foldlM_cons]
    have : (({ range := a.range.map ([·]), nonnull := a.nonnull, align := a.align } : ValMd).applyPoison
        (Val.int w (.val x)) : M Val) = pure (.int w (.val x)) := by
      cases hra : a.range with
      | none => simp [ValMd.applyPoison, ValMd.applyLeaf]
      | some r =>
        simp only [hra, Option.all_some] at hr
        simp [ValMd.applyPoison, ValMd.applyLeaf, hr]
    simp only [hre, hnf, Val.noFPClass_none, Bool.false_eq_true, ↓reduceIte, this, pure_bind]
    exact foldlM_poison_range x as h2

/-- One boundary check on a defined integer under sources `plain` but for a `range` holding of
it: the value. -/
theorem checkAttrsAll_int_val_eq (what : String) {as : List ParamAttrs} {w : Nat} (x : BitVec w)
    (ha : as.all (fun a => ({ a with range := none } : ParamAttrs).plain &&
      a.range.all (fun r => inRange x r.1 r.2)) = true) {pend : Bool} :
    checkAttrsAll what as {} (.int w (.val x)) pend = pure (.int w (.val x)) := by
  have hall := fun a (h : a ∈ as) => ParamAttrs.of_plain_range (List.all_eq_true.mp ha a h)
  have hd : as.foldl (fun n a => max n a.derefBytes) 0 = 0 := by
    suffices ∀ (l : List ParamAttrs), (∀ a ∈ l, a.derefBytes = 0) →
        l.foldl (fun n a => max n a.derefBytes) 0 = 0 from this as fun a h => (hall a h).2.1
    intro l; induction l with
    | nil => intro _; rfl
    | cons a l ih => intro h; simp only [List.foldl_cons, h a (by simp), Nat.max_zero]; exact ih fun b hb => h b (by simp [hb])
  have hn : as.foldl (fun n a => max n a.derefOrNull) 0 = 0 := by
    suffices ∀ (l : List ParamAttrs), (∀ a ∈ l, a.derefOrNull = 0) →
        l.foldl (fun n a => max n a.derefOrNull) 0 = 0 from this as fun a h => (hall a h).2.2.1
    intro l; induction l with
    | nil => intro _; rfl
    | cons a l ih => intro h; simp only [List.foldl_cons, h a (by simp), Nat.max_zero]; exact ih fun b hb => h b (by simp [hb])
  have hb : as.any (fun a => a.byval.isSome) = false := List.any_eq_false.mpr fun a h => by
    simp [(hall a h).2.2.2.2.1]
  unfold checkAttrsAll
  rw [forIn_yield_of _ _ (fun a h => by simp [(ParamAttrs.of_plain_range h).1]) as ha]
  have : (({} : ValMd).applyPoison (Val.int w (.val x)) : M Val) = pure (.int w (.val x)) := by
    simp [ValMd.applyPoison, ValMd.applyLeaf]
  simp only [foldlM_poison_range x as ha, this, hd, hn, pure_bind]
  simp [checkDeref, hb, Val.hasPoison]

/-- **Boundary attributes of several sources on a defined integer** (a call's integer argument
or result), `plain` but for a `range` that holds of the value (a value outside the range would
become poison, `LangRef c46feed:1945-1946`, which `noundef` makes UB): the value, the state
unchanged. That the sources are such is one side condition, decided on the literal module by
`rfl` when the value is a literal or no source has a `range` (as `Spec.checkAttrsAll_int`'s);
otherwise it is the VC that the value is in the range. Keyed on a defined value (`.val`) and
ranked above `Spec.checkAttrsAll_int`, whose side condition it replaces one for one, so that the
VCs of a block keep their number and names. -/
@[spec high] theorem Spec.checkAttrsAll_int_val (what : String) (as : List ParamAttrs) {w : Nat}
    (x : BitVec w)
    (ha : as.all (fun a => ({ a with range := none } : ParamAttrs).plain &&
      a.range.all (fun r => inRange x r.1 r.2)) = true)
    (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) {pend : Bool} :
    Triple (checkAttrsAll what as {} (.int w (.val x)) pend) (Q (.int w (.val x)))
      Q E :=
  ⟨fun o s h hq => by rw [checkAttrsAll_int_val_eq what x ha, M.wp_pure]; exact hq⟩

end

end LLVM2Lean.IR
