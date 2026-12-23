import LLVM2Lean.IR.CallKept.Owned

/-!
# One walk for every invariant of the global part that `CallKept` extends

LLVM2Lean's `IR/CallKept/Owned.lean` shows that every machine step keeps `OwnedLt`, by walking the
`do` blocks of `init`, `fnStep`, `envStep`, `fnResume` and `envResume` with `kt_step`. The same
walk, with only the leaves changed, proves that every step keeps other predicates of the memory's
global part. This file holds the walk once, for any `P : Glob → Prop` that has the leaves of a
`Walk P`:

* `callKept`: `P` is kept by `CallKept` (every step but the ones below keeps `CallKept`);
* the memory steps that move a frame or the stack counters: `popFrame`, `pushFrame`, `alloca`,
  `stacksave`, `stackrestore`, `charged` (a stack charge), `uncharged` (a call's copies given
  back, `releaseCopies`), and `hideAll` (a `tail` call's hide and reveal; its `noModRef` flags
  keep `CallKept`).

From a `Walk P`, `kw_mstep` says that every machine step keeps `P (globOf s.mem)`.

Instances: `MemInst.GRel g` (`ArgvStrEq.Keep.grelWalk` in `ArgvStrLowKeep`, for `StrKeepStmt`)
and LLVM2Lean's own `OwnedLt` (`ownedLtWalk`, below: a check that the walk is the one of
`Owned.lean`). The `KQ N S` walk of `ArgvStrAvoidKeep` has the same shape.

No `axiom`, no `sorry`.
-/

open Std.WP Lean.Order

namespace Equiv.Whole.KeptWalk

open LLVM2Lean FVM LLVM2Lean.IR MemInst CallKept

set_option autoImplicit false

/-- **The leaves of the walk** for a predicate `P` of the memory's global part. -/
structure Walk (P : Glob → Prop) : Prop where
  /-- A step that keeps `CallKept` keeps `P`. -/
  callKept : ∀ {g g' : Glob}, P g → CallKept g g' → P g'
  /-- Leaving a function: the top frame popped. -/
  popFrame : ∀ {mm mm' : Mem}, P (globOf mm) → mm.popFrame = .ok mm' → P (globOf mm')
  /-- Entering a function: an empty frame pushed. -/
  pushFrame : ∀ {mm : Mem}, P (globOf mm) → P (globOf mm.pushFrame)
  /-- A stack charge moves `used` and `peak` only. -/
  charged : ∀ {mm : Mem} {n : Nat}, P (globOf mm) → P (globOf (charged mm n))
  /-- A call's copies given back (`releaseCopies`) move `used` only. -/
  uncharged : ∀ {mm : Mem} {n : Nat}, P (globOf mm) → P (globOf (uncharged mm n))
  /-- An `alloca`: a fresh block on the top frame. -/
  alloca : ∀ {mm mm' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}, P (globOf mm) →
    mm.alloca size align d c = .ok (p, mm') → P (globOf mm')
  /-- `stacksave`: a fresh token block on the top frame. -/
  stacksave : ∀ {mm mm' : Mem} {c : Nat} {p : Ptr}, P (globOf mm) →
    mm.stacksave c = .ok (p, mm') → P (globOf mm')
  /-- `stackrestore`: blocks of the top frame dropped. -/
  stackrestore : ∀ {mm mm' : Mem} {tok : PPtr}, P (globOf mm) →
    mm.stackrestore tok = .ok mm' → P (globOf mm')
  /-- A `tail` call's hide or reveal of blocks. -/
  hideAll : ∀ {mm : Mem} {bs : List BlockId} {h : Bool}, P (globOf mm) →
    P (globOf (hideAll bs h mm))

variable {w : Who} {P : Glob → Prop} (W : Walk P)
include W

/-! ## The memory steps that move a frame -/

theorem Walk.charge {mm mm' : Mem} {B : Option Nat} {n : Nat} (h : P (globOf mm))
    (hc : mm.charge B n = .ok mm') : P (globOf mm') := by
  obtain rfl := charge_ok hc
  exact W.charged h

theorem Walk.pushFrameB {mm mm' : Mem} {cfg : SemCfg} {f : Nat} (h : P (globOf mm))
    (hp : mm.pushFrameB cfg f = .ok mm') : P (globOf mm') := by
  unfold Mem.pushFrameB at hp
  obtain rfl := charge_ok hp
  exact W.charged (W.pushFrame h)

/-- A `tail` call's hide and reveal set flags only. -/
theorem kw_hideFrame {fn : Func} {ρ : Env} {hd : Bool} :
    KT (fun s => P (globOf s.mem)) (hideFrame fn ρ hd) (fun _ s => P (globOf s.mem)) :=
  KT.intro fun s₀ hs₀ => (hideFrame_mem fn ρ hd s₀).conseq (fun _ h => h) fun _ s ⟨L, hs⟩ => by
    rw [hs]
    exact W.callKept (W.hideAll (W.hideAll hs₀)) (callKept_setNoModRef _ L hd)

/-! ## The primitives -/

/-- `P` of the current state is extended by `CallKept`: the side condition of `Keeps.kt_bind`. -/
theorem kw_ext (s₀ s : St) (h : P (globOf s₀.mem))
    (hk : CallKept (globOf s₀.mem) (globOf s.mem)) : P (globOf s.mem) :=
  W.callKept h hk

/-- A computation that keeps `CallKept` keeps `P`. -/
theorem kw_keeps {α : Type} {x : M α} (hx : Keeps x) :
    KT (fun s => P (globOf s.mem)) x (fun _ s => P (globOf s.mem)) :=
  hx.kt fun _ _ _ h hk => W.callKept h hk

/-- One step of a proof of a `do` block (`kt_step` with `kw_ext`). -/
macro "kw_step " W:term : tactic => `(tactic| kt_step (kw_ext $W))

/-- **Leaving a function** (`popFrame`) keeps `P`. -/
theorem kw_popFrameM :
    KT (fun s => P (globOf s.mem)) IR.popFrame (fun _ s => P (globOf s.mem)) := by
  rw [popFrame_mem]
  exact KT.bind (R := fun _ s => P (globOf s.mem))
    (KT.memWrite fun _ h _ hm => W.popFrame h hm) fun _ => KT.modify fun _ h => h

/-- An `alloca` keeps `P` (`Walk.alloca`). -/
theorem kw_allocaReq (size align : Nat) (sd : Bool) (c : Nat) :
    KT (fun s => P (globOf s.mem)) (liftMem fun x => x.alloca size align sd c)
      (fun _ s => P (globOf s.mem)) :=
  KT.liftMem fun _ h _ _ hm => W.alloca h hm

/-- A store keeps `P` (`callKept_storeVia`). -/
theorem kw_storeReq (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    KT (fun s => P (globOf s.mem)) (memWrite fun x => x.storeVia sp t p v a)
      (fun _ s => P (globOf s.mem)) :=
  KT.memWrite fun _ h _ hm => W.callKept h (callKept_storeVia hm)

omit W in
/-- A state update outside the memory keeps `P`. -/
theorem kw_modify (f : St → St) (hf : ∀ s, (f s).mem = s.mem) :
    KT (fun s => P (globOf s.mem)) (modify f : M Unit) (fun _ s => P (globOf s.mem)) :=
  KT.modify fun s h => by rw [hf s]; exact h

/-- **A variadic definition's areas keep `P`** (`vaBuild`): two `alloca`s, the activation's
record. -/
theorem kw_vaBuild (pr : VaPrep) :
    KT (fun s => P (globOf s.mem)) (vaBuild pr : M VaRec)
      (fun _ s => P (globOf s.mem)) := by
  unfold vaBuild
  simp only [access_mem, memAccess_alloca]
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | ((with_reducible refine KT.modify ?_) <;> (intro _ h; exact h))
    | ((with_reducible refine (kw_modify _ ?_).bind fun _ => ?_) <;> try (intro _; rfl))
    | with_reducible refine Keeps.chooseInt.kt_bind (kw_ext W) fun _ => ?_
    | with_reducible refine (kw_allocaReq W _ _ _ _).bind fun _ => ?_
    | split
    | dsimp only)

/-- **The activation's areas** (`vaAreas`) keep `P`. -/
theorem kw_vaAreas :
    KT (fun s => P (globOf s.mem)) (vaAreas : M (VaRec × Option VaPrep))
      (fun _ s => P (globOf s.mem)) := by
  unfold vaAreas
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible refine (kw_vaBuild W _).bind fun _ => ?_
    | with_reducible exact KT.unsupported _
    | with_reducible refine Keeps.get.kt_bind (kw_ext W) fun _ => ?_
    | split
    | dsimp only)

/-- **`va_start` keeps `P`**: its checks keep `CallKept`, its first run makes the areas
(`kw_vaAreas`), then the tag's store. -/
theorem kw_vaStartExec (p : Val) :
    KT (fun s => P (globOf s.mem)) (vaStartExec p : M Unit)
      (fun _ s => P (globOf s.mem)) := by
  unfold vaStartExec
  simp only [access_mem, memAccess_store]
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | ((with_reducible refine KT.modify ?_) <;> (intro _ h; exact h))
    | with_reducible exact KT.ub_bind _
    | with_reducible exact KT.ub _
    | with_reducible refine CallKept.keeps_asPtr.kt_bind (kw_ext W) fun _ => ?_
    | with_reducible refine Keeps.get.kt_bind (kw_ext W) fun _ => ?_
    | with_reducible refine CallKept.keeps_checkEffect.discard.kt_bind (kw_ext W) fun _ => ?_
    | with_reducible refine CallKept.keeps_checkR.kt_bind (kw_ext W) fun _ => ?_
    | with_reducible refine (kw_vaAreas W).bind fun _ => ?_
    | with_reducible refine (kw_storeReq W _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine CallKept.keeps_vaFill.kt_bind (kw_ext W) fun _ => ?_
    | with_reducible exact kw_keeps W CallKept.keeps_vaFill
    | split
    | dsimp only)

/-- **An intrinsic keeps `P`**: `stacksave`, `stackrestore` and `va_start` move the innermost
frame (`Walk.stacksave`, `Walk.stackrestore`, `kw_vaStartExec`), every other intrinsic
keeps `CallKept` (`CallKept.keeps_intrinsicExec`). -/
theorem kw_intrinsic (i : Intrinsic) (args : List Val) (fty : FnTy) (cfg : SemCfg) :
    KT (fun s => P (globOf s.mem)) (Intrinsic.exec i args fty cfg)
      (fun _ s => P (globOf s.mem)) := by
  by_cases h₃ : i = .vaStart
  · subst h₃
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> delta Intrinsic.exec <;> dsimp only
    · exact kw_keeps W (Keeps.throwIllFormed _)
    · exact (kw_vaStartExec W a).bind fun _ => KT.pure _ fun _ h => h
    · exact kw_keeps W (Keeps.throwIllFormed _)
  by_cases h₁ : i = .stacksave
  · subst h₁
    rcases args with _ | ⟨a, rest⟩ <;> delta Intrinsic.exec <;> dsimp only
    · exact Keeps.chooseInt.kt_bind (kw_ext W) fun c =>
        (KT.liftMem fun _ hs _ _ hm => W.stacksave hs hm).bind fun _ =>
          KT.pure _ fun _ h => h
    · exact kw_keeps W (Keeps.throwIllFormed _)
  by_cases h₂ : i = .stackrestore
  · subst h₂
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> delta Intrinsic.exec <;> dsimp only
    · exact kw_keeps W (Keeps.throwIllFormed _)
    · exact CallKept.keeps_asPtr.kt_bind (kw_ext W) fun q =>
        (KT.memWrite fun _ hs _ hm => W.stackrestore hs hm).bind fun _ =>
          KT.pure _ fun _ h => h
    · exact kw_keeps W (Keeps.throwIllFormed _)
  exact kw_keeps W (CallKept.keeps_intrinsicExec h₁ h₂ h₃)

/-- **`allocaStep`** keeps `P`: the charge moves counters only, the new block is the next
id. -/
theorem kw_allocaStep (cfg : SemCfg) (ρ : Env) (static sd : Bool) (t : Ty) (cw : Nat)
    (count : Opd) (align : Nat) :
    KT (fun s => P (globOf s.mem)) (allocaStep cfg ρ static sd t cw count align)
      (fun _ s => P (globOf s.mem)) := by
  unfold allocaStep
  simp only [stackWrite_charge]
  refine CallKept.keeps_opdEval.kt_bind (kw_ext W) fun _ => ?_
  refine CallKept.keeps_asInt.kt_bind (kw_ext W) fun _ => ?_
  refine CallKept.keeps_getDefined.kt_bind (kw_ext W) fun _ => ?_
  repeat' (first
    | exact KT.bind (R := fun _ s => P (globOf s.mem))
        (KT.memWrite fun _ h _ hm => W.charge h hm) fun _ =>
        KT.bind (R := fun _ s => P (globOf s.mem))
          (KT.liftMem fun _ h _ _ hm => W.alloca h hm) fun _ => KT.pure _ fun _ h => h
    | kw_step W)

/-- **A call's arguments** keep `P`: the checks and the copies keep `CallKept`, the copies'
charge moves counters only. -/
theorem kw_evalCallArgs {cfg : SemCfg} {n : Nat} {ρ : Env} {ps : List ParamAttrs} {i : Nat}
    {as : List Arg} {pend : Option String} :
    KT (fun s => P (globOf s.mem)) (evalCallArgs cfg n ρ ps i as pend)
      (fun _ s => P (globOf s.mem)) := by
  unfold evalCallArgs
  refine (CallKept.keeps_checkCallArgs i as).kt_bind (kw_ext W) fun _ => ?_
  refine (CallKept.keeps_checkStoreBacks _).kt_bind (kw_ext W) fun _ => ?_
  refine (CallKept.keeps_raiseRefused _).kt_bind (kw_ext W) fun _ => ?_
  refine (KT.chargeCopies (Q' := fun _ s => P (globOf s.mem)) (fun _ _ h => h)
    fun _ h _ hm => W.charge h hm).bind fun _ => ?_
  exact kw_keeps W (CallKept.keeps_makeCopies _ _)

/-- A `tail` `va_start`'s tag check (`vaTailTag`): a hide, a check, a reveal. -/
theorem kw_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    KT (fun s => P (globOf s.mem)) (vaTailTag fn ρ tl i args : M Unit)
      (fun _ s => P (globOf s.mem)) := by
  unfold vaTailTag
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible exact kw_hideFrame W
    | with_reducible refine (kw_hideFrame W).bind fun _ => ?_
    | with_reducible refine CallKept.keeps_checkR.kt_bind (kw_ext W) fun _ => ?_
    | split)

/-- **`beginCall`** keeps `P`: an intrinsic, with the hide and reveal of a `tail` memory
intrinsic around it, and the checks and copies of the arguments. -/
theorem kw_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    KT (fun s => P (globOf s.mem)) (beginCall cfg m fn ρ c)
      (fun _ s => P (globOf s.mem)) := by
  unfold beginCall
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible refine (kw_evalCallArgs W).bind fun _ => ?_
    | with_reducible refine (kw_vaTailTag W _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine (CallKept.keeps_checkCallArgs _ _).kt_bind (kw_ext W) fun _ => ?_
    | with_reducible refine (CallKept.keeps_checkStoreBacks _).kt_bind (kw_ext W) fun _ => ?_
    | with_reducible refine (kw_hideFrame W).bind fun _ => ?_
    | with_reducible refine (kw_intrinsic W _ _ _ _).bind fun _ => ?_
    | with_reducible exact KT.unsupported_bind _
    | rw [bind_assoc]
    | kw_step W)

/-- **`leave`** keeps `P`: the parameters' ends keep `CallKept`, the `captures` check of the
result reads the state, then the pop (LLVM2Lean dropped the `noalias` entry-mark check,
`KT.noaliasEnteredM`, as `IR/CallKept/Owned.lean`'s `ownedLt_leave` did). -/
theorem kw_leave (fn : Func) (ρ : Env) (r : Ret) :
    KT (fun s => P (globOf s.mem)) (leave fn ρ r) (fun _ s => P (globOf s.mem)) := by
  cases r with
  | unwind e =>
    unfold leave
    dsimp only
    repeat' (first
      | exact (kw_popFrameM W).bind fun _ => KT.pure _ fun _ h => h
      | kw_step W)
  | ret v =>
    unfold leave
    dsimp only
    refine CallKept.keeps_vaExit.kt_bind (kw_ext W) fun _ => ?_
    split
    · exact KT.ub_bind _
    refine (CallKept.keeps_exitParams _ _).kt_bind (kw_ext W) fun _ => ?_
    refine (KT.retCapturedM _ _).bind fun _ => ?_
    refine (kw_popFrameM W).bind fun _ =>
      KT.bind (R := fun _ s => P (globOf s.mem)) ?_ fun _ => KT.pure _ fun _ h => h
    split
    · refine KT.get.bind fun _ => ?_
      split
      · exact KT.unsupported _
      · exact KT.pure _ fun _ h => h.2
    · exact KT.pure _ fun _ h => h

/-- **One step of a defined function's frame keeps `P`.** -/
theorem kw_fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    KT (fun s => P (globOf s.mem)) (fnStep cfg m fr) (fun _ s => P (globOf s.mem)) := by
  unfold IR.fnStep
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible exact kw_leave W _ _ _
    | with_reducible refine (kw_hideFrame W).bind fun _ => ?_
    | with_reducible refine (kw_beginCall W _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine (kw_allocaStep W _ _ _ _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine CallKept.keeps_checkResume.kt_bind (kw_ext W) fun _ => ?_
    | with_reducible refine (checkInstEffect_keeps _ _).kt_bind (kw_ext W) fun _ => ?_
    | with_reducible refine (inst_exec_keeps _ _ _ _ _ _).kt_bind (kw_ext W) fun _ => ?_
    | kw_step W)

/-- **`fnResume` keeps `P`**, on every path: a `tail` call's reveal, a returned call's
result, the unwound call's arguments, and unwinding past the frame (`exitParams`, then the pop). -/
theorem kw_fnResume (m : Module) (fr : FnFrame) (r : Ret) :
    KT (fun s => P (globOf s.mem)) (fnResume m fr r) (fun _ s => P (globOf s.mem)) := by
  unfold fnResume
  refine (KT.releaseCopies (Q' := fun _ s => P (globOf s.mem)) (fun _ _ h => h)
    fun _ h => W.uncharged h).bind fun _ => ?_
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible refine (kw_hideFrame W).bind fun _ => ?_
    | with_reducible refine (kw_popFrameM W).bind fun _ => ?_
    | with_reducible refine CallKept.keeps_padFor.kt_bind (kw_ext W) fun _ => ?_
    | with_reducible refine (CallKept.keeps_unwindArgs _ _).kt_bind (kw_ext W) fun _ => ?_
    | with_reducible refine (CallKept.keeps_unwindCopies _ _).kt_bind (kw_ext W) fun _ => ?_
    | kw_step W)

/-- **`envResume` keeps `P`**: it writes `escaped` flags and state outside the memory
(`envResume_kept`'s steps). -/
theorem kw_envResume (e : EnvFrame) (r : Ret) :
    KT (fun s => P (globOf s.mem)) (EnvFrame.resume e r)
      (fun _ s => P (globOf s.mem)) := by
  unfold EnvFrame.resume; simp only [wholeMem_mem]
  cases r with
  | ret v =>
    dsimp only
    split
    · refine Keeps.kt_bind (Keeps.modify ?_) (kw_ext W) fun _ => KT.pure _ fun _ h => h
      intro; rfl
    · exact KT.pure _ fun _ h => h
    · refine (KT.get (P := fun s => P (globOf s.mem))).bind fun s₁ => ?_
      refine KT.conseq (P := fun s => P (globOf s.mem)) ?_ (fun _ h => h.2)
        (fun _ _ h => h)
      split
      · exact KT.unsupported_bind _
      · simp only [pure_bind]
        refine Keeps.kt_bind (Keeps.modify ?_) (kw_ext W) fun _ => ?_
        · intro; rfl
        refine Keeps.kt_bind (Keeps.modify ?_) (kw_ext W) fun _ => ?_
        · intro; rfl
        refine Keeps.kt_bind (Keeps.memWrite ?_) (kw_ext W) fun _ => KT.pure _ fun _ h => h
        intro mm mm' h
        cases h; exact callKept_escapeVal mm v
  | unwind _ =>
    dsimp only
    split
    · exact Keeps.kt_bind (Keeps.emit _) (kw_ext W) fun _ => KT.throw _
    · exact KT.throw _

/-- **The environment step keeps `P`**: it keeps `CallKept` (`CallKept.keepsR_envStep`), callbacks,
the built-ins and exit processing included. -/
theorem kw_envStep (cfg : SemCfg) (m : Module) (e : EnvFrame) :
    KT (fun s => P (globOf s.mem)) (envStep cfg m e) (fun _ s => P (globOf s.mem)) :=
  (CallKept.keepsR_envStep cfg m e).kt fun _ _ _ h _ hk => W.callKept h hk

/-- **Entering a defined function keeps `P`**: `initFn_kept`'s steps, with the push of an
empty frame (`Walk.pushFrameB`). -/
theorem kw_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    KT (fun s => P (globOf s.mem)) (initFn cfg m f args site)
      (fun _ s => P (globOf s.mem)) := by
  unfold initFn
  dsimp only
  refine (CallKept.keeps_func? m f).kt_bind (kw_ext W) fun fn => ?_
  split
  · refine (Keeps.mapM_list fun _ _ => CallKept.keeps_checkAttrs _ _ _).kt_bind (kw_ext W) fun _ => ?_
    refine (CallKept.keeps_enterActive m f).kt_bind (kw_ext W) fun _ => ?_
    refine (CallKept.keeps_pushAct _).kt_bind (kw_ext W) fun _ => ?_
    refine (CallKept.keeps_bindRoots _ _ _ _).kt_bind (kw_ext W) fun _ => ?_
    refine KT.bind (R := fun _ s => P (globOf s.mem)) ?_ fun _ => KT.pure _ fun _ h => h
    exact KT.memWrite fun s h mm hm => W.pushFrameB h hm
  · exact KT.throw_bind _

/-- **Entering a variadic definition keeps `P`** (`vaInit`): the note taken, the layout
prepared, `kw_initFn`, then the layout recorded. -/
theorem kw_vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    KT (fun s => P (globOf s.mem)) (vaInit cfg m f args site)
      (fun _ s => P (globOf s.mem)) := by
  unfold vaInit
  refine (CallKept.keeps_func? m f).kt_bind (kw_ext W) fun fn => ?_
  refine CallKept.keeps_vaTakeCall.kt_bind (kw_ext W) fun x => ?_
  split
  all_goals first
    | refine CallKept.keeps_vaPrep.kt_bind (kw_ext W) fun _ => ?_
    | simp only [pure_bind]
  all_goals
    refine (kw_initFn W cfg m f _ site).bind fun _ => ?_
    exact KT.bind (KT.modify fun _ h => h) fun _ => KT.pure _ fun _ h => h

/-- **`init` keeps `P`**: a defined function's entry (`kw_initFn`, `kw_vaInit`), or
an environment frame, which pushes no memory frame. -/
theorem kw_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    KT (fun s => P (globOf s.mem)) (IR.init cfg m c) (fun _ s => P (globOf s.mem)) := by
  unfold IR.init
  split
  · dsimp only
    refine (CallKept.keeps_func? m _).kt_bind (kw_ext W) fun _ => ?_
    split
    · exact KT.throw_bind _
    · refine (CallKept.keeps_func? m _).kt_bind (kw_ext W) fun _ => ?_
      split
      · exact (kw_vaInit W cfg m _ _ _).bind fun _ => KT.pure _ fun _ h => h
      · exact (kw_initFn W cfg m _ _ _).bind fun _ => KT.pure _ fun _ h => h
  · exact (CallKept.keeps_decl? m _).kt_bind (kw_ext W) fun _ => KT.pure _ fun _ h => h
  · exact KT.throw _


/-! ## Every machine step -/

/-- **Every machine step keeps `P`**: `init`, a frame step, a resumption. -/
theorem kw_mstep (cfg : SemCfg) (m : Module) :
    ∀ ms : MState CallTarget CallFrame Ret, KT (fun s => P (globOf s.mem))
      (mstep (sem cfg m) ms) (fun _ s => P (globOf s.mem))
  | .call c _ => KT.map_same (kw_init W cfg m c)
  | .exec (.fn fr) _ => KT.map_same (kw_fnStep W cfg m fr)
  | .exec (.env e) _ => KT.map_same (kw_envStep W cfg m e)
  | .ret _ [] => KT.pure _ fun _ h => h
  | .ret r (.fn fr :: _) => KT.map_same (kw_fnResume W m fr r)
  | .ret r (.env e :: _) => KT.map_same (kw_envResume W e r)

/-! ## A second instance: LLVM2Lean's `OwnedLt` -/

omit W in
/-- **`OwnedLt` has the leaves**, from `Owned.lean`'s own (`ownedLt_popFrame`, ...): the walk
above is the one `Owned.lean` runs for `OwnedLt`. -/
theorem ownedLtWalk : Walk OwnedLt where
  callKept h hk := h.callKept hk
  popFrame h hp := ownedLt_popFrame h hp
  pushFrame {mm} h := ownedLt_of h (by simp [globOf, Mem.pushFrame]) fun b hb => .inl (by
    simpa [Glob.owned, globOf, Mem.pushFrame] using hb)
  charged h := ownedLt_charged h
  uncharged h := h
  alloca h ha := ownedLt_alloca h ha
  stacksave h hs := ownedLt_stacksave h hs
  stackrestore h hs := ownedLt_stackrestore h hs
  hideAll {mm bs hd} h := ownedLt_of h (grel_hideAll bs hd mm).count fun b hb => .inl (by
    simpa only [Glob.owned, frames_hideAll] using hb)

end Equiv.Whole.KeptWalk
