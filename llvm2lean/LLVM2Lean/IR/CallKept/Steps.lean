import LLVM2Lean.IR.CallKept.Step
import LLVM2Lean.IR.CallKept.EnvStep
import LLVM2Lean.IR.CallKept.Init

/-!
# Every call keeps `CallKept`, with no hypothesis

The five primitive obligations of `KeepSteps` (`IR/CallKept/Main.lean`) are proved: `init_kept`
(`Init`), `fnStep_kept` (`Step`), `envStep_kept` (`EnvStep`), `fnResume_kept` and
`envResume_kept` (`Resume`). So `keepSteps cfg m : KeepSteps cfg m` for every configuration and
module, and every call of every module keeps the caller's frames, `used`, visible blocks and the
instance's rely (`Module.call_kept`, `Module.runM_call_kept`), so the access guard and
`alloca`'s guard hold after a call if they held before it (`Module.call_accessOK`,
`Module.call_frames_ne_nil`): `Main`'s statements (`Module.call_kept_of`, …) without their
`KeepSteps` hypothesis.

Two compositions at the caller's level follow, for a call instruction that suspends the frame,
that is a call of a function or a declaration. An intrinsic runs within the step and is not
covered: a `tail` memory intrinsic hides and reveals within that step (`fnKept_hidden_bind`), and
`stacksave` and `stackrestore` move the frame.
* **a call of a function or a declaration as its caller sees it** (`callInst_kept`): from the
  caller's state just before the step that suspends its frame on the call, through the callee, to
  its state after `fnResume` continues the frame, `CallKept`, a `tail` call's hide and reveal
  included (`CallerSusp`, the caller's relation at the suspension; `kt_fnStep_callerSusp`,
  `kt_fnResume_callKept`);
* **`freeCopy` at the call's end**: `fnResume` runs as its layer view `fnResumeL`, in
  which every `byval` argument's end is `memOp stL id (Op.freeCopy x)` (`callInst_freeCopy`,
  `fnResume_eq_layer`): the copies are made marked (`Mem.allocCopy_copyAt`) and the mark, a
  static field, is what `freeCopy`'s guard reads. `callInst_freeCopy` is stated from `OwnedLt` at
  the call instruction's start, the state predicate of the layer equivalence (`Mem.Wf` gives it,
  `ownedLt_of_wf`); `OwnedLt` holds at every configuration of the reference run, from the empty
  memory through module initialisation, so the guard holds at every call instruction of that run
  with no hypothesis (`runAt_callInst_freeCopy`, `IR/CallKept/Owned.lean`), and the whole reference
  run equals the run of the layer semantics `semL` (`runAt_eq_layer`, `IR/CallKept/Layer.lean`).
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst

section
variable {w : Who}

/-- **The primitive obligations hold** for every configuration and module. -/
theorem keepSteps (cfg : SemCfg) (m : Module) : KeepSteps cfg m where
  init := init_kept cfg m
  fnStep := fnStep_kept cfg m
  envStep := envStep_kept cfg m
  fnResume g fr g' r h := fnResume_kept m g g' fr r h
  envResume g e g' r h := envResume_kept g g' e r h

end

end LLVM2Lean.IR.CallKept

namespace LLVM2Lean.IR

open LLVM2Lean FVM MemInst CallKept

variable {cfg : SemCfg} {m : Module}

section
variable {w : Who}

/-- **A whole call keeps `CallKept`**: every call `c` of every module,
started with global part `g`, ends, if it returns or unwinds to its caller, with a global part
`g'` such that `CallKept g g'`. -/
theorem Module.call_kept (cfg : SemCfg) (m : Module) (g : Glob) (c : CallTarget) :
    KT (Pre g) (Module.call cfg m c) (fun _ s => Post g s) :=
  Module.call_kept_of (keepSteps cfg m) g c

/-- `Module.call_kept` on the explicit-stack machine from the empty stack. -/
theorem Module.runM_call_kept (cfg : SemCfg) (m : Module) (g : Glob) (c : CallTarget) :
    KT (Pre g) (runM (sem cfg m) (.call c [])) (fun _ s => Post g s) :=
  Module.runM_call_kept_of (keepSteps cfg m) g c

/-- `Module.call_kept` read off a run. -/
theorem Module.call_kept_run (c : CallTarget) {o : Orc} {s s' : St} {l : List Event} {r : Ret}
    (h : (Module.call cfg m c).run o s = .ret l (.ok r, s')) :
    CallKept (globOf s.mem) (globOf s'.mem) :=
  Module.call_kept_run_of (keepSteps cfg m) c h

/-- **The access guard after a call**: the access guard (the global half of the access check) that
held before the call holds after it. `AccessOK` has no liveness clause: the callee may have freed
the block, and the access is then UB. -/
theorem Module.call_accessOK (c : CallTarget) {o : Orc} {s s' : St} {l : List Event} {r : Ret}
    (h : (Module.call cfg m c).run o s = .ret l (.ok r, s')) {q : Ptr} {n a : Nat}
    {acc : Mem.Access} (hA : AccessOK (globOf s.mem) q n a acc) :
    AccessOK (globOf s'.mem) q n a acc :=
  Module.call_accessOK_of (keepSteps cfg m) c h hA

/-- **`alloca`'s guard after a call.** -/
theorem Module.call_frames_ne_nil (c : CallTarget) {o : Orc} {s s' : St} {l : List Event}
    {r : Ret} (h : (Module.call cfg m c).run o s = .ret l (.ok r, s')) (hf : s.mem.frames ≠ []) :
    s'.mem.frames ≠ [] :=
  Module.call_frames_ne_nil_of (keepSteps cfg m) c h hf

end

end LLVM2Lean.IR

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst

/-! ## A call of a function or a declaration as its caller sees it

From the caller's state just before a `call` (or `invoke`) instruction that suspends the frame
(its callee is a function or a declaration) to its state after `fnResume` continues the frame:
`CallKept`. The step that suspends the frame keeps `CallKept` except that the call's `byval`
copies are charged (`CallKeptBy`, `kt_beginCall_callKept`) and that a `tail` call hides the
caller's own memory frame and its `byval` parameter blocks (`hideFrame fn ρ true`); the callee
keeps `CallKept` (`Module.call_kept`), so the frames are the same, `fnResume` gives the charge
back first (`kt_releaseCopies_callerSusp`) and its reveal (`hideFrame fn ρ false`) makes exactly
those blocks visible again.
`CallerSusp` is that relation at the suspension. It differs from `SuspKept`, the link of the frame
invariant, by its reference point: `SuspKept` relates the activation's snapshot (the global part
when the caller itself was called) to the suspension, and the frame's own blocks are not the
snapshot's; here the reference is the caller's state just before the call, whose own frame's
blocks are visible and hidden by a `tail` call.

An intrinsic call does not suspend the frame and is not covered here: a `tail` memory intrinsic
hides and reveals within one step (`fnKept_hidden_bind`), and `stacksave` and `stackrestore` move
the frame, so no `CallKept` lemma covers every intrinsic call. -/

section
variable [Who]

/-- **The caller's relation at a suspension**: from the caller's global part `g` just before the
call instruction to `g'` while the frame `fr` is suspended in it. `CallKept`, except that the
call's `byval` copies are charged (`used` is up by `fr.copyCharge`, given back first by
`fnResume`), and a block of `g` visible before may be hidden when the call is a `tail` call and
the block is the caller's own memory frame's or a `byval` parameter block (`tailHidden`). -/
def CallerSusp (m : Module) (fr : FnFrame) (g g' : Glob) : Prop :=
  MemInst.GRel g g' ∧ g'.frames = g.frames ∧ g'.used = g.used + fr.copyCharge ∧
    ∀ b, g.Visible b → g'.Visible b ∨ (fr.tail = true ∧ (b ∈ g.topBlks ∨ b ∈ tailHidden m fr))

end

namespace CallerSusp

variable {m : Module} {fr : FnFrame} {g g₁ g₂ : Glob}

section
variable {w : Who}

/-- After the arguments, with the copies' charge the frame records. -/
theorem of_callKeptBy {n : Nat} (hc : fr.copyCharge = n) (h : CallKeptBy n g g₁) :
    CallerSusp m fr g g₁ :=
  ⟨h.grel, h.frames, hc ▸ h.used, fun b hb => .inl (h.visible b hb)⟩

/-- A callee's `CallKept` extends it. -/
theorem callKept (h : CallerSusp m fr g g₁) (h₂ : CallKept g₁ g₂) : CallerSusp m fr g g₂ :=
  ⟨h.1.trans h₂.grel, h₂.frames.trans h.2.1, h₂.used.trans h.2.2.1,
    fun b hb => (h.2.2.2 b hb).imp (h₂.visible b) id⟩

/-- Without a `tail` call nothing is hidden, and once the charge is given back: `CallKept`. -/
theorem toCallKept (h : CallerSusp m fr g g₁) (ht : fr.tail = false) (hc : fr.copyCharge = 0) :
    CallKept g g₁ :=
  ⟨h.1, h.2.1, by rw [h.2.2.1, hc, Nat.add_zero],
    fun b hb => (h.2.2.2 b hb).resolve_right fun ⟨h', _⟩ => by simp [ht] at h'⟩

/-- `CallerSusp` reads of the suspended frame only its function, its scope, its `tail` flag and
its copies' charge. -/
theorem of_eq {fr' : FnFrame} (h : CallerSusp m fr g g₁) (hfn : fr'.fn = fr.fn)
    (he : fr'.env = fr.env) (ht : fr'.tail = fr.tail) (hc : fr'.copyCharge = fr.copyCharge) :
    CallerSusp m fr' g g₁ := by
  have hh : tailHidden m fr' = tailHidden m fr := by unfold tailHidden; rw [hfn, he]
  exact ⟨h.1, h.2.1, hc ▸ h.2.2.1,
    fun b hb => (h.2.2.2 b hb).imp id fun ⟨h₁, h₂⟩ => ⟨ht ▸ h₁, hh ▸ h₂⟩⟩

end

end CallerSusp

section
variable {w : Who}

/-- **A `tail` call's hide, at the caller**: from `CallKept g` with the call's copies charged, the
caller's relation at the suspension of a frame of function `fn` and scope `ρ` whose `tail` flag is
set. -/
theorem callerSusp_hideFrame {m : Module} {g : Glob} {fn : Func} {ρ : Env} {fr : FnFrame}
    (hf : m.funcs[fr.fn]? = some fn) (he : fr.env = ρ) (ht : fr.tail = true) :
    KT (fun s => CallKeptBy fr.copyCharge g (globOf s.mem)) (hideFrame fn ρ true)
      (fun _ s => CallerSusp m fr g (globOf s.mem)) := by
  refine KT.intro fun s₀ hk => (hideFrame_mem fn ρ true s₀).conseq (fun _ h => h)
    fun _ s ⟨L, hs⟩ => ?_
  have hkm := callKept_setNoModRef
    (hideAll (byvalBlks fn ρ) true (hideAll (topBlks s₀.mem) true s₀.mem)) L true
  refine ⟨?_, ?_, ?_, fun b hb => ?_⟩
  · rw [hs]; exact ((hk.grel.trans (grel_hideAll _ _ _)).trans (grel_hideAll _ _ _)).trans hkm.grel
  · rw [hs, hkm.frames, frames_hideAll, frames_hideAll]; exact hk.frames
  · rw [hs, hkm.used, used_hideAll, used_hideAll]; exact hk.used
  · by_cases hm : b ∈ byvalBlks fn ρ
    · refine .inr ⟨ht, .inr ?_⟩
      unfold tailHidden; rw [hf, he]; exact hm
    · by_cases ht' : b ∈ topBlks s₀.mem
      · refine .inr ⟨ht, .inl ?_⟩
        rw [topBlks_globOf, topBlks_eq_of_frames hk.frames] at ht'
        exact ht'
      · refine .inl ?_
        rw [hs]
        exact hkm.visible b
          (visible_hideAll_of_not_mem hm (visible_hideAll_of_not_mem ht' (hk.visible b hb)))

/-- **`fnResume`'s reveal, at the caller**: the caller's relation at the suspension of a frame of
function `fn`, its charge given back, becomes `CallKept` again. -/
theorem callKept_hideFrame_reveal {m : Module} {g : Glob} {fn : Func} {fr : FnFrame}
    (hf : m.funcs[fr.fn]? = some fn) (hc : fr.copyCharge = 0) :
    KT (fun s => CallerSusp m fr g (globOf s.mem)) (hideFrame fn fr.env false)
      (fun _ s => CallKept g (globOf s.mem)) := by
  refine KT.intro fun s₀ hsk => (hideFrame_mem fn fr.env false s₀).conseq (fun _ h => h)
    fun _ s ⟨L, hs⟩ => ?_
  have hk₁ := callKept_hideAll_false (topBlks s₀.mem) s₀.mem
  have hk₂ := callKept_hideAll_false (byvalBlks fn fr.env) (hideAll (topBlks s₀.mem) false s₀.mem)
  have hk₃ := callKept_setNoModRef
    (hideAll (byvalBlks fn fr.env) false (hideAll (topBlks s₀.mem) false s₀.mem)) L false
  have hk' := hsk.callKept ((hk₁.trans hk₂).trans hk₃)
  rw [← hs] at hk'
  refine ⟨hk'.1, hk'.2.1, by rw [hk'.2.2.1, hc, Nat.add_zero], fun b hb => ?_⟩
  have hlt₀ : b < (globOf s₀.mem).blocks.size := by
    obtain ⟨k, hk, -⟩ := hb
    obtain ⟨h₁, -⟩ := Array.getElem?_eq_some_iff.mp hk
    exact Nat.lt_of_lt_of_le h₁ hsk.1.count
  rcases hk'.2.2.2 b hb with hv | ⟨_, hm | hm⟩
  · exact hv
  · -- the caller's own frame's block: revealed by the first `hideAll`, kept by the second
    have hm' : b ∈ topBlks s₀.mem := by
      rw [topBlks_globOf, topBlks_eq_of_frames hsk.2.1]; exact hm
    rw [hs]
    exact hk₃.visible b (hk₂.visible b (visible_hideAll_false hm' hlt₀))
  · have hm' : b ∈ byvalBlks fn fr.env := by unfold tailHidden at hm; rw [hf] at hm; exact hm
    have hlt : b < (globOf (hideAll (topBlks s₀.mem) false s₀.mem)).blocks.size :=
      Nat.lt_of_lt_of_le hlt₀ hk₁.grel.count
    rw [hs]
    exact hk₃.visible b (visible_hideAll_false hm' hlt)

/-- **A call's copies' charge, at the caller**: from `CallKept g`, `CallKept` with the `n`
bytes charged. -/
theorem kt_chargeCopies_by {g : Glob} {cfg : SemCfg} {n : Nat} :
    KT (fun s => CallKept g (globOf s.mem)) (chargeCopies cfg n)
      (fun _ s => CallKeptBy n g (globOf s.mem)) :=
  KT.chargeCopies (fun hn _ h => hn ▸ CallKeptBy.of_callKept h) fun s h mm hm => by
    obtain rfl := charge_ok hm
    exact ⟨h.grel.trans (grel_charged _ _), h.frames, congrArg (· + n) h.used, h.visible⟩

/-- **A call's arguments, at the caller**: the checks and the copies keep `CallKept` (the copies are
fresh blocks owned by no frame), and the copies' charge `n` stays in use. -/
theorem kt_evalCallArgs_by {g : Glob} {cfg : SemCfg} {n : Nat} {ρ : Env} {ps : List ParamAttrs}
    {i : Nat} {as : List Arg} {pend : Option String} :
    KT (fun s => CallKept g (globOf s.mem)) (evalCallArgs cfg n ρ ps i as pend)
      (fun _ s => CallKeptBy n g (globOf s.mem)) := by
  unfold evalCallArgs
  refine (keeps_checkCallArgs i as).kt_bind (fun _ _ h hk => CallKept.trans h hk) fun _ => ?_
  refine (keeps_checkStoreBacks _).kt_bind (fun _ _ h hk => CallKept.trans h hk) fun _ => ?_
  refine (keeps_raiseRefused _).kt_bind (fun _ _ h hk => CallKept.trans h hk) fun _ => ?_
  refine kt_chargeCopies_by.bind fun _ => ?_
  exact (keeps_makeCopies _ _).kt fun _ _ _ h hk => h.callKept hk

/-- `kt_evalCallArgs_by` at a call's charge (`beginCall`'s, for a call target). -/
theorem kt_evalCallArgs_copyCharge {g : Glob} {cfg : SemCfg} {c : Call} {ρ : Env}
    {ps : List ParamAttrs} {i : Nat} {as : List Arg} {pend : Option String} :
    KT (fun s => CallKept g (globOf s.mem)) (evalCallArgs cfg (c.copyCharge cfg) ρ ps i as pend)
      (fun _ s => CallKeptBy (c.copyCharge cfg) g (globOf s.mem)) :=
  kt_evalCallArgs_by

/-- **`beginCall` at the caller**: when it resolves a call target, `CallKept` holds from its
start up to the call's copies' charge (`Call.copyCharge`; the copies are fresh blocks owned by no
frame). -/
theorem kt_beginCall_callKept (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call)
    (g : Glob) :
    KT (fun s => CallKept g (globOf s.mem)) (beginCall cfg m fn ρ c)
      (fun r s => ∀ t, r = .inl t → CallKeptBy (c.copyCharge cfg) g (globOf s.mem)) := by
  unfold beginCall
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h _ _ => h
    | with_reducible exact kt_pure_inr
    | with_reducible refine kt_evalCallArgs_copyCharge.bind fun _ => ?_
    | with_reducible refine (keeps_checkCallArgs _ _).kt_bind (fun _ _ h hk => CallKept.trans h hk) fun _ => ?_
    | with_reducible refine (keeps_checkStoreBacks _).kt_bind (fun _ _ h hk => CallKept.trans h hk) fun _ => ?_
    | kt_step (fun _ _ h hk => CallKept.trans h hk)
    | with_reducible refine (keeps_vaNoteCall.kt
        (Q := fun _ s => CallKeptBy (c.copyCharge cfg) g (globOf s.mem))
        fun _ _ _ h hk => h.callKept hk).bind fun _ => ?_
    | with_reducible refine KT.any_bind fun _ => ?_)

/-- A pure suspension, from `CallKept` with the copies' charge the frame records. -/
theorem kt_susp_callKeptBy {m : Module} {g : Glob} {t : CallTarget} {fr' : FnFrame} {n : Nat}
    (hc : fr'.copyCharge = n) :
    KT (fun s => CallKeptBy n g (globOf s.mem))
      (pure (Sum.inr (Sum.inr (t, CallFrame.fn fr'))) : M StepRes)
      (SuspPost fun _ fr s => CallerSusp m fr g (globOf s.mem)) :=
  KT.pure _ fun _ h _ _ ht => by cases ht; exact CallerSusp.of_callKeptBy hc h

/-- A pure suspension after a `tail` call's hide. -/
theorem kt_susp_tail {m : Module} {g : Glob} {fr : FnFrame} {t : CallTarget} {fr' : FnFrame}
    {n : Nat} (hfn : fr'.fn = fr.fn) (he : fr'.env = fr.env) (ht : fr'.tail = true)
    (hc : fr'.copyCharge = n) :
    KT (fun s => CallerSusp m { fr with tail := true, copyCharge := n } g (globOf s.mem))
      (pure (Sum.inr (Sum.inr (t, CallFrame.fn fr'))) : M StepRes)
      (SuspPost fun _ fr s => CallerSusp m fr g (globOf s.mem)) :=
  KT.pure _ fun _ h _ _ hx => by cases hx; exact h.of_eq hfn he ht hc

/-- The callee's return attributes, read while the frame is suspended. -/
theorem kt_retAttrs_callerSusp {m : Module} {g : Glob} {fr : FnFrame} {t : CallTarget}
    {f : ParamAttrs → M StepRes} {Q : StepRes → St → Prop}
    (hf : ∀ a, KT (fun s => CallerSusp m fr g (globOf s.mem)) (f a) Q) :
    KT (fun s => CallerSusp m fr g (globOf s.mem)) (t.retAttrs m >>= f) Q :=
  keeps_targetRetAttrs.kt_bind (fun _ _ h hk => h.callKept hk) hf

/-- A `tail` call suspends the frame with its stack hidden (`callerSusp_hideFrame`). -/
theorem kt_hide_callerSusp {m : Module} {g : Glob} {fn : Func} {fr : FnFrame} {n : Nat}
    (hf : m.funcs[fr.fn]? = some fn) {f : Unit → M StepRes} {Q : StepRes → St → Prop}
    (hk : ∀ u, KT (fun s => CallerSusp m { fr with tail := true, copyCharge := n } g
      (globOf s.mem)) (f u) Q) :
    KT (fun s => CallKeptBy n g (globOf s.mem)) (hideFrame fn fr.env true >>= f) Q :=
  (callerSusp_hideFrame (fr := { fr with tail := true, copyCharge := n }) hf rfl rfl).bind hk

/-- **The step that suspends a frame, at the caller**: from the caller's global part `g` (any
state with `CallKept g`), a step of a defined function's frame that suspends it on a call ends in
the caller's relation `CallerSusp` to the suspended frame. -/
theorem kt_fnStep_callerSusp (cfg : SemCfg) (m : Module) (fr : FnFrame) (g : Glob) :
    KT (fun s => CallKept g (globOf s.mem)) (fnStep cfg m fr)
      (SuspPost fun _ fr' s => CallerSusp m fr' g (globOf s.mem)) := by
  unfold IR.fnStep
  refine KT.bind kt_funcQ fun fn => KT.intro fun s₀ ⟨hf, hs₀⟩ => ?_
  refine KT.conseq (P := fun s => CallKept g (globOf s.mem)) ?_ (fun _ h => h ▸ hs₀)
    (fun _ _ h => h)
  repeat' (first
    | with_reducible exact kt_susp_inl
    | with_reducible exact kt_susp_ret
    | with_reducible exact kt_leave_susp
    | with_reducible exact kt_susp_callKeptBy rfl
    | with_reducible exact kt_susp_tail rfl rfl ‹_› rfl
    | with_reducible refine (kt_beginCall_callKept _ _ _ _ _ g).bind fun _ => ?_
    | with_reducible refine KT.of_inl ?_
    | with_reducible refine kt_hide_callerSusp hf fun _ => ?_
    | with_reducible refine kt_retAttrs_callerSusp fun _ => ?_
    | kt_step (fun _ _ h hk => CallKept.trans h hk)
    | kt_step (fun _ _ h hk => CallKeptBy.callKept h hk)
    | with_reducible refine KT.any_bind fun _ => ?_)

/-- A jump continues the frame. -/
theorem kt_takeJump_cont {g : Glob} {fn : Func} {fr : FnFrame} {ρ : Env} {vis pushed : List Val}
    {j : Jump} :
    KT (fun s => CallKept g (globOf s.mem))
      (takeJump fn fr ρ vis pushed j >>= fun x => pure (Sum.inl x) : M (CallFrame ⊕ Ret))
      (fun x s => ∀ cf, x = .inl cf → CallKept g (globOf s.mem)) :=
  keeps_takeJump.kt_bind (fun _ _ h hk => CallKept.trans h hk) fun _ =>
    KT.pure _ fun _ h _ _ => h

end

section
variable {w : Who}

/-- **`fnResume`'s release of the copies' charge, at the caller**: the caller's relation with
nothing charged. -/
theorem kt_releaseCopies_callerSusp {m : Module} {fr : FnFrame} {g : Glob} :
    KT (fun s => CallerSusp m fr g (globOf s.mem)) (releaseCopies fr.copyCharge)
      (fun _ s => CallerSusp m { fr with copyCharge := 0 } g (globOf s.mem)) :=
  KT.releaseCopies (fun hn _ h => ⟨h.1, h.2.1, by rw [h.2.2.1, hn], h.2.2.2⟩) fun s h =>
    ⟨h.1.trans (grel_uncharged _ _), h.2.1, by
      show s.mem.used - fr.copyCharge = g.used + 0
      rw [show s.mem.used = g.used + fr.copyCharge from h.2.2.1, Nat.add_sub_cancel,
        Nat.add_zero], h.2.2.2⟩

end

/-- `fnResume_rest_with` from `CallKept g`, to a continued frame. -/
macro "fnResume_cont" : tactic => `(tactic| fnResume_rest_with (fun _ _ h hk => CallKept.trans h hk)
  (fun _ h _ _ => h) kt_takeJump_cont
  (KT.any_bind fun _ => KT.any_bind fun _ => KT.pure _ fun _ _ _ hx => by cases hx))

section
variable {w : Who}

/-- **`fnResume` at the caller**: from the caller's relation at the suspension of `fr`, when
`fnResume` continues the frame (a return, or an unwinding caught by an `invoke`'s pad),
`CallKept` from the caller's global part `g` before the call. -/
theorem kt_fnResume_callKept (m : Module) (fr : FnFrame) (r : Ret) (g : Glob) :
    KT (fun s => CallerSusp m fr g (globOf s.mem)) (fnResume m fr r)
      (fun x s => ∀ cf, x = .inl cf → CallKept g (globOf s.mem)) := by
  unfold fnResume
  refine kt_releaseCopies_callerSusp.bind fun _ => ?_
  refine KT.bind kt_funcQ fun fn => KT.intro fun s₀ ⟨hf, hs₀⟩ => ?_
  refine KT.conseq (P := fun s => CallerSusp m { fr with copyCharge := 0 } g (globOf s.mem)) ?_
    (fun _ h => h ▸ hs₀) (fun _ _ h => h)
  dsimp only
  split
  · refine (callKept_hideFrame_reveal (fr := { fr with copyCharge := 0 }) hf rfl).bind
      fun _ => ?_
    fnResume_cont
  · rename_i ht
    refine KT.conseq ?_ (fun _ h => h.toCallKept (by simpa using ht) rfl) (fun _ _ h => h)
    fnResume_cont

/-- **A call of a function or a declaration as its caller sees it**: a step of a defined
function's frame `fr` that suspends it on a call to `t` (the frame `fr'`, from state `s₀` to `s₁`),
the callee's run (`Module.call`, to `s₂`) and `fnResume`'s continuation of the frame (to `s₃`),
with the same oracles: `CallKept` from `s₀` to `s₃`, a `tail` call's hide and reveal included. A
`fnResume` that ends the frame (an unwinding past it) is not a continuation and is not covered. -/
theorem callInst_kept (cfg : SemCfg) (m : Module) (fr : FnFrame) {o : Orc} {s₀ s₁ s₂ s₃ : St}
    {l₁ l₂ l₃ : List Event} {t : CallTarget} {fr' : FnFrame} {r : Ret} {cf : CallFrame}
    (h₁ : (fnStep cfg m fr).run o s₀ = .ret l₁ (.ok (.inr (.inr (t, .fn fr'))), s₁))
    (h₂ : (Module.call cfg m t).run o s₁ = .ret l₂ (.ok r, s₂))
    (h₃ : (fnResume m fr' r).run o s₂ = .ret l₃ (.ok (.inl cf), s₃)) :
    CallKept (globOf s₀.mem) (globOf s₃.mem) := by
  have hs₁ := (kt_fnStep_callerSusp (w := w) cfg m fr (globOf s₀.mem)).run (o := o) (s := s₀)
    (CallKept.refl _)
  rw [h₁] at hs₁
  have hs₂ := (hs₁ t fr' rfl).callKept (Module.call_kept_run t h₂)
  have hs₃ := (kt_fnResume_callKept (w := w) m fr' r (globOf s₀.mem)).run (o := o) (s := s₂) hs₂
  rw [h₃] at hs₃
  exact hs₃ cf rfl

end

/-! ## `freeCopy` at the call's end, composed at the caller

The pieces are in `IR/CallKept/Step.lean`: at a step that suspends the frame, the call's `byval`
arguments are marked copies (`kt_fnStep_copies`); the callee keeps that
(`CopiesOK.callKept`), so does the reveal (`copiesOK_hideFrame`), and each argument's end keeps it
for the others (`kt_argAtExit_copies`); where it holds, a `byval` argument's end is the layer's
`Op.freeCopy` (`argAtExit_freeCopy_eq`). Chained here: `fnResume` runs, from the callee's end,
as `fnResumeL`, the same function in which every `byval` argument's end is
`memOp stL id (Op.freeCopy x)` (`argAtExitL`, through `checkReturnedArgsL`, `unwindArgsL` and
`callResultL`). The equality is run for run (`RunEqOn`), from every state where the call's
arguments satisfy `CopiesOK` (`fnResume_eq_layer`), which a call instruction gives
(`callInst_freeCopy`, stated from `OwnedLt` at its start; `Mem.Wf` gives `OwnedLt`,
`ownedLt_of_wf`). -/

section
variable [Who]

/-- Two programs whose runs agree from every state satisfying `P`. -/
def RunEqOn {α : Type} (P : St → Prop) (x y : M α) : Prop :=
  ∀ o s, P s → x.run o s = y.run o s

end

namespace RunEqOn

variable {α β : Type} {P P' : St → Prop} {x y : M α} {f g : α → M β}

section
variable {w : Who}

theorem refl : RunEqOn P x x := fun _ _ _ => rfl

theorem mono (h : ∀ s, P' s → P s) (hxy : RunEqOn P x y) : RunEqOn P' x y :=
  fun o s hs => hxy o s (h s hs)

/-- **Sequencing**: the prefixes agree from `P` and the prefix ends in `R`, from which the
continuations agree. -/
theorem bind {R : α → St → Prop} (hxy : RunEqOn P x y) (hx : KT P x R)
    (hfg : ∀ a, RunEqOn (R a) (f a) (g a)) : RunEqOn P (x >>= f) (y >>= g) := by
  intro o s hs
  have hr := hx.run (o := o) hs
  have he := hxy o s hs
  cases h : x.run o s with
  | ret l p =>
    obtain ⟨res, s'⟩ := p
    cases res with
    | ok a =>
      rw [h] at hr
      rw [SemM.run_bind_ok h, SemM.run_bind_ok (he.symm.trans h), hfg a o s' hr]
    | error e => rw [SemM.run_bind_error h, SemM.run_bind_error (he.symm.trans h)]
  | div d => rw [SemM.run_bind_div h, SemM.run_bind_div (he.symm.trans h)]

/-- UB in front of anything. -/
theorem ub_bind (w : String) : RunEqOn P ((IR.ub w : M α) >>= f) ((IR.ub w : M α) >>= g) :=
  fun _ _ _ => by rw [SemM.run_bind_error rfl, SemM.run_bind_error rfl]

end

end RunEqOn

section
variable [Who]

/-- **An argument's end as the memory layer sees it**: a `byval` copy's free is the layer's
operation `Op.freeCopy` through the lens, then the copy leaves the stack's list (`Stack.dropCopy`)
(`argAtExit`, `IR/Sem/Frame.lean`, otherwise). -/
def argAtExitL (a : ParamAttrs) (unwind : Bool) (x : Val) : M Unit :=
  if a.byval.isSome then do
    Memory.memOp stL id (Op.freeCopy x)
    stackWrite (Stack.dropCopy x)
  else argAtExit a unwind x

/-- `checkReturnedArgs` (`IR/Sem/Step.lean`) with `argAtExitL`. -/
def checkReturnedArgsL (ret : Ty) (v : Val) : List Arg → List Val → M Unit
  | [], _ => pure ()
  | _ :: _, [] => pure ()
  | ⟨_, _, a⟩ :: as, x :: xs => do
    argAtExitL a false x
    checkReturnedArgsL ret v as xs

/-- `unwindCopies` (`IR/Sem/Step.lean`) with `argAtExitL`. -/
def unwindCopiesL : List Arg → List Val → M Unit
  | [], _ => pure ()
  | _ :: _, [] => pure ()
  | ⟨_, _, a⟩ :: as, x :: xs => do
    if a.byval.isSome then argAtExitL a true x
    unwindCopiesL as xs

/-- `callResult` (`IR/Sem/Step.lean`) with `checkReturnedArgsL`. -/
def callResultL (c : Call) (callee : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate := {}) : M Val := do
  if c.attrs.noreturn then ub "a noreturn call returned"
  checkReturnedArgsL c.fty.ret v c.args args
  let w ← checkAttrsAll "call result" [callee, c.retAttrs] c.md v
  if returnedArgsBad c.fty.ret v c.args args then
    ub "returned: the call's result is not its argument (LLVM replaces the result by it)"
  if late.retdBad v then
    ub "returned: the result is not the argument (LLVM replaces the call's result by it)"
  match late.why? v with
  | some why => unsupported why
  | none => return w

/-- **`fnResume` as the memory layer sees it** (`IR/Sem/Step.lean`, with `callResultL` and
`unwindCopiesL`): every `byval` argument's end is `memOp stL id (Op.freeCopy x)`. -/
def fnResumeL (m : Module) (fr : FnFrame) (r : Ret) : M (CallFrame ⊕ Ret) := do
  releaseCopies fr.copyCharge
  let fn ← m.func? fr.fn
  let ρ := fr.env
  if fr.tail then hideFrame fn ρ false
  match r with
  | .ret v => do
    let v ← callResultL fr.site fr.calleeRet fr.callArgs v fr.calleeLate
    match fr.k with
    | .inst => return .inl (.fn { fr with pc := fr.pc + 1, env := ρ.push v, tail := false,
                                          site := default, calleeRet := {}, callArgs := [],
                                          copyCharge := 0, calleeLate := {} })
    | .invoke normal _ => return .inl (← takeJump fn fr ρ [v] [] normal)
  | .unwind e => do
    if fr.site.attrs.nounwind then ub "a nounwind call unwound"
    unwindArgs fr.site.args fr.callArgs
    let pad ← padFor m fn fr.k e
    unwindCopiesL fr.site.args fr.callArgs
    match pad with
    | some (unwind, e') => return .inl (← takeJump fn fr ρ [] [e'] unwind)
    | none =>
      vaExit fn
      if fn.attrs.nounwind then ub "unwinding out of a nounwind function"
      exitParams true true (ρ[·]?) fn.paramAttrs 0
      popFrame
      return .inr (.unwind e)

end

section
variable {w : Who}

/-- The end of the first argument, under `CopiesOK`, is its layer view (`argAtExit_freeCopy_eq`). -/
theorem argAtExit_eq_layer {t : Ty} {o : Opd} {a : ParamAttrs} {as : List Arg} {x : Val}
    {xs : List Val} {unwind : Bool} :
    RunEqOn (fun s => CopiesOK (⟨t, o, a⟩ :: as) (x :: xs) (globOf s.mem)) (argAtExit a unwind x)
      (argAtExitL a unwind x) := by
  intro orc s h
  unfold argAtExitL
  cases hb : a.byval.isSome with
  | true => simp only [↓reduceIte]; exact argAtExit_freeCopy_eq orc s h hb
  | false => simp only [Bool.false_eq_true, ↓reduceIte]

/-- **The returned call's arguments end through the layer**, under `CopiesOK`. -/
theorem checkReturnedArgs_eq_layer (ret : Ty) (v : Val) :
    ∀ (as : List Arg) (xs : List Val), RunEqOn (fun s => CopiesOK as xs (globOf s.mem))
      (checkReturnedArgs ret v as xs) (checkReturnedArgsL ret v as xs)
  | [], _ => by rw [checkReturnedArgs, checkReturnedArgsL]; exact RunEqOn.refl
  | _ :: _, [] => by rw [checkReturnedArgs, checkReturnedArgsL]; exact RunEqOn.refl
  | ⟨t, o, a⟩ :: as, x :: xs => by
    rw [checkReturnedArgs, checkReturnedArgsL]
    exact RunEqOn.bind argAtExit_eq_layer kt_argAtExit_copies fun _ =>
      checkReturnedArgs_eq_layer ret v as xs

/-- **The unwound call's copies end through the layer**, under `CopiesOK`. -/
theorem unwindCopies_eq_layer :
    ∀ (as : List Arg) (xs : List Val), RunEqOn (fun s => CopiesOK as xs (globOf s.mem))
      (unwindCopies as xs) (unwindCopiesL as xs)
  | [], _ => by rw [unwindCopies, unwindCopiesL]; exact RunEqOn.refl
  | _ :: _, [] => by rw [unwindCopies, unwindCopiesL]; exact RunEqOn.refl
  | ⟨t, o, a⟩ :: as, x :: xs => by
    rw [unwindCopies, unwindCopiesL]
    dsimp only
    split
    · exact RunEqOn.bind argAtExit_eq_layer kt_argAtExit_copies fun _ =>
        unwindCopies_eq_layer as xs
    · exact RunEqOn.mono (fun _ h a' x' hm => h a' x'
        (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hm)) (unwindCopies_eq_layer as xs)

theorem callResult_eq_layer (c : Call) (callee : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) :
    RunEqOn (fun s => CopiesOK c.args args (globOf s.mem)) (callResult c callee args v late)
      (callResultL c callee args v late) := by
  unfold callResult callResultL
  dsimp only
  split
  · exact RunEqOn.ub_bind _
  · exact RunEqOn.bind (checkReturnedArgs_eq_layer _ _ _ _) (KT.of_post fun _ _ => trivial)
      fun _ => RunEqOn.refl

/-- **`fnResume` is its layer view** from every state where the call's `byval` arguments are
marked copies (`CopiesOK`): every `freeCopy` of the call's copies runs as
`memOp stL id (Op.freeCopy x)`. -/
theorem fnResume_eq_layer (m : Module) (fr : FnFrame) (r : Ret) :
    RunEqOn (fun s => CopiesOK fr.site.args fr.callArgs (globOf s.mem)) (fnResume m fr r)
      (fnResumeL m fr r) := by
  unfold fnResume fnResumeL
  refine RunEqOn.bind RunEqOn.refl
    (KT.releaseCopies (Q' := fun _ s => CopiesOK fr.site.args fr.callArgs (globOf s.mem))
      (fun _ _ h => h) fun _ h => h) fun _ => ?_
  refine RunEqOn.bind RunEqOn.refl kt_funcQ fun fn => RunEqOn.mono (fun _ h => h.2) ?_
  dsimp only
  cases r <;> dsimp only <;>
  repeat' (first
    | exact RunEqOn.ub_bind _
    | exact RunEqOn.bind (callResult_eq_layer _ _ _ _ _) (KT.of_post fun _ _ => trivial)
        fun _ => RunEqOn.refl
    | exact RunEqOn.bind (unwindCopies_eq_layer _ _) (KT.of_post fun _ _ => trivial)
        fun _ => RunEqOn.refl
    | refine RunEqOn.bind RunEqOn.refl
        ((keeps_unwindArgs _ _).kt
          (Q := fun _ s => CopiesOK fr.site.args fr.callArgs (globOf s.mem))
          fun _ _ _ h hk => CopiesOK.callKept h hk) fun _ => ?_
    | refine RunEqOn.bind RunEqOn.refl copiesOK_hideFrame fun _ => ?_
    | refine RunEqOn.bind RunEqOn.refl
        (keeps_padFor.kt (Q := fun _ s => CopiesOK fr.site.args fr.callArgs (globOf s.mem))
          fun _ _ _ h hk => CopiesOK.callKept h hk) fun _ => ?_
    | split
    | dsimp only)

/-- **`freeCopy`'s guard at the call's end, from the call instruction's start**:
given a step that suspends the frame `fr` on a call, from `OwnedLt` (the layer equivalence's state
predicate; `Mem.Wf` gives it, `ownedLt_of_wf`), and the callee's run, `fnResume` runs as its layer
view `fnResumeL`, in which every `byval` argument's end is `memOp stL id (Op.freeCopy x)`. -/
theorem callInst_freeCopy (cfg : SemCfg) (m : Module) (fr : FnFrame) {o : Orc} {s₀ s₁ s₂ : St}
    {l₁ l₂ : List Event} {t : CallTarget} {fr' : FnFrame} {r : Ret}
    (hw : OwnedLt (globOf s₀.mem))
    (h₁ : (fnStep cfg m fr).run o s₀ = .ret l₁ (.ok (.inr (.inr (t, .fn fr'))), s₁))
    (h₂ : (Module.call cfg m t).run o s₁ = .ret l₂ (.ok r, s₂)) :
    (fnResume m fr' r).run o s₂ = (fnResumeL m fr' r).run o s₂ := by
  have hs₁ := (kt_fnStep_copies (w := w) cfg m fr).run (o := o) (s := s₀) hw
  rw [h₁] at hs₁
  exact fnResume_eq_layer m fr' r o s₂ ((hs₁ t fr' rfl).callKept (Module.call_kept_run t h₂))

end

end LLVM2Lean.IR.CallKept
