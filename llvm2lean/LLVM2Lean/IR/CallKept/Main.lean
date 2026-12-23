import FVM.Core.Machine.InvariantLink
import FVM.Core.Machine.Invariant
import LLVM2Lean.IR.CallKept.Defs
import LLVM2Lean.IR.Sound.Logic

/-!
# Every call keeps `CallKept`, from its primitive obligations

The assertions of `IR/CallKept/Defs.lean` form a `FrameInvLink`
(`FVM/Core/Machine/InvariantLink.lean`) of `sem cfg m` under the exception postcondition that allows
every outcome and divergence (`anyErr`: a run that ends in an `Outcome` ends the program; partial
correctness). Its ghost is the memory's global part at the call's start
(`Pre g s : globOf s.mem = g`), which `FrameInv` cannot express: a callee's ghost is the global part
at the suspension, linked to its caller's by `Link`. Given the five primitive obligations
(`KeepSteps`, in the style of Sound's `FrameSteps`, `IR/Sound/Main.lean`), every call keeps
`CallKept` on the big step (`Module.call_kept_of`) and on the machine from the empty stack
(`Module.runM_call_kept_of`), so the access guard and `alloca`'s guard hold after a call if they
held before it (`Module.call_accessOK_of`, `Module.call_frames_ne_nil_of`). The obligations are
proved in `IR/CallKept/Steps.lean` (`keepSteps`), which states these without the hypothesis
(`Module.call_kept`, …).

`KT P x Q` is the state triple of this development: Sound's `ST` (`IR/Sound/Logic.lean`) with every
outcome allowed instead of every outcome but `illFormed`; an `ST` gives a `KT` (`ST.toKT`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst Sound
variable {w : Who}

/-! ## The state logic: every outcome allowed -/

/-- Every outcome, and divergence (partial correctness), allowed. -/
def anyErr : SemM.EPost Outcome St Event := (fun _ _ _ => True, DivPost.partial)

theorem divOK_anyErr (P : SemM.Assn St Event) : DivOK P anyErr :=
  fun _ _ h _ => divOK_partial h

/-- **A state triple, every outcome allowed**: from a state satisfying `P`, if `x` returns `a`
then the final state satisfies `Q a`. Oracles and histories are universally quantified. -/
def KT {α : Type} (P : St → Prop) (x : M α) (Q : α → St → Prop) : Prop :=
  Triple x (fun _ s _ => P s) (fun a _ s _ => Q a s) anyErr

variable {α β : Type} {P P' : St → Prop} {Q Q' : α → St → Prop} {x : M α}

/-- A state triple read off the run. -/
theorem KT.of_run (h : ∀ o s, P s → match x.run o s with
    | .ret _ (.ok a, s') => Q a s'
    | .ret _ (.error _, _) => True
    | .div _ => True) : KT P x Q :=
  ⟨fun o s hh hs => by
    show wp x _ (_, _) o s hh
    rw [SemM.wp_eq]
    have := h o s hs
    split at this <;> simp_all [DivPost.partial]⟩

/-- The converse: a state triple speaks about every run from a `P` state that returns. -/
theorem KT.run (h : KT P x Q) {o : Orc} {s : St} (hs : P s) : match x.run o s with
    | .ret _ (.ok a, s') => Q a s'
    | .ret _ (.error _, _) => True
    | .div _ => True := by
  have := h.le_wp o s [] hs
  change wp x _ (_, _) o s [] at this
  rw [SemM.wp_eq] at this
  split <;> simp_all

theorem KT.conseq (h : KT P x Q) (hp : ∀ s, P' s → P s) (hq : ∀ a s, Q a s → Q' a s) :
    KT P' x Q' :=
  ⟨fun o s hh hs => Triple.entails_wp_of_pre_post h (fun _ _ _ h => hp _ h)
    (fun a _ _ _ h => hq a _ h) o s hh hs⟩

theorem KT.pure (a : α) (h : ∀ s, P s → Q a s) : KT P (pure a : M α) Q :=
  Triple.pure a fun _ s _ hs => h s hs

theorem KT.bind {f : α → M β} {R : α → St → Prop} {Q : β → St → Prop} (hx : KT P x R)
    (hf : ∀ a, KT (R a) (f a) Q) : KT P (x >>= f) Q :=
  Triple.bind x f (fun a _ s _ => R a s) hx hf

/-- A fact about the initial state may be assumed. -/
theorem KT.intro (h : ∀ s₀, P s₀ → KT (fun s => s = s₀) x Q) : KT P x Q :=
  ⟨fun o s hh hs => (h s hs).le_wp o s hh rfl⟩

/-- **Sound's triples are `KT`s**: `noIll` allows fewer outcomes than `anyErr`. -/
theorem ST.toKT (h : ST P x Q) : KT P x Q :=
  KT.of_run fun o s hs => by
    have := h.run (o := o) hs
    split <;> simp_all

/-! ## The primitive obligations -/

/-- **The primitives of `sem cfg m` keep the frame assertions**, one statement per primitive (as
Sound's `FrameSteps`). A running activation that started at `g` stays in `FrameA g`, ends in
`Post g`, or suspends in `Link` to the current global part; a resumption after a callee that
started at `g'` and kept `CallKept g'`, with the link from `g` to `g'`, does the same. -/
structure KeepSteps [Who] (cfg : SemCfg) (m : Module) : Prop where
  init : ∀ g c, KT (Pre g) (IR.init cfg m c) (FrameA g)
  fnStep : ∀ g fr, KT (FrameA g (.fn fr)) (fnStep cfg m fr) (StepA m g)
  envStep : ∀ g e, KT (FrameA g (.env e)) (envStep cfg m e) (StepA m g)
  fnResume : ∀ g fr g' r, SuspKept m g fr g' → KT (Post g') (fnResume m fr r) (ResumeA g)
  envResume : ∀ g e g' r, CallKept g g' → KT (Post g') (EnvFrame.resume e r) (ResumeA g)

/-- The step postcondition of `FrameInvLink`, from `StepA`: at a suspension the callee's ghost is
the current global part. -/
theorem stepPost_of_stepA {m : Module} {g : Glob} (x : StepRes) (o : Orc) (s : St)
    (h : List Event) (hx : StepA m g x s) :
    stepPost (fun fr (_ : Orc) s (_ : List Event) => FrameA g fr s)
      (fun (_ : Ret) (_ : Orc) s (_ : List Event) => Post g s)
      (linkPre (fun fr (_ : CallTarget) g' => Link m g fr g')
        fun g' (_ : CallTarget) (_ : Orc) s (_ : List Event) => Pre g' s) x o s h := by
  match x, hx with
  | .inl _, hx => exact hx
  | .inr (.inl _), hx => exact hx
  | .inr (.inr (c', fr)), hx =>
    simp only [stepPost_call, linkPre, iSup_apply, meet_apply, CompleteLattice.ofProp_apply,
      iSup_prop_eq_exists, meet_prop_eq_and, ofProp_prop_eq]
    exact ⟨globOf s.mem, hx, rfl⟩

/-- **The frame invariant with linked ghosts** of `CallKept`, from its primitive obligations. -/
def keepInv [Who] {cfg : SemCfg} {m : Module} (S : KeepSteps cfg m) :
    FrameInvLink DivOK Glob (sem cfg m) anyErr where
  pre g _ _ s _ := Pre g s
  post g _ _ _ s _ := Post g s
  frame g _ fr _ s _ := FrameA g fr s
  link g _ fr _ g' := Link m g fr g'
  init g c := S.init g c
  fstep g _ fr := by
    match fr with
    | .fn fr => exact ⟨fun o s hh hs => Triple.entails_wp_of_post (S.fnStep g fr)
            (fun x o s h hx => stepPost_of_stepA x o s h hx) o s hh hs⟩
    | .env e => exact ⟨fun o s hh hs => Triple.entails_wp_of_post (S.envStep g e)
            (fun x o s h hx => stepPost_of_stepA x o s h hx) o s hh hs⟩
  resume g _ fr _ g' r hl := by
    match fr with
    | .fn fr => exact ⟨fun o s hh h => Triple.entails_wp_of_post (S.fnResume g fr g' r hl)
            (fun x _ _ _ hx => by cases x <;> exact hx) o s hh h⟩
    | .env e => exact ⟨fun o s hh h => Triple.entails_wp_of_post (S.envResume g e g' r hl)
            (fun x _ _ _ hx => by cases x <;> exact hx) o s hh h⟩
  divPre _ _ := divOK_anyErr _
  divFrame _ _ _ := divOK_anyErr _

end LLVM2Lean.IR.CallKept

namespace LLVM2Lean.IR

open LLVM2Lean FVM MemInst CallKept

variable {w : Who} {cfg : SemCfg} {m : Module}

/-- **A whole call keeps `CallKept`**: from the primitive obligations,
every call `c` started with global part `g` ends, if it returns or unwinds to its caller, with a
global part `g'` such that `CallKept g g'`; every outcome is allowed. -/
theorem Module.call_kept_of (S : KeepSteps cfg m) (g : Glob) (c : CallTarget) :
    KT (Pre g) (Module.call cfg m c) (fun _ s => Post g s) :=
  (keepInv S).callBig g c

/-- `Module.call_kept_of` on the explicit-stack machine from the empty stack. -/
theorem Module.runM_call_kept_of (S : KeepSteps cfg m) (g : Glob) (c : CallTarget) :
    KT (Pre g) (runM (sem cfg m) (.call c [])) (fun _ s => Post g s) :=
  (keepInv S).runM_call_nil g c

/-- `Module.call_kept_of` read off a run. -/
theorem Module.call_kept_run_of (S : KeepSteps cfg m) (c : CallTarget) {o : Orc} {s s' : St}
    {l : List Event} {r : Ret} (h : (Module.call cfg m c).run o s = .ret l (.ok r, s')) :
    CallKept (globOf s.mem) (globOf s'.mem) := by
  have := (Module.call_kept_of S (globOf s.mem) c).run (o := o) (s := s) rfl
  rw [h] at this
  exact this

/-- **The access guard after a call**: the access guard (the global half of the access check) that
held before the call holds after it. `AccessOK` has no liveness clause: the callee may have freed
the block, and the access is then UB. -/
theorem Module.call_accessOK_of (S : KeepSteps cfg m) (c : CallTarget) {o : Orc} {s s' : St}
    {l : List Event} {r : Ret} (h : (Module.call cfg m c).run o s = .ret l (.ok r, s'))
    {q : Ptr} {n a : Nat} {acc : Mem.Access} (hA : AccessOK (globOf s.mem) q n a acc) :
    AccessOK (globOf s'.mem) q n a acc :=
  (Module.call_kept_run_of S c h).accessOK hA

/-- **`alloca`'s guard after a call.** -/
theorem Module.call_frames_ne_nil_of (S : KeepSteps cfg m) (c : CallTarget) {o : Orc} {s s' : St}
    {l : List Event} {r : Ret} (h : (Module.call cfg m c).run o s = .ret l (.ok r, s'))
    (hf : s.mem.frames ≠ []) : s'.mem.frames ≠ [] :=
  (Module.call_kept_run_of S c h).frames_ne_nil hf

end LLVM2Lean.IR
