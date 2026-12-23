import LLVM2Lean.IR.Spec.KeepsSig.Env
import LLVM2Lean.IR.Spec.Run

/-!
# A call keeps the thread's signal state

The semantics writes the thread's signal state (`StG.sig`, `OS.ThreadSignals SigCtx`) nowhere: the
OS requests the heap issues (`LHeap.osReq`) touch the process's OS state (`StG.os`) only
(`osReqPlain`, `IR/Sem/HeapClass.lean`). So every primitive of the plain frame semantics keeps the
signal state (`Fixes StG.sig`), in every module, and so does every call (`Module.call_keepsSig`):
what a program logic proves of a call holds in the product with the signal state, with no
hypothesis on the module.

* **The walk**: one lemma per definition, bottom-up, each by unfolding the definition and walking
  its body with `keepsSig` (`semwalk`), as the walk of the OS state (`IR/Spec/KeepsOs.lean`) does:
  the leaves, with the OS entries (`IR/Spec/KeepsSig/Base.lean`, `IR/Spec/KeepsSig/Sys.lean`), a
  defined function's primitives and module initialisation (`IR/Spec/KeepsSig/Fn.lean`), the
  environment's step and resumption (`IR/Spec/KeepsSig/Env.lean`).
* **The call**: the frame invariant "the signal state is `v`" (`sigInv`), which every primitive
  keeps, gives the call's partial-correctness triple (`FrameInv.callBig`), hence `Fixes StG.sig`
  of the call, as `Module.call_keepsSig` does for the signal state.

Unlike the walk of the OS state, no lemma takes a hypothesis on the module: the OS entries write
the OS state, not the signal state, so the POSIX entries, the raw entry and the `syscall()`
intrinsic are walked like the rest.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {w : Who}

/-! ## The frame semantics -/

/-- **Every step of the frame semantics keeps the signal state**, both kinds of frame, in every
module. -/
theorem keepsSig_fstep (cfg : SemCfg) (m : Module) (f : CallFrame) :
    Fixes StG.sig ((sem (H := Mem) cfg m).fstep f) := by
  cases f with
  | fn fr => exact keepsSig_fnStep cfg m fr
  | env e => exact keepsSig_envStep cfg m e

/-- **Every resumption of the frame semantics keeps the signal state**, both kinds of frame. -/
theorem keepsSig_resume (m : Module) (f : CallFrame) (r : Ret) (cfg : SemCfg) :
    Fixes StG.sig ((sem (H := Mem) cfg m).resume f r) := by
  cases f with
  | fn fr => exact keepsSig_fnResume m fr r
  | env e => exact keepsSig_envResume e r

/-! ## The call -/

section Call

/-- The exception postcondition "the signal state is `v`", under partial correctness. -/
abbrev sigE (v : OS.ThreadSignals SigCtx) : SemM.EPost Outcome St Event :=
  ((fun _ s _ => s.sig = v), DivPost.partial)

/-- A computation that keeps the signal state satisfies the partial-correctness triple "the signal
state is `v`", at a value and at an outcome. -/
theorem triple_of_keepsSig {α : Type} {x : M α} (h : Fixes StG.sig x)
    (v : OS.ThreadSignals SigCtx) :
    Triple x (fun _ s _ => s.sig = v) (fun _ _ s _ => s.sig = v) (sigE v) :=
  ⟨fun o s hh hs => by
    show wp x _ (_, _) o s hh
    rw [SemM.wp_eq]
    have := (preserves_of_fixes h (· = v)).run o s hs
    revert this
    cases x.run o s with
    | ret l p => obtain ⟨r, s'⟩ := p; cases r <;> exact id
    | div t => exact fun _ => trivial⟩

/-- **The frame invariant "the signal state is `v`"**: every
primitive keeps it, whatever the frame, and an outcome ends with it too. -/
def sigInv (cfg : SemCfg) (m : Module) (v : OS.ThreadSignals SigCtx) :
    FrameInv Sound.DivOK Unit (sem cfg m) (sigE v) where
  pre _ _ _ s _ := s.sig = v
  post _ _ _ _ s _ := s.sig = v
  frame _ _ _ _ s _ := s.sig = v
  susp _ _ _ _ := True
  callee _ _ _ _ := ()
  init _ c := triple_of_keepsSig (keepsSig_init cfg m c) v
  fstep _ _ fr := by
    have h := triple_of_keepsSig (keepsSig_fstep (w := w) cfg m fr) v
    refine ⟨fun o s hh hs => Triple.entails_wp_of_post h (fun x o s h hx => ?_) o s hh hs⟩
    match x with
    | .inl _ => exact hx
    | .inr (.inl _) => exact hx
    | .inr (.inr (_, _)) =>
      simp only [stepPost_call, meet_apply, meet_prop_eq_and, CompleteLattice.ofProp_apply,
        ofProp_prop_eq]
      exact ⟨trivial, hx⟩
  resume _ _ fr _ r _ := by
    have h := triple_of_keepsSig (keepsSig_resume (w := w) m fr r cfg) v
    exact ⟨fun o s hh hs => Triple.entails_wp_of_post h
      (fun x _ _ _ hx => by cases x <;> exact hx) o s hh hs⟩
  divPre _ _ _ _ h _ := divOK_partial h
  divFrame _ _ _ _ _ h _ := divOK_partial h

/-- **A call keeps the signal state `v`** (partial correctness: every run that returns or raises
an outcome ends with the signal state `v`, if it started with it). -/
theorem Module.call_sig (cfg : SemCfg) (m : Module) (c : CallTarget)
    (v : OS.ThreadSignals SigCtx) :
    Triple (Module.call cfg m c) (fun _ s _ => s.sig = v) (fun _ _ s _ => s.sig = v) (sigE v) :=
  (sigInv cfg m v).callBig () c

/-- **A call keeps the signal state**: every run of `Module.call cfg m c` that returns or raises an
outcome ends with the signal state it started with, in every module. -/
theorem Module.call_keepsSig (cfg : SemCfg) (m : Module)
    (c : CallTarget) : Fixes StG.sig (Module.call cfg m c) := by
  refine Fixes.of_run fun o s l r s' hr => ?_
  have h := (Module.call_sig (w := w) cfg m c s.sig).le_wp o s [] rfl
  rw [SemM.wp_eq, hr] at h
  cases r <;> exact h

end Call

end LLVM2Lean.IR
