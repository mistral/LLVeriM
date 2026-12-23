import LLVM2Lean.IR.Spec.KeepsOs.Env
import LLVM2Lean.IR.Spec.Run

/-!
# A call keeps the OS state

The semantics writes the process's OS state (`StG.os`) only through the heap's OS requests
(`LHeap.osReq`), which only the OS entries issue: the POSIX entries (`Sys.exec`, `Sys.resume`;
`Libc.Fn.callsOs`) and the raw entry (`Sys.raw`; `Intrinsic.callsOs`). So in a module that calls
none of them (`Module.noOsCalls`) every primitive of the frame semantics keeps the OS state
(`Fixes StG.os`), and so does every call (`Module.call_keepsOs`): what a program logic about the
memory proves of a call holds in the product of the memory and the OS state
(`IR/Spec/MemModel/OS.lean`, `LTriple.withOs`).

* **The walk**: one lemma per definition, bottom-up, each by unfolding the definition and walking
  its body with `keepsOs` (`semwalk`): a defined function's primitives and module initialisation
  (`IR/Spec/KeepsOs/Fn.lean`, the list of the exit-state walk), the environment's step and
  resumption (`IR/Spec/KeepsOs/Env.lean`, the list of the relocation walk).
* **The call**: the frame invariant "the OS state is `v`" (`osInv`), which every primitive keeps,
  gives the call's partial-correctness triple (`FrameInv.callBig`), hence `Fixes StG.os` of the
  call, as `Module.call_noHandlers` does for the exit handlers (`IR/Spec/Run.lean`).

An entry that writes the OS state has no lemma in the walk; the lemmas of the definitions that
reach it take the hypothesis that the call is not one of its: the C library's dispatch
(`keepsOs_libcExec`, the built-in), the intrinsics (`keepsOs_intrinsicExec`) and a call's start
(`keepsOs_beginCall`, the call), and the two steps (`keepsOs_fnStep`, `keepsOs_envStep`, the
module, `Module.noOsCalls`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR

open LLVM2Lean FVM

variable {w : Who}

/-! ## The frame semantics -/

/-- **Every step of the frame semantics keeps the OS state**, both kinds of frame, in a module
without system calls. -/
theorem keepsOs_fstep (cfg : SemCfg) (m : Module) (hm : m.noOsCalls = true) (f : CallFrame) :
    Fixes StG.os ((sem (H := Mem) cfg m).fstep f) := by
  cases f with
  | fn fr => exact keepsOs_fnStep cfg m fr hm
  | env e => exact keepsOs_envStep cfg m e hm

/-- **Every resumption of the frame semantics keeps the OS state**, both kinds of frame. -/
theorem keepsOs_resume (m : Module) (f : CallFrame) (r : Ret) (cfg : SemCfg) :
    Fixes StG.os ((sem (H := Mem) cfg m).resume f r) := by
  cases f with
  | fn fr => exact keepsOs_fnResume m fr r
  | env e => exact keepsOs_envResume e r

/-! ## The call -/

section Call

/-- The exception postcondition "the OS state is `v`", under partial correctness. -/
abbrev osE (v : OS.State PosixExt) : SemM.EPost Outcome St Event :=
  ((fun _ s _ => s.os = v), DivPost.partial)

/-- A computation that keeps the OS state satisfies the partial-correctness triple "the OS state
is `v`", at a value and at an outcome. -/
theorem triple_of_keepsOs {α : Type} {x : M α} (h : Fixes StG.os x) (v : OS.State PosixExt) :
    Triple x (fun _ s _ => s.os = v) (fun _ _ s _ => s.os = v) (osE v) :=
  ⟨fun o s hh hs => by
    show wp x _ (_, _) o s hh
    rw [SemM.wp_eq]
    have := (preserves_of_fixes h (· = v)).run o s hs
    revert this
    cases x.run o s with
    | ret l p => obtain ⟨r, s'⟩ := p; cases r <;> exact id
    | div t => exact fun _ => trivial⟩

/-- **The frame invariant "the OS state is `v`"** in a module without system calls: every
primitive keeps it, whatever the frame, and an outcome ends with it too. -/
def osInv (cfg : SemCfg) (m : Module) (hm : m.noOsCalls = true) (v : OS.State PosixExt) :
    FrameInv Sound.DivOK Unit (sem cfg m) (osE v) where
  pre _ _ _ s _ := s.os = v
  post _ _ _ _ s _ := s.os = v
  frame _ _ _ _ s _ := s.os = v
  susp _ _ _ _ := True
  callee _ _ _ _ := ()
  init _ c := triple_of_keepsOs (keepsOs_init cfg m c) v
  fstep _ _ fr := by
    have h := triple_of_keepsOs (keepsOs_fstep (w := w) cfg m hm fr) v
    refine ⟨fun o s hh hs => Triple.entails_wp_of_post h (fun x o s h hx => ?_) o s hh hs⟩
    match x with
    | .inl _ => exact hx
    | .inr (.inl _) => exact hx
    | .inr (.inr (_, _)) =>
      simp only [stepPost_call, meet_apply, meet_prop_eq_and, CompleteLattice.ofProp_apply,
        ofProp_prop_eq]
      exact ⟨trivial, hx⟩
  resume _ _ fr _ r _ := by
    have h := triple_of_keepsOs (keepsOs_resume (w := w) m fr r cfg) v
    exact ⟨fun o s hh hs => Triple.entails_wp_of_post h
      (fun x _ _ _ hx => by cases x <;> exact hx) o s hh hs⟩
  divPre _ _ _ _ h _ := divOK_partial h
  divFrame _ _ _ _ _ h _ := divOK_partial h

/-- **A call keeps the OS state `v`** in a module without system calls (partial correctness:
every run that returns or raises an outcome ends with the OS state `v`, if it started with it). -/
theorem Module.call_os (cfg : SemCfg) (m : Module) (hm : m.noOsCalls = true) (c : CallTarget)
    (v : OS.State PosixExt) :
    Triple (Module.call cfg m c) (fun _ s _ => s.os = v) (fun _ _ s _ => s.os = v) (osE v) :=
  (osInv cfg m hm v).callBig () c

/-- **A call keeps the OS state**: every run of `Module.call cfg m c` that returns or raises an
outcome ends with the OS state it started with, in every module without system calls
(`Module.noOsCalls`). -/
theorem Module.call_keepsOs (cfg : SemCfg) (m : Module) (hm : m.noOsCalls = true)
    (c : CallTarget) : Fixes StG.os (Module.call cfg m c) := by
  refine Fixes.of_run fun o s l r s' hr => ?_
  have h := (Module.call_os (w := w) cfg m hm c s.os).le_wp o s [] rfl
  rw [SemM.wp_eq, hr] at h
  cases r <;> exact h

end Call

end LLVM2Lean.IR
