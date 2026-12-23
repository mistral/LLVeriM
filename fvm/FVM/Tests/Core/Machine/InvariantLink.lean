import FVM.Core.Machine.InvariantLink
import FVM.Tests.Core.Machine.Invariant

/-!
# Tests for `FVM.Core.Machine.InvariantLink`

* **The special case and back.** The toy checker soundness of `FVM.Tests.Core.Machine.Invariant`
  taken to the linked development (`FrameInv.toLink`), then back to a frame invariant over sets of
  ghosts (`FrameInvLink.callBig_viaInv`): the same theorem, `no_abort`, follows from the round trip.
* **A snapshot ghost.** The toy with a stack of frames in its state (a call pushes an empty frame,
  `tick v` appends `v` to the top frame, a return pops it), and the two-state contract *a call
  ends with exactly the frame stack it started with*. The ghost is the stack at the call's start;
  the callee's ghost is the stack at the suspension, linked to the caller's by
  `∃ top, g' = top :: g`. The link lets the ghost be that snapshot directly. A `FrameInv` states
  the same contract through a set of ghosts (`FrameInvLink.toInv`; `call_restores_viaInv`),
  so the link is a convenience. Every abort is allowed.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Machine.InvariantLink

open FVM FVM.Tests.Core.Machine.Toy FVM.Tests.Core.Machine.Invariant

/-! ## The special case and back: `toLink`, then `toInv` -/

/-- `no_abort` through the linked development and back: `FrameInv.toLink`, then
`FrameInvLink.toInv` over sets of ghosts, gives the contract of the frame invariant it started
from. -/
theorem no_abort_viaLink {p : Prog} (hp : progWf p = true) (c : Call) :
    Triple (callBig (sem p : FrameSem LM Call Frame Nat) c) (fun _ _ => c.1 < p.length)
      (fun _ _ _ => True) noAbort :=
  (inv hp).toLink.callBig_viaInv (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) () c

/-! ## A snapshot ghost: a call restores the frame stack -/

/-- A stack of frames, each the list of values ticked in it. -/
abbrev Stk := List (List Nat)

/-- The toy's monad shape, a reader around outcomes around a state, with the frame stack as the
state. -/
abbrev FM := ReaderT Nat (ExceptT String (StateT Stk Option))

/-- Exception postconditions of `FM`. -/
abbrev EPF := (String → Stk → Prop) × (Unit → Prop)

/-- Every abort and divergence allowed. -/
def anyEndF : EPF := ((fun _ _ => True), fun _ => True)

/-- `tick v` appends `v` to the top frame. -/
def tickTop (v : Nat) : Stk → Stk
  | [] => []
  | f :: fs => (f ++ [v]) :: fs

instance : ToyEff FM where
  fail w := throw w
  tick v := modify (tickTop v)
  fail_bind _ _ := rfl

/-- The toy with frames in the state: `init` pushes an empty frame, a return pops it. -/
def semF (p : Prog) : FrameSem FM Call Frame Nat where
  init c := do modify (fun st => [] :: st); FVM.Tests.Core.Machine.Toy.init p c
  fstep fr := do
    let r ← FVM.Tests.Core.Machine.Toy.fstep p fr
    match (r : Frame ⊕ (Nat ⊕ (Call × Frame))) with
    | .inr (.inl _) => do modify List.tail; pure r
    | _ => pure r
  resume fr v := pure (.inl (fr.resume v))

/-- A `modify` moves the stack by its function. -/
theorem modify_tr {f : Stk → Stk} {P Q : Stk → Prop} (h : ∀ st, P st → Q (f st)) :
    Triple (modify f : FM Unit) (fun _ st => P st) (fun _ _ st => Q st) anyEndF :=
  ⟨fun _ st hp => by rw [wp_stack_eq]; exact h st hp⟩

/-- A step of the plain toy keeps the shape `top :: g` (a tick changes `top` only). -/
theorem fstep_shape (p : Prog) (g : Stk) (fr : Frame) :
    Triple (FVM.Tests.Core.Machine.Toy.fstep p fr : FM _) (fun _ st => ∃ top, st = top :: g)
      (fun _ _ st => ∃ top, st = top :: g) anyEndF := by
  simp only [FVM.Tests.Core.Machine.Toy.fstep]
  split
  · exact ⟨fun _ _ _ => by rw [wp_stack_eq]; trivial⟩
  · split
    · rename_i i _
      cases i with
      | op d e => exact Triple.pure _ fun _ _ h => h
      | tick r =>
        refine Triple.bind _ _ _ (modify_tr (P := fun st => ∃ top, st = top :: g)
          (Q := fun st => ∃ top, st = top :: g) ?_) fun _ => Triple.pure _ fun _ _ h => h
        rintro _ ⟨top, rfl⟩; exact ⟨_, rfl⟩
      | call d f as => exact Triple.pure _ fun _ _ h => h
    · exact Triple.pure _ fun _ _ h => h

/-- **The frame-stack contract**, with a snapshot ghost: the callee's ghost is the stack at the
suspension, linked to the caller's by `∃ top, g' = top :: g`. The caller's top frame (its ticks so
far) is no function of its ghost, its call or its `Frame`, since a register can be overwritten
after a tick. -/
def stackInv (p : Prog) : FrameInvLink (fun P E => ∀ r s, P r s → E.2 ()) Stk
    (semF p : FrameSem FM Call Frame Nat) anyEndF where
  pre g _ _ st := st = g
  post g _ _ _ st := st = g
  frame g _ _ _ st := ∃ top, st = top :: g
  link g _ _ _ g' := ∃ top, g' = top :: g
  init g c := by
    dsimp only [semF]
    refine Triple.bind _ _ _ (modify_tr (P := fun st => st = g) (Q := fun st => st = [] :: g)
      fun _ h => by subst h; rfl) fun _ => ?_
    simp only [FVM.Tests.Core.Machine.Toy.init]
    split
    · exact ⟨fun _ _ _ => by rw [wp_stack_eq]; trivial⟩
    · exact Triple.pure _ fun _ _ h => ⟨[], h⟩
  fstep g _ fr := by
    dsimp only [semF]
    refine Triple.bind _ _ _ (fstep_shape p g fr) fun r => ?_
    match r with
    | .inl fr' => exact Triple.pure _ fun _ _ h => h
    | .inr (.inl v) =>
      exact Triple.bind _ _ _ (modify_tr (P := fun st => ∃ top, st = top :: g)
        (Q := fun st => st = g) (by rintro _ ⟨top, rfl⟩; rfl)) fun _ =>
        Triple.pure _ fun _ _ h => h
    | .inr (.inr (c', s)) =>
      refine Triple.pure _ fun o st h => ?_
      simp only [stepPost_call, linkPre, iSup_apply, meet_apply, CompleteLattice.ofProp_apply,
        iSup_prop_eq_exists, meet_prop_eq_and, ofProp_prop_eq]
      exact ⟨st, h, rfl⟩
  resume _ _ _ _ _ _ hl := by
    dsimp only [semF]
    obtain ⟨top, rfl⟩ := hl
    exact Triple.pure _ fun _ _ h => ⟨top, h⟩
  divPre _ _ _ _ _ := trivial
  divFrame _ _ _ _ _ _ := trivial

/-- **A call restores the frame stack it started with**, whatever the program (or aborts, or
diverges). -/
theorem call_restores (p : Prog) (c : Call) (g : Stk) :
    Triple (callBig (semF p : FrameSem FM Call Frame Nat) c) (fun _ st => st = g)
      (fun _ _ st => st = g) anyEndF :=
  (stackInv p).callBig g c

/-- The same on the machine from the empty stack. -/
theorem call_restores_machine (p : Prog) (c : Call) (g : Stk) :
    Triple (runM (semF p : FrameSem FM Call Frame Nat) (.call c [])) (fun _ st => st = g)
      (fun _ _ st => st = g) anyEndF :=
  (stackInv p).runM_call_nil g c

/-- The same through a plain `FrameInv` over ghost sets (`FrameInvLink.callBig_viaInv`). -/
theorem call_restores_viaInv (p : Prog) (c : Call) (g : Stk) :
    Triple (callBig (semF p : FrameSem FM Call Frame Nat) c) (fun _ st => st = g)
      (fun _ _ st => st = g) anyEndF :=
  (stackInv p).callBig_viaInv (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) g c

-- `fact(3)` from `[[7]]`: its ticks go to frames popped since; the stack comes back as `[[7]]`.
#guard match ((callBig (semF prog : FrameSem FM Call Frame Nat) (0, [3])) 0).run.run [[7]] with
  | some (.ok v, st) => st == [[7]] && v == 6
  | _ => false

end FVM.Tests.Core.Machine.InvariantLink
