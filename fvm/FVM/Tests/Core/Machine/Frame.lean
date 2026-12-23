import FVM.Tests.Core.Machine.Toy

/-!
# Tests for `FVM.Core.Machine.Frame`

The toy language of `FVM.Tests.Core.Machine.Toy` run by the machine and by the big step, in three
monads: `Option`, `StateT Nat (ExceptT String Option)` and
`ReaderT Nat (ExceptT String (LogBase Nat))` (events in the state).
Machine and big step agree on values, counters, events and aborts (`#guard`), and the main
theorems of the module are instantiated on the toy semantics (`example`); among them, no machine
step over `StateT Nat (ExceptT String Option)` ends in `none`, from the primitives (`mstep_of`).
Over the trace base, `FVM.Tests.Core.Trace.Adequacy` runs the same toy language by the big step
and by the machine's step sequence. Fixpoint induction on the big step proves a contract in the
tests of `FVM.Core.Machine.Contracts` (`callBig_induct_le` among them).
-/

open Lean.Order

namespace FVM.Tests.Core.Machine.Frame

open FVM FVM.Tests.Core.Machine.Toy

/-! ## Over `Option` -/

def runO (c : Call) : Option Nat := runM (sem prog) (.call c [])
def bigO (c : Call) : Option Nat := callBig (sem prog) c

#guard runO (0, [5]) == some 120
#guard bigO (0, [5]) == some 120
#guard runO (1, [10]) == some 55
#guard bigO (1, [10]) == some 55
#guard runO (2, [10]) == some 55
#guard bigO (2, [10]) == some 55
#guard runO (3, [6]) == some (720 + 8 + 21)
#guard bigO (3, [6]) == some (720 + 8 + 21)
-- aborts: a missing block, a missing function
#guard runO (5, []) == none
#guard bigO (9, []) == none
#guard (List.range 8).all fun n => runO (1, [n]) == bigO (1, [n])

/-! ## Over `StateT Nat (ExceptT String Option)` -/

def runS (c : Call) : SM Nat := runM (sem prog) (.call c [])
def bigS (c : Call) : SM Nat := callBig (sem prog) c

-- `fact 4` ticks the results of `fact 0 … fact 3`: 1 + 1 + 2 + 6
#guard obsSM (runS (0, [4])) == some (.inr (24, 10))
#guard obsSM (bigS (0, [4])) == some (.inr (24, 10))
#guard obsSM (runS (3, [4])) == some (.inr (24 + 3 + 10, 10 + 24 + 3 + 10))
#guard obsSM (bigS (3, [4])) == some (.inr (24 + 3 + 10, 10 + 24 + 3 + 10))
#guard obsSM (runS (5, [])) == some (.inl "no block")
#guard obsSM (bigS (5, [])) == some (.inl "no block")
#guard obsSM (runS (9, [])) == some (.inl "no function")
#guard (List.range 6).all fun n => obsSM (runS (3, [n])) == obsSM (bigS (3, [n]))

/-! ## Over `ReaderT Nat (ExceptT String (LogBase Nat))` -/

def runL (c : Call) : LM Nat := runM (sem prog) (.call c [])
def bigL (c : Call) : LM Nat := callBig (sem prog) c

#guard obsLM (runL (0, [3])) == some ([1, 1, 2], .inr 6)
#guard obsLM (bigL (0, [3])) == some ([1, 1, 2], .inr 6)
#guard obsLM (runL (3, [3])) == some ([1, 1, 2, 6, 2, 6], .inr 14)
#guard obsLM (bigL (3, [3])) == some ([1, 1, 2, 6, 2, 6], .inr 14)
#guard obsLM (runL (5, [])) == some ([], .inl "no block")
-- `twice 3`: the events of `fact 1`, then those of `fact 3`, then the two results
#guard obsLM (runL (6, [3])) == some ([1, 1, 1, 1, 2, 6], .inr 7)
#guard (List.range 6).all fun n => obsLM (runL (3, [n])) == obsLM (bigL (3, [n]))

/-! ## The theorems, instantiated -/

example : runM (sem prog : FrameSem Option _ _ _) = denM (sem prog) := runM_eq_denM _
example : runM (sem prog : FrameSem SM _ _ _) = denM (sem prog) := runM_eq_denM _
example : runM (sem prog : FrameSem LM _ _ _) = denM (sem prog) := runM_eq_denM _

example (c : Call) : runL c = bigL c := runM_call_nil _ c
example (c : Call) : runS c = bigS c := runM_call_nil _ c
example (c : Call) : runO c = bigO c := runM_call_nil _ c

example (c : Call) (susp : Frame) (st : List Frame) :
    runM (sem prog : FrameSem LM _ _ _) (.call c (susp :: st)) =
      (callBig (sem prog) c >>= fun r => runM (sem prog) (.ret r (susp :: st))) :=
  runM_call_cons _ c susp st

example (fr : Frame) : runM (sem prog : FrameSem LM _ _ _) (.exec fr []) =
    iter (bigStep (sem prog) (callBig (sem prog))) fr :=
  runM_exec_nil _ fr

example (st : List Frame) : resumeM (sem prog : FrameSem SM _ _ _) st = resumeBig (sem prog) st :=
  resumeM_eq_resumeBig _ st

/-- The big step unfolds to `init` and the frame loop. -/
example (n : Nat) : bigO (0, [n]) = (init prog (0, [n]) >>= iter (bigStep (sem prog) (callBig (sem prog)))) :=
  callBig_unfold _ _

/-- `MState.depth` and `mstep_depth`: a machine step moves the depth by at most one. -/
example (s : MState Call Frame Nat) :
    ∃ (X : Type) (p : Option X) (g : X → MState Call Frame Nat ⊕ Nat),
      mstep (sem prog) s = g <$> p ∧
        ∀ x s', g x = .inl s' → s'.depth ≤ s.depth + 1 ∧ s.depth ≤ s'.depth + 1 :=
  mstep_depth _ s

#guard (MState.call ((0 : Nat), ([] : List Nat)) ([] : List Frame) : MState Call Frame Nat).depth == 1

/-! ## What the primitives have, every machine step has -/

/-- A computation of `SM` whose runs never end in `none`, the divergence of `Option`. -/
def NoNone {α : Type} (x : SM α) : Prop := ∀ n, ((x.run n).run).isSome

theorem noNone_map {α β : Type} (g : α → β) {x : SM α} (h : NoNone x) : NoNone (g <$> x) := by
  intro n
  simpa [StateT.run_map, ExceptT.run_map] using h n

theorem noNone_pure {α : Type} (a : α) : NoNone (pure a : SM α) := fun _ => rfl

/-- **No step of the toy's machine ends in `none`** (`mstep_of`): its primitives never do. -/
example (s : MState Call Frame Nat) : NoNone (mstep (sem prog : FrameSem SM _ _ _) s) := by
  refine mstep_of _ (fun _ x => NoNone x) noNone_map noNone_pure (fun c n => ?_)
    (fun fr n => ?_) (fun _ _ => noNone_pure _) s
  · simp only [sem_init, init]; split <;> rfl
  · simp only [sem_fstep, fstep]
    split
    · rfl
    · split
      · rename_i i _; cases i <;> rfl
      · rfl

end FVM.Tests.Core.Machine.Frame
