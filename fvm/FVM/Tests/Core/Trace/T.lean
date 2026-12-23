import FVM.Core.Trace.T
import FVM.Core.Iter

/-!
# Tests for `FVM.Core.Trace.T`

Concrete runs in `T`: a finite trace, a server whose least fixpoint keeps its infinite trace, and a
silent spin whose least fixpoint is the bottom `div Str.empty`. The event type is a local toy, which
is the point: `T` is generic in it.
-/

open Lean.Order

namespace FVM.Tests.Core.Trace.T

open FVM

inductive Ev where
  | puts
  | tick
  deriving DecidableEq, Repr

/-! ## Finite traces compute -/

#guard (T.emit Ev.puts >>= fun _ => pure 3 : T Ev Nat).toOption == some ([.puts], 3)
#guard (do T.emit Ev.tick; T.emit Ev.puts; pure 0 : T Ev Nat).toOption == some ([.tick, .puts], 0)
#guard (T.prepend [Ev.tick] (T.ret [Ev.puts] 1)).toOption == some ([.tick, .puts], 1)
#guard (T.div Str.empty : T Ev Nat).toOption == none
#guard Str.ofList [Ev.tick, Ev.puts] 1 == some .puts
#guard Str.ofList [Ev.tick, Ev.puts] 2 == none
#guard Str.prepend [Ev.tick] (fun _ => some Ev.puts) 5 == some .puts

/-- `while (n > 0) { call @tick(); n-- }; ret 0` -/
def countdown (n : Nat) : T Ev Nat := do
  if n = 0 then return 0
  T.emit .tick
  countdown (n - 1)
partial_fixpoint

#guard (countdown 3).toOption == some ([.tick, .tick, .tick], 0)

theorem countdown_two : countdown 2 = .ret [.tick, .tick] 0 := by
  rw [countdown]; simp [T.emit]; rw [countdown]; simp [T.emit]; rw [countdown]; simp

/-- The same loop as an `iter`. -/
def countdownIter : Nat → T Ev Nat :=
  iter fun n => if n = 0 then pure (.inr 0) else T.ret [.tick] (.inl (n - 1))

#guard (countdownIter 4).toOption == some ([.tick, .tick, .tick, .tick], 0)

/-! ## The least fixpoint keeps an infinite trace -/

/-- `L0: call @puts(); br L0` -/
def server : T Ev Unit := do T.emit .puts; server
partial_fixpoint

theorem server_eq : server = T.prepend [.puts] server := by
  conv => lhs; rw [server]
  rfl

/-- The server diverges, and the event at every index of its trace is `puts`: the infinite trace
is the least fixpoint's, not lost to divergence. -/
theorem server_div : ∃ s, server = .div s ∧ ∀ n, s n = some .puts := by
  cases h : server with
  | ret l a =>
    have := congrArg (fun x : T Ev Unit => match x with | .ret l _ => l.length | .div _ => 0)
      server_eq
    rw [h] at this; simp at this
  | div s =>
    have hs : s = Str.prepend [.puts] s := by
      have := server_eq; rw [h] at this; simpa using this
    refine ⟨s, rfl, fun n => ?_⟩
    induction n with
    | zero => rw [hs]; rfl
    | succ m ih => rw [hs]; exact ih

/-! ## A silent spin is the bottom -/

/-- `L0: br L0` -/
def spin : T Ev Unit := do pure (); spin
partial_fixpoint

/-- Silent divergence: the least fixpoint is `div Str.empty`, by fixpoint induction (the motive
`· ⊑ div Str.empty` is admissible by `csup_le`). -/
theorem spin_eq_bot : spin = .div Str.empty := by
  apply PartialOrder.rel_antisymm _ (T.bot_le _)
  refine spin.fixpoint_induct (fun x => x ⊑ .div Str.empty) (fun _ hc h => csup_le hc h) ?_
  intro x hx
  simpa using hx

example : (Lean.Order.bot : T Ev Nat) = .div Str.empty := T.bot_eq

/-! ## The order and the instances -/

example : T.ret [Ev.puts] () ⊑ T.ret [Ev.puts] () := PartialOrder.rel_refl
/-- A diverging run below a halted one that extends its trace. -/
example : (T.div (Str.ofList [Ev.puts]) : T Ev Unit) ⊑ T.ret [Ev.puts, .tick] () := by
  refine T.div_le_ret.mpr ?_
  have := Str.ofList_le_prepend [Ev.puts] (Str.ofList [Ev.tick])
  simpa [Str.ofList] using this
example : LawfulMonad (T Ev) := inferInstance
example : MonoBind (T Ev) := inferInstance
example : MonadTail (T Ev) := inferInstance
example : BindAdm (T Ev) := inferInstance

/-- A run that grows has a trace that grows. -/
example (s : Str Ev) (h : (T.div s : T Ev Unit) ⊑ T.ret [Ev.puts] ()) :
    s ⊑ Str.ofList [Ev.puts] :=
  T.events_mono h

/-- The trace of a chain's supremum is the supremum of the traces, so it extends every trace of
the chain. -/
example {c : T Ev Unit → Prop} (hc : chain c) {x : T Ev Unit} (hx : c x) :
    x.events ⊑ (CCPO.csup hc).events := by
  rw [T.events_csup]
  exact le_csup (T.chain_events hc) ⟨x, hx, rfl⟩

/-- `adm_of_div` at work: "the run, if it halts, emitted no `tick`" is admissible. -/
example : admissible (fun x : T Ev Nat => ∀ l a, x = .ret l a → Ev.tick ∉ l) :=
  T.adm_of_div _ fun _ _ _ h => by cases h

/-! ## Reading a run back through `prepend` and `map` -/

#guard ((Nat.succ <$> T.ret [Ev.puts] 1 : T Ev Nat)).toOption == some ([.puts], 2)
example : (Nat.succ <$> T.ret [Ev.puts] 1 : T Ev Nat) = T.ret [Ev.puts] 2 := T.map_ret _ _ _

/-- What follows a prefix in a halted run: the rest of its trace, and the value. -/
example (y : T Ev Nat) (h : T.prepend [Ev.tick] y = .ret [.tick, .puts] 3) :
    y = .ret [.puts] 3 := by
  obtain ⟨l₂, rfl, hl⟩ := T.prepend_eq_ret h
  cases hl; rfl

/-- What follows a prefix in a diverging run diverges, with the stream after the prefix. -/
example (y : T Ev Nat) (d : Str Ev) (h : T.prepend [Ev.tick] y = .div d) :
    ∃ d', y = .div d' ∧ d = Str.prepend [.tick] d' :=
  T.prepend_eq_div h

end FVM.Tests.Core.Trace.T
