import FVM.Core.Trace.Erase

/-!
# Tests for `FVM.Core.Trace.Erase`

The erasure on concrete runs, its commutation with `iter`, and spec transfer.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Trace.Erase

open FVM

inductive Ev where
  | puts
  | tick
  deriving DecidableEq, Repr

#guard T.erase (T.ret [Ev.puts] 3) [.tick] == some (3, [.tick, .puts])
#guard T.erase (T.div (Str.ofList [Ev.puts]) : T Ev Nat) [] == none

/-- The countdown loop as an `iter` in `T`. -/
def step (n : Nat) : T Ev (Nat ⊕ Nat) :=
  if n = 0 then pure (.inr 0) else T.ret [.tick] (.inl (n - 1))

/-- Its erasure is the same loop over the log base, which keeps the log in a state. -/
example (n : Nat) : T.erase (iter step n) = iter (fun s => T.erase (step s)) n :=
  T.erase_iter step n

#guard (iter (fun s => T.erase (step s)) 2 : LogBase Ev Nat) [] ==
  some (0, [.tick, .tick])

/-- A diverging run erases to `none`, whatever its trace. -/
example (s : Str Ev) : T.erase (T.div s : T Ev Nat) [] = none :=
  (T.erase_eq_none_iff _ _).mpr ⟨s, rfl⟩

/-- Spec transfer: a property of the erasure is the property of the run with a constant
divergence postcondition. -/
example (x : T Ev Nat) (post : Nat → List Ev → Prop) (h : List Ev) :
    wp (T.erase x) post (fun _ => True) h = wp x post DivPost.partial h := T.wp_erase x post _ h

/-- Fixing a reader value commutes with `iter`. -/
example (step : Nat → ReaderT Nat (T Ev) (Nat ⊕ Nat)) (r n : Nat) :
    (iter step n).run r = iter (fun s => (step s).run r) n := _root_.ReaderT.run_iter step r n

end FVM.Tests.Core.Trace.Erase
