import FVM.Tests.Concurrency.Graph.Basic

/-!
# Tests of `FVM.Libraries.Concurrency.Graph.Prefix`

Prefixes of message passing (`FVM.Tests.Concurrency.Graph.mpOk`): what remains, a well-formed
prefix, and a closed prefix that keeps an event of thread `2` keeps the whole initialising thread.
-/

namespace FVM.Tests.Concurrency.Graph.Prefix

open FVM.Concurrency Graph FVM.Tests.Concurrency.Graph

#guard (mpOk.dropLast 2).lab ⟨2, 1⟩ == none
#guard (mpOk.dropLast 2).lab ⟨2, 0⟩ == mpOk.lab ⟨2, 0⟩
#guard (mpOk.restrict fun t => if t = 2 then 0 else 3).events.length == 6
#guard mpOk.size == 8 && (mpOk.dropLast 2).size == 7

/-- Dropping the data read keeps every remaining read's source … -/
theorem rfClosed_drop : mpOk.RfClosed (mpOk.lensDrop 2) := by
  intro r w h _
  have := mem_of_rfOf h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- … so the prefix is well-formed. -/
example : (mpOk.dropLast 2).Wf := mpOk_wf.restrict rfClosed_drop

/-- A closed prefix that keeps the flag read keeps all three events of thread `0`. -/
example (n : Nat → Nat) (hn : mpOk.PorfClosed n) (h : 0 < n 2) : 3 ≤ n 0 :=
  Basic.mpOk_initFirst.whole hn (b := ⟨2, 0⟩) (by decide) (by decide) h

/-- A closed prefix of message passing creates its threads well: its spawns all synchronise, so a
closed prefix keeps them. -/
example : (mpOk.restrict fun t => if t = 2 then 0 else 3).SyncWf :=
  Basic.mpOk_syncWf.restrict (porfClosed_of_closedB mpOk_wf (by decide)) fun a _ _ h _ _ _ => by
    have hall : mpOk.events.all (fun e => !((mpOk.lab e).any fun
        | .spawn _ .unsync => true
        | _ => false)) = true := by decide
    have := List.all_eq_true.mp hall a ((mem_events a).mpr (mem_of_lab h))
    rw [h] at this; simp at this

end FVM.Tests.Concurrency.Graph.Prefix
