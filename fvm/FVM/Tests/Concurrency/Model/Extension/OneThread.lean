import FVM.Libraries.Concurrency.Model.Extension.OneThread

/-!
# Tests of `FVM.Libraries.Concurrency.Model.Extension.OneThread`

On one thread, `x := 1; x := 2; r := x` is consistent under SC with initial values exactly when
the read returns `2` (`cons_oneThreadRf`, `seesLatest_of_graph`); a read with no earlier write
returns the initial value.
-/

namespace FVM.Tests.Concurrency.Model.Extension.OneThread

open FVM.Concurrency Graph

abbrev TL := Lab Unit Nat Nat Empty

/-- `x := 1; x := 2; r := x` with the read returning `v`. -/
def ls (v : Nat) : List TL := [.wr () 0 1, .wr () 0 2, .rd () 0 v]

theorem sees2 : SeesLatest (fun _ => 0) (ls 2) := by
  intro i hi m x v h
  match i, hi, h with
  | 2, _, h => simp only [ls] at h; cases h; rfl

theorem rw2 : ∀ l ∈ ls 2, IsRW l := by
  intro l hl
  simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact .inr ⟨_, _, _, rfl⟩
  · exact .inr ⟨_, _, _, rfl⟩
  · exact .inl ⟨_, _, _, rfl⟩

/-- **The list's own graph is consistent when the read returns the latest write.** -/
example :
    (oneThreadRf (ls 2)).Wf ∧
      (SC.splitInit fun _ => 0 : SplitModel Unit Nat Nat Empty).cons (oneThreadRf (ls 2)) :=
  cons_oneThreadRf rw2 sees2

/-- **No one-thread consistent graph has the read return the older write.** -/
example (G : Graph Unit Nat Nat Empty)
    (hlab : ∀ e, G.lab e = if e.tid = 0 then (ls 1)[e.idx]? else none) (hw : G.Wf) :
    ¬ (SC.splitInit fun _ => 0 : SplitModel Unit Nat Nat Empty).pre G := fun hc =>
  absurd (seesLatest_of_graph hlab hw hc 2 (by decide) () 0 1 rfl) (by decide)

/-- A read with no earlier write returns the initial value. -/
example : regs (fun _ => (7 : Nat)) ([.wr () 1 3] : List TL) 0 = 7 := rfl

end FVM.Tests.Concurrency.Model.Extension.OneThread
