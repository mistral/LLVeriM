import FVM.Tests.Core.Memory.Toy
import FVM.Core.Memory.Settled

/-!
# Tests for `FVM.Core.Memory.Settled`

On the toy memory of `FVM.Tests.Core.Memory.Toy`, whose global part is the next block and the
capacity and whose rely lets the next block grow and fixes the capacity:

* the capacity is a settled read (`settled_cap`), so it keeps its value across any sequence of
  successful requests, whichever code issues them (`cap_steps`, by `settled_steps`); a function
  of it is settled too (`settled_room`, by `settled_map`), and so are a partial function of it
  (`settled_capPos`, by `settled_bind`) and a constant read (`settled_const`);
* the next block is not settled (`not_settled_next`): an allocation moves it within the rely;
* whether a block was ever allocated is settled but undefined before the first allocation
  (`settled_allocated`): read with a default, it keeps its value where it is defined
  (`settled_getD`), and the default changes into the defined value after an allocation.
-/

namespace FVM.Tests.Core.Memory.Settled

open FVM.Memory FVM.Tests.Core.Memory.Toy MemModel

theorem settled_cap : Settled TM (fun g : Nat × Nat => some g.2) := by
  intro g g' a hr h
  have hr : g.1 ≤ g'.1 ∧ g'.2 = g.2 := hr
  simp only at h ⊢
  rw [hr.2, h]

theorem settled_room (k : Nat) : Settled TM (fun g : Nat × Nat => (some g.2).map (k ≤ ·)) :=
  settled_map settled_cap _

/-- The capacity when it is not zero: a partial function of a settled read. -/
theorem settled_capPos :
    Settled TM (fun g : Nat × Nat => (some g.2).bind fun c => if c = 0 then none else some c) :=
  settled_bind settled_cap _

/-- A constant read is settled. -/
example : Settled TM (fun _ : Nat × Nat => some 5) := settled_const _

theorem not_settled_next : ¬ Settled TM (fun g : Nat × Nat => some g.1) := by
  intro h
  have := h (0, 1) (1, 1) 0 ⟨Nat.zero_le _, rfl⟩ rfl
  simp at this

/-- Whether a block was ever allocated: undefined before the first allocation, `true` after. -/
def allocated (g : Nat × Nat) : Option Bool := if g.1 = 0 then none else some true

/-- The next block only grows, so once defined, `allocated` stays defined with the same value. -/
theorem settled_allocated : Settled TM allocated := by
  intro g g' a hr h
  have hr : g.1 ≤ g'.1 ∧ g'.2 = g.2 := hr
  unfold allocated at h ⊢
  split at h
  · cases h
  · split
    · exfalso; omega
    · exact h

/-- **`settled_getD`**: where the read is defined, the read with a default keeps its value across
every move the rely admits. -/
example (g' : Nat × Nat) (hr : GRel (μ := TM) (1, 1) g') : (allocated g').getD false = true :=
  settled_getD settled_allocated hr rfl false

/-- Where the read is undefined the read with a default is not settled: it reads `false` before the
first allocation and `true` after it, a move the rely admits. -/
example : (allocated (0, 1)).getD false = false ∧ GRel (μ := TM) (0, 1) (1, 1) ∧
    (allocated (1, 1)).getD false = true :=
  ⟨rfl, ⟨Nat.zero_le _, rfl⟩, rfl⟩

/-- An empty memory with two free block slots (capacity 2). -/
def m₀ : TM := ⟨fun _ => none, fun _ _ => 0, 0, 2⟩

/-- **The capacity survives any sequence of successful requests.** -/
theorem cap_steps {m : TM} (hs : Steps m₀ m) : (glob m).2 = 2 := by
  have := settled_steps settled_cap hs (fun _ _ => rfl) (a := 2) rfl
  simpa using this

/-- Two allocations: a sequence of successful requests. -/
example : ∃ m, Steps m₀ m ∧ m.next = 2 := by
  refine ⟨_, .step (TOp.alloc 1) (v := 0) rfl (.step (TOp.alloc 3) (v := 1) rfl (.refl _)), rfl⟩

end FVM.Tests.Core.Memory.Settled
