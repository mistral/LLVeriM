import FVM.Libraries.Concurrency.PoolGraph.Logged
import FVM.Tests.Core.Memory.Toy

/-!
# Tests of `FVM.Libraries.Concurrency.PoolGraph.Logged`

The toy memory of the memory layer's tests (`FVM.Tests.Core.Memory.Toy`) with its loads and stores
reported as accesses: the report stays inside the footprint and is determined (`LawfulMemEvents`),
the logging memory is lawful and read-deterministic, a few logged operations build the log, and
`delta` is each step's accesses. A report that reads data outside the footprint is not
determined.
-/

namespace FVM.Tests.Concurrency.PoolGraph.Logged

open FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy

/-- The toy's accesses: a load reads its cell, a store writes it; the mode is trivial. -/
def toyAccesses : {β : Type} → TOp β → TM → β → TM → List (Access (Nat × Nat) Nat Unit)
  | _, .load l, _, v, _ => [.read l v ()]
  | _, .store l v, _, _, _ => [.write l v ()]
  | _, _, _, _, _ => []

instance : MemEvents TM (Nat × Nat) Nat Unit TOp := ⟨toyAccesses⟩

instance : LawfulMemEvents TM where
  read_fp o m m' v l x md _ h := by
    cases o <;> simp [MemEvents.accesses, toyAccesses] at h
    exact h.1
  write_fp o m m' v l x md _ h := by
    cases o <;> simp [MemEvents.accesses, toyAccesses] at h
    exact h.1
  update_fp o m m' v l xr xw md _ h := by
    cases o <;> simp [MemEvents.accesses, toyAccesses] at h
  det o _ _ _ _ _ _ _ _ _ _ _ _ := by cases o <;> rfl

/-- The logging toy is lawful … -/
example : LawfulMemModel (Logged TM (Access (Nat × Nat) Nat Unit)) := inferInstance

/-- … and read-deterministic, as the toy is. -/
example : ReadDetMemModel (Logged TM (Access (Nat × Nat) Nat Unit)) := inferInstance

/-! ## A report inside the footprint that is not determined

A load that reports its cell (inside the footprint) with a value read from data outside every
cell stays inside the footprint, but two states that agree on everything the load may read log
different values, so it is not `LawfulMemEvents.det` (and the logging memory over it would not be
read-deterministic). -/

/-- The junk report: a load of `l` reports the data at offset `9` of block `0`. -/
def junkAccesses : {β : Type} → TOp β → TM → β → TM → List (Access (Nat × Nat) Nat Unit)
  | _, .load l, m, _, _ => [.read l (m.data 0 9) ()]
  | _, _, _, _, _ => []

/-- Block `0` of one cell holding `5`; the data at offset `9` (no cell) is `j`. -/
def mj (j : Nat) : TM :=
  ⟨fun b => if b = 0 then some 1 else none, fun b o => if b = 0 ∧ o = 9 then j else 5, 1, 1⟩

example : ¬ ∀ (m₁ m₂ m₁' m₂' : TM) (v : Nat), MemModel.Wf m₁ → MemModel.Wf m₂ →
    MemModel.glob m₁ = MemModel.glob m₂ →
    (∀ l, (MemModel.fp (TOp.load (0, 0)) m₁).reads l → MemModel.cell? m₁ l = MemModel.cell? m₂ l) →
    (∀ b, (MemModel.fp (TOp.load (0, 0)) m₁).rrecs b → MemModel.info? m₁ b = MemModel.info? m₂ b) →
    MemModel.run (TOp.load (0, 0)) m₁ = .ok (v, m₁') →
    MemModel.run (TOp.load (0, 0)) m₂ = .ok (v, m₂') →
    junkAccesses (TOp.load (0, 0)) m₁ v m₁' = junkAccesses (TOp.load (0, 0)) m₂ v m₂' := by
  intro h
  have hw : ∀ j, MemModel.Wf (mj j) := fun j b hb => by
    show (mj j).len b = none
    simp only [mj]; split
    · rename_i h0; subst h0; simp [mj] at hb
    · rfl
  have hcell : ∀ l, MemModel.cell? (mj 1) l = MemModel.cell? (mj 2) l := fun ⟨b, o⟩ => by
    show TM.cell (mj 1) (b, o) = TM.cell (mj 2) (b, o)
    simp only [TM.cell, mj]
    by_cases hb : b = 0
    · subst hb; by_cases ho : o < 1
      · have : o ≠ 9 := by omega
        simp [ho, this]
      · simp [ho]
    · simp [hb]
  have := h (mj 1) (mj 2) (mj 1) (mj 2) 5 (hw 1) (hw 2) rfl (fun l _ => hcell l)
    (fun _ _ => rfl) rfl rfl
  simp [junkAccesses, mj] at this


/-- The logging toy's state. -/
abbrev LT := Logged TM (Access (Nat × Nat) Nat Unit)

/-- Allocate a block of two cells, store `7` in its second cell, load it back; return the loaded
value, the final log and the last step's `delta`. -/
def script : Except TErr (Nat × List (Access (Nat × Nat) Nat Unit) ×
    List (Access (Nat × Nat) Nat Unit)) := do
  let s₀ : LT := MemModel.init
  let (_, s₁) ← Logged.run (TOp.alloc 2) s₀
  let (_, s₂) ← Logged.run (TOp.store (0, 1) 7) s₁
  let (v, s₃) ← Logged.run (TOp.load (0, 1)) s₂
  pure (v, s₃.log, Logged.delta s₂ s₃)

#guard match script with
  | .ok (v, log, d) => v == 7 && log == [.write (0, 1) 7 (), .read (0, 1) 7 ()] &&
      d == [.read (0, 1) 7 ()]
  | .error _ => false

-- A failing operation (a load outside any block) fails in the logging memory too.
#guard match Logged.run (TOp.load (5, 0)) (MemModel.init : LT) with
  | .error (.ub _) => true
  | _ => false

/-- After any successful step, `delta` is the step's accesses. -/
example {β : Type} (o : TOp β) (s s' : LT) (v : β) (h : Logged.run o s = .ok (v, s')) :
    Logged.delta s s' = toyAccesses o s.mem v s'.mem :=
  Logged.delta_run h

end FVM.Tests.Concurrency.PoolGraph.Logged
