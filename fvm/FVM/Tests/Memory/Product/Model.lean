import FVM.Libraries.Memory.Product.Model
import FVM.Tests.Core.Memory.Toy

/-!
# Tests of `FVM.Libraries.Memory.Product.Model`

The toy memory of the core's tests taken twice. Instance search finds the product and its three
laws under `open scoped FVM.Memory.Product`; a request of either memory changes only its own
component, reads its cells back through the sums, and fails with an error of its own side, whose
kind is its model's (`#guard`s).
-/

namespace FVM.Tests.Memory.Product

open FVM.Memory FVM.Tests.Core.Memory.Toy
open scoped FVM.Memory.Product

example : LawfulMemModel (TM × TM) := inferInstance
example : ReadDetMemModel (TM × TM) := inferInstance
example : CoherentMemModel (TM × TM) := inferInstance

/-- Two empty toy memories of capacity 1. -/
def start : TM × TM := MemModel.init

/-- A block of two cells allocated in the first memory. -/
def allocFirst : Except (TErr ⊕ TErr) (Nat × (TM × TM)) :=
  MemModel.run (Product.Op.inl (Op₂ := TOp) (.alloc 2)) start

#guard match allocFirst with
  | .ok (b, m) => b == 0 && m.1.next == 1 && m.2.next == 0
  | .error _ => false

#guard match allocFirst with
  | .ok (_, m) => MemModel.cell? m (.inl (0, 1) : (Nat × Nat) ⊕ (Nat × Nat)) == some (.inl 0) &&
      MemModel.cell? m (.inr (0, 1) : (Nat × Nat) ⊕ (Nat × Nat)) == none &&
      MemModel.info? m (.inl 0 : Nat ⊕ Nat) == some (.inl 2)
  | .error _ => false

-- The first memory is full: a second allocation there is exhausted, on its own side.
#guard match allocFirst with
  | .ok (_, m) =>
    match MemModel.run (Product.Op.inl (Op₂ := TOp) (.alloc 1)) m with
    | .error (.inl .oom) => true
    | _ => false
  | .error _ => false

-- The second memory still has room.
#guard match allocFirst with
  | .ok (_, m) =>
    match MemModel.run (Product.Op.inr (Op₁ := TOp) (.alloc 1)) m with
    | .ok (b, m') => b == 0 && m'.1.next == 1 && m'.2.next == 1
    | .error _ => false
  | .error _ => false

-- A store to a cell the second memory lacks is undefined behaviour of the second side.
#guard match MemModel.run (Product.Op.inr (Op₁ := TOp) (.store (0, 0) 5)) start with
  | .error (.inr (.ub _)) => true
  | _ => false

#guard MemModel.kind (μ := TM × TM) (.inr .oom) == .exhausted
#guard MemModel.kind (μ := TM × TM) (.inl .trap) == .trap
#guard MemModel.kind (μ := TM × TM) (.inr (.ub "no cell")) == .ub

end FVM.Tests.Memory.Product
