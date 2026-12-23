import LLVM2Lean.IR.Memory.Mem

/-!
# Executable tests for the access check at size 0

`Mem.check`, its record form `Mem.checkRec` (what `checkR` runs) and its reader form `Mem.checkIn`
give the same answer to an access of no byte (`Mem.checkZero`): UB through null and when
misaligned, UB where a sized access's rule would refuse it (llubi's reading, `Mem.zeroUB`: freed,
past the end, a store to a dead block or to read-only memory), `Mem.zeroSizeAccess` in a block a
`tail` call hides, and success in bounds, one past the end included, and for a load of a dead
block.
-/

namespace LLVM2Lean.Tests.IR.Memory.ZeroSize
open FVM
open LLVM2Lean.IR

/-- A memory with one function frame, as inside `main`. -/
def m0 : Mem := Mem.empty.pushFrame

/-- How a check ended: success, UB, `zeroSizeAccess`, or another outcome. -/
inductive Ans where
  | ok
  | ub
  | zero
  | other
  deriving BEq, Repr

/-- The message of `Mem.zeroSizeAccess`. -/
def zeroMsg : String := match Mem.zeroSizeAccess with
  | .unsupported w => w
  | _ => ""

/-- The answer of a check. -/
def ans {α : Type} : Except Outcome α → Ans
  | .ok _ => .ok
  | .error (.ub _) => .ub
  | .error (.unsupported w) => if w == zeroMsg then .zero else .other
  | .error _ => .other

/-- The answers of `check`, `checkRec` and `checkIn` at size 0 and alignment `a` through `p` on
`m`, for a read and a write. -/
def answers (m : Mem) (p : Ptr) (a : Nat) : List Ans :=
  [Mem.Access.read, .write].flatMap fun acc =>
    [ans (m.check p 0 a acc), ans (Mem.checkRec (m.fixedOf p.blk) (m.livenessOf p.blk) p 0 a acc),
      ans (Mem.checkIn m.meta? p 0 a acc)]

/-- All three forms, at both accesses, answer `x`. -/
def allAre (m : Mem) (p : Ptr) (a : Nat) (x : Ans) : Bool := (answers m p a).all (· == x)

/-- All three forms answer `r` to a read and `w` to a write. -/
def rwAre (m : Mem) (p : Ptr) (a : Nat) (r w : Ans) : Bool :=
  answers m p a == [r, r, r, w, w, w]

/-- An 8-byte `malloc` block. -/
def heap : Except Outcome (Ptr × Mem) := m0.malloc .malloc 8 16 true 0

#guard allAre m0 Ptr.null 1 .ub
#guard match heap with
  | .ok (p, m) =>
    allAre m p 4 .ok && allAre m { p with off := 8 } 4 .ok &&
      allAre m { p with off := 12 } 4 .ub && allAre m { p with off := 1 } 4 .ub
  | .error _ => false
#guard match heap with
  | .ok (p, m) =>
    match m.free .malloc (.val p) with
    | .ok m' => allAre m' p 4 .ub && allAre m' { p with off := 1 } 4 .ub
    | .error _ => false
  | .error _ => false

-- A dead block (a stack object outside its lifetime, or a returned frame's): a load of no byte is
-- defined, a store UB.
#guard match heap with
  | .ok (p, m) => rwAre (m.setLive p.blk .dead) p 4 .ok .ub
  | .error _ => false
-- A block a `tail` call hides: `zeroSizeAccess` for both, in bounds; UB past the end.
#guard match heap with
  | .ok (p, m) => allAre (m.setHidden p.blk true) p 4 .zero &&
      allAre (m.setHidden p.blk true) { p with off := 12 } 4 .ub
  | .error _ => false
-- Read-only memory: a load of no byte is defined, a store UB.
#guard match m0.allocGlobal 4 4 true 0 with
  | .ok (p, m) => rwAre m p 4 .ok .ub
  | .error _ => false

end LLVM2Lean.Tests.IR.Memory.ZeroSize
