import FVM.Core.Effects.Monad
import FVM.Libraries.Memory.WeakModels.C11Ord

/-!
# Protocols over atomic operations: the accesses, and what an instance runs them with

The generic part of the library: what any protocol over atomic operations needs, whatever object
it implements. The wait queue (`FVM/Libraries/SyncObjects/WaitQueue.lean`) imports only this part;
POSIX's and the C ABI's objects (`FVM/Libraries/SyncObjects/Ops.lean`) add theirs (`SyncOps`).

Each step of a protocol makes at most one access to shared memory, and a thread that must wait
blocks on a condition on the shared memory (`Wait.cond`) and retries the access. An instance
supplies:

* **The accesses** (`Atomics.acc`): a protocol names each access as data (`Access`): a
  compare-exchange, a read-modify-write, a load or a store of a `w`-bit word at a pointer, with its
  orderings. The instance runs it as its own atomic operation, so that a model judging its runs
  sees the synchronisation as that operation's. The access returns the instance's raw value
  (`V`), which the protocol decodes only where it uses it (`Atomics.int`; a compare-exchange's
  result, `SyncOps.casRes`): an access whose result is discarded meets no decoding fault.
* **Errors** (`SyncErr`): the instance's undefined behaviour and its "outside the model".

**Orderings** are C11's (`FVM.Memory.WeakModels.C11Ord`), the protocols' common vocabulary: they use
`relaxed`, `acquire` and `release`, and an instance runs each access at its own counterpart of the
ordering.
-/

namespace FVM.SyncObjects

open FVM
open FVM.Memory.WeakModels (C11Ord)

/-- The read-modify-write operations the protocols use. -/
inductive RmwOp where
  /-- write the operand, read the old value -/
  | xchg
  /-- add the operand -/
  | add
  /-- subtract the operand -/
  | sub
  deriving DecidableEq, Repr, Inhabited

/-- **One access to shared memory** at a pointer of type `P`, on a `w`-bit word. -/
inductive Access (P : Type) where
  /-- compare-exchange of the word at `q` from `x` to `y`, at orderings `succ` (it wrote) and
  `fail` (it did not); it never fails spuriously -/
  | cas (w : Nat) (q : P) (x y : BitVec w) (succ fail : C11Ord)
  /-- read-modify-write of the word at `q` with operand `x` -/
  | rmw (op : RmwOp) (w : Nat) (q : P) (x : BitVec w) (o : C11Ord)
  /-- atomic load of the word at `q` -/
  | load (w : Nat) (q : P) (o : C11Ord)
  /-- store of `x` at `q`: atomic at `some o`, plain at `none` -/
  | store (w : Nat) (q : P) (x : BitVec w) (o : Option C11Ord)

/-- **The atomic operations an instance runs the protocols with**, in FVM's semantic monad over
errors `ε`, state `σ` and events `E`, with shared memory `μ` (unused here: the objects' wake-up
reads take it, `SyncOps.wordAt`), pointers `P` and values `V`: the generic part, an access and the
integer a value is, which
is all the wait queue's read uses (`QueueOps.loadOf`); POSIX's and the C ABI's objects ask more
(`SyncOps`, `FVM/Libraries/SyncObjects/Ops.lean`). -/
structure Atomics (ε σ E μ P V : Type) where
  /-- run an access, as one of the instance's operations (atomic but for a plain store); the value
  it read -/
  acc : Access P → SemM ε σ E V
  /-- the `w`-bit integer a value is -/
  int (w : Nat) : V → SemM ε σ E (BitVec w)

/-- **The errors the protocols raise**, as an instance's errors: undefined behaviour (a misuse the
standards leave undefined), a case outside the model, and an abnormal end of the program (a failed
assertion of the C library the protocol follows, which calls `abort`). -/
class SyncErr (ε : Type) where
  /-- undefined behaviour; the argument names the rule -/
  ub : String → ε
  /-- outside the model -/
  unsupported : String → ε
  /-- the program ends abnormally, as `abort` ends it; the argument names the failed
  check. The default says outside the model: an instance gives its own abnormal end. -/
  abort : String → ε := unsupported

end FVM.SyncObjects
