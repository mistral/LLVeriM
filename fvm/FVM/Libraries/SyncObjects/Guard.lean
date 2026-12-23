import FVM.Libraries.SyncObjects.Step
import FVM.Libraries.SyncObjects.Owner
import FVM.Libraries.Concurrency.Pool.Basic

/-!
# The guard of a one-time initialisation (Itanium C++ ABI §3.3.3)

`__cxa_guard_acquire`, `_release` and `_abort` on the 64-bit guard of a static object: its first
byte is nonzero once the object is initialised (compiled code may read it inline, with an `acquire`
load);
its claim (`Layout.claim`, `32` bits) is the initialising thread's owner word, `0` when no thread
initialises the object.

* `Guard.check` reads the first byte (`acquire`), returning `0` if set; otherwise `Guard.claim`
  claims the guard with a compare-exchange of the claim from `0` to the thread's owner word
  (`acquire`) and returns `1`, is UB if the claim is its own (a recursive initialisation, C++20
  [stmt.dcl]/4, C++23 [stmt.dcl]/3), or blocks while another thread holds the claim.
* `Guard.release` stores `1` in the first byte (`release`) and leaves the claim, so no thread
  initialises twice; `Guard.abort` clears the claim (`release`).

**Credits.** The guard and its three calls are the Itanium C++ ABI's (§3.3.3); the recursive
initialisation's undefined behaviour is C++'s (C++20 [stmt.dcl]/4, C++23 [stmt.dcl]/3) (docs:
credits, "Synchronisation objects").
-/

namespace FVM.SyncObjects

open FVM FVM.Concurrency

namespace Guard

variable {ε σ E μ P V σ' C R : Type} [SyncErr ε]

/-- **`__cxa_guard_acquire`, the done byte** of the guard at `g`: an `acquire` load; done, the call
returns `0`; else the next step claims the guard (`k` of `guardClaim`). -/
def check (A : SyncOps ε σ E μ P V) (g : P) (k : SyncStep P → C)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  let d ← A.int 8 (← A.acc (.load 8 g .acquire))
  if d != 0 then ret 0
  else return .cont (k (.guardClaim g))

/-- **`__cxa_guard_acquire`, the claim** of the guard at `g`, thread `i`: a compare-exchange from
`0` to the thread's owner word (`ownerWord?`), `acquire`. Claimed, the caller initialises and the
call returns `1`. The thread's own word is UB: the thread is initialising the object already, so
control re-entered the declaration recursively during its initialisation (C++20 [stmt.dcl]/4,
C++23 [stmt.dcl]/3: "the behavior is undefined"; the ABI's runtimes abort or deadlock). Another
word: another thread is initialising, or has; the thread blocks until the done byte is set or the
claim changes (`abort` clears it), then reads the done byte again. A release leaves the claim, so
no thread claims a guard twice. -/
def claim (A : SyncOps ε σ E μ P V) (L : Layout P) (i : Tid) (g : P) (k : SyncStep P → C)
    (ret : BitVec 32 → SemM ε σ E (Next σ' μ C R)) : SemM ε σ E (Next σ' μ C R) := do
  let w ← ownerWord? (A.owner i)
  let (old, ok) ← A.casRes 32 (← A.acc (.cas 32 (L.claim g) 0 w .acquire .acquire))
  if ok then ret 1
  else if old == w then
    throw (SyncErr.ub
      "__cxa_guard_acquire: a recursive initialisation (the calling thread initialises it already)")
  else return .block (.cond (fun h => A.wordAt 8 h g != some 0 ||
      A.wordAt 32 h (L.claim g) != some old.toNat) (k (.guardCheck g)))

/-- `__cxa_guard_release` of the guard at `g`: `1` in the done byte (`release`); then `fin`. -/
def release (A : SyncOps ε σ E μ P V) (g : P) (fin : SemM ε σ E (Next σ' μ C R)) :
    SemM ε σ E (Next σ' μ C R) := do
  let _ ← A.acc (.store 8 g 1 (some .release))
  fin

/-- `__cxa_guard_abort` of the guard at `g`: the claim cleared (`release`); then `fin`. -/
def abort (A : SyncOps ε σ E μ P V) (L : Layout P) (g : P) (fin : SemM ε σ E (Next σ' μ C R)) :
    SemM ε σ E (Next σ' μ C R) := do
  let _ ← A.acc (.store 32 (L.claim g) 0 (some .release))
  fin

end Guard

end FVM.SyncObjects
