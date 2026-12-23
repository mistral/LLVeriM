import LLVM2Lean.IR.CallKept.Keeps
import LLVM2Lean.IR.Spec.Run

/-!
# Tests for `LLVM2Lean.IR.CallKept.Keeps`

* **The tactics beside the program logic's.** The call rule's `ck_keeps`/`ck_keeps_leaf` and the
  program logic's `keeps` (`IR/Spec/Run.lean`, the walker `semwalk` on `Fixes StG.atexit`) have
  distinct tokens, so a file that imports both modules runs each on its own goals; Run's leaves
  are registered with `@[semwalk]`.
* **`KT`'s state rules** (through Sound's `ST`) on a concrete computation.
-/

namespace LLVM2Lean.Tests.IR.CallKept.Keeps

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept

/-! ## The two `keeps` tactics in one file -/

example : Fixes StG.atexit (pure 1 >>= fun (n : Nat) => pure (n + 1) : M Nat) := by
  keeps

example : CallKept.Keeps (pure 1 >>= fun (n : Nat) => pure (n + 1) : M Nat) := by
  ck_keeps

def three : M Nat := pure 3

@[local semwalk] theorem keeps_three : Fixes StG.atexit three := Fixes.pure' _

example : Fixes StG.atexit (three >>= fun n => pure (n + 1)) := by
  keeps

theorem ckKeeps_three : CallKept.Keeps three := Keeps.pure _

local macro_rules | `(tactic| ck_keeps_leaf) => `(tactic| with_reducible exact ckKeeps_three)

example : CallKept.Keeps (three >>= fun n => pure (n + 1)) := by
  ck_keeps

/-! ## `KT`'s state rules -/

/-- `get`, then a `modify` that keeps the memory: the memory is the one read. -/
example (mm : Mem) :
    KT (fun s => s.mem = mm) ((get : M St) >>= fun _ => modify fun s => { s with nextAct := 0 })
      (fun _ s => s.mem = mm) :=
  KT.get.bind fun _ => KT.modify fun _ ⟨_, h⟩ => h

end LLVM2Lean.Tests.IR.CallKept.Keeps
