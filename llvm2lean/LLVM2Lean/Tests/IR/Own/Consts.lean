import LLVM2Lean.IR.Own.Consts
import LLVM2Lean.Frontend.LLDef

/-!
# Tests for `IR/Own/Consts.lean`: `undef`, `poison` and a `range` return in the walk

Each test is one block walked by `llvm_lvcgen` with no whole-state proof underneath.

* **`undef` and `poison` as `phi` inputs** (`@phis`): the jump binds both to the poison integer.
* **A branch on `undef` is UB** (`@brUndef`): every run of the block raises UB, none returns or
  jumps. The lift keeps `undef` as nondeterministic as the semantics makes it (poison), so the walk
  does not pick a successor.
* **A returned value under `range(i32 0, 10)`** (`@ranged`): the `ret`'s range check
  (`triple_checkAttrsFull_int`) is the one side condition, that the value is in the range; the
  value is returned unchanged.
-/

namespace LLVM2Lean.Tests.IR.Own.Consts

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Own FVM.Memory LLVM2Lean.IR.MemInst MProp

ll_def toyMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @phis(i32 %x) {
entry:
  br label %next
next:
  %u = phi i32 [ undef, %entry ]
  %p = phi i32 [ poison, %entry ]
  ret i32 %x
}
define i32 @brUndef(i32 %x) {
entry:
  br i1 undef, label %a, label %b
a:
  ret i32 0
b:
  ret i32 1
}
define range(i32 0, 10) i32 @ranged(i32 %x) {
entry:
  ret i32 %x
}"

section
variable {w : Who}

/-- **`undef` and `poison` as `phi` inputs**: the entry block jumps to `%next` with both bound to
the poison integer. -/
example (x : BitVec 32) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL ((fnBody {} toyMod (Module.call {} toyMod) 0 toyMod.f0) (0, #[.int 32 (.val x)])).run
      (fun _ _ _ r => emp r)
      (fun e _ _ _ r => e = .error (1, #[.int 32 (.val x), .int 32 .poison, .int 32 .poison]) ∧ emp r)
      QE D := by
  llvm_lvcgen

/-- **A branch on `undef` is UB**: no run of the block returns or jumps, every one raises UB. -/
example (x : BitVec 32) (D : DivPost Event) :
    LTriple stL ((fnBody {} toyMod (Module.call {} toyMod) 1 toyMod.f1) (0, #[.int 32 (.val x)])).run
      (fun _ _ _ r => emp r) (fun _ _ _ _ _ => False)
      (fun e _ _ _ => ∃ why, e = .ub why) D := by
  llvm_lvcgen

/-- **A returned value under `range(i32 0, 10)`**: in the range, it is returned unchanged; the
frame pop of a frame that owns no block (`lspec_popFrame`). -/
example (x : BitVec 32) (hx : x.toNat < 10)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL ((fnBody {} toyMod (Module.call {} toyMod) 2 toyMod.f2) (0, #[.int 32 (.val x)])).run
      (fun _ s _ r => TopFrameEmpty s.mem ∧ emp r)
      (fun e _ _ _ r => e = .ok (.ret (.int 32 (.val x))) ∧ emp r) QE D := by
  llvm_lvcgen
  vcs_eq 1
  simp only [Option.all_some, inRange_iff]
  right
  simpa using hx

end

end LLVM2Lean.Tests.IR.Own.Consts
