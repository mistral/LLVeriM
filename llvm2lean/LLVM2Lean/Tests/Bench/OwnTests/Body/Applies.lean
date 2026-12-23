import LLVM2Lean.Tests.Bench.OwnTests.Body.Call
import LLVM2Lean.Tests.Bench.OwnTests.StoredInts
import LLVM2Lean.IR.Own.CallOfBody

/-!
# A body-mode contract applies inside a call

`twice_bodyBW` (`Call.lean`) is `twice`'s body contract proved from its block in body mode
(`llvm_bwalk`, the call to `sum` through `sum`'s contract). It is shown here to apply at a concrete
state inside the call to `twice`: `StoredInts.lean`'s caller state `stFrag` (a stored pointer read
as the two `i32`s `[0x10, 0]`, a non-empty array), entered with `twice`'s arguments, the array's
pointer rooted as the body receives it (`twiceArg`). The body's precondition (the caller's facts
`TFrB`, the array's bytes owned) therefore holds of a real state, and the contract is not vacuous.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open MProp MemModel BenchProofs.B2.Sum BenchProofs.B2.SumCaller BenchProofs.OwnTests.FragMem
open BenchProofs.OwnTests.StoredInts

namespace BenchProofs.OwnTests.Body.Applies

section
variable {w : Who}

/-- The state inside the call to `twice` from `stFrag`, its arguments the stored pointer and `2`. -/
abbrev sIn : St := (enterR {} 1 twiceMod.f1 {} [.ptr (.val fragPtr), .int 32 (.val 2#32)] stFrag).2

/-- **`twice`'s body contract in body mode applies inside the call**, over the non-empty array
`[0x10, 0]`. -/
theorem twice_bodyBW_applies :
    Applies (Call.twice_bodyBW (w := w) (twiceArg fragPtr stFrag) Perm.full fragBytes ys 2#32
      (by decide) (by decide) hovY hov2Y stFrag fragMem (by decide +kernel) (by decide)) sIn := by
  concrete_applies
  case left =>
    have h : (enterR {} 1 twiceMod.f1 {} [.ptr (.val fragPtr), .int 32 (.val 2#32)]
        stFrag).2.mem.Wf := by
      rw [enterR_mem]; exact (keptRel_pushMem (cfg := {}) (f := 1) fragMem_wf trivial).2.2
    exact h
  case right.hφ =>
    exact enter_tfrB fragPtr fragMem fragBytes ys 2#32 stFrag
      (fun _ => .of_untaggedFree rfl (StG.IdsBelow.of_acts_nil rfl Nat.one_pos) rfl false)
      (GuardsKept.refl _) fragMem_reads (by decide) (by decide)

end

#print axioms twice_bodyBW_applies

end BenchProofs.OwnTests.Body.Applies
