import LLVM2Lean.IR.Spec
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own.Initializes

/-!
# Tests of the LLVM simplification set

The set is in `IR/Spec/Tactic.lean`; the walk over owned memory (`llvm_lvcgen`,
`IR/Own/VCGen.lean`) normalises with it (`llvmNames`).

* **Negative literals**: `add_m1_*` match the literal forms a VC carries.
* **Literal conditions in the walk over owned memory**: on `dec` (`add i32 %x, -1`), no VC holds
  the literal `2³² - 1`; at the exit of `init` (an `initializes` parameter), the parameters' exit
  evaluates the literal `initializes` record and reaches the shadow's finalisation, leaving no
  condition on a field of a literal parameter record (`initializes`, `deadOnReturn`,
  `deadOnUnwind`, `returned` through `retViol`).
-/

open Lean Meta Elab Term Tactic Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Logic
set_option experimental.vcgen true

namespace LLVM2Lean.Tests.IR.Logic.Tactic

/-! ## Negative literals -/

example (j : BitVec 64) : j + 18446744073709551615#64 = j - 1#64 := add_m1_64 j
example (c : BitVec 32) : c + 4294967295#32 = c - 1#32 := add_m1_32 c
example (c : BitVec 16) : c + 65535#16 = c - 1#16 := add_m1_16 c
example (c : BitVec 8) : c + 255#8 = c - 1#8 := add_m1_8 c

ll_def litMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @dec(i32 %x) {
entry:
  %m = add i32 %x, -1
  ret i32 %m
}

define void @init(ptr noundef initializes((0, 4)) %p) {
entry:
  ret void
}

define void @dead(ptr noundef dead_on_return %p) {
entry:
  ret void
}
"

/-- After `tac` on `type`: the number of goals left, whether a hypothesis or target of one of them
holds one of the constants `cs`, and whether one holds the raw literal `n`. -/
def leftover (type : Lean.Term) (tac : TSyntax `tactic) (cs : List Name) (n : Nat) :
    TermElabM (Nat × Bool × Bool) := do
  let g ← mkFreshExprMVar (← elabType type)
  let gs ← Tactic.run g.mvarId! (evalTactic tac)
  let rs ← gs.mapM fun g => g.withContext do
    let mut es := #[← instantiateMVars (← g.getType)]
    for d in ← getLCtx do
      unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
    return (es.any fun e => (e.find? fun x => cs.any x.isConstOf).isSome,
      es.any fun e => (e.find? fun x => x.rawNatLit? == some n).isSome)
  return (gs.length, rs.any (·.1), rs.any (·.2))

/-- The constants of a literal attribute condition at a function's exit. -/
def attrConsts : List Name :=
  [``ParamAttrs.initializes, ``ParamAttrs.deadOnReturn, ``ParamAttrs.deadOnUnwind,
    ``ParamAttrs.returned, ``retViol, ``retBad]

/-! ## Literal conditions in the walk over owned memory (`llvm_lvcgen`)

The walk normalises with the set (`llvmNames`, `IR/Own/VCGen.lean`). On `dec`, the block's
result carries `x - 1#32`; at the exit of `init`, the walk evaluates the literal `initializes`
record through the parameters' exit (`Spec.exitParams_cons`) and reaches the shadow's
finalisation (`ltripleL_finalizeInit_kept`, here under a precondition that it is quiet, `FinalizeQuiet`):
only the postcondition is left, with no condition on a record. The constants checked include
`LTriple`, so a walk that stops early, or does nothing, leaves a local triple and fails the test:
the last entry, the same goal with no walk, shows it. -/

/-- The walk tests' constants: the record conditions and a local triple left. -/
def walkConsts : List Name := attrConsts ++ [``FVM.Memory.LTriple]

-- `dec` and `init`: one goal each, the postcondition at the result; `dec` with no walk: its triple
/-- info: [(1, (false, false)), (1, (false, false)), (1, (true, false))] -/
#guard_msgs in
#eval show TermElabM Unit from do
  let dec ← leftover (← `(∀ {w : Who} (Q : Except (Label × Env) Ret → Prop) (x : BitVec 32) call,
      FVM.Memory.LTriple LLVM2Lean.IR.MemInst.stL
        (fnBody {} litMod call 0 litMod.f0 (0, #[.int 32 (.val x)])).run
        (fun _ s _ r => TopFrameEmpty s.mem ∧ FVM.Memory.MProp.emp r)
        (fun v _ _ _ _ => Q v) (fun _ _ _ _ => False) DivPost.total))
    (← `(tactic| (intros; llvm_lvcgen))) walkConsts 4294967295
  let noWalk ← leftover (← `(∀ {w : Who} (Q : Except (Label × Env) Ret → Prop) (x : BitVec 32) call,
      FVM.Memory.LTriple LLVM2Lean.IR.MemInst.stL
        (fnBody {} litMod call 0 litMod.f0 (0, #[.int 32 (.val x)])).run
        (fun _ s _ r => TopFrameEmpty s.mem ∧ FVM.Memory.MProp.emp r)
        (fun v _ _ _ _ => Q v) (fun _ _ _ _ => False) DivPost.total))
    (← `(tactic| intros)) walkConsts 4294967295
  let init ← leftover (← `(∀ {w : Who} (Q : Except (Label × Env) Ret → Prop) (p : Ptr) call,
      FVM.Memory.LTriple LLVM2Lean.IR.MemInst.stL
        (fnBody {} litMod call 1 litMod.f1 (0, #[.ptr (.val p)])).run
        (fun _ s _ r => (TopFrameEmpty s.mem ∧ FinalizeQuiet 0 s) ∧
          FVM.Memory.MProp.emp r)
        (fun v _ _ _ _ => Q v) (fun _ _ _ _ => False) DivPost.total))
    (← `(tactic| (intros; llvm_lvcgen specs [
        (LLVM2Lean.IR.Own.ltripleL_finalizeInit_kept 0
          (fun s => TopFrameEmpty s.mem ∧ FinalizeQuiet 0 s) (fun _ h => h.2))])))
    walkConsts 4294967295
  logInfo m!"{[dec, init, noWalk]}"

end LLVM2Lean.Tests.IR.Logic.Tactic
