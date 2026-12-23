import LLVM2Lean.Kit.VC.OwnNamed
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own.Bytes

/-!
# Tests of `llvm_lvcs`: a local fact in its first clause

`llvm_lvcs` reads its first clause as `llvm_lvcgen` does: a global constant by its name, any other
term (a local hypothesis) as a fact the normal form rewrites with. A block branches on
`%x == 0`; the local hypothesis `hx : p.1 = 0` (the value a projection, so that the walk does not
substitute it away) is passed in the first clause, where it rewrites the branch's condition. With
`%other`'s cut `False`, the walk's pure solvers would also close the jump there from `hx` in the
context (`cutG`: the clause takes a local hypothesis). With `%other`'s cut an owned array the entry
does not have (`cutH`), the jump leaves a resource no pure solver sees: only the fact in the first
clause, which removes the branch, closes the block, and without it the walk leaves a goal.
-/

namespace LLVMKitTests.VC.OwnNamed

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own

ll_def brMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @g(i32 noundef %x) {
entry:
  %c = icmp eq i32 %x, 0
  br i1 %c, label %zero, label %other
zero:
  ret i32 1
other:
  ret i32 2
}"

/-- The cut map: the entry at `p.1`; `%zero` (label 2, the branch's true target) reached; `%other`
(label 1) never. -/
def cutG (p : BitVec 32 × BitVec 32) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, _, _, _ => ρ = #[.int 32 (.val p.1)]
  | (2, _), _, _, _, _ => True
  | _, _, _, _, _ => False

section
variable {w : Who}

/-- **A local fact in `llvm_lvcs`'s first clause**, rewriting the entry's branch condition. -/
example (p : BitVec 32 × BitVec 32) (hx : p.1 = 0) (ρ : Env) :
    BlockTriple stL (fnBody {} brMod (Module.call {} brMod) 0 brMod.f0) (cutG p)
      (fun j => if j.1 = 0 then 1 else 0) (fun _ _ _ _ _ => True) (fun _ _ _ _ => False)
      DivPost.total (0, ρ) := by
  llvm_lvcs [cutG, hx]

/-- The cut map with `%other` (label 1) owning an array the entry does not own. -/
def cutH (p : BitVec 32 × BitVec 32) (q : Ptr) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, _, _, _ => ρ = #[.int 32 (.val p.1)]
  | (2, _), _, _, _, _ => True
  | (1, _), _, _, _, r => ownInts 32 q Perm.full [0] r
  | _, _, _, _, _ => False

/-- **The local fact is what removes the branch**: in the first clause it rewrites the condition,
and the jump to `%other` is never walked; in the context only, the jump's entailment leaves
`%other`'s array. -/
example (p : BitVec 32 × BitVec 32) (q : Ptr) (hx : p.1 = 0) (ρ : Env) :
    BlockTriple stL (fnBody {} brMod (Module.call {} brMod) 0 brMod.f0) (cutH p q)
      (fun j => if j.1 = 0 then 1 else 0) (fun _ _ _ _ _ => True) (fun _ _ _ _ => False)
      DivPost.total (0, ρ) := by
  fail_if_success (llvm_lvcs [cutH]; done)
  llvm_lvcs [cutH, hx]

end

end LLVMKitTests.VC.OwnNamed
