import LLVM2Lean.IR.Own.Struct
import LLVM2Lean.IR.Own.Concrete
import LLVM2Lean.Frontend.LLDef

/-!
# Tests for `IR/Own/Struct.lean`: fields of an owned struct

One block walked by `llvm_lvcgen` with no whole-state proof underneath (`@full`, the entry of a ring
buffer's push): two `i32` fields loaded from an owned struct over a snapshot
(`ltripleL_loadInt_ownOut`), their answers rewritten by the fields' facts, compared, and the
branch on the comparison.
-/

namespace LLVM2Lean.Tests.IR.Own.Struct

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Own FVM.Memory LLVM2Lean.IR.MemInst MProp

ll_def toyMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @full(ptr %r) {
entry:
  %count = getelementptr inbounds nuw i8, ptr %r, i64 12
  %0 = load i32, ptr %count, align 4
  %cap = getelementptr inbounds nuw i8, ptr %r, i64 16
  %1 = load i32, ptr %cap, align 8
  %cmp = icmp eq i32 %0, %1
  br i1 %cmp, label %a, label %b
a:
  ret i32 1
b:
  ret i32 0
}"

section
variable {w : Who}

/-- **Two fields of an owned struct, compared**: the block jumps to `%a` (label 2) exactly when the
`count` field (offset 12) and the `cap` field (offset 16) read as the same value. The cells hold no
fragment of a parameter-based pointer (`hf`): an integer load of one is refused under
`captures(none)`. -/
example (r : Ptr) (f : BlockId × Nat → Option Byte) (g₀ : Glob) (Φ : St → Prop) (c k : BitVec 32)
    (hnw : r.off.toNat + 24 < 2 ^ 64)
    (hG : ∀ s, Φ s → (AccessOK (globOf s.mem) (r.add 12) 4 4 .read ∧
      AccessOK (globOf s.mem) (r.add 16) 4 8 .read) ∧ (globOf s.mem).blocks = g₀.blocks)
    (hc : loadAns g₀ (.int 32) (r.add 12) f .alive = .int 32 (.val c))
    (hk : loadAns g₀ (.int 32) (r.add 16) f .alive = .int 32 (.val k))
    (hf : ∀ l c, f l = some c → argFragByte c = false)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL ((fnBody {} toyMod (Module.call {} toyMod) 0 toyMod.f0) (0, #[.ptr (.val r)])).run
      (fun _ s _ res => (Φ s ∧ Room s.mem r 16 ∧ s.accessFree = true) ∧ ownOut r 24 f res)
      (fun e _ _ _ res => (∃ l ρ, e = .error (l, ρ) ∧ (l = 2 ↔ c = k)) ∧ ownOut r 24 f res)
      QE D := by
  llvm_lvcgen [hc, hk] specs [
    ltripleL_loadInt_ownOut (wd := 32) (n := 24) (f := f) (d := 12) (a := 4) (by decide)
      (fun s => Φ s ∧ Room s.mem r 16 ∧ s.accessFree = true) g₀
      (fun s h => ⟨(hG s h.1).1.1, (hG s h.1).2⟩) _ _ _ (by decide) hnw
      (hb := fun _ _ _ h => hf _ _ h),
    ltripleL_loadInt_ownOut (wd := 32) (n := 24) (f := f) (d := 16) (a := 8) (by decide)
      (fun s => Φ s ∧ Room s.mem r 16 ∧ s.accessFree = true) g₀
      (fun s h => ⟨(hG s h.1).1.2, (hG s h.1).2⟩) _ _ _ (by decide) hnw
      (hb := fun _ _ _ h => hf _ _ h)]
  all_goals first | exact Room.mono ‹_› (by decide) | simp_all

end

end LLVM2Lean.Tests.IR.Own.Struct
