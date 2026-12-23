import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Progress.Violation
import FVM.Core.Memory.ProgBare
import Std.Tactic.Do
import FVM.Core.Trace.Step

/-!
# Pilot `gcd` (family F1): the module and the definitions of its card's statements

```c
__attribute__((noinline)) unsigned gcd(unsigned a, unsigned b) {
  while (b != 0) { unsigned t = a % b; a = b; b = t; }
  return a;
}
int main(void) { return (int)(gcd(1071u, 462u) + gcd(0u, 5u) + gcd(7u, 0u)); }  /* 33 */
```

`bench/cases/pilot/ll/gcd.O1.ll` (clang 23.1.5, `-O1`), card
`bench/cases/pilot/gcd.yaml`. Labels of `gcd` (`f0`): 0 `%entry`, 1 `%while.body`, 2 `%while.end`.
The proof over owned memory is `LLVM2Lean/Tests/CaseStudies/Ported/Pilot/Gcd.lean`; the card's statements are
`LLVM2Lean/Tests/CaseStudies/Pilot/Gcd.lean`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.Pilot.Gcd

ll_def gcdMod "; ModuleID = 'src/gcd.c'
source_filename = \"src/gcd.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree noinline norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @gcd(i32 noundef %a, i32 noundef %b) local_unnamed_addr #0 {
entry:
  %cmp.not4 = icmp eq i32 %b, 0
  br i1 %cmp.not4, label %while.end, label %while.body

while.body:                                       ; preds = %entry, %while.body
  %a.addr.06 = phi i32 [ %b.addr.05, %while.body ], [ %a, %entry ]
  %b.addr.05 = phi i32 [ %rem, %while.body ], [ %b, %entry ]
  %rem = urem i32 %a.addr.06, %b.addr.05
  %cmp.not = icmp eq i32 %rem, 0
  br i1 %cmp.not, label %while.end, label %while.body, !llvm.loop !9

while.end:                                        ; preds = %while.body, %entry
  %a.addr.0.lcssa = phi i32 [ %a, %entry ], [ %b.addr.05, %while.body ]
  ret i32 %a.addr.0.lcssa
}

; Function Attrs: nofree norecurse nosync nounwind memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @gcd(i32 noundef 1071, i32 noundef 462)
  %call1 = tail call i32 @gcd(i32 noundef 0, i32 noundef 5)
  %add = add i32 %call1, %call
  %call2 = tail call i32 @gcd(i32 noundef 7, i32 noundef 0)
  %add3 = add i32 %add, %call2
  ret i32 %add3
}

attributes #0 = { nofree noinline norecurse nosync nounwind memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree norecurse nosync nounwind memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
!4 = !{!5, !6, i64 0}
!5 = !{!\"__libc_errno\", !6, i64 0}
!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
!9 = distinct !{!9, !10, !11}
!10 = !{!\"llvm.loop.mustprogress\"}
!11 = !{!\"llvm.loop.unroll.disable\"}
"

/- The parsed module keeps `gcd`'s `norecurse` attribute (attribute group `#0`). -/
#guard gcdMod.f0.attrs.norecurse

section
variable [Who]

/-- The arguments of a call of `gcd`. -/
def args (a b : BitVec 32) : List Val := [.int 32 (.val a), .int 32 (.val b)]

/-- The mathematical result, at width 32. -/
def gcdBV (a b : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (Nat.gcd a.toNat b.toNat)

/-- The result `gcd a b`, the caller's state kept. -/
abbrev Post (a b : BitVec 32) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (gcdBV a b))) ∧ St.Kept s₀ s

end

end CaseStudies.Pilot.Gcd
