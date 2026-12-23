import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Progress.Violation
import FVM.Core.Memory.ProgBare
import FVM.Core.Trace.Step

/-!
# F4 `ackermann`: the module and the definitions of its card's statements (`-O1`)

```c
__attribute__((noinline)) unsigned ack(unsigned m, unsigned n) {
  if (m == 0) return n + 1;
  if (n == 0) return ack(m - 1, 1);
  return ack(m - 1, ack(m, n - 1));
}
int main(void) { return (int)(ack(2u, 3u) + ack(3u, 3u)); }  /* 9 + 61 = 70 */
```

`bench/cases/f4/ll/ackermann.O1.ll` (clang 23.1.5, `-O1`), card
`bench/cases/f4/ackermann.yaml`. At `-O1` the outer recursion is a loop (`%tailrecurse`,
tail-recursion elimination) and the inner call `ack(m, n - 1)` stays a `tail` call. The proof over
owned memory is `LLVM2Lean/Tests/CaseStudies/Ported/F4/Ackermann.lean`; the card's statements are
`LLVM2Lean/Tests/CaseStudies/F4/Ackermann.lean`.
-/

open LLVM2Lean FVM LLVM2Lean.IR BenchProofs.B1

namespace CaseStudies.F4.Ackermann

ll_def ackMod "
; ModuleID = 'src/ackermann.c'
source_filename = \"src/ackermann.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: nofree noinline nosync nounwind memory(none) uwtable
define dso_local i32 @ack(i32 noundef %m, i32 noundef %n) local_unnamed_addr #0 {
entry:
  br label %tailrecurse

tailrecurse:                                      ; preds = %if.end, %if.end3, %entry
  %m.tr = phi i32 [ %m, %entry ], [ %sub, %if.end3 ], [ %sub, %if.end ]
  %n.tr = phi i32 [ %n, %entry ], [ %call6, %if.end3 ], [ 1, %if.end ]
  %cmp = icmp eq i32 %m.tr, 0
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %tailrecurse
  %add = add i32 %n.tr, 1
  ret i32 %add

if.end:                                           ; preds = %tailrecurse
  %cmp1 = icmp eq i32 %n.tr, 0
  %sub = add i32 %m.tr, -1
  br i1 %cmp1, label %tailrecurse, label %if.end3

if.end3:                                          ; preds = %if.end
  %sub5 = add i32 %n.tr, -1
  %call6 = tail call i32 @ack(i32 noundef %m.tr, i32 noundef %sub5)
  br label %tailrecurse
}

; Function Attrs: nofree nosync nounwind memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @ack(i32 noundef 2, i32 noundef 3)
  %call1 = tail call i32 @ack(i32 noundef 3, i32 noundef 3)
  %add = add i32 %call1, %call
  ret i32 %add
}

attributes #0 = { nofree noinline nosync nounwind memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree nosync nounwind memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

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
"

/-- The Ackermann-Péter function at width 32 (`n + 1` wraps), by the lexicographic order on
`(m, n)`. -/
def ackBV (m n : BitVec 32) : BitVec 32 :=
  if hm : m = 0 then n + 1
  else if hn : n = 0 then ackBV (m - 1) 1
  else ackBV (m - 1) (ackBV m (n - 1))
termination_by (m.toNat, n.toNat)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; bv_omega)
    | (apply Prod.Lex.right; bv_omega)

section
variable [Who]

/-- The arguments of a call of `ack`. -/
def args (a b : BitVec 32) : List Val := [.int 32 (.val a), .int 32 (.val b)]

/-- The result `ackBV a b`, the caller's state kept. -/
abbrev Post (a b : BitVec 32) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (ackBV a b))) ∧ St.Kept s₀ s

end

end CaseStudies.F4.Ackermann
