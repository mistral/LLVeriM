import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.Tests.Bench.B1.Common

/-!
# F1 `midpoint`: the module and the definitions of its card's statements (`-O2`)

```c
__attribute__((noinline)) int mid(int a, int b) { return (a & b) + ((a ^ b) >> 1); }
```

`bench/cases/f1/ll/midpoint.O2.ll` (clang 23.1.5, `-O2`), card
`bench/cases/f1/midpoint.yaml`. `mid` (`f0`) is one block: `and`, `xor`, `ashr 1`, `add nsw`. The
proof of `mid_spec` is `LLVM2Lean/Tests/CaseStudies/Ported/F1/Midpoint.lean`; the card's statements are
`LLVM2Lean/Tests/CaseStudies/F1/Midpoint.lean`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.F1.Midpoint

ll_def midMod "; ModuleID = 'src/midpoint.c'
source_filename = \"src/midpoint.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [10 x i8] c\"%d %d %d\\0A\\00\", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local i32 @mid(i32 noundef %a, i32 noundef %b) local_unnamed_addr #0 {
entry:
  %and = and i32 %b, %a
  %xor = xor i32 %b, %a
  %shr = ashr i32 %xor, 1
  %add = add nsw i32 %shr, %and
  ret i32 %add
}

; Function Attrs: nofree nounwind uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @mid(i32 noundef 2147483647, i32 noundef 2147483645)
  %call1 = tail call i32 @mid(i32 noundef -7, i32 noundef 2)
  %call2 = tail call i32 @mid(i32 noundef -2147483648, i32 noundef -2147483648)
  %call3 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call, i32 noundef %call1, i32 noundef %call2)
  %call4 = tail call i32 @mid(i32 noundef 10, i32 noundef 20)
  ret i32 %call4
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree nounwind uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { nofree nounwind \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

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

section
variable [Who]

/-- The arguments of a call of `mid`. -/
def args (a b : BitVec 32) : List Val := [.int 32 (.val a), .int 32 (.val b)]

/-- `floor((a + b) / 2)` at width 32: the sum at 33 bits, halved by an arithmetic shift. -/
def midBV (a b : BitVec 32) : BitVec 32 :=
  ((a.signExtend 33 + b.signExtend 33).sshiftRight 1).signExtend 32

/-- The result `midBV a b`, the caller's state kept. -/
abbrev Post (a b : BitVec 32) (s₀ : St) : Ret → SemM.Assn St Event :=
  fun r _ s _ => r = .ret (.int 32 (.val (midBV a b))) ∧ St.Kept s₀ s

end

end CaseStudies.F1.Midpoint
