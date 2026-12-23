import LLVM2Lean.Tests.Bench.B2.Common
import LLVM2Lean.Tests.Bench.B1.Common
import LLVM2Lean.IR.Progress.Budget
import FVM.Core.Memory.ProgBare
import FVM.Core.Trace.Step

/-!
# F4 `fact_rec`: the module, its mutant and the definitions of the card's statements (`-O0`)

```c
__attribute__((noinline)) unsigned fact(unsigned n) {
  if (n <= 1) return 1;
  return n * fact(n - 1);
}
int main(void) { return (int)(fact(5u) + (fact(12u) == 479001600u) + fact(0u)); }  /* 122 */
```

`bench/cases/f4/ll/fact_rec.O0.ll` (clang 23.1.5, `-O0` then `mem2reg`),
card `bench/cases/f4/fact_rec.yaml`. Labels of `fact` (`f0`): 0 `%entry`, 1 `%if.then`, 2 `%if.end`,
3 `%return`. The proof over owned memory is `LLVM2Lean/Tests/CaseStudies/Ported/F4/FactRec.lean`; the card's
statements are `LLVM2Lean/Tests/CaseStudies/F4/FactRec.lean`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace CaseStudies.F4.FactRec

ll_def factMod "
; ModuleID = 'll/fact_rec.O0raw.ll'
source_filename = \"src/fact_rec.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @fact(i32 noundef %n) #0 {
entry:
  %cmp = icmp ule i32 %n, 1
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  br label %return

if.end:                                           ; preds = %entry
  %sub = sub i32 %n, 1
  %call = call i32 @fact(i32 noundef %sub)
  %mul = mul i32 %n, %call
  br label %return

return:                                           ; preds = %if.end, %if.then
  %retval.0 = phi i32 [ 1, %if.then ], [ %mul, %if.end ]
  ret i32 %retval.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call i32 @fact(i32 noundef 5)
  %call1 = call i32 @fact(i32 noundef 12)
  %cmp = icmp eq i32 %call1, 479001600
  %conv = zext i1 %cmp to i32
  %add = add i32 %call, %conv
  %call2 = call i32 @fact(i32 noundef 0)
  %add3 = add i32 %add, %call2
  ret i32 %add3
}

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
"

section
variable [Who]

/-- `n!` on `Nat`. -/
def factN : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factN n

/-- The result of `fact(x)` at width 32: `x! mod 2^32`. -/
def factBV (x : BitVec 32) : BitVec 32 := BitVec.ofNat 32 (factN x.toNat)

/-- The number of `fact` frames of the call `fact(x)`: `x` for `x ≥ 1`, one for `x = 0`. -/
def depth (x : BitVec 32) : Nat := max x.toNat 1

/-- The call `fact(x)`. -/
def factCall (x : BitVec 32) (tys : List Ty) (site : FnAttrs) : CallTarget :=
  ⟨.fn 0, [.int 32 (.val x)], tys, site⟩

/-- What the call relates: the caller's state kept (`St.Kept`), its stack usage given back. -/
def Rel (s₀ s : St) : Prop := St.Kept s₀ s ∧ s.mem.used = s₀.mem.used

/-- The precondition of `fact(x)` under budget `b`: the active functions are the module's and
the `depth x` frames fit. -/
def Pre (cfg : SemCfg) (b : Nat) (x : BitVec 32) (s : St) : Prop :=
  activeOK factMod s ∧ s.mem.used + depth x * cfg.cost.push 0 ≤ b

end

/-! ## The mutant `fact_rec_frame` (card `bench/cases/f4/fact_rec_frame.yaml`)

Each activation of `fact` (`f1` there) keeps a 64-byte `alloca` live across its recursive call. -/

ll_def frameMod "
; ModuleID = 'll/fact_rec_frame.O0raw.ll'
source_filename = \"src/fact_rec_frame.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @touch(ptr noundef %buf, i32 noundef %n) #0 {
entry:
  %conv = trunc i32 %n to i8
  %arrayidx = getelementptr inbounds i8, ptr %buf, i64 0
  store i8 %conv, ptr %arrayidx, align 1
  %arrayidx1 = getelementptr inbounds i8, ptr %buf, i64 63
  store i8 1, ptr %arrayidx1, align 1
  %arrayidx2 = getelementptr inbounds i8, ptr %buf, i64 63
  %0 = load i8, ptr %arrayidx2, align 1
  %conv3 = zext i8 %0 to i32
  ret i32 %conv3
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @fact(i32 noundef %n) #0 {
entry:
  %buf = alloca [64 x i8], align 16
  %cmp = icmp ule i32 %n, 1
  br i1 %cmp, label %if.then, label %if.end

if.then:                                          ; preds = %entry
  %arraydecay = getelementptr inbounds [64 x i8], ptr %buf, i64 0, i64 0
  %call = call i32 @touch(ptr noundef %arraydecay, i32 noundef %n)
  br label %return

if.end:                                           ; preds = %entry
  %sub = sub i32 %n, 1
  %call1 = call i32 @fact(i32 noundef %sub)
  %mul = mul i32 %n, %call1
  %arraydecay2 = getelementptr inbounds [64 x i8], ptr %buf, i64 0, i64 0
  %call3 = call i32 @touch(ptr noundef %arraydecay2, i32 noundef %n)
  %mul4 = mul i32 %mul, %call3
  br label %return

return:                                           ; preds = %if.end, %if.then
  %retval.0 = phi i32 [ %call, %if.then ], [ %mul4, %if.end ]
  ret i32 %retval.0
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 {
entry:
  %call = call i32 @fact(i32 noundef 5)
  %call1 = call i32 @fact(i32 noundef 12)
  %cmp = icmp eq i32 %call1, 479001600
  %conv = zext i1 %cmp to i32
  %add = add i32 %call, %conv
  %call2 = call i32 @fact(i32 noundef 0)
  %add3 = add i32 %add, %call2
  ret i32 %add3
}

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
"

end CaseStudies.F4.FactRec
