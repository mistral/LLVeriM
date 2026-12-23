import LLVM2Lean.Tests.CaseStudies.Kit.Eval.Eval
import LLVM2Lean.Frontend.LLDef

/-!
# F6 `fastmath_nnan`: a NaN meets `nnan` (target `nnan_ub`, UB presence, `-O1`)

```c
int main(int argc, char **argv) {
  unsigned long long bits = 0x7ff8000000000000ULL + (unsigned long long)(argc - 1); /* quiet NaN */
  double x;
  __builtin_memcpy(&x, &bits, sizeof x);
  double y = x * 2.0;
  printf("%d\n", y > 0.0);
  return 0;
}
```

`bench/cases/f6/ll/fastmath_nnan.O1.ll` (clang 23.1.5, `-O1`,
`-ffinite-math-only`), card `bench/cases/f6/fastmath_nnan.yaml`. Function 0 is `@main`, one block:
`sext`, `add nsw` of `0x7FF7FFFFFFFFFFFF`, `bitcast` to `double`, `fmul nnan ninf` by `2.0`,
`fcmp nnan ninf ogt` with `0.0`, `zext`, then `printf` with that `i32 noundef`.

**Why UB.** For every `argc`, the `bitcast` is a NaN (`isNaN_bits`: exponent all ones, fraction
nonzero). `fmul nnan` on a NaN operand is poison (`LangRef c46feed:4469-4477`), so is `fcmp` on it,
and the `zext`; printf's argument is `noundef`, so the call is immediate UB
(`LangRef c46feed:1727-1731`).

**How it is proved.** By evaluation, with the evaluation kit (`Kit/Eval/Eval.lean`): the driver run
of `main(1, null)` (the runner's `argc`; `main` never reads `argv`, which is `readnone`) from the
state module initialisation builds ends in UB, "argument 1 violates noundef", at the zero oracle; so
the run has UB there (`HasUB`) and the safety facade fails (`nnan_ub`). The run makes no internal
choice before the UB (`fmul nnan` on a NaN is poison, not a pick), so the zero oracle stands for
every oracle; the proof covers that one run, not every `argc` or oracle.

**Every `argc`, every oracle** (not proved here): the program logic reaches the `printf` call with
`%conv1` poison for every `argc` once two missing step specs are given (the kit's
`Tests/CaseStudies/Kit/FloatConv/Spec.lean`: `bitcast i64 → double`, and the constant conversion
that spells every `double` literal), then stops: `vcgen` has no spec for `beginCall` on a
declaration (`Spec.beginCall_defined` and `_intrinsic` only, `IR/Spec/Call.lean:580,682`). The kit's
`Tests/CaseStudies/Kit/FloatConv/UB.lean` (`hasUB_of_wp`) is the adequacy step that route would end
with.
-/

open LLVM2Lean FVM LLVM2Lean.IR CaseStudies.Kit.Eval

namespace CaseStudies.F6.FastmathNnan

ll_def nnanMod "; ModuleID = 'src/fastmath_nnan.c'
source_filename = \"src/fastmath_nnan.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [4 x i8] c\"%d\\0A\\00\", align 1

; Function Attrs: nofree nounwind uwtable
define dso_local noundef i32 @main(i32 noundef %argc, ptr nofree noundef readnone captures(none) %argv) local_unnamed_addr #0 {
entry:
  %0 = sext i32 %argc to i64
  %add = add nsw i64 %0, 9221120237041090559
  %1 = bitcast i64 %add to double
  %mul = fmul nnan ninf double %1, 2.000000e+00
  %cmp = fcmp nnan ninf ogt double %mul, 0.000000e+00
  %conv1 = zext i1 %cmp to i32
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %conv1)
  ret i32 0
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #1

attributes #0 = { nofree nounwind uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree nounwind \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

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


/-- `main(1, null)`: the runner's `argc`, and an `argv` `main` never reads. -/
abbrev mainCall : CallTarget := ⟨.fn 0, [.int 32 (.val 1#32), .ptr (.val Ptr.null)], [], {}⟩

/-- **The run ends in UB at `printf`'s `noundef` argument** (the reference run `runAt`, at the zero
oracle), by evaluation of the driver. -/
theorem nnan_ub_run :
    ∃ l s, runAt {} nnanMod 0 [.int 32 (.val 1#32), .ptr (.val Ptr.null)] =
      .ret l (.error (.ub "argument 1 violates noundef"), s) :=
  runAt_ub_of_ubWhy (fuel := 1000) (by decide +kernel)

/-- The start state: what initialisation builds; nothing is active there. -/
theorem initState_active : (initState nnanMod).active = [] := by decide +kernel

/-- **`nnan_ub`** (UB presence): from the state initialisation builds, the run of `main(1, null)`
at the zero oracle reaches UB ("argument 1 violates noundef", `HasUB`), so `main` is not safe
there (`SafeCall` fails, at every alias table). -/
theorem nnan_ub {T : AATable} :
    haveI : Who := Who.main
    HasUB {} nnanMod Orc.zero .direct (.call mainCall [], initState nnanMod) ∧
      ¬ SafeCall nnanMod T mainCall (initState nnanMod) :=
  letI : Who := Who.main
  ⟨hasUB_of_ubWhy (fuel := 1000) (why := "argument 1 violates noundef") .direct (by decide +kernel),
    SafeCall.not_of_not_strip (not_safeCallAt_of_ubWhy (o := Orc.zero) (fuel := 1000)
      (why := "argument 1 violates noundef") (by decide +kernel))⟩

/-- **Witness**: the start state is one a program starts from, nothing active. -/
theorem nnan_ub_pre : (initState nnanMod).active = [] := initState_active

end CaseStudies.F6.FastmathNnan
