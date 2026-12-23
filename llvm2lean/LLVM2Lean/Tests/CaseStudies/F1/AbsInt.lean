import LLVM2Lean.Tests.CaseStudies.Kit.Eval.Eval
import LLVM2Lean.Frontend.LLDef

/-!
# F1 `abs_int`: a proved bug (UB presence, `-O2`)

```c
__attribute__((noinline)) void show_abs(int x) {
  int a = x < 0 ? -x : x;   /* -INT_MIN overflows */
  printf("%d\n", a);
}
int main(void) { show_abs(-5); show_abs(-2147483647 - 1); return 0; }
```

`bench/cases/f1/ll/abs_int.O2.ll` (clang 23.1.5, `-O2`), card
`bench/cases/f1/abs_int.yaml`, target `abs_ub_presence`. `show_abs` is `llvm.abs.i32(x, i1 true)`:
with the flag set, `INT_MIN` gives poison (LangRef c46feed: `llvm.abs`), which reaches `printf`'s
`noundef` argument: immediate UB. Functions: `f0` = `show_abs`, `f1` = `main`.

**By evaluation** (`decide +kernel` on the fuelled driver, `LLVM2Lean.Tests.CaseStudies.Kit.Eval.Eval`):
* `abs_ub_presence`: no safety from every state with nothing active: `show_abs(INT_MIN)`'s run from
  the state initialisation builds ends in UB (`SafeCall` fails there), which the statement does not
  record;

**By the program logic: blocked.** The whole-state walk the study used had no rule for a call of a
declared library function (`beginCall` at `Callee.external`: only `Spec.beginCall_defined` and
`Spec.beginCall_intrinsic`), so the `noundef` check at `printf`'s call could not be reached
(a scratch proof, not in the package). The walk over owned memory has
such a rule (`Spec.beginCall_decl`, `IR/Own/Builtin.lean`).

`main`'s run (`show_abs(-5)` prints first) is evaluated in `LLVM2Lean/Tests/CaseStudies/Eval/Memory.lean`
(`abs_main_ub_run`); the card's recorded run (`summary.tsv`) reports `main`'s UB.
-/

open LLVM2Lean FVM LLVM2Lean.IR CaseStudies.Kit.Eval

namespace CaseStudies.F1.AbsInt

ll_def absMod "; ModuleID = 'src/abs_int.c'
source_filename = \"src/abs_int.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [4 x i8] c\"%d\\0A\\00\", align 1

; Function Attrs: nofree noinline nounwind uwtable
define dso_local void @show_abs(i32 noundef %x) local_unnamed_addr #0 {
entry:
  %cond = tail call i32 @llvm.abs.i32(i32 %x, i1 true)
  %call = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %cond)
  ret void
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #1

; Function Attrs: nofree nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #2 {
entry:
  tail call void @show_abs(i32 noundef -5)
  tail call void @show_abs(i32 noundef -2147483648)
  ret i32 0
}

; Function Attrs: nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare i32 @llvm.abs.i32(i32, i1 immarg) #3

attributes #0 = { nofree noinline nounwind uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree nounwind \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { nofree nounwind uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #3 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }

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

/-- `show_abs`'s call with `x`. -/
abbrev showAbs (x : BitVec 32) : CallTarget := ⟨.fn 0, [.int 32 (.val x)], [], {}⟩

/-- The start state: what initialisation builds; nothing is active there. -/
theorem initState_active : (initState absMod).active = [] := by decide +kernel

/-- **`abs_ub_presence`: no safety from every state with nothing active.** `show_abs(INT_MIN)` is
not safe from every state with nothing active: from the one initialisation builds, its run at the
zero oracle ends in UB ("argument 1 violates noundef", `HasUB`), by evaluation; the statement does
not record that run. -/
theorem abs_ub_presence {T : AATable} :
    ∃ x : BitVec 32, ¬ ∀ s₀ : St, s₀.active = [] →
      haveI : Who := Who.main; SafeCall absMod T (showAbs x) s₀ :=
  letI : Who := Who.main
  ⟨BitVec.intMin 32, fun h => not_safeCallAt_of_ubWhy (o := Orc.zero) (fuel := 10000)
    (why := "argument 1 violates noundef") (by decide +kernel) (h _ initState_active).strip⟩


end CaseStudies.F1.AbsInt
