import LLVM2Lean.Tests.CaseStudies.Kit.Eval.Eval
import LLVM2Lean.Frontend.LLDef

/-!
# F1 `midpoint_naive`: a proved bug (UB presence, `-O2`)

```c
__attribute__((noinline)) int mid(int a, int b) { return (a + b) / 2; }
int main(void) {
  int x = mid(2147483647, 2147483645);   /* a + b overflows */
  int y = mid(-7, 2);
  int z = mid(-2147483647 - 1, -2147483647 - 1);
  printf("%d %d %d\n", x, y, z);
  return mid(10, 20);
}
```

`bench/cases/f1/ll/midpoint_naive.O2.ll` (clang 23.1.5, `-O2`), card
`bench/cases/f1/midpoint_naive.yaml`, target `mid_naive_ub_presence`. `mid` is `add nsw` then
`sdiv %add, 2`: at `INT_MAX + INT_MAX - 2` the `add nsw` is poison (LangRef c46feed: `add`'s `nsw`),
the `sdiv` of a poison dividend by 2 is poison, `mid` returns it (no `noundef` on its return), and
`main` passes it to `printf`'s `noundef` argument: immediate UB (LangRef c46feed: "Parameter
Attributes", `noundef`). Functions: `f0` = `mid`, `f1` = `main`.

**By evaluation** (`decide +kernel` on the fuelled driver, `LLVM2Lean.Tests.CaseStudies.Kit.Eval.Eval`):
* `mid_naive_poison`: `mid(INT_MAX, INT_MAX - 2)` returns poison (the call halts, no UB);
* `mid_naive_ub_run`: the reference run of the program (`IR.runAt`: initialisation, `main` above
  the start frame) at the zero oracle ends in UB, "argument 1 violates noundef";
* `mid_naive_ub_presence`: the facade is refuted, `main` is not safe from every state with nothing
  active (its run from the state initialisation builds ends in UB, which the statement does not
  record), so no proof of `main_safe` in the form of the pilot's
  `Gcd.main_safe` exists for this program.
-/

open LLVM2Lean FVM LLVM2Lean.IR CaseStudies.Kit.Eval

namespace CaseStudies.F1.MidpointNaive

ll_def naiveMod "; ModuleID = 'src/midpoint_naive.c'
source_filename = \"src/midpoint_naive.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [10 x i8] c\"%d %d %d\\0A\\00\", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local range(i32 -1073741824, 1073741824) i32 @mid(i32 noundef %a, i32 noundef %b) local_unnamed_addr #0 {
entry:
  %add = add nsw i32 %b, %a
  %div = sdiv i32 %add, 2
  ret i32 %div
}

; Function Attrs: nofree nounwind uwtable
define dso_local range(i32 -1073741824, 1073741824) i32 @main() local_unnamed_addr #1 {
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

/-- `mid`'s call with `a`, `b`. -/
abbrev midCall (a b : BitVec 32) : CallTarget := ⟨.fn 0, [.int 32 (.val a), .int 32 (.val b)], [], {}⟩

/-- A poison `i32` result. -/
def retPoison : MEnd → Bool
  | (.ok (.ret (.int 32 .poison)), _) => true
  | _ => false

/-- The start state: what initialisation builds; nothing is active there. -/
theorem initState_active : (initState naiveMod).active = [] := by decide +kernel

/-- **`mid` returns poison** for `(INT_MAX, INT_MAX - 2)`: from the state initialisation builds,
the call's run at the zero oracle halts returning poison (no UB in `mid` itself: its return has
no `noundef`), by evaluation. -/
theorem mid_naive_poison :
    ∃ t y, retPoison y = true ∧ (haveI : Who := Who.main; SemM.machineStep (sem {} naiveMod) Orc.zero).Halts
      (.call (midCall (BitVec.intMax 32) (BitVec.intMax 32 - 2)) [], initState naiveMod) t y :=
  halts_of_endP (fuel := 10000) (by decide +kernel)

/-- `main`'s call. -/
abbrev mainCall : CallTarget := ⟨.fn 1, [], [], {}⟩

/-- **The program's run ends in UB** at `printf`'s `noundef` argument (the reference run `runAt`,
at the zero oracle), by evaluation of the driver (`Exec.runAt_of_done`). -/
theorem mid_naive_ub_run :
    ∃ l s, runAt {} naiveMod 1 [] = .ret l (.error (.ub "argument 1 violates noundef"), s) :=
  runAt_ub_of_ubWhy (fuel := 10000) (by decide +kernel)

/-- **`mid_naive_ub_presence`: the safety facade is refuted.** Not every state with nothing active
makes `main` safe: from the one initialisation builds, the run at the zero oracle reaches UB
("argument 1 violates noundef", `HasUB`), by evaluation; the statement does not record that run. -/
theorem mid_naive_ub_presence {T : AATable} :
    ¬ ∀ s₀ : St, s₀.active = [] → haveI : Who := Who.main; SafeCall naiveMod T mainCall s₀ :=
  letI : Who := Who.main
  fun h => not_safeCallAt_of_ubWhy (o := Orc.zero) (fuel := 10000)
    (why := "argument 1 violates noundef") (by decide +kernel) (h _ initState_active).strip

end CaseStudies.F1.MidpointNaive
