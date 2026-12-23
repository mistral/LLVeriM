import LLVM2Lean.Tests.CaseStudies.Kit.Progress.Common
import LLVM2Lean.IR.Progress.Detect

/-!
# `spin_cpp_nt` (family F5) at `-O0`: a `mustprogress` violation, proved

```cpp
extern "C" int putchar(int);
__attribute__((noinline)) unsigned spin(unsigned k) {
  putchar('0' + (int)k);
  while (k != 0) { k ^= 2u; }
  return k;
}
int main(int argc, char **) { return (int)spin((unsigned)argc); }
```

`bench/cases/f5/ll/spin_cpp_nt.O0.ll` (clang 23.1.5 `-O0 -disable-O0-optnone`, then `mem2reg`),
card `bench/cases/f5/spin_cpp_nt.yaml`, target `spin_cpp_nt_mp_ub`. Functions: 0 `@_Z4spinj`
(`mustprogress`), 1 `@main` (`mustprogress`); declaration 0 `@putchar`.

With `argc = 1`, `k ^= 2` alternates 1 and 3: after printing `1`, `spin` loops forever without
an event, in an activation that owes progress (C++, `mustprogress`; LangRef c46feed:2960-2970):
UB. The run reaches the loop head (six silent steps, the `putchar` step, two silent steps:
`reach₁`-`reach₃`, by `rfl`), and the loop head recurs after eight silent steps that never leave
`spin`'s activation, which owes progress: the detector's hit (`detect_hit`, by `decide +kernel`)
and its soundness (`detectMP_sound`, whose core is `TStep.actSilentDiv_of_cycle`, the frame-aware form
of `silentForever_of_cycle`). Stated from one concrete start state at the zero oracle: the kernel
evaluation needs a closed configuration.
-/

open LLVM2Lean FVM LLVM2Lean.IR CaseStudies.Kit.Progress

namespace CaseStudies.F5.SpinCppNt

ll_def nt "; ModuleID = 'll/spin_cpp_nt.O0raw.ll'
source_filename = \"src/spin_cpp_nt.cpp\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: mustprogress noinline nounwind uwtable
define dso_local noundef i32 @_Z4spinj(i32 noundef %k) #0 {
entry:
  %add = add nsw i32 48, %k
  %call = call i32 @putchar(i32 noundef %add)
  br label %while.cond

while.cond:                                       ; preds = %while.body, %entry
  %k.addr.0 = phi i32 [ %k, %entry ], [ %xor, %while.body ]
  %cmp = icmp ne i32 %k.addr.0, 0
  br i1 %cmp, label %while.body, label %while.end

while.body:                                       ; preds = %while.cond
  %xor = xor i32 %k.addr.0, 2
  br label %while.cond, !llvm.loop !5

while.end:                                        ; preds = %while.cond
  ret i32 %k.addr.0
}

declare i32 @putchar(i32 noundef) #1

; Function Attrs: mustprogress noinline norecurse nounwind uwtable
define dso_local noundef i32 @main(i32 noundef %argc, ptr noundef %0) #2 {
entry:
  %call = call noundef i32 @_Z4spinj(i32 noundef %argc)
  ret i32 %call
}

attributes #0 = { mustprogress noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { \"frame-pointer\"=\"all\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { mustprogress noinline norecurse nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
!5 = distinct !{!5, !6}
!6 = !{!\"llvm.loop.mustprogress\"}
"

#guard nt.funcs[0]!.name == "_Z4spinj"
#guard nt.funcs[1]!.name == "main"
#guard nt.decls[0]!.name == "putchar"
#guard nt.funcs[0]!.attrs.mustprogress

/-- The runs are the main thread's. -/
local instance : Who := Who.main

/-- The machine at oracles `o`. -/
abbrev step (o : Orc) : TStep Event MCfg MEnd := SemM.machineStep (sem {} nt) o

/-- The start state: null metadata in the six-block table, `St.init`'s other fields. -/
def s0 : St := stAt (memAt .null .null .null .null .null .null ∅ [] 0 0 0) {} {} [] {} 1 false []

/-- The call of `main(1, argv)` from `s0`. -/
abbrev x0 : MCfg := (.call (mainCall 1 0) [], s0)

/-- The `putchar` frame, six silent steps in. -/
def x6 : MCfg := (TStep.silentAbove? (step Orc.zero) cfgDepth 0 6 x0).getD x0

/-- After the `putchar` step. -/
def x7 : MCfg := match step Orc.zero x6 with
  | (_, .inl x) => x
  | _ => x0

/-- The loop head, two silent steps later. -/
def y : MCfg := (TStep.silentAbove? (step Orc.zero) cfgDepth 0 2 x7).getD x0

theorem reach₁ : TStep.silentAbove? (step Orc.zero) cfgDepth 0 6 x0 = some x6 := by exact rfl
theorem reach₂ : ∃ es, step Orc.zero x6 = (es, .inl x7) := by exact ⟨_, rfl⟩
theorem reach₃ : TStep.silentAbove? (step Orc.zero) cfgDepth 0 2 x7 = some y := by exact rfl

/-- **The detector hits at the loop head** (`detectMP`, Brent's search over silent steps above
the starting depth, in an activation that owes progress), evaluated by the kernel: the elaborator's
`rfl` on the eight steps of the period-2 cycle runs out of time. -/
theorem detect_hit : (detectMP {} nt Orc.zero y 64).isSome = true := by decide +kernel

/-- **`spin_cpp_nt_mp_ub`: the run of `main(1, argv)` violates `mustprogress`**, under both
carve-out readings, at the zero oracle (every write succeeds), from `s0`: the run reaches the loop
head (`reach₁`, `reach₂`, `reach₃`), where the detector finds a silent cycle of `spin`'s
activation, which owes progress (`detectMP_sound`, whose core is `TStep.actSilentDiv_of_cycle`). -/
theorem spin_cpp_nt_mp_ub (rd : Excuse) : MPViol {} nt Orc.zero rd x0 := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp detect_hit
  obtain ⟨es, h₂⟩ := reach₂
  exact detectMP_sound ((TStep.star_of_silentAbove? reach₁).trans
    (TStep.Star.next _ _ _ _ _ h₂ (TStep.star_of_silentAbove? reach₃))) hw

/-- ... so `main` is not `SafeCall` from `s0`, at every alias table. -/
theorem spin_cpp_nt_not_safe {T : AATable} : ¬ SafeCall nt T (mainCall 1 0) s0 :=
  SafeCall.not_of_not_strip fun h => (h Orc.zero).1 (.inr (.inl (spin_cpp_nt_mp_ub .direct)))

end CaseStudies.F5.SpinCppNt
