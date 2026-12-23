import LLVM2Lean.Tests.CaseStudies.Kit.Progress.Common
import LLVM2Lean.IR.Concurrency.Safety

/-!
# `spin_c` (family F5) at `-O0`: silent divergence without UB

```c
int putchar(int);
__attribute__((noinline)) void spin(int n) { putchar('0' + n); while (1) ; }
int main(int argc, char **argv) { (void)argv; spin(argc); return 0; }
```

`bench/cases/f5/ll/spin_c.O0.ll` (clang 23.1.5 `-O0 -disable-O0-optnone`, then `mem2reg`), card
`bench/cases/f5/spin_c.yaml`, targets `spin_c_diverges` and `spin_c_no_mp_viol`. Functions: 0
`@spin`, 1 `@main`; declaration 0 `@putchar`. C has no forward-progress rule for functions, and
`while (1)` has a constant controlling expression, so Clang marks neither function `mustprogress`
nor the loop `llvm.loop.mustprogress` (C17 6.8.5p6 [recalled]); no frame owes progress (LangRef
c46feed:2960-2973, 8783-8789), and the silent loop is defined.

The run (`spin_lasso`, computed by the kernel): six silent steps to the `putchar` frame, its step
(one event), two silent steps to the loop block, which steps to itself. So the run diverges
(`spin_c_diverges`), and every configuration it reaches is on that path, where no activation owes
progress (`owesNone`, evaluated): no violation of a function (`noMPViol_of_not_mp`). No latch
carries `llvm.loop.mustprogress`, so no loop owes progress either (`noLoopMPViol_of_noLoops`); the
two together are `spin_c_no_mp_viol`. The mutant `spin_c_cond` (`while (n)`, its latch flagged)
breaks the second.
-/

open LLVM2Lean FVM LLVM2Lean.IR CaseStudies.Kit.Progress

namespace CaseStudies.F5.SpinC

ll_def spinMod "; ModuleID = 'll/spin_c.O0raw.ll'
source_filename = \"src/spin_c.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: noinline nounwind uwtable
define dso_local void @spin(i32 noundef %n) #0 {
entry:
  %add = add nsw i32 48, %n
  %call = call i32 @putchar(i32 noundef %add)
  br label %while.body

while.body:                                       ; preds = %while.body, %entry
  br label %while.body
}

declare i32 @putchar(i32 noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main(i32 noundef %argc, ptr noundef %argv) #0 {
entry:
  call void @spin(i32 noundef %argc)
  ret i32 0
}

attributes #0 = { noinline nounwind uwtable \"frame-pointer\"=\"all\" \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { \"frame-pointer\"=\"all\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2, !3}
!llvm.ident = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{i32 7, !\"frame-pointer\", i32 2}
!4 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
"

#guard spinMod.funcs[0]!.name == "spin"
#guard spinMod.funcs[1]!.name == "main"
#guard spinMod.decls[0]!.name == "putchar"
-- No function, declaration or call site owes progress.
#guard spinMod.noProgressDuties

/-- The runs are the main thread's. -/
local instance : Who := Who.main

/-- The machine at oracles `o`. -/
abbrev step (o : Orc) : TStep Event MCfg MEnd := SemM.machineStep (sem {} spinMod) o

/-- The start configuration: the call of `main(1, argv)` from a state of the six-block shape. -/
abbrev x0 (b0 b1 b2 b3 b4 b5 : BlockMeta) (C : Mem.Contents)
    (F : List Frame) (u pk mk : Nat) (tk : Ticks) (A : Addrs) (eh : List Ptr) (ae : ExitState)
    (na : Nat) (tg : Bool) (hd : List (BlockId × List Root)) (off : BitVec 64) : MCfg :=
  (.call (mainCall 1 off) [], stAt (memAt b0 b1 b2 b3 b4 b5 C F u pk mk) tk A eh ae na tg hd)

/-- No activation of `x` owes progress (its depth is at most 4). -/
def owesNone (x : MCfg) : Bool :=
  decide (cfgDepth x ≤ 4) && (List.range 5).all fun k => mpAt spinMod k x == false

theorem owesNone_spec {x : MCfg} {k : Nat} (h : owesNone x = true) (hk : k ≤ cfgDepth x) :
    mpAt spinMod k x = false := by
  simp only [owesNone, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    at h
  simpa using h.2 k (by omega)

section
variable (oi : Oracle) (b0 b1 b2 b3 b4 b5 : BlockMeta) (C : Mem.Contents)
  (F : List Frame) (u pk mk : Nat) (tk : Ticks) (A : Addrs) (eh : List Ptr) (ae : ExitState)
  (na : Nat) (tg : Bool) (hd : List (BlockId × List Root)) (off : BitVec 64)

set_option maxHeartbeats 4000000 in
/-- **The run of `main(1, argv)`**: six silent steps to the `putchar` frame `x6`, its step to
`x7`, two silent steps to the loop block `y`, which steps silently to itself; no activation owes
progress along the way. -/
theorem spin_lasso : ∃ x6 es x7 y,
    TStep.silentAbove? (step (orc0 oi)) cfgDepth 0 6
      (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off) = some x6 ∧
    step (orc0 oi) x6 = (es, .inl x7) ∧
    TStep.silentAbove? (step (orc0 oi)) cfgDepth 0 2 x7 = some y ∧
    step (orc0 oi) y = ([], .inl y) ∧
    allAlong (step (orc0 oi)) owesNone 6 (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off)
      = true ∧ owesNone x6 = true ∧ allAlong (step (orc0 oi)) owesNone 2 x7 = true ∧
    owesNone y = true := by
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`spin_c_diverges`: the run of `main(1, argv)` diverges** (an infinite step sequence), at
every oracle whose environment answers are `0`, from every state of the six-block shape. -/
theorem spin_c_diverges :
    TStep.Diverges (step (orc0 oi)) (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off) := by
  obtain ⟨x6, es, x7, y, h₁, h₂, h₃, h₄, -⟩ :=
    spin_lasso oi b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off
  have hsil : TStep.SilentForever (step (orc0 oi)) y :=
    TStep.silentForever_of_cycle (dep := cfgDepth) (n := 1) Nat.one_pos
      (TStep.silentAbove?_succ.mpr ⟨y, h₄, Nat.zero_le _, rfl⟩)
  exact Kit.Progress.TStep.Star.diverges ((TStep.star_of_silentAbove? h₁).trans
    (TStep.Star.next _ _ _ _ _ h₂ (TStep.star_of_silentAbove? h₃)))
    (Kit.Progress.TStep.SilentForever.diverges hsil)

/-- **`spin_c_no_mp_viol`: the run has no `mustprogress` violation**, of a function or of a loop,
under both carve-out readings: every configuration it reaches is on the lasso, where no activation
owes progress, and no loop owes progress (no latch carries `llvm.loop.mustprogress`). -/
theorem spin_c_no_mp_viol (rd : Excuse) :
    ¬ MPViol {} spinMod (orc0 oi) rd (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off) ∧
      ¬ LoopMPViol {} spinMod (orc0 oi) rd (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off) := by
  refine ⟨?_, noLoopMPViol_of_noLoops (Module.owesLoopProgress_of_nil rfl)⟩
  obtain ⟨x6, es, x7, y, h₁, h₂, h₃, h₄, a₁, a₂, a₃, a₄⟩ :=
    spin_lasso oi b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off
  refine noMPViol_of_not_mp fun t x k hs hk => owesNone_spec ?_ hk
  rcases TStep.star_cases_silent h₁ hs with ⟨i, hi, hx⟩ | ⟨t₁, hs₁⟩
  · exact allAlong_spec a₁ hi hx
  rcases TStep.star_cases_step h₂ hs₁ with rfl | ⟨t₂, hs₂⟩
  · exact a₂
  rcases TStep.star_cases_silent h₃ hs₂ with ⟨i, hi, hx⟩ | ⟨t₃, hs₃⟩
  · exact allAlong_spec a₃ hi hx
  rw [TStep.star_self_loop h₄ hs₃]; exact a₄

/-- The frame-blind rule flags the same run: the loop is a silent divergence. -/
theorem spin_c_frameBlind :
    TStep.ReachesSilentDiv (step (orc0 oi)) (x0 b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off) := by
  obtain ⟨x6, es, x7, y, h₁, h₂, h₃, h₄, -⟩ :=
    spin_lasso oi b0 b1 b2 b3 b4 b5 C F u pk mk tk A eh ae na tg hd off
  exact ⟨_, y, (TStep.star_of_silentAbove? h₁).trans
      (TStep.Star.next _ _ _ _ _ h₂ (TStep.star_of_silentAbove? h₃)),
    TStep.silentForever_of_cycle (dep := cfgDepth) (n := 1) Nat.one_pos
      (TStep.silentAbove?_succ.mpr ⟨y, h₄, Nat.zero_le _, rfl⟩)⟩

end

/-- **Witness**: a concrete start state of the shape (null metadata everywhere, `St.init`'s
other fields) satisfies the hypotheses, at the zero oracle. -/
example : TStep.Diverges (step Orc.zero)
    (x0 .null .null .null .null .null .null ∅ [] 0 0 0 {} {} [] {} 1 false [] 0) ∧
    ¬ MPViol {} spinMod Orc.zero .direct
      (x0 .null .null .null .null .null .null ∅ [] 0 0 0 {} {} [] {} 1 false [] 0) ∧
    ¬ LoopMPViol {} spinMod Orc.zero .direct
      (x0 .null .null .null .null .null .null ∅ [] 0 0 0 {} {} [] {} 1 false [] 0) :=
  ⟨spin_c_diverges (fun _ => 0) .null .null .null .null .null .null ∅ [] 0 0 0 {} {} [] {} 1 false [] 0,
   spin_c_no_mp_viol (fun _ => 0) .null .null .null .null .null .null ∅ [] 0 0 0 {} {} [] {} 1 false
     [] 0 .direct⟩

end CaseStudies.F5.SpinC
