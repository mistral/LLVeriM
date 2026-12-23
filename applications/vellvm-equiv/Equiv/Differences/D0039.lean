import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0039: `malloc`'s alignment, 8 in Vellvm, 16 in LLVM2Lean (DIFFERENCES.md)

Program `differences/D-0039.ll` (it already has the target lines `ll_def` requires), and
the two variants `heap_gap.ll` and `heap_low4.ll`.
Form: whole program, as D-0001.

- LLVM2Lean's side is proved: at the entry point `IR.runAt`, at `Orc.zero`, D-0039.ll returns 7
  with no UB (`D0039_llvm2lean`): the second `malloc(16)` block is 16-aligned, so the `align 16`
  store and load pass `Mem.check`. The variants return the 16-byte gap (`D0039_llvm2lean_gap`) and
  low bits 0 (`D0039_llvm2lean_low4`). `malloc` asks `Mem.malloc` for alignment 16
  (LLVM2Lean/IR/Sem/Libc/Stdlib.lean:28) and `place` rounds every candidate up to
  `lcm align maxAlign` (LLVM2Lean/IR/Memory/Mem.lean:547, `maxAlign := 16`, :302). Only `Orc.zero`
  is proved; the recorded runs give the same values in det, seeds 1-8 and every oracle list tried
  on which both `malloc`s succeed. E3 is reached through a failing `malloc` (D-0047), where both
  sides are UB: `D0039E3.E3_D0039`.
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0039`
  (`Equiv/Differences/Vellvm/D0039.lean`).
-/

namespace Equiv.Differences.D0039
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

declare ptr @malloc(i64)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 16)
  store i128 7, ptr %q, align 16
  %v = load i128, ptr %q, align 16
  %r = trunc i128 %v to i32
  ret i32 %r
}
"

ll_def progGap "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

declare ptr @malloc(i64)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  %a = ptrtoint ptr %p to i64
  %b = ptrtoint ptr %q to i64
  %d = sub i64 %b, %a
  %r = trunc i64 %d to i32
  ret i32 %r
}
"

ll_def progLow4 "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

declare ptr @malloc(i64)

define i32 @main() {
  %p = call ptr @malloc(i64 8)
  %q = call ptr @malloc(i64 8)
  %a = ptrtoint ptr %q to i64
  %m = and i64 %a, 15
  %r = trunc i64 %m to i32
  ret i32 %r
}
"

/-- `@main` is function 0 (the declaration of `@malloc` is not a function body). -/
abbrev mainFn : FnId := 0

/-- The returned value of a finished run of the fuelled driver, if it returned. -/
def retOf : Exec.Halt Event MCfg MEnd × Unit → Option Val
  | (.done _ (.ok (.ret v), _), _) => some v
  | _ => none

theorem retOf_some {r : Exec.Halt Event MCfg MEnd × Unit} {v : Val} (h : retOf r = some v) :
    ∃ out s, r = (.done out (.ok (.ret v), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok rr =>
      cases rr with
      | ret w => simp only [retOf, Option.some.injEq] at h; subst h; exact ⟨out, s, rfl⟩
      | _ => simp [retOf] at h
    | error _ => simp [retOf] at h
  | _ => simp [retOf] at h

set_option maxRecDepth 100000

/-- The run of `prog`, evaluated in the kernel. -/
theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel

/-- **LLVM2Lean**: the `align 16` store and load into the second `malloc` block are defined; the
program returns 7 at the entry point (Vellvm: UB). -/
theorem D0039_llvm2lean :
    ∃ evs s, runAt {} prog mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 7))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

theorem progGap_run : retOf (Exec.run {} progGap (Exec.callSetup progGap mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 16)) := by decide +kernel

/-- **LLVM2Lean**, `heap_gap.ll`: two `malloc(8)` blocks are 16 bytes apart (Vellvm: 8). -/
theorem D0039_llvm2lean_gap :
    ∃ evs s, runAt {} progGap mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 16))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progGap_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progGap mainFn [] Orc.zero _ 1000 () () out _ hr⟩

theorem progLow4_run : retOf (Exec.run {} progLow4 (Exec.callSetup progLow4 mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

/-- **LLVM2Lean**, `heap_low4.ll`: the second `malloc(8)` block's address is 0 mod 16 (Vellvm: 8). -/
theorem D0039_llvm2lean_low4 :
    ∃ evs s, runAt {} progLow4 mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 0))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progLow4_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progLow4 mainFn [] Orc.zero _ 1000 () () out _ hr⟩

end Equiv.Differences.D0039
