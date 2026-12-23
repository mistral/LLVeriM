import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0044: a zero-byte `load`/`store` through a freed, dead, out-of-bounds or null pointer, LLVM2Lean's side (DIFFERENCES.md)

Programs `differences/D-0044.ll` (a), `D-0044-b.ll` (b), `D-0044-c.ll` (c), `D-0044-d.ll` (d)
and the control `D-0044-ctl.ll`, each with the target lines `ll_def` requires added. Form: whole
program, as D-0043.

- LLVM2Lean's side is proved at the entry point `IR.runAt`, at `Orc.zero`, through the fuelled
  driver and `Exec.runAt_of_done`, evaluated in the kernel (`decide +kernel`). At llvm2lean v0.3.1
  `Mem.check` (LLVM2Lean/IR/Memory/Mem.lean:964) gives UB
  through null (:965), and at `n = 0` (:969) `checkZero` (:951) answers `zeroRefusal` (:937), UB
  with a sized access's message where `zeroUB` (:927) holds (Readings.lean:707, "Accesses of no
  byte", llubi's reading). So the four cases are UB with 0.1.0's messages
  (`Mem.check` :769-782), not v0.2.0's `unsupported` `Mem.zeroSizeAccess` on (a)-(c):
  - (a) `load {}` through a freed `malloc` block: UB "use after free" (`D0044_llvm2lean_a`);
  - (b) `store [0 x i32]` 8 bytes into a 4-byte `alloca`: UB "out-of-bounds access"
    (`D0044_llvm2lean_b`);
  - (c) `store {}` through a returned callee `alloca`: UB "store to a stack object outside its
    lifetime" (`D0044_llvm2lean_c`);
  - (d) `load {}` through `null`: UB "null pointer dereference" (`D0044_llvm2lean_d`);
  - the control (zero-byte accesses in and at the end of a live `alloca`) returns 0
    (`D0044_llvm2lean_ctl`), as Vellvm.
  Value mutations: each UB run does not return (`*_not_ret`), and the control is not UB
  (`ctl_not_ub`). `progA_run`..`progC_run` name the UB message, so they also refute v0.2.0's
  `unsupported` answer. Only `Orc.zero` is proved; the recorded runs give the same results in det and
  seeds 1-8.
- Vellvm's side: Equiv/Differences/Vellvm/D0044.lean, `obs_D0044`, `obs_D0044_b`, `obs_D0044_c`,
  `obs_D0044_d` and `obs_D0044_ctl`, each `ret 0`.
-/

namespace Equiv.Differences.D0044
open LLVM2Lean FVM LLVM2Lean.IR

-- D-0044.ll
ll_def progA "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
entry:
  %p = call ptr @malloc(i64 8)
  call void @free(ptr %p)
  %v = load {}, ptr %p
  ret i32 0
}
"

-- D-0044-b.ll
ll_def progB "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %a = alloca i32, align 4
  %q = getelementptr i8, ptr %a, i64 8
  store [0 x i32] zeroinitializer, ptr %q
  ret i32 0
}
"

-- D-0044-c.ll
ll_def progC "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define ptr @f() {
entry:
  %a = alloca i32, align 4
  ret ptr %a
}
define i32 @main() {
entry:
  %p = call ptr @f()
  store {} zeroinitializer, ptr %p
  ret i32 0
}
"

-- D-0044-d.ll
ll_def progD "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %v = load {}, ptr null
  store [0 x i32] zeroinitializer, ptr null
  ret i32 0
}
"

-- D-0044-ctl.ll
ll_def progCtl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  %a = alloca i32, align 4
  store [0 x i32] zeroinitializer, ptr %a
  %v = load {}, ptr %a
  %q = getelementptr i8, ptr %a, i64 4
  store {} zeroinitializer, ptr %q
  %w = load [0 x i32], ptr %q
  ret i32 0
}
"

/-- The UB reason of a finished run of the fuelled driver, if it ended in UB. -/
def whyOf : Exec.Halt Event MCfg MEnd × Unit → Option String
  | (.done _ (.error (.ub why), _), _) => some why
  | _ => none

theorem whyOf_some {r : Exec.Halt Event MCfg MEnd × Unit} {w : String} (h : whyOf r = some w) :
    ∃ out s, r = (.done out (.error (.ub w), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok _ => simp [whyOf] at h
    | error o =>
      cases o with
      | ub why => simp only [whyOf, Option.some.injEq] at h; subst h; exact ⟨out, s, rfl⟩
      | _ => simp [whyOf] at h
  | _ => simp [whyOf] at h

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

theorem progA_run : whyOf (Exec.run {} progA (Exec.callSetup progA 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "use after free" := by
  decide +kernel

/-- **LLVM2Lean**, D-0044.ll (a): the zero-byte access is UB (Vellvm accesses no byte and returns 0). -/
theorem D0044_llvm2lean_a : ∃ evs s, runAt {} progA 0 [] Orc.zero =
    .ret evs (.error (.ub "use after free"), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some progA_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progA 0 [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: D-0044.ll's run does not return (Vellvm's `ret 0`). -/
theorem progA_not_ret : retOf (Exec.run {} progA (Exec.callSetup progA 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = none := by
  decide +kernel

theorem progB_run : whyOf (Exec.run {} progB (Exec.callSetup progB 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "out-of-bounds access" := by
  decide +kernel

/-- **LLVM2Lean**, D-0044-b.ll (b): the zero-byte access is UB (Vellvm accesses no byte and returns 0). -/
theorem D0044_llvm2lean_b : ∃ evs s, runAt {} progB 0 [] Orc.zero =
    .ret evs (.error (.ub "out-of-bounds access"), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some progB_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progB 0 [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: D-0044-b.ll's run does not return (Vellvm's `ret 0`). -/
theorem progB_not_ret : retOf (Exec.run {} progB (Exec.callSetup progB 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = none := by
  decide +kernel

theorem progC_run : whyOf (Exec.run {} progC (Exec.callSetup progC 1 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "store to a stack object outside its lifetime" := by
  decide +kernel

/-- **LLVM2Lean**, D-0044-c.ll (c): the zero-byte access is UB (Vellvm accesses no byte and returns 0). -/
theorem D0044_llvm2lean_c : ∃ evs s, runAt {} progC 1 [] Orc.zero =
    .ret evs (.error (.ub "store to a stack object outside its lifetime"), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some progC_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progC 1 [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: D-0044-c.ll's run does not return (Vellvm's `ret 0`). -/
theorem progC_not_ret : retOf (Exec.run {} progC (Exec.callSetup progC 1 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = none := by
  decide +kernel

theorem progD_run : whyOf (Exec.run {} progD (Exec.callSetup progD 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some "null pointer dereference" := by
  decide +kernel

/-- **LLVM2Lean**, D-0044-d.ll (d): the zero-byte access is UB (Vellvm accesses no byte and returns 0). -/
theorem D0044_llvm2lean_d : ∃ evs s, runAt {} progD 0 [] Orc.zero =
    .ret evs (.error (.ub "null pointer dereference"), s) := by
  obtain ⟨out, s, hr⟩ := whyOf_some progD_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progD 0 [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: D-0044-d.ll's run does not return (Vellvm's `ret 0`). -/
theorem progD_not_ret : retOf (Exec.run {} progD (Exec.callSetup progD 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = none := by
  decide +kernel

theorem progCtl_run : retOf (Exec.run {} progCtl (Exec.callSetup progCtl 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by
  decide +kernel

/-- **LLVM2Lean**, the control D-0044-ctl.ll: zero-byte accesses to a live `alloca` return 0, as Vellvm. -/
theorem D0044_llvm2lean_ctl : ∃ evs s, runAt {} progCtl 0 [] Orc.zero =
    .ret evs (.ok (.ret (.int 32 (.val 0))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progCtl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progCtl 0 [] Orc.zero _ 1000 () () out _ hr⟩

/-- Mutation: the control's run is not UB. -/
theorem ctl_not_ub : whyOf (Exec.run {} progCtl (Exec.callSetup progCtl 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = none := by
  decide +kernel

end Equiv.Differences.D0044
