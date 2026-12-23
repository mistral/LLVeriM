import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0037, pointer instance: `freeze ptr poison` exposed by `ptrtoint`

Program `differences/D-0037-ptr.ll` (hand-written), comments removed, with the target lines
`ll_def` requires: `%p = freeze ptr poison; %a = ptrtoint ptr %p to i64; %r = trunc %a to
i32; ret i32 %r`. Form: whole program, as D-0001.

- LLVM2Lean's side is proved, at the entry point `IR.runAt`, evaluated in the kernel
  (`decide +kernel`): at `Orc.zero` it returns `i32 0` (`D0037Ptr_llvm2lean`), the frozen pointer
  being `noprov 0`; at the oracle `orc5`, whose internal choices are all 5, it returns `i32 5`
  (`D0037Ptr_llvm2lean_orc5`): the frozen pointer is `noprov 5`, whose address `ptrtoint` exposes.
- Vellvm's side: `freeze ptr poison` is `null` under the draw handler
  (`Equiv.Sim.FreezePtrFr.vfreeze_ptr_poison`, and `vrun_freeze_ptr_good` at every `F1fr.Good`
  runner), so `main` returns `i32 0` for `vellvm -i`
  (`D-0037-ptr.vellvm-i.json`, "Program terminated with: i32 0").
- So the two sides agree at `Orc.zero` (null against `noprov 0`, `PtrRel.noprovNil 0`) and differ at
  `orc5`: D-0037's both-allowed freeze value, pointer instance (`FreezePtrFr.freeze_ptr_poison_gap`).
-/

namespace Equiv.Differences.D0037Ptr
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @main() {
entry:
  %p = freeze ptr poison
  %a = ptrtoint ptr %p to i64
  %r = trunc i64 %a to i32
  ret i32 %r
}
"

/-- `@main` is function 0. -/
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

/-- The oracle whose internal choices are all 5. -/
def orc5 : Orc := ⟨fun _ => 5, fun _ => 0⟩

set_option maxRecDepth 100000

theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 0)) := by decide +kernel

theorem prog_run5 : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) orc5
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 5)) := by decide +kernel

/-- **LLVM2Lean at `Orc.zero`**: `ret i32 0`, as Vellvm's. -/
theorem D0037Ptr_llvm2lean :
    ∃ evs s, runAt {} prog mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 0))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- **LLVM2Lean at `orc5`** (the mutation of the oracle): `ret i32 5`, which Vellvm's `null` never
gives. -/
theorem D0037Ptr_llvm2lean_orc5 :
    ∃ evs s, runAt {} prog mainFn [] orc5 = .ret evs (.ok (.ret (.int 32 (.val 5))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run5
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] orc5 _ 1000 () () out _ hr⟩

end Equiv.Differences.D0037Ptr
