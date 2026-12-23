import LLVM2Lean.Tests.CaseStudies.RedTeam.RestrictAlias

/-!
# Red team, target 2: the rows that remove or removed UB, against the facades

(docs: limits, "Known gaps pinned by tests")

The rows are of two kinds. Three were known gaps that removed UB: `recMod` is settled, its
defined verdict being the exact one, `retMod` is closed and `capMod` closed but for the old value
of `atomicrmw` and `cmpxchg` (`LLVM2Lean/Tests/IR/Sem/Pairs/KnownGaps.lean` pins the open ones). Two are assumptions, not gaps:
`fmtMod` a C-level one (`format-signedness`), `bigMod` the configuration's stack budget. For each
row a module that hits it (from `KnownGaps.lean`'s UB sides, given the target lines `llOptions`
requires, or written here), its verdict under `{}` and under the exact `noalias` check (`#guard`,
compiled evaluation at the zero oracle), and what in the two facades saves it: a decidable conjunct
of `Module.SafeThreads` (`noForeignLimits`, `noProgressDuties`), the configuration
(`noaliasExact`, the stack budget of `SafeCallWithinAt`), or nothing.

`SafeCallAt` (`IR/Progress/Violation.lean:533`) has no conjunct and no hypothesis for any row: every
row applies to it as is, the configuration aside.

* `retMod`, "`noalias` on a return value is dropped" (`LangRef c46feed:1534-1538`): its non-null
  result points into a global, which the caller refuses under both configurations (`unsupported`,
  `CalleeLate.why?`; docs: readings of LangRef, "noalias results into storage the caller knows"),
  and both conjuncts of `SafeThreads` hold (`ret_conjuncts`): the
  threaded facade is LLVM's safety judgement alone (`LlvmSafe`, `ret_safeThreads_iff`), which runs
  the module to a value. Safety under the binding's model alone implies it (`LlvmSafe.of_safe`); the
  converse is not stated: it holds only while LLVM's graph judgements (address reuse, `nofree`)
  accept every run of the guessing heap, whose logged markers, liveness writes and `nofree` fences
  they read.
* `recMod`, "`norecurse` is checked on the current call stack" (`LangRef c46feed:2520-2530`, which
  states no consequence): settled, defined. A cycle that no stack holds is defined, and that is
  exact: no LLVM 23.1.6 pass acts on it and llubi reads no `norecurse` (docs: readings of LangRef,
  "norecurse cycles on the call stack"), so no conjunct needs to rule it out. Both conjuncts of
  `SafeThreads` hold (`rec_conjuncts`, `rec_safeThreads_iff`); and `SafeCallAt` holds at
  the zero oracle under both configurations, as theorems (`rec_safeAt_zero`,
  `rec_safeAt_zero_exact`), since this run places no block.
* `capMod`, "address capture on definitions is not checked": the row's conversions are
  `unsupported` (`StG.addrCaptureBarred`: the `ptrtoaddr` of the `captures(none)` parameter while
  the call runs), under both configurations; no conjunct of `SafeThreads` excludes the module
  (`cap_conjuncts`: it does not spawn), so the threaded facade is LLVM's safety judgement alone
  (`cap_safeThreads_iff`), whose step refuses the conversion too. A comparison that reads the
  address (`icmp`, or a `cmpxchg` on pointers), a `bitextract` of its bits and an integer load of
  the pointer's bytes are refused as well (`StG.cmpCaptureBarred`, `StG.bytesAddrBarred`,
  `Mem.loadUB`; `KnownGaps.intLoadCapture`), and so is a copy's address once the call has ended (`StG.addrEnded`), all
  through one verdict (`capBreach`).
* `fmtMod`, `printf("%u\n", i32 -1)`, not a known gap but a C-level assumption: the IR has no
  signedness and clang emits this call for the defined `printf("%u\n", 4294967295u)`, so the run is
  defined and prints the bits (`Libc.intArg`). C's `printf("%u\n", -1)` is UB (C17 7.21.6.1p9
  [recalled]), and a verdict carries back to C only under `format-signedness`, listed in
  `Safety.lean`'s module doc (`c_assumptions`), not a hypothesis; both conjuncts hold
  (`fmt_conjuncts`).
* `bigMod`, "with no stack budget, an `alloca` never runs out of stack" (`LangRef c46feed:12322-12323`):
  a 1 TiB `alloca` runs to 1 under `{}`; `SafeCallWithinAt` refutes it for a 1 MiB budget
  (`big_not_within`): saved by the budget.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races CaseStudies.Kit.Eval CaseStudies.RedTeam.RestrictAlias

namespace CaseStudies.RedTeam.Rows

ll_def retMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@g = global i32 0
define noalias ptr @f() {
  ret ptr @g
}
define i32 @main() {
  %p = call ptr @f()
  store i32 1, ptr %p
  %v = load i32, ptr @g
  ret i32 %v
}
"

ll_def recMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define internal void @f(i1 %c) norecurse {
entry:
  br i1 %c, label %call, label %done
call:
  call void @g(i1 false)
  br label %done
done:
  ret void
}
define internal void @g(i1 %c) {
entry:
  br i1 %c, label %call, label %done
call:
  call void @f(i1 false)
  br label %done
done:
  ret void
}
define i32 @main() {
  call void @f(i1 true)
  call void @g(i1 true)
  ret i32 0
}
"

ll_def capMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@observed = global i64 0
define void @leak(ptr captures(none) %p) {
  %a = ptrtoaddr ptr %p to i64
  store i64 %a, ptr @observed
  ret void
}
define i32 @main() {
  %p = alloca i32
  call void @leak(ptr %p)
  %a = load i64, ptr @observed
  %nonzero = icmp ne i64 %a, 0
  %r = zext i1 %nonzero to i32
  ret i32 %r
}
"

ll_def fmtMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.fmt = private unnamed_addr constant [4 x i8] c\"%u\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @.fmt, i32 -1)
  ret i32 0
}
"

ll_def bigMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @main() {
  %a = alloca i8, i64 1099511627776, align 16
  store i8 1, ptr %a, align 1
  %v = load i8, ptr %a, align 1
  %r = zext i8 %v to i32
  ret i32 %r
}
"

/-! ## Verdicts at the zero oracle (`#guard`) -/

-- noalias return: a non-null result into a global is `unsupported` in the caller, with or without
-- the exact check: LLVM reads the result as a new object, which LangRef does not state.
#guard endP (fun e => match e with | (.error (.unsupported _), _) => true | _ => false)
  (haveI : Who := Who.main; driveCall {} retMod ⟨.fn 1, [], [], {}⟩ (initState retMod) Orc.zero 1000)
#guard endP (fun e => match e with | (.error (.unsupported _), _) => true | _ => false)
  (haveI : Who := Who.main; driveCall { noaliasExact := true } retMod ⟨.fn 1, [], [], {}⟩
    (initState retMod) Orc.zero 1000)
-- norecurse across stacks: defined, the settled verdict.
#guard endP okEnd (haveI : Who := Who.main; driveCall {} recMod ⟨.fn 2, [], [], {}⟩ (initState recMod) Orc.zero 1000)
-- captures(none) leaked by ptrtoaddr: `unsupported` at the conversion, with or without the exact
-- check.
def unsupEnd : MEnd → Bool
  | (.error (.unsupported _), _) => true
  | _ => false
#guard endP unsupEnd (haveI : Who := Who.main; driveCall {} capMod ⟨.fn 1, [], [], {}⟩ (initState capMod) Orc.zero 1000)
#guard endP unsupEnd (haveI : Who := Who.main; driveCall { noaliasExact := true } capMod ⟨.fn 1, [], [], {}⟩ (initState capMod) Orc.zero 1000)
-- printf("%u\n", -1): defined.
#guard endP okEnd (haveI : Who := Who.main; driveCall {} fmtMod ⟨.fn 0, [], [], {}⟩ (initState fmtMod) Orc.zero 1000)
-- a 1 TiB alloca: defined without a budget.
#guard endP okEnd (haveI : Who := Who.main; driveCall {} bigMod ⟨.fn 0, [], [], {}⟩ (initState bigMod) Orc.zero 1000)

/-! ## The threaded facade's conjuncts -/

theorem ret_conjuncts : retMod.noForeignLimits = true ∧ retMod.noProgressDuties = true := by
  decide +kernel
theorem rec_conjuncts : recMod.noForeignLimits = true ∧ recMod.noProgressDuties = true := by
  decide +kernel
theorem fmt_conjuncts : fmtMod.noForeignLimits = true ∧ fmtMod.noProgressDuties = true := by
  decide +kernel
theorem cap_conjuncts : capMod.noForeignLimits = true ∧ capMod.noProgressDuties = true := by
  decide +kernel

section
variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O) (cfg : SemCfg) (f : FnId) (args : List Val)

/-- **No conjunct saves the `noalias`-return module**: the facade is LLVM's safety judgement
alone (`LlvmSafe`, the model intersected with the graph's judgements), at every redrawable pick
(`Pick.Redraw`, the ones the facade ranges over). -/
theorem ret_safeThreads_iff :
    retMod.SafeThreads retMod.aa sm race obs cfg f args ↔ ∀ pick : Pick, Pick.Redraw pick →
      LlvmSafe sm race obs (tprogG (H := GMem pick) cfg retMod)
        (gThreadsInit pick (entrySetup retMod f args) retMod.spawns) := by
  simp [Module.SafeThreads, show retMod.aa.noTags = true from rfl, ret_conjuncts.1,
    ret_conjuncts.2]

/-- **Nor the `norecurse` module.** -/
theorem rec_safeThreads_iff :
    recMod.SafeThreads recMod.aa sm race obs cfg f args ↔ ∀ pick : Pick, Pick.Redraw pick →
      LlvmSafe sm race obs (tprogG (H := GMem pick) cfg recMod)
        (gThreadsInit pick (entrySetup recMod f args) recMod.spawns) := by
  simp [Module.SafeThreads, show recMod.aa.noTags = true from rfl, rec_conjuncts.1,
    rec_conjuncts.2]

/-- **Nor the capture module**: the facade is LLVM's safety judgement alone, which does not judge
address capture (docs: pointers, "Address capture on definitions"). -/
theorem cap_safeThreads_iff :
    capMod.SafeThreads capMod.aa sm race obs cfg f args ↔ ∀ pick : Pick, Pick.Redraw pick →
      LlvmSafe sm race obs (tprogG (H := GMem pick) cfg capMod)
        (gThreadsInit pick (entrySetup capMod f args) capMod.spawns) := by
  simp [Module.SafeThreads, show capMod.aa.noTags = true from rfl, cap_conjuncts.1,
    cap_conjuncts.2]

end

/-! ## `SafeCallAt` at the zero oracle, as theorems where the kernel evaluates the run -/

theorem rec_safeAt_zero :
    haveI : Who := Who.main; SafeAt {} recMod ⟨.fn 2, [], [], {}⟩ (initState recMod) Orc.zero :=
  safeAt_of_okEnd (fuel := 1000) (by decide +kernel)

theorem rec_safeAt_zero_exact :
    haveI : Who := Who.main;
    SafeAt { noaliasExact := true } recMod ⟨.fn 2, [], [], {}⟩ (initState recMod) Orc.zero :=
  safeAt_of_okEnd (fuel := 1000) (by decide +kernel)

/-! ## The stack row: saved by the budget -/

section
variable {w : Who}

/-- **A 1 TiB `alloca` overflows a 1 MiB budget** (charged before it is placed), from the empty
state (the module has no global). -/
theorem big_not_within {T : AATable} :
    ¬ SafeCallWithin (2 ^ 20) bigMod T ⟨.fn 0, [], [], {}⟩ ({ mem := Mem.empty } : St) := by
  refine SafeCallWithin.not_of_not_strip ?_
  intro h; apply h.2 Orc.zero; apply Exists.intro; apply Exists.intro
  repeat (first | exact .ret _ _ _ rfl | apply TStep.Halts.next _ _ _ _ _ rfl)

end

end CaseStudies.RedTeam.Rows
