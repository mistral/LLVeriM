import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit

/-! # D-0007, wild base: `getelementptr inbounds` off an `inttoptr` pointer (DIFFERENCES.md)

Programs `differences/D-0007-wild.ll` (the base's integer from a freed `malloc` block) and
`D-0007-wild-live.ll` (from a live exposed `alloca`), with their controls `D-0007-wild-ctl.ll`
(the same without `inbounds`) and `D-0007-wild-live-inb.ll` (the `inbounds` gep inside the
block), comments removed; the rest is unchanged. Form: whole program
.

- LLVM2Lean's side is proved at the entry point `IR.runAt`, at `Orc.zero`: both programs return
  poison (`wild_llvm2lean`, `wildLive_llvm2lean`), both controls return 2 (`wildCtl_llvm2lean`,
  `wildLiveInb_llvm2lean`), so the pairs differ in the one `inbounds` flag or offset.
- Vellvm's side is proved by symbolic execution in `Equiv/Differences/Vellvm/D0007Wild.lean`
  (`obs_w`, `obs_wl`, `obs_wc`, `obs_wli`: `ret 2` on all four); Vellvm in Lean and vellvm -i 7f0610c
  agree (the records beside the programs).
-/

namespace Equiv.Differences.D0007Wild
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit

-- `D-0007-wild.ll`.
ll_def wild "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
  %a = call ptr @malloc(i64 16)
  %x = ptrtoint ptr %a to i64
  call void @free(ptr %a)
  %y = add i64 %x, 4
  %p = inttoptr i64 %y to ptr
  %q = getelementptr inbounds i8, ptr %p, i64 100
  %c = icmp eq ptr %q, null
  %r = select i1 %c, i32 1, i32 2
  ret i32 %r
}
"

-- `D-0007-wild-ctl.ll`.
ll_def wildCtl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

declare ptr @malloc(i64)
declare void @free(ptr)

define i32 @main() {
  %a = call ptr @malloc(i64 16)
  %x = ptrtoint ptr %a to i64
  call void @free(ptr %a)
  %y = add i64 %x, 4
  %p = inttoptr i64 %y to ptr
  %q = getelementptr i8, ptr %p, i64 100
  %c = icmp eq ptr %q, null
  %r = select i1 %c, i32 1, i32 2
  ret i32 %r
}
"

-- `D-0007-wild-live.ll`.
ll_def wildLive "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @main() {
  %a = alloca [16 x i8], align 16
  %x = ptrtoint ptr %a to i64
  %y = add i64 %x, 4
  %p = inttoptr i64 %y to ptr
  %q = getelementptr inbounds i8, ptr %p, i64 100
  %c = icmp eq ptr %q, null
  %r = select i1 %c, i32 1, i32 2
  ret i32 %r
}
"

-- `D-0007-wild-live-inb.ll`.
ll_def wildLiveInb "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @main() {
  %a = alloca [16 x i8], align 16
  %x = ptrtoint ptr %a to i64
  %y = add i64 %x, 4
  %p = inttoptr i64 %y to ptr
  %q = getelementptr inbounds i8, ptr %p, i64 4
  %c = icmp eq ptr %q, null
  %r = select i1 %c, i32 1, i32 2
  ret i32 %r
}
"

set_option maxRecDepth 100000

theorem wild_run : retOf (Exec.run {} wild (Exec.callSetup wild 0 []) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 .poison) := by decide +kernel

theorem wildCtl_run : retOf (Exec.run {} wildCtl (Exec.callSetup wildCtl 0 []) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 2)) := by decide +kernel

theorem wildLive_run : retOf (Exec.run {} wildLive (Exec.callSetup wildLive 0 []) (Orc.zero)
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 .poison) := by decide +kernel

theorem wildLiveInb_run : retOf (Exec.run {} wildLiveInb (Exec.callSetup wildLiveInb 0 [])
    (Orc.zero) (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 2)) := by decide +kernel

/-- **LLVM2Lean**, `D-0007-wild.ll`: `ret poison` at the entry point. -/
theorem wild_llvm2lean :
    ∃ evs s, runAt {} wild 0 [] (Orc.zero) = .ret evs (.ok (.ret (.int 32 .poison)), s) :=
  runAt_ret wild_run

/-- **LLVM2Lean**, the control `D-0007-wild-ctl.ll`: `ret 2`. -/
theorem wildCtl_llvm2lean :
    ∃ evs s, runAt {} wildCtl 0 [] (Orc.zero) = .ret evs (.ok (.ret (.int 32 (.val 2))), s) :=
  runAt_ret wildCtl_run

/-- **LLVM2Lean**, `D-0007-wild-live.ll`: `ret poison` at the entry point. -/
theorem wildLive_llvm2lean :
    ∃ evs s, runAt {} wildLive 0 [] (Orc.zero) = .ret evs (.ok (.ret (.int 32 .poison)), s) :=
  runAt_ret wildLive_run

/-- **LLVM2Lean**, the control `D-0007-wild-live-inb.ll`: `ret 2`. -/
theorem wildLiveInb_llvm2lean :
    ∃ evs s, runAt {} wildLiveInb 0 [] (Orc.zero) = .ret evs (.ok (.ret (.int 32 (.val 2))), s) :=
  runAt_ret wildLiveInb_run

end Equiv.Differences.D0007Wild
