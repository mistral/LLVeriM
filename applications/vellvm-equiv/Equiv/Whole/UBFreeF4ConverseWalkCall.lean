import Equiv.Whole.UBFreeF4ConverseExactCall

/-!
# `Exact3` along the lock's call push, return pop and resume

The `StepF4`-level call step (`RelF4.call_step4_def`) and return step (`RelF4.atTerm_ret4`) build
the following objects, and `Exact3 = LogExact ∧ ConstExact ∧ HeapAlivePos` moves across each:
* **push** (`call_step4_def`'s callee entry `x1`, LLVM2Lean memory `(enterSt {} g a s).mem`):
  `exact_step_call` (`UBFreeF4ConverseExactCall`).
* **pop at the callee's returning position** (`atTerm_ret4`'s `y = x`, `s.mem.popFrame = .ok
  s'.mem`): `exact_pop` (same position, memory after the pop).
* **resume** (`call_step4_def`'s alternative-4 resume: the caller's `x2` after `VStep.ret` from
  the callee's returning `y`, LLVM2Lean memory `s2.mem` after the callee's pop): `exact_resume`.
  `VStep.ret` keeps the log, and every `VStep4` keeps the globals, while the memory does not
  change between `y` and `x2`.

`StepF4`'s resume receives no `Exact3` of the callee's `s2` (its `logK` is `HeapRetLog4`), so the
lock's composition carries `Exact3` through the callee: `exact_step_call` at the entry, the walk
leaves in the body, `exact_pop` at its `ret`, and `exact_resume` back in the caller.
-/

namespace Equiv.Whole.UBFreeF4Converse4
open Equiv.Bridge (MemMap)
open Equiv.Whole.RunHypF3 (FTab VPos)
open LLVM2Lean.IR (Mem St)

set_option autoImplicit false

/-- **`Exact3` across the callee's `popFrame`, at its returning position.** `atTerm_ret4`'s
alternative 1 keeps the position (`y = x`) and pops LLVM2Lean's frame. -/
theorem exact_pop (q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp)
    {μ μ' : MemMap} {x : VPos} {mem mem' : Mem} (hle : μ.Le μ') (hp : mem.popFrame = .ok mem') :
    Exact3 q μ x mem → Exact3 q μ' x mem' :=
  exact_frame q hle (fixedFwd_popFrame hp) (heapAliveBack_popFrame hp) rfl rfl

/-- **`Exact3` across the resume after a `ret`**: the caller's position `x2` after the run
machine's return step from the callee's returning position `y`, at the same LLVM2Lean memory (the
callee's, after its pop). -/
theorem exact_resume (q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp) {F : FTab}
    {μ μ' : MemMap} {y x2 : VPos} {mem : Mem}
    (hS : Equiv.Whole.GlueF4.VStep4 q F y x2) (hc : x2.callers.length + 1 = y.callers.length)
    (hle : μ.Le μ') :
    Exact3 q μ y mem → Exact3 q μ' x2 mem :=
  exact_frame q hle (fixedFwd_of_meta fun _ _ h => h) (heapAliveBack_of_meta fun _ _ h => h)
    (vstep4_log_ret hS hc) hS.2

end Equiv.Whole.UBFreeF4Converse4
