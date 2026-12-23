import Equiv.Sim.HeapCallSim4
import Equiv.Sim.HeapCallVRun
import Equiv.Ops.HeapCallCloseExamples

/-!
# `HeapCallSim4` on `heapProg`'s states (rule 6)

* Instance: `malloc(16)`'s pointer `q1` at `s1` (its block is mapped) passes the empty attribute
  checks of the call's argument and result (`plainVAt_ptr`), so `blockStep_declCall`'s `hev`/`hw`
  hold for `free(q1)` and for `malloc`'s result. The size argument `i64 16` is plain everywhere.
* Mutation: the same pointer at `s0`, before `malloc` made block 1, is not `PlainVAt`: the check
  reads no address and returns a poison pointer. So the state-indexed premise is needed, and
  `PlainV` (state-free) is false for pointers.
-/

namespace Equiv.Sim.HeapCallSim4Examples
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.HeapCallSim4
open Equiv.Ops.HeapCallExecExamples (s0 s1 q1)

local instance : Who := Who.main

/-- **Instance**: `q1` is mapped at `s1`, so it is `PlainVAt` there. -/
theorem q1_plain_s1 (o : Orc) : PlainVAt o s1 (.ptr (.val q1)) :=
  plainVAt_ptr (by decide +kernel)

/-- **Instance**: the `i64 16` argument of `malloc(16)`. -/
theorem i16_plain (o : Orc) : PlainVAt o s0 (.int 64 (.val 16#64)) :=
  plainVAt_of (plainV_int _) o s0

theorem leaf_none {o : Orc} {s : St} {p : PPtr} (hp : p.addr? s.mem = none) :
    (({} : ValMd).applyLeaf (.ptr p) : M Val).run o s = .ret [] (.ok (.ptr .poison), s) := by
  rw [ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem, T.ret_bind]
  simp only [hp]
  rfl

/-- **Mutation**: at `s0` (block 1 not yet made) the check of `q1` returns a poison pointer. -/
theorem q1_not_plain_s0 (o : Orc) : ¬ PlainVAt o s0 (.ptr (.val q1)) := by
  intro h
  have e := h "" false
  unfold checkAttrsAll at e
  simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl,
    show ({} : ParamAttrs).derefBytes = 0 from rfl] at e
  have h1 : (PPtr.val q1).addr? s0.mem = none := by decide +kernel
  have h2 : (PPtr.poison).addr? s0.mem = none := rfl
  rw [run_bind_ret (leaf_none h1)] at e
  simp only [] at e
  rw [run_bind_ret (leaf_none h2), leaf_none h2] at e
  simp at e

end Equiv.Sim.HeapCallSim4Examples

/-! ## Vellvm's side: the intrinsic family `VRun_malloc`/`VRun_free` need (`hint`) -/

/-- Instance: `@malloc` and `@free` are Vellvm's `Intr_malloc`/`Intr_free` (`Equiv.Ops.heap_names_intrinsic`),
so `VRun_malloc`/`VRun_free`'s `hint` holds at an F4 call site. -/
example : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "malloc") = some .Intr_malloc ∧
    Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "free") = some .Intr_free :=
  ⟨Equiv.Ops.heap_names_intrinsic.1, Equiv.Ops.heap_names_intrinsic.2.1⟩

/-- Mutation: `@calloc` is no intrinsic of Vellvm, so `VRun_malloc`'s `hint` fails there. -/
example : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string% "calloc") = none := rfl
