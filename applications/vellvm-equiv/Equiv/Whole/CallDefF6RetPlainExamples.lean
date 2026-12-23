import Equiv.Whole.CallDefF6RetPlain
import Equiv.Whole.CallDefF6RetExamples

/-!
# Rule 6 for `CallDefF6RetPlain` (`PlainVS s2 w` at the resume)

The state and value are `CallDefF6RetExamples`': `memD` with the dead stack block `1` (the `alloca`
that `dangle_stack.ll`'s `@f` leaves behind), and the returned dangling pointer `pV` on Vellvm's side
and `wD = .ptr (.val ⟨1, 0, []⟩)` on LLVM2Lean's, related at `μAt 4096`.

* **Instance** `plainVS_dangling`: `plainVS_resume6`'s chain (`blocks_of_liveValF6` on
  `liveValF6_dangling`, `leafMapped_of_valRel`, `run_applyPoison_self`, `plainVS_of_applyPoison`)
  at `memD`. Block 0 exists there, and block 1 has a record although it is dead. That is
  `dangle_stack.ll`'s `%p = call ptr @f()`.
* **Mutation** `not_plainVS_empty`: the same pointer at `Mem.empty`, where block 1 has no record.
  `applyLeaf` reads no address and returns a poison pointer, so `PlainVS` fails. So the block facts
  that `RetLive6` supplies (`LeafMapped`) are needed: `PlainVS` does not hold for every pointer.
-/

namespace Equiv.Whole.CallDefF6RetPlainExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues Vellvm.Syntax.CFG
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.CallArgsF6Examples (memD pV blockOf_1)
open Equiv.Ops.MemF3Examples (μAt)
open Equiv.Whole.CallDefF6RetPlain
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

local instance : Who := Who.main

/-- LLVM2Lean's side of the returned dangling pointer: block 1 at offset 0. -/
def wD : Val := .ptr (.val ⟨1, BitVec.ofInt 64 ((Z.ofInt 4096).toInt - (Z.ofInt 4096).toInt), []⟩)

theorem valRel_wD : Equiv.Bridge.ValRel (μAt 4096).ι (.DTYPE_Base .DTYPE_Pointer)
    (DVALUE_Pointer pV) wD :=
  .ptr _ _ (.alloc _ 1 1 _ blockOf_1)

/-- **Instance**: the dangling pointer passes the empty attribute checks at `memD`. -/
theorem plainVS_dangling (o : Orc) (q : mcfg dtyp) (x : VPos) (sz al : N)
    (hx : x.log 1 = some ⟨Z.ofInt 4096, sz, al⟩) :
    Equiv.Sim.CallF3.PlainVS (o := o) ({ mem := memD } : St) wD :=
  plainVS_of_applyPoison (run_applyPoison_self (leafMapped_of_valRel valRel_wD
    (blocks_of_liveValF6 (CallDefF6RetExamples.liveValF6_dangling q x sz al hx))
    (by decide +kernel)))

theorem leaf_none {o : Orc} {s : St} {p : PPtr} (hp : p.addr? s.mem = none) :
    (({} : ValMd).applyLeaf (.ptr p) : M Val).run o s = .ret [] (.ok (.ptr .poison), s) := by
  rw [ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem, T.ret_bind]
  simp only [hp]
  rfl

/-- **Mutation**: at `Mem.empty` block 1 has no record, so the check returns a poison pointer. -/
theorem not_plainVS_empty (o : Orc) :
    ¬ Equiv.Sim.CallF3.PlainVS (o := o) ({ mem := Mem.empty } : St) wD := by
  intro h
  have e := h "" false
  unfold checkAttrsAll at e
  simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl,
    show ({} : ParamAttrs).derefBytes = 0 from rfl] at e
  have h1 : (PPtr.val ⟨1, BitVec.ofInt 64 ((Z.ofInt 4096).toInt - (Z.ofInt 4096).toInt), []⟩).addr?
      ({ mem := Mem.empty } : St).mem = none := by decide +kernel
  have h2 : (PPtr.poison).addr? ({ mem := Mem.empty } : St).mem = none := rfl
  rw [wD] at e
  dsimp only at e
  erw [run_bind_ret (leaf_none h1)] at e
  dsimp only at e
  erw [run_bind_ret (leaf_none h2)] at e
  dsimp only at e
  erw [leaf_none h2] at e
  simp at e

end Equiv.Whole.CallDefF6RetPlainExamples
