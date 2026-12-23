import Equiv.Ops.MemInvInitF4Call
import Equiv.Ops.MemInvInitF4Examples
import Equiv.Ops.MemInvInitF4LowExamples

/-!
# `memInv_init_F4_call_pad` on a program (rule 6)

On an example (`@g = global i32 7`, `putchar`, the
`memset` intrinsic, `i32 @main()`; `MemInvInitF4Examples`):

1. **Instance.** `vpreC_P`: `interpreter_gen`'s entry state exists (`VPreC qP s0`, from
   `genv_run` at `initial_state`), and `GlobalsLow` holds there (`globalsLow_call`, through
   `globalsSmall_P`). `memInv_init_F4_call_P_o0`: every conclusion of `memInv_init_F4_call_pad`,
   with the pinned padding `μ0.pad = padF4 mP`, at an actual `initModule` run (the zero oracle).
2. **Mutation (the start state matters).** At `@main`'s entry `@g` is at Vellvm address 40
   (`MemInvInitF4Examples.addrG_val`: after argv's two blocks). At the call's entry it is at
   `addrGC = 24` (`addrGC_val`), so `@main`'s pinned address is wrong for the call
   (`call_not_addr40`). An entry lemma stated at `VPre` cannot be reused at `VPreC` as it stands.

`#print axioms memInv_init_F4_call_P_o0`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Ops.MemInvInitF4CallExamples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4Examples Equiv.Ops.MemInvInitF4Examples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `interpreter_gen`'s initial state. -/
abbrev sI : FusedS := (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty))

/-- **The call's entry state exists** on `entry_f4.ll`, with `GlobalsLow`. -/
theorem vpreC_P : ∃ s0, VPreC qP s0 ∧ GlobalsLow qP s0.2.2 := by
  obtain ⟨s3, r3, -⟩ := genv_run sI ainv_initC
  exact ⟨s3, r3, globalsLow_call_of_small modF4_P hba_P r3 MemInvInitF4LowExamples.globalsSmall_P⟩

/-- **The instance**: `memInv_init_F4_call_pad` on `entry_f4.ll` at an actual run (zero oracle). -/
theorem memInv_init_F4_call_P_o0 : ∃ s0 sL μ0, VPreC qP s0 ∧
    (letI : Who := Who.main; (IR.initModule mP : M Unit)).run o0 St.init = .ret [] (.ok (), sL) ∧
    MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 qP s0.2.2 sL ∧ GlobalsBlk μ0 qP mP s0.2.2 sL.mem ∧
      μ0.pad = padF4 mP := by
  obtain ⟨s0, hV, hlow⟩ := vpreC_P
  obtain ⟨sL, hrun⟩ := initModule_P_o0
  obtain ⟨μ0, h⟩ := memInv_init_F4_call_pad modF4_P hba_P hV hlow o0 sL hrun
  exact ⟨s0, sL, μ0, hV, hrun, h⟩

/-! ## Mutation: `@g`'s address at the call's entry is not `@main`'s -/

/-- `@g`'s address from `initial_state`: after `putchar`'s and `main`'s pointer blocks. -/
def addrGC : Z :=
  Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    (allocBind (allocBind sI xPut MemInvInitF4Examples.ptrT) xMain MemInvInitF4Examples.ptrT).1.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gG.g_typ).preferred_alignment

theorem addrGC_val : addrGC.toInt = 24 := by
  unfold addrGC allocBind; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

/-- At every call entry state, `@g` is at `addrGC`. -/
theorem lookup_gC {s0 : FusedS} (hV : VPreC qP s0) :
    ∃ aid, Maps.lookup gG.g_ident s0.2.2 = some (vptr (addrGC, some [aid])) := by
  obtain ⟨s3, r3, e3⟩ := genv_run sI ainv_initC
  obtain ⟨rfl, -⟩ := TopRet_det hV r3
  rw [e3]
  refine ⟨Vellvm.Semantics.Interfaces.Provenance.next_provenance
    (allocBind (allocBind sI xPut MemInvInitF4Examples.ptrT) xMain MemInvInitF4Examples.ptrT).1.state_provenance, ?_⟩
  show Maps.lookup gG.g_ident (Maps.add gG.g_ident (vptr (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    (allocBind (allocBind sI xPut MemInvInitF4Examples.ptrT) xMain MemInvInitF4Examples.ptrT).1.state_memory_stack.Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment gG.g_typ).preferred_alignment, some [_])) _) = _
  rw [lookup_add_self]; rfl

/-- **Mutation**: at the call's entry, `@g` is not at `@main`'s address 40. -/
theorem call_not_addr40 {s0 : FusedS} (hV : VPreC qP s0) (aid : N) (a : Z) (ha : a.toInt = 40) :
    Maps.lookup gG.g_ident s0.2.2 ≠ some (vptr (a, some [aid])) := by
  obtain ⟨aid', hl⟩ := lookup_gC hV
  intro h
  rw [hl] at h
  have hb := congrArg Prod.fst (vptr_inj h.symm)
  simp only at hb
  have := addrGC_val
  rw [← hb, ha] at this
  cases this

end Equiv.Ops.MemInvInitF4CallExamples
