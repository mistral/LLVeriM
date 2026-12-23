import Equiv.Whole.GlueF4
import Equiv.Whole.RelF6EntryArgvExamples
import Equiv.Ops.PtrFragCanonRangeExamples
import Equiv.Whole.MemPtrsEntryCleanF6

/-!
# `PtrBytesFrag` at `@main`'s entry

The entry case of `PtrBytesFrag` (`Ops/PtrFragCanonRange.lean`), which is `LockF6`'s
third conjunct. It is also the non-vacuity evidence for that conjunct.

* `ptrBytesFrag_entry0_stmt`: the statement at the entry of `i32 @main()`, with
  `MemPtrsF6Defs.memPtrsLive6_entry0_stmt`'s premises. `ptrBytesFrag_entry0` proves it from
  `MemPtrsEntryF6.entry0_clean` (`MemInvEntryCleanF6`). At that
  entry every Vellvm `BYTE_Pointer` is `argv`'s: `(8, some [1])` in `@main`'s varargs block, or
  `(16, some [2])` in `argv`'s array. Their owners (the varargs block and allocation 1) are
  Vellvm-only, so they are unmapped and the invariant's `blockOf` premise fails. This instance is
  therefore weak evidence on its own. The concrete instance below carries the
  non-vacuity.
* **Pointer-valued global initialisers.** `ModF4` excludes them. `ModF4.ok` puts every global at a
  byte-sized type (`byteTy`) or an F5 memory type (`memTyD5`), both pointer-free, so every
  initialiser serialises to bytes with no pointer and no allocation id
  (`F6MemTypingEntry.clean_iniOf` and `MemPtrsEntryF6.iniClean8_of_modF4`). `entry_f4_ptrinit.ll`
  (`@p = global ptr @g`) is not `ModF4` (`MemInvInitF4ModExamples.not_modF4_PB`). So
  `entry_ptrBytes_argv` is enough under these premises. An F6 entry that admits pointer globals
  (`EntryF6.modF4_of_F6` assumes `NoPtrGlob6`) would need an initialiser case: LLVM2Lean writes a
  `.val` pointer initialiser as `.frag` cells (`Mem.store`'s `encode`), so the statement would stay
  the same, but its proof would need that case. The `global_ptr_init` probe is outside these premises.
* `ptrBytesFrag_argc`: the **concrete instance** at the real `argc` entry of the corpus program
  `mainargs.ll`. LLVM2Lean's memory is `mainSetupL mainargsM` under the oracle `oArgv`
  (`RelF6EntryArgvExamples`). Its blocks are null, `@main` and `@puts`' code, `argv`'s string (block 3)
  and `argv`'s array (block 4), all alive. Vellvm's is `build_main_args`' memory `a4`
  (`MemInvVOnlyExamples`; `mainargs.ll` has no globals). The map `μArgv` maps `argv` (allocation 1)
  to block 4 and its string (allocation 2) to block 3, so `argv` is mapped here. Its 8 pointer bytes
  face the `.frag` cells that `argvSetupL` writes (`ptrBytesFrag_argc_count`).
* `not_ptrBytesFrag_argc_bits`: the **mutation**. Overwriting the first cell of `argv`'s array with
  `.bits` breaks the invariant, by the complete checker `ptrBytesFrag?`.
-/

namespace Equiv.Whole.PtrBytesFragEntry

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Bridge (MemMap VOnly)
open Equiv.Ops (PtrBytesFrag memV)
open Equiv.Ops.PtrFragCanonRangeExamples (ptrBytesFrag? ptrBytesFrag?_sound ptrBytesFrag?_complete)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.InterpretationStack (FusedS)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **`PtrBytesFrag` holds at the entry of `i32 @main()`** (statement). The premises are
`MemPtrsF6Defs.memPtrsLive6_entry0_stmt`'s: the module facts and pin (`ModF4`, no block addresses,
`VMainEntry`, `PinF4`), `@main` without parameters, and the entry map `μ0` with `argv`'s
allocations 1 and 2 and `@main`'s varargs block Vellvm-only. LLVM2Lean's memory `mem` is arbitrary:
under these premises no Vellvm pointer byte has a mapped owner. -/
def ptrBytesFrag_entry0_stmt : Prop :=
  ∀ (q : mcfg dtyp) (m : LLVM2Lean.IR.Module) (F : Equiv.Whole.RunHypF3.FTab) (fv : dvalue)
    (a : List (dtyp × dvalue)) (s0 : FusedS) (x0 : Equiv.Whole.RunHypF3.VPos) (μ0 : MemMap) (mem : Mem),
    Equiv.Ops.MemInvInitF4.ModF4 q m → mcfg_block_addresses q = [] →
    Equiv.Whole.RunHypF3.VMainEntry q F fv a s0 x0 → Equiv.Whole.GlueF4.PinF4 q F s0 a →
    (∀ df ∈ q.m_definitions, dc_name (df_prototype df) = Name (string.ofString "main") →
      df_args df = []) →
    VOnly μ0.ι μ0.vo 1 → VOnly μ0.ι μ0.vo 2 →
    (∀ va aid, x0.top.va = some va → Equiv.Bridge.VPtr.aid? va = some aid → VOnly μ0.ι μ0.vo aid) →
    PtrBytesFrag μ0 x0.st.1 mem

/-- **`PtrBytesFrag` at `@main`'s entry**, for every program: at the entry state the only Vellvm
pointer bytes belong to `VOnly` allocations (`MemPtrsEntryF6.entry0_clean`), which have no
LLVM2Lean block, so the premise `blockOf aid = some _` never holds and the fact is vacuous. -/
theorem ptrBytesFrag_entry0 : ptrBytesFrag_entry0_stmt := by
  intro q m F fv a s0 x0 μ0 mem hM hba he h4 _ hv1 hv2 hva
  intro x p i aid b base k hr hb _ _
  exact absurd (Equiv.Whole.MemPtrsEntryF6.entry0_clean hM hba he h4 hv1 hv2 hva x _ _ hr
    (fun k' hk' => by cases hk'; exact Equiv.Bridge.VOnly.not_mapped hb)).1
    (by simp [Equiv.Whole.MemPtrsF6Defs.mbPtrs])

/-! ## The concrete instance at `mainargs.ll`'s `argc` entry -/

/-- LLVM2Lean's memory after `mainSetupL mainargsM` under `oArgv`: `argv`'s string in block 3, and
its array (one `.val` pointer to the string, written as 8 `.frag` cells) in block 4. -/
def mArgc : Mem :=
  letI : Who := Who.main
  match ((Equiv.Sim.L.mainSetupL Equiv.Whole.ExamplesRunF1.mainargsM 0 "todo" : M CallTarget).run
      Equiv.Whole.RelF6EntryArgvExamples.oArgv St.init) with
  | .ret _ (.ok _, s) => s.mem
  | _ => Mem.empty

/-- `argv`'s array (allocation 1, Vellvm address `8`, 8 bytes) at block 4, and its string
(allocation 2, Vellvm address `16`, 5 bytes) at block 3. -/
def μArgv : MemMap :=
  MemMap.ofList [(N.ofNat 1, 4, Z.ofInt 8), (N.ofNat 2, 3, Z.ofInt 16)] [(N.ofNat 1, 8), (N.ofNat 2, 5)] []

/-- **The instance**: at the `argc` entry, every Vellvm pointer byte with a mapped, alive owner faces a
fragment. -/
theorem ptrBytesFrag_argc : PtrBytesFrag μArgv Equiv.Ops.MemInvVOnlyExamples.a4 mArgc :=
  ptrBytesFrag?_sound (by decide +kernel)

/-- Not vacuous: `argv`'s 8 pointer bytes have a mapped owner whose block is alive. -/
theorem ptrBytesFrag_argc_count :
    ((Vellvm.Utils.IntMaps.IM.elements (memV Equiv.Ops.MemInvVOnlyExamples.a4)).filter fun e =>
      match e.2.1, e.2.2 with
      | .BYTE_Pointer _ _, some aid => match μArgv.ι.blockOf aid with
        | some (b, _) => match mArgc.meta? b with
          | some k => decide (k.live = .alive)
          | none => false
        | none => false
      | _, _ => false).length = 8 := by decide +kernel

/-- **The mutation**: with `argv`'s first array cell overwritten by `.bits`, Vellvm's pointer byte
there faces no fragment. -/
theorem not_ptrBytesFrag_argc_bits :
    ¬ PtrBytesFrag μArgv Equiv.Ops.MemInvVOnlyExamples.a4 (mArgc.writeBytes 4 0 [Byte.bits 0 0]) :=
  fun h => absurd (ptrBytesFrag?_complete h) (by decide +kernel)

end Equiv.Whole.PtrBytesFragEntry
