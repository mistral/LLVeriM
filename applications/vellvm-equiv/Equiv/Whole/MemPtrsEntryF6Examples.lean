import Equiv.Whole.EntryF6Init
import Equiv.Whole.ExamplesRunF1

/-!
# Rule 6 for `MemPtrsEntryF6.memPtrsLive6_entry_argc` and `MemF6InitF6.memF6_init_argc_str`

* **Instance** `memF6InitArgc_mainargs`: on the corpus program `mainargs.ll`
  (`i32 @main(i32, ptr)`), `EntryF6Init.memF6InitArgc_of_F6` gives `EntryF6.MemF6InitArgc`. Its
  last conjunct is `MemPtrsLive6 μ0 e.2.2.2.2 sL.mem` at the entry's position, proved by
  `memPtrsLive6_entry_argc` with `hA` from `MemF6InitF6.memF6_init_argc_ext`'s `hA` conjunct.
  `memF6_init_argc_str` is the projection of `memF6_init_argc_ext` that keeps that conjunct and
  drops the map's shape, so the same run instantiates it. Both theorems therefore apply,
  unconditionally, at a real argc entry.
* **Mutation** `not_memPtrsLive6_argv_unmapped`: `argv`'s array byte `(16, some [2])` (owner 1,
  as `build_main_args` writes it) with allocation 1 mapped but allocation 2 unmapped. The owner
  is not Vellvm-only, so the byte is checked, and allocation 2 is not `AdmAid6`. That is the case
  `hA` (id 2 mapped to a live, visible, unpadded global block) excludes.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.MemPtrsEntryF6Examples

set_option autoImplicit false

open Equiv.Whole.ExamplesRunF1 (mainargsP mainargsM corrP_mainargs)
open Equiv.Whole.MemPtrsF6Defs (MemPtrsLive6 memB withMem read_memB_self vmem_withMem
  not_admAid6_unmapped memx)
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.MemoryBytes
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Equiv.Bridge (MemMap VPtr)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

theorem inF6_mainargs : Equiv.Fragment.InF6 mainargsP := by decide +kernel

theorem noPtrGlob6_mainargs : EntryF6.NoPtrGlob6 mainargsP = true := by decide +kernel

/-- **Instance**: `MemF6InitArgc` (with its `MemPtrsLive6` conjunct from
`memPtrsLive6_entry_argc` and `memF6_init_argc_ext`'s `hA`) on `mainargs.ll`. -/
theorem memF6InitArgc_mainargs : EntryF6.MemF6InitArgc mainargsP mainargsM :=
  EntryF6Init.memF6InitArgc_of_F6 mainargsP mainargsM inF6_mainargs corrP_mainargs
    noPtrGlob6_mainargs

/-- Allocation 1 (`argv`'s array) at block 1, base 4096; allocation 2 (the string) unmapped. -/
def μ1 : MemMap := Equiv.Bridge.MemMap.ofList [(1, 1, Z.ofInt 4096)] [(1, 8)] []

/-- **Mutation**: `argv`'s array byte, a pointer to allocation 2 owned by allocation 1, fails
`MemPtrsLive6` when allocation 2 is unmapped (no `hA`). -/
theorem not_memPtrsLive6_argv_unmapped (x0 : Equiv.Whole.RunHypF3.VPos) :
    ¬ MemPtrsLive6 μ1
      (withMem x0 (memB (BYTE_Pointer ((Z.ofInt 16, some [2]) : VPtr) 0) (some 1))
        x0.log) (memx .alive) := by
  intro h
  have := ((h (Z.ofInt 4096) _ _ (by rw [vmem_withMem]; exact read_memB_self _ _)
    (fun k hk hv => by
      obtain rfl := Option.some.inj hk.symm
      exact absurd hv.2 (by decide +kernel))).2 2 (List.mem_singleton_self _)).1
  exact not_admAid6_unmapped (by decide +kernel) this

end Equiv.Whole.MemPtrsEntryF6Examples
