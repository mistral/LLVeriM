import Equiv.Whole.RelF6AdCarryExamples
import Equiv.Whole.TermStepF6AdAA
import Equiv.Whole.PutsStrF6Examples

/-!
# Rule 6 for the puts read at `{Ad}`

`callPuts6_scan` at `[AdCarry Ad E New]` reads `puts_byte_case6`'s address premise
`AddrAgreeExcept E μ.ι m` off `AdCarry.read hMF.addr`. Its exemption is split in two:
`PutsExcept6 E₀` (no global's byte points into `E₀`) and the site form `PutsScanOk E₁` (the pointer
byte `puts`' scan reads carries no id in `E₁`). `callStep6W_AdAA` takes `E₀ := ArgvAid`
(`PutsArgv6`) and `E₁ := R`. At the relocated state of `RelF6AdCarryExamples` (allocation `3` at
Vellvm base `24`, LLVM2Lean `24 + K`, `R := (· = 3)`):

* Instance: at `AdAA R K` the read gives `puts_byte_case6`'s `hA` at `E := ArgvAid ∨ R`
  (`puts_hA_AA`), which is the premise `callStep6W_AdAA` passes down.
* Instance (scan side): a scan whose pointer byte names allocation `5`, not relocated, satisfies
  `PutsScanByte R` (`scan_ok_unreloc`).
* Mutations: the default `Ad` gives no such premise there (`puts_hA_default_fails`: the default
  `AddrAgreeNoArgv` is false at that state, `default_ad_fails`). On the scan side, a byte naming
  allocation `3` passes `PutsArgv6`'s per-id test (`¬ ArgvAid 3`, `exempt_byte_reloc`; the global's
  bytes satisfy `GlobBytesNoArgv6`, `PutsStrF6Examples.globBytes_ok`) but fails `PutsScanByte R`
  at the byte the scan reads (`scan_reloc_fails`). So `PutsScanOk R` is the premise that excludes
  the relocated read, and `PutsArgv6` alone does not.
-/

namespace Equiv.Whole.CallStepF6AdAAExamples
open Equiv.Bridge Equiv.Whole.RelF6 Equiv.Whole.RelF6.AddrExceptExamples
  Equiv.Whole.RelF6.AdCarryExamples

set_option autoImplicit false

attribute [local instance] adCarry_AA

/-- **Instance**: at `AdAA R K`, `AdCarry.read` (the read `callPuts6_rq` makes) gives
`puts_byte_case6`'s `hA` at the exemption `ArgvAid ∨ R`, at the relocated state. -/
theorem puts_hA_AA :
    AddrAgreeExcept (fun a => ArgvAid a ∨ R a) μR.ι (heapAt (24 + K)) :=
  AdCarry.read aa_ok

/-- **Mutation**: at the default `Ad` (`AddrAgreeNoArgv`, `E := ArgvAid`) the read has no source
at the relocated state: its `Ad` is false there. -/
theorem puts_hA_default_fails : ¬ AddrAgreeNoArgv μR.ι (heapAt (24 + K)) := default_ad_fails

/-- **Mutation** (byte side): a byte naming the relocated allocation `3` passes the default
`PutsArgv6` per-id test, but is exempt at `ArgvAid ∨ R`. -/
theorem exempt_byte_reloc : ¬ ArgvAid (N.ofNat 3) ∧ ¬ ¬ (ArgvAid (N.ofNat 3) ∨ R (N.ofNat 3)) :=
  ⟨not_argv3, fun h => h (.inr rfl)⟩

section Scan
open Equiv.Whole.PutsStrF6Examples Equiv.Whole.PutsStrF6
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The byte `puts`' scan reads first at `@g`'s address `8` (`k = 0`) is `mb`. -/
theorem read_stWith (mb : Vellvm.Semantics.MemoryBytes.memory_byte) :
    read_byte_raw_mem (Equiv.Whole.F6.vmem (stWith mb).1)
      (Z.ofInt ((Z.ofInt 8 : Z).toInt + (0 : Nat))) = some (mb, some (N.ofNat 5)) := by
  simp only [stWith, Equiv.Whole.F6.vmem, Equiv.Ops.VState.setMem, read_byte_raw_mem,
    set_byte_raw_mem, Equiv.Bridge.IM_find_add']
  rfl

/-- **Instance** (scan side): the scan's byte at `@g`'s address `8` is a pointer byte into
allocation `5`, which is not relocated, so `PutsScanByte R` holds there. -/
theorem scan_ok_unreloc :
    PutsScanByte R (stWith (frag 5)) (Z.ofInt 8, some [N.ofNat 5]) 0 := by
  intro pp idx aid' h a ha
  rw [read_stWith] at h
  cases h
  simp only [Equiv.Whole.GlueF4.mbAids, VPtr.aid?, Option.toList, List.mem_singleton] at ha
  subst ha
  decide +kernel

/-- **Mutation** (scan side): the same byte pointing into the relocated allocation `3` fails
`PutsScanByte R` at the byte the scan reads, although `@g`'s bytes pass the default
`GlobBytesNoArgv6` (`PutsStrF6Examples.globBytes_ok`). -/
theorem scan_reloc_fails :
    ¬ PutsScanByte R (stWith (frag 3)) (Z.ofInt 8, some [N.ofNat 5]) 0 := fun h =>
  h _ _ _ (read_stWith (frag 3)) (N.ofNat 3) (by simp [Equiv.Whole.GlueF4.mbAids, VPtr.aid?]) rfl

/-- The default exemption holds at the mutation's state: `PutsArgv6`'s per-state form does not
exclude the relocated byte. -/
theorem scan_reloc_globBytes : GlobBytesNoArgv6 (stWith (frag 3)) ∧
    ¬ PutsScanByte R (stWith (frag 3)) (Z.ofInt 8, some [N.ofNat 5]) 0 :=
  ⟨globBytes_ok, scan_reloc_fails⟩

end Scan

end Equiv.Whole.CallStepF6AdAAExamples
