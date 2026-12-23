import Equiv.Whole.PutsByteOwnerF6
import Equiv.Whole.PutsStrF6Examples
import Equiv.Whole.FnF4AggI64RunHypMem912

/-!
# Rule 6 for `PutsByteOwnerF6`

States from `PutsStrF6Examples.stWith`: the only stored byte is at address `8`, owned by
allocation `5`; `puts`' pointer is `(8, some [5])`.

* **Instance** `owner_ok`: the byte is an integer byte owned by `5`. Vellvm's `i8` load through
  `(8, some [5])` returns (`load_i8_byte`), so `strByteLoad` at offset `0` runs, and
  `strByteLoad_owner` gives the owner `none ∨ some 5` (it is `some 5`). Not vacuous: the premise
  is a real run.
* **Mutation** `not_runs_foreign`: the same byte owned by allocation `3` instead (an out-of-block
  byte of the scan: the byte past `sp`'s block belongs to another allocation, as in an unterminated
  buffer). The load is UB (`load_i8_notOwned_ub`), so `strByteLoad` at `0` does not run, and the
  lemma's premise fails exactly where its conclusion would (owner `some 3`).
* **Mutation** `not_runs_unmapped`: no byte at the address (the buffer ends at an unmapped address).
  The load is UB again, so the premise fails.

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.PutsByteOwnerF6Examples

open Equiv.Whole.PutsByteOwnerF6 Equiv.Whole.PutsStrF6Examples Equiv.Sim.VInstr Equiv.Bridge
open Vellvm.Syntax.LLVMAst Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory (initial_state)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- An integer byte. -/
def ib : Vellvm.Semantics.MemoryBytes.memory_byte :=
  .BYTE_I (Vellvm.Numeric.Integers.repr 8 (Z.ofInt 65))

/-- `stWith`'s byte, with owner `o`, at address `8`. -/
def stOwn (o : Option N) : FusedS :=
  (Equiv.Ops.VState.setMem initial_state
      (set_byte_raw_mem (Memory_stack_memory (state_memory_stack initial_state)) (Z.ofInt 8)
        (ib, o)), (stWith ib).2)

theorem read8 (o : Option N) :
    read_byte_raw_mem (Equiv.Ops.memV (stOwn o).1) (Z.ofInt ((Z.ofInt 8).toInt + ((0 : Nat) : Int))) =
      some (ib, o) := by
  simp only [stOwn, Equiv.Ops.memV, Equiv.Ops.VState.setMem, read_byte_raw_mem, set_byte_raw_mem,
    Equiv.Bridge.IM_find_add']
  simp [Equiv.Bridge.Num.Z_ofInt_toInt]

/-- The `i8` load at offset `0` of `(8, some [5])` runs when the byte is `5`'s. -/
theorem runs_ok (F : Equiv.Whole.RunHypF3.FTab) : ∃ d,
    Equiv.Whole.RunHypF3.RunsTo F
      (Equiv.Whole.GlueF4.strByteLoad (Z.ofInt 8, some [N.ofNat 5]) (Z.of_nat 0))
      (stOwn (some (N.ofNat 5))) d (stOwn (some (N.ofNat 5))) := by
  obtain ⟨d, hd⟩ := Equiv.Whole.FnF4AggI64RunHypMem912.load_i8_total ib
  refine ⟨d, Equiv.Whole.PutsStrF4.strByteLoad_runsTo F _ _ 0 _ d ?_⟩
  have := Equiv.Whole.PutsF4Examples.load_i8_byte (stOwn (some (N.ofNat 5))).1 (Z.ofInt 8)
    (N.ofNat 5) ib d (read8 _) hd
  have e : Z.ofInt ((Z.ofInt 8).toInt + ((0 : Nat) : Int)) = Z.ofInt 8 := by
    simp [Equiv.Bridge.Num.Z_ofInt_toInt]
  rw [e]; exact this

/-- **Instance**: the scanned byte's load runs, and `strByteLoad_owner` reads its owner. -/
theorem owner_ok (F : Equiv.Whole.RunHypF3.FTab) :
    ∀ mb aid', read_byte_raw_mem (Equiv.Ops.memV (stOwn (some (N.ofNat 5))).1)
        (Z.ofInt ((Z.ofInt 8).toInt + ((0 : Nat) : Int))) = some (mb, aid') →
      aid' = none ∨ aid' = some (N.ofNat 5) := by
  obtain ⟨d, h⟩ := runs_ok F
  exact (strByteLoad_owner h).2

/-- **Mutation**: the scanned byte belongs to another allocation (`3`); the load does not run. -/
theorem not_runs_foreign (F : Equiv.Whole.RunHypF3.FTab) : ¬ ∃ d s',
    Equiv.Whole.RunHypF3.RunsTo F
      (Equiv.Whole.GlueF4.strByteLoad (Z.ofInt 8, some [N.ofNat 5]) (Z.of_nat 0))
      (stOwn (some (N.ofNat 3))) d s' := by
  rintro ⟨d, s', h⟩
  rcases (strByteLoad_owner h).2 ib (some (N.ofNat 3)) (read8 _) with e | e
  · cases e
  · cases e

/-- **Mutation**: no byte at the scanned address; the load does not run. -/
theorem not_runs_unmapped (F : Equiv.Whole.RunHypF3.FTab) : ¬ ∃ d s',
    Equiv.Whole.RunHypF3.RunsTo F
      (Equiv.Whole.GlueF4.strByteLoad (Z.ofInt 9, some [N.ofNat 5]) (Z.of_nat 0))
      (stOwn (some (N.ofNat 5))) d s' := by
  rintro ⟨d, s', h⟩
  obtain ⟨mb, aid', hr⟩ := (strByteLoad_owner h).1
  simp only [stOwn, Equiv.Ops.memV, Equiv.Ops.VState.setMem, read_byte_raw_mem, set_byte_raw_mem,
    Equiv.Bridge.IM_find_add'] at hr
  rw [if_neg (by decide +kernel)] at hr
  have h0 : (Vellvm.Utils.IntMaps.IM.find (Z.ofInt ((Z.ofInt 9).toInt + ((0 : Nat) : Int)))
      (Memory_stack_memory (state_memory_stack initial_state))).isNone = true := by decide +kernel
  rw [hr] at h0; cases h0

end Equiv.Whole.PutsByteOwnerF6Examples
