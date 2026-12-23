import Equiv.Whole.RelF6Examples
import Equiv.Whole.RelF6AdCarryExamples
import Equiv.Sim.MemEscapeF6
import Equiv.Whole.RelF6EntryProof

/-!
# Rule 6 for the `AdCarry`-generic `MemF6` carries

`MemF6.write`/`writeW`/`escape`/`copy`/`fill`, `memF6_free`, `memF6_setUsed(W)` and `MemF6.weaken`
take `{Ad E New} [AdCarry Ad E New]` (or any `Ad`); default callers elaborate
unchanged. Here they are used at the relocation route's `AdAA R K` (`adCarry_AA`, a local instance).

* Instance: F6's empty start state satisfies `MemF6 … (AdAA R K)` (`memF6AA_empty`: `adAA_of_noArgv`,
  nothing mapped), and `MemF6.escape`, `memF6_setUsed` and `MemF6.weaken` keep it at `AdAA R K`
  (`memF6AA_escape_setUsed_weaken`).
* Instance, the carry's address step at a relocated block: at `RelF6AdCarryExamples`' relocated state
  (`heapAt (24 + K)`, allocation `3` at Vellvm base `24`), the escape step's `of_addr` premise holds
  and the carried `AdAA` still reads block `1` at `24 + K` (`aa_escape_reloc`).
* Mutation: at that escaped state the default `Ad` (`AddrAgreeNoArgv`) fails
  (`default_escape_fails`), so a carry fixed at the default could not be used on the AA run.
-/

namespace Equiv.Whole.RelF6.CarryExamples
open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples Equiv.Whole.RelF6.AddrExceptExamples
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open LLVM2Lean.IR (Mem BlockMeta)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory

set_option autoImplicit false

attribute [local instance] adCarry_AA IPZ IPZTheory MemoryModelPrimitivesV

/-- **Instance**: F6's start state at the AA address agreement (nothing is mapped, so nothing is
relocated). -/
theorem memF6AA_empty (pad : LLVM2Lean.IR.BlockId → Nat → Bool) (hpad : ∀ b o, pad b o = false) :
    MemF6 (MemMap.empty pad) initial_state Mem.empty false (AdAA R K) :=
  { Examples.memF6_empty pad hpad with
    addr := adAA_of_noArgv (fun _ _ h => nomatch h) (Examples.memF6_empty pad hpad).addr
      ⟨fun _ _ _ _ _ _ h _ => (nomatch h), fun _ _ _ _ _ h _ => (nomatch h),
        fun _ _ _ _ _ h _ => (nomatch h)⟩ }

/-- **Instance, carries at `AdAA`**: `MemF6.escape` (an `of_addr` carry), then `memF6_setUsed` and
`MemF6.weaken` (identity rows), all at `Ad := AdAA R K`. -/
theorem memF6AA_escape_setUsed_weaken (pad : LLVM2Lean.IR.BlockId → Nat → Bool)
    (hpad : ∀ b o, pad b o = false) (b : LLVM2Lean.IR.BlockId) (u p : Nat) :
    MemF6 (MemMap.empty pad) initial_state
      {(Mem.empty.escape b) with used := u, peak := p} true (AdAA R K) :=
  (RelF6EntryProof.memF6_setUsed u p
    (Equiv.Sim.MemEscapeF6.MemF6.escape (memF6AA_empty pad hpad) b)).weaken

/-- The escape step's address premise (`MemF6.escape`'s `of_addr` argument), at `heapAt (24 + K)`. -/
theorem escape_addr (m : Mem) (b' : LLVM2Lean.IR.BlockId) :
    ∀ b k', (m.escape b').meta? b = some k' → ∃ k, m.meta? b = some k ∧ k.addr = k'.addr ∧
      k.size = k'.size :=
  fun b k' hk' => by
    obtain ⟨k, hk, he⟩ := Equiv.Sim.MemEscapeF6.escape_back hk'
    exact ⟨k, hk, (he.map (·.addr) fun _ => rfl).symm, (he.map (·.size) fun _ => rfl).symm⟩

/-- **Instance, relocated block**: the AA agreement carried through `escape` of the relocated block
still reads it at Vellvm's base plus `K`. -/
theorem aa_escape_reloc {k : BlockMeta} (hk : ((heapAt (24 + K)).escape 1).meta? 1 = some k) :
    k.addr = BitVec.ofInt 64 ((Z.ofInt 24).toInt + K) :=
  (AdCarry.of_addr AdCarryExamples.aa_ok (escape_addr _ 1)).reloc (aid := N.ofNat 3) rfl
    (by decide +kernel) hk

/-- **Mutation**: after the same escape, the default `Ad` fails: block `1` is not at Vellvm's base. -/
theorem default_escape_fails : ¬ AddrAgreeNoArgv μR.ι ((heapAt (24 + K)).escape 1) := fun h => by
  have := h (N.ofNat 3) 1 (Z.ofInt 24)
    { blk (.heap .malloc) with addr := BitVec.ofInt 64 (24 + K), escaped := true }
    not_argv3 (by decide +kernel) (by decide +kernel)
  revert this; decide +kernel

end Equiv.Whole.RelF6.CarryExamples
