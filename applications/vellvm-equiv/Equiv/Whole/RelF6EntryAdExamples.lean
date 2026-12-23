import Equiv.Whole.RelF6CarryExamples
import Equiv.Whole.TermStepF6
import Equiv.Whole.CalleeEntryF6
import Equiv.Whole.CallDefWildF6

/-!
# Rule 6 for the `Ad`-generic entry producers

`MemF6.of_memF3` takes its address agreement at any `Ad` (`ha : Ad μ.ι m`); `MemF6.pop`
(`TermStepF6`) and the callee entries `R_F6_callee_entry` / `_entry6` / `_entry_of6` / `_entry6W`
take `{Ad E New} [AdCarry Ad E New]`. Default callers elaborate unchanged (the examples below with
no `Ad` argument). Here they are used at the relocation route's `AdAA R K` (`adCarry_AA`, local).

* Instance, entry: F6's start state built by `MemF6.of_memF3` directly at `AdAA R K`
  (`memF6AA_of_memF3`, `ha := adAA_of_noArgv`, nothing mapped).
* Instance, the call/return frame at a relocated block: at `RelF6AddrExceptExamples`' relocated state
  (`heapAt (24 + K)`, allocation `3` at Vellvm base `24`), `AdAA` is carried through `pushFrame`
  (the callee entries' `addr` field) and `popFrame` (`MemF6.pop`'s `addr` field), and block `1` is
  still read at `24 + K` (`aa_push_pop_reloc`).
* Mutation: at the popped state the default `Ad` (`AddrAgreeNoArgv`) fails (`default_pop_fails`),
  so a `MemF6.pop` fixed at the default could not be used on the AA run. The entry map's premise is
  load-bearing (`AdCarryExamples.entry_needs_unmapped_R`).
-/

namespace Equiv.Whole.RelF6.EntryAdExamples
open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples Equiv.Whole.RelF6.AddrExceptExamples
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open LLVM2Lean.IR (Mem BlockMeta)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- The default forms elaborate with no `Ad` argument: `MemF6.pop` at `AddrAgreeNoArgv`. -/
example {μ : MemMap} {σ σ' : VState} {m m' : Mem} {wild : Bool} (h : MemF6 μ σ m wild)
    (hL : m.popFrame = .ok m') (hV : VState.pop σ = some σ') (hI : MemInv μ σ' m') :
    MemF6 μ σ' m' wild :=
  Equiv.Whole.TermStepF6.MemF6.pop h hL hV hI

/-- The default form of `MemF6.of_memF3`: `Ad` is inferred from `ha`. -/
example (pad : LLVM2Lean.IR.BlockId → Nat → Bool) (hpad : ∀ b o, pad b o = false) :
    MemF6 (MemMap.empty pad) initial_state Mem.empty :=
  Examples.memF6_empty pad hpad

attribute [local instance] adCarry_AA

/-- **Instance, entry**: `MemF6.of_memF3` at `AdAA R K`, the address field by `adAA_of_noArgv`. -/
theorem memF6AA_of_memF3 (pad : LLVM2Lean.IR.BlockId → Nat → Bool) (hpad : ∀ b o, pad b o = false) :
    MemF6 (MemMap.empty pad) initial_state Mem.empty false (AdAA R K) :=
  let h := Examples.memF6_empty pad hpad
  MemF6.of_memF3 (Ad := AdAA R K) (memF3_empty pad hpad) h.lock
    (adAA_of_noArgv (fun _ _ hb => nomatch hb) h.addr
      ⟨fun _ _ _ _ _ _ h _ => (nomatch h), fun _ _ _ _ _ h _ => (nomatch h),
        fun _ _ _ _ _ h _ => (nomatch h)⟩) h.live h.owned h.vcover h.place h.glue
    h.heap h.stackSz

/-- The callee entries' frame push then `MemF6.pop`'s frame pop at the relocated state, through the
`AdCarry` interface at `AdAA R K`. -/
theorem aa_push_pop {m' : Mem} (hL : (heapAt (24 + K)).pushFrame.popFrame = .ok m') :
    AdAA R K μR.ι m' :=
  AdCarry.popFrame (AdCarry.pushFrame AdCarryExamples.aa_ok) hL

/-- The popped state of `heapAt (24 + K)`'s pushed frame. -/
theorem push_pop :
    (heapAt (24 + K)).pushFrame.popFrame = .ok { heapAt (24 + K) with used := 0 } := by
  decide +kernel

/-- **Instance, relocated block**: after the push and the pop, block `1` is still read at Vellvm's
base plus `K`. -/
theorem aa_push_pop_reloc {k : BlockMeta}
    (hk : ({ heapAt (24 + K) with used := 0 } : Mem).meta? 1 = some k) :
    k.addr = BitVec.ofInt 64 ((Z.ofInt 24).toInt + K) :=
  (aa_push_pop push_pop).reloc (aid := N.ofNat 3) rfl (by decide +kernel) hk

/-- **Mutation**: at the popped state the default `Ad` fails: block `1` is not at Vellvm's base. -/
theorem default_pop_fails : ¬ AddrAgreeNoArgv μR.ι { heapAt (24 + K) with used := 0 } := fun h =>
  AdCarryExamples.default_ad_fails (AdCarry.of_addr' h fun _ k' hk' => ⟨k', hk', rfl, rfl⟩)

end Equiv.Whole.RelF6.EntryAdExamples
