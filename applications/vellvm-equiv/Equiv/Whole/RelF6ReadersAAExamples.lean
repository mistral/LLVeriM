import Equiv.Whole.RelF6ReadersAA
import Equiv.Whole.RelF6AddrExceptSitesExamples
import Equiv.Whole.RelF6Examples
import Equiv.Whole.RelF6AdCarryExamples

/-!
# Rule 6 for `RelF6ReadersAA`

* **Instance** `memF6_empty_AA`: `RelF6.Examples.memF6_empty` (the program's start) is a `MemF6` at
  the route's `Ad := AdAA R K` (`MemF6.toAA`, with `R := ∅`), so `ptrtoint_step_AA` and
  `addr?_zero_AA`'s `hM` is satisfiable.
* **Instance** `aa_route`: `AdAA R K` on `AddrExceptExamples`' relocated state (allocation `3 ∈ R`,
  Vellvm base `24`, LLVM2Lean address `24 + K`), where F6's current `AddrAgreeNoArgv` fails
  (`AddrExceptExamples.noArgv_fails`).
* **Instance** `aa_route_escape`: `AdCarry.adCarry_AA`'s `of_addr` carries it across `Mem.escape` of the relocated
  block (the `ptrtoint` post-state's memory).
* **Mutation** `aa_unmoved_fails`: the carry's address premise binds: with block `1` back at Vellvm's
  base `24` (an address change), `AdAA R K` fails.
* **Mutation** `ptr_reloc_AA`: `ptrtoint_step_AA`'s `hna` binds: at the relocated operand
  `(24, some [3])`, `AdAA R K` holds and `AddrAgreeAt` (what `ptrtoint_exec` reads) fails
  (`AddrExceptSitesExamples.ptr_reloc`).
* **Instance** `icmp_self_reloc`: `icmp_ptr_self_agree` at the relocated operand `(24, some [3])` on
  the route state (block at `24 + K`), every predicate, with and without `samesign`, where
  `AddrAgreeAt` fails (`ptr_reloc_AA`): `icmp p, p` needs no address premise.
* **Mutation** `icmp_other_reloc`: the same-operand premise binds. The relocated pointer and a
  no-provenance pointer at the same Vellvm address `24` are both related, and Vellvm's `icmp eq`
  compares `24` with `24`, while LLVM2Lean compares `24 + K` with `24`, with a different result.
-/

namespace Equiv.Whole.RelF6.ReadersAAExamples
open Equiv.Bridge Equiv.Ops Equiv.Ops.MemF3Examples
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.RelF6.ReadersAA
open Equiv.Whole.RelF6 (AdAA adCarry_AA)
open Equiv.Whole.RelF6.AddrExceptExamples (K R μR heapAt route_ok reloc_unmoved_fails blockOf_μR)
open Equiv.Ops.PtrIntAgree (AddrAgreeAt)
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open LLVM2Lean.IR (Mem PPtr Ptr ICmpPred Who St Val M NullBlk BlockMeta)
open Vellvm.Semantics.DynamicValues Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Instance**: the program's start is a `MemF6` at `AdAA R K` (nothing relocated). -/
theorem memF6_empty_AA (pad : LLVM2Lean.IR.BlockId → Nat → Bool) (hpad : ∀ b o, pad b o = false) :
    MemF6 (MemMap.empty pad) (initial_state : VState) Mem.empty false (AdAA (fun _ => False) K) :=
  MemF6.toAA (fun _ _ _ h => h) (Equiv.Whole.RelF6.Examples.memF6_empty pad hpad)
    (Equiv.Whole.RelF6.Reloc.RegionsR.of_empty fun _ => rfl)

/-- **Instance**: the route's `Ad` on the relocated state. -/
theorem aa_route : AdAA R K μR.ι (heapAt (24 + K)) := Equiv.Whole.RelF6.AdCarryExamples.aa_ok

/-- **Instance**: `adCarry_AA`'s `of_addr` across `Mem.escape` of the relocated block. -/
theorem aa_route_escape : AdAA R K μR.ι ((heapAt (24 + K)).escape 1) :=
  (adCarry_AA R K).of_addr aa_route fun _ _ hk' =>
    let ⟨k, hk, he⟩ := Equiv.Sim.MemEscapeF6.escape_back hk'
    ⟨k, hk, (he.map (·.addr) fun _ => rfl).symm, (he.map (·.size) fun _ => rfl).symm⟩

/-- **Mutation**: at the unmoved memory (block `1` at `24`, not `24 + K`), `AdAA R K` fails. -/
theorem aa_unmoved_fails : ¬ AdAA R K μR.ι (heapAt 24) := fun h => reloc_unmoved_fails.2 h.2.1

/-- **Mutation**: `hna` dropped. `AdAA R K` holds and `AddrAgreeAt` fails at `(24, some [3])`. -/
theorem ptr_reloc_AA :
    AdAA R K μR.ι (heapAt (24 + K)) ∧
      ¬ AddrAgreeAt μR.ι (heapAt (24 + K)) (Z.ofInt 24, some [N.ofNat 3]) :=
  ⟨aa_route, Equiv.Whole.RelF6.AddrExceptSitesExamples.ptr_reloc.2⟩

/-- The route state's null block. -/
theorem nullBlk_heapAt (a : Int) : NullBlk (heapAt a) := ⟨BlockMeta.null, rfl, rfl, rfl, rfl⟩

theorem mapped_μR (a : Int) : ∀ aid b base, μR.ι.blockOf aid = some (b, base) →
    ∃ k, (heapAt a).meta? b = some k := by
  intro aid b base hb
  obtain ⟨-, rfl, -⟩ := blockOf_μR hb
  exact ⟨_, rfl⟩

theorem nolab_μR (a : Int) : ∀ aid b base, μR.ι.blockOf aid = some (b, base) →
    (heapAt a).labelAt b = false := by
  intro aid b base hb
  obtain ⟨-, rfl, -⟩ := blockOf_μR hb
  rfl

/-- The relocated pointer `(24, some [3])`, LLVM2Lean side. -/
def qR : Ptr := ⟨1, BitVec.ofInt 64 ((Z.ofInt 24).toInt - (Z.ofInt 24).toInt), []⟩

theorem rel_qR : PtrRel μR.ι (Z.ofInt 24, some [N.ofNat 3]) (.val qR) :=
  .alloc _ _ _ _ (by decide +kernel)

theorem valRel_qR :
    ValRel μR.ι (DTYPE_Base DTYPE_Pointer) (DVALUE_Base (DVALUE_Pointer (Z.ofInt 24, some [N.ofNat 3])))
      (.ptr (.val qR)) := .ptr _ _ rel_qR

/-- **Instance**: `icmp p, p` of the relocated operand agrees on the route state. -/
theorem icmp_self_reloc (o : FVM.Orc) (c : Vellvm.Syntax.LLVMAst.icmp) (ss : Bool) :
    letI : Who := Who.main
    ∃ vres, Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer)
        (DVALUE_Base (DVALUE_Pointer (Z.ofInt 24, some [N.ofNat 3])))
        (DVALUE_Base (DVALUE_Pointer (Z.ofInt 24, some [N.ofNat 3]))) = pure vres ∧
      ∃ x, (LLVM2Lean.IR.icmpVal (Equiv.Ops.icmpPred c) ss .ptr (.ptr (.val qR)) (.ptr (.val qR)) : M Val).run o
          ({ mem := heapAt (24 + K) } : St) = .ret [] (x, { mem := heapAt (24 + K) }) ∧
        Equiv.Ops.PtrIntAgree.OkOrNoClaim μR.ι (DTYPE_Base (DTYPE_I 1)) vres x :=
  letI : Who := Who.main
  icmp_ptr_self_agree c ss o _ (nullBlk_heapAt _) (mapped_μR _) (nolab_μR _) valRel_qR

/-- **Mutation: the same operand dropped.** Two different operands at the same Vellvm address `24`
(the relocated pointer and a no-provenance one) are both related, LLVM2Lean reads `24 + K` and `24`, and
its `icmp eq` differs from Vellvm's (`24` against `24`). -/
theorem icmp_other_reloc :
    PtrRel μR.ι (Z.ofInt 24, some []) (.noprov (BitVec.ofInt 64 (Z.ofInt 24).toInt) none false) ∧
    (PPtr.val qR).addr? (heapAt (24 + K)) = some (BitVec.ofInt 64 (24 + K)) ∧
    (PPtr.noprov (BitVec.ofInt 64 (Z.ofInt 24).toInt) none false).addr? (heapAt (24 + K)) =
      some (BitVec.ofInt 64 24) ∧
    ICmpPred.eq.evalBits false (BitVec.ofInt 64 (24 + K)) (BitVec.ofInt 64 24) ≠
      ICmpPred.eq.evalBits false (BitVec.ofInt 64 (Z.ofInt 24).toInt) (BitVec.ofInt 64 (Z.ofInt 24).toInt) :=
  ⟨.noprovNil _ _ _, by decide +kernel, rfl, by decide +kernel⟩
end Equiv.Whole.RelF6.ReadersAAExamples
