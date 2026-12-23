import Equiv.Ops.MemAggLoad
import Equiv.Ops.MemLoadExamples
import Equiv.Ops.MemAgg

/-!
# Examples for `MemAggLoad`

A concrete aggregate load, decided by the kernel: the hypotheses of `load_agree_leaves` hold on a
real memory, so the statement is not vacuous, and a mutation is rejected.

* `store {i8, i32} {1, 2}, p; load {i8, i32} p`: the struct has 3 padding bytes (offsets 1-3), poison
  on both sides. `MemRel` holds, `load_agree_leaves` applies, LLVM2Lean reads `{1, 2}`, and Vellvm
  therefore reads a related value. Mutation: LLVM2Lean storing `{1, 3}` breaks `MemRel`.
* The store itself (`store_agree`, `MemAgg.lean`): from the
  states after `alloca {i8, i32}` (`allocS_rel`), every hypothesis of `store_agree` holds by the
  kernel (`stS`), LLVM2Lean's store gives `stL 2` (`stSL`), so Vellvm's store succeeds with a state
  related to `stL 2`, interior padding included. Mutation: the LLVM2Lean value `{1, 3}` is not
  `ValRel` to Vellvm's `{1, 2}` (`valRel?` false), so `store_agree` does not apply to it.
-/

namespace Equiv.Ops.AggLoadExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples Equiv.Ops.LoadExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store Load)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open LLVM2Lean.IR (Mem Ty Val)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

private def i8 : dtyp := .DTYPE_Base (.DTYPE_I 8)
private def i32 : dtyp := .DTYPE_Base (.DTYPE_I 32)
private def sT : dtyp := .DTYPE_Struct false [i8, i32]
private def sL : Ty := .struct false [.int 8, .int 32]
private def iv (w : positive) (n : Int) : dvalue :=
  .DVALUE_Base (.DVALUE_I w (Vellvm.Numeric.Integers.repr w (Z.ofInt n)))

def stV : memM dvalue := do
  handle_memoryM MemPush
  let p ← handle_memoryM (Alloca sT (N.ofNat 1) none)
  handle_memoryM (Store sT p (.DVALUE_Struct false [iv 8 1, iv 32 2]))
  pure p

/-- LLVM2Lean's memory after `store {i8, i32} {1, v}, p`. -/
def stL (v : Nat) : Mem := ok do
  let (p, m) ← Mem.empty.pushFrame.alloca 8 4 false 0
  m.store sL (.val p) (.agg [.int 8 (.val 1), .int 32 (.val (BitVec.ofNat 32 v))]) 4

def tabS : List (N × Nat × Z) := [(N.ofNat 1, 1, Z.ofInt 4)]
def sizeS : List (N × Nat) := [(N.ofNat 1, 8)]
abbrev μS : MemMap := MemMap.ofList tabS sizeS []

/-- The pointer: allocation 1 at address 4. -/
example : (runMem stV initial_state).map (fun r => match r.2 with
    | .DVALUE_Base (.DVALUE_Pointer p) => some (p.1.toInt, (p.2 : Option (List N)).map (List.map N.toNat))
    | _ => none) = some (some (4, some [1])) := by
  decide +kernel

/-- The padding bytes 1-3 are poison on LLVM2Lean's side. -/
example : ((stL 2).readBytes 1 1 3).all (· == LLVM2Lean.IR.Byte.poison) = true := by decide +kernel

theorem stS_rel : MemRel μS (final stV) (stL 2) := (memRel?_sound (gs := []) (by decide +kernel)).1

/-- Mutation: LLVM2Lean stored `{1, 3}`. -/
example : memRel? tabS sizeS [] [] (final stV) (stL 3) = false := by decide +kernel

/-- **`load_agree_leaves` applies** to `load {i8, i32} p`: every hypothesis holds, by the kernel. -/
theorem ldS : MemResultRel.Strict (fun (s', v) (w, m') => s' = final stV ∧ m' = stL 2 ∧ ValRel μS.ι sT v w)
    (runMemE (handle_memoryM (Load sT (vptr (Z.ofInt 4, some [N.ofNat 1])))) (final stV))
    ((Mem.loadU (stL 2) sL (.val (blockPtr 1 (Z.ofInt 4) (Z.ofInt 4))) 4).map (·, stL 2)) :=
  load_agree_leaves μS (final stV) (stL 2) stS_rel sT sL ⟨by decide +kernel, by decide +kernel⟩
    (by simp [sT, i8, i32, LoadLeaves, LoadLeavesList])
    (by simp [sL, PsnTy, PsnTyList]) (by decide +kernel) (by decide +kernel)
    (Z.ofInt 4) (N.ofNat 1) 1 (Z.ofInt 4) (by decide +kernel) (by decide +kernel) 4
    (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel)) (fun _ _ => rfl)
    (noFrag_of _ (by decide +kernel))

/-- LLVM2Lean reads `{1, 2}`. -/
theorem ldSL : Mem.loadU (stL 2) sL (.val (blockPtr 1 (Z.ofInt 4) (Z.ofInt 4))) 4
    = .ok (.agg [.int 8 (.val 1), .int 32 (.val 2)]) := by decide +kernel

/-- Vellvm therefore reads a value related to `{1, 2}`. -/
example : ∃ s' v, runMemE (handle_memoryM (Load sT (vptr (Z.ofInt 4, some [N.ofNat 1])))) (final stV)
      = .raise_ret (s', v) ∧ ValRel μS.ι sT v (.agg [.int 8 (.val 1), .int 32 (.val 2)]) := by
  have h := ldS; rw [ldSL] at h
  obtain ⟨⟨s', v⟩, hr, -, -, hv⟩ := strict_val h
  exact ⟨s', v, hr, hv⟩

/-! ## The store `store {i8, i32} {1, 2}, p` (`store_agree`) -/

def allocV : memM dvalue := do
  handle_memoryM MemPush
  handle_memoryM (Alloca sT (N.ofNat 1) none)

/-- LLVM2Lean's memory after `alloca {i8, i32}`. -/
def allocL : Mem := ok do
  let (_, m) ← Mem.empty.pushFrame.alloca 8 4 false 0
  pure m

theorem allocS_rel : MemRel μS (final allocV) allocL := (memRel?_sound (gs := []) (by decide +kernel)).1

/-- The stored value, on both sides. -/
def vS : dvalue := .DVALUE_Struct false [iv 8 1, iv 32 2]
def wS (v : Nat) : Val := .agg [.int 8 (.val 1), .int 32 (.val (BitVec.ofNat 32 v))]

/-- **`store_agree` applies** to `store {i8, i32} {1, 2}, p`: every hypothesis holds, by the
kernel. -/
theorem stS : MemResultRel.Strict (fun (s', _) (_, m') => MemRel μS s' m')
    (runMemE (handle_memoryM (Store sT (vptr (Z.ofInt 4, some [N.ofNat 1])) vS)) (final allocV))
    ((Mem.store allocL sL (.val (blockPtr 1 (Z.ofInt 4) (Z.ofInt 4))) (wS 2) 4).map ((), ·)) :=
  store_agree μS (final allocV) allocL allocS_rel sT sL ⟨by decide +kernel, by decide +kernel⟩
    (by simp [sL, ByteVecs, ByteVecsList]) (by decide +kernel) (by decide +kernel)
    vS (wS 2) (valRel?_sound (by decide +kernel)) (by decide +kernel)
    (Z.ofInt 4) (N.ofNat 1) 1 (Z.ofInt 4) (by decide +kernel) (by decide +kernel) 4
    (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel))

/-- LLVM2Lean's store gives `stL 2`, whose padding bytes 1-3 are poison (above). -/
theorem stSL : Mem.store allocL sL (.val (blockPtr 1 (Z.ofInt 4) (Z.ofInt 4))) (wS 2) 4
    = .ok (stL 2) := by decide +kernel

/-- Vellvm's store therefore succeeds, in a state related to `stL 2`. -/
example : ∃ s', runMemE (handle_memoryM (Store sT (vptr (Z.ofInt 4, some [N.ofNat 1])) vS))
      (final allocV) = .raise_ret (s', ()) ∧ MemRel μS s' (stL 2) := by
  have h := stS; rw [stSL] at h
  obtain ⟨⟨s', u⟩, hr, hm⟩ := strict_val h
  exact ⟨s', by cases u; exact hr, hm⟩

/-- Mutation: LLVM2Lean's `{1, 3}` is not related to Vellvm's `{1, 2}`, so `store_agree`'s
`ValRel` hypothesis fails. -/
example : valRel? μS.ι sT vS (wS 3) = false := by decide +kernel

/-! `LayoutAgree` holds by `decide` at scalars and at an aggregate whose layouts agree (`hlay` for
load/store): `i32`, `i64`, `ptr`, `{i32, i32}`, and the example's `{i8, i32}`; `<4 x i1>` is
outside it. -/
example : LayoutAgree i32 (.int 32) := ⟨by decide +kernel, by decide +kernel⟩
example : LayoutAgree (.DTYPE_Base (.DTYPE_I 64)) (.int 64) := ⟨by decide +kernel, by decide +kernel⟩
example : LayoutAgree (.DTYPE_Base .DTYPE_Pointer) (.ptr 0) := ⟨by decide +kernel, by decide +kernel⟩
example : LayoutAgree (.DTYPE_Struct false [i32, i32]) (.struct false [.int 32, .int 32]) :=
  ⟨by decide +kernel, by decide +kernel⟩
example : LayoutAgree sT sL := ⟨by decide +kernel, by decide +kernel⟩
example : layoutOk? (.DTYPE_Array true (N.ofNat 4) (.DTYPE_Base (.DTYPE_I 1))) = false := by
  decide +kernel

/-! ## Zero-size store (`store_agree_zero`, D-0044's complement)

`store {} {}, p` into the live `{i8, i32}` block: LLVM2Lean's `check` passes, both sides write
nothing, and the states are related by the same `μS`. Mutation: through the null block, LLVM2Lean's
`check` fails (UB) while Vellvm writes nothing, which is D-0044, so `store_agree_zero` does not
apply. -/

private def eT : dtyp := .DTYPE_Struct false []
private def eL : Ty := .struct false []

theorem stE : MemResultRel.Strict (fun (s', _) (_, m') => s' = final stV ∧ m' = stL 2 ∧ MemRel μS s' m')
    (runMemE (handle_memoryM (Store eT (vptr (Z.ofInt 4, some [N.ofNat 1]))
      (.DVALUE_Struct false []))) (final stV))
    ((Mem.store (stL 2) eL (.val (blockPtr 1 (Z.ofInt 4) (Z.ofInt 4))) (.agg []) 1).map ((), ·)) := by
  have hok : ((stL 2).check (blockPtr 1 (Z.ofInt 4) (Z.ofInt 4)) 0 1 .write).toBool = true := by
    decide +kernel
  cases hck : (stL 2).check (blockPtr 1 (Z.ofInt 4) (Z.ofInt 4)) 0 1 .write with
  | error e => rw [hck] at hok; cases hok
  | ok k =>
    exact store_agree_zero μS (final stV) (stL 2) stS_rel eT eL ⟨by decide +kernel, by decide +kernel⟩
      trivial (by decide +kernel) (by decide +kernel) _ _ (valRel?_sound (by decide +kernel))
      (by decide +kernel) (Z.ofInt 4) (N.ofNat 1) 1 (Z.ofInt 4) (by decide +kernel)
      (by decide +kernel) 1 k hck

/-- Mutation (D-0044): through the null block LLVM2Lean's `check` fails, so `store_agree_zero`'s
`hck` cannot hold. -/
example : ((stL 2).check (blockPtr 0 (Z.ofInt 4) (Z.ofInt 4)) 0 1 .write).toBool = false := by
  decide +kernel

end Equiv.Ops.AggLoadExamples
