import Equiv.Ops.Mem
import Equiv.Bridge.MemExamples

/-!
# `alloca_agree` on a real state

Non-vacuity of `alloca_agree` (`Equiv/Ops/Mem.lean`), rule 6: its hypotheses hold on
`third_party/vellvm/tests/ll/gep2.ll`'s state just before `%1 = alloca i64`. That state is
`gep2V` of `Equiv/Bridge/MemExamples.lean` without its last event (`preV`), and LLVM2Lean's
`gep2L … true false`. `MemRel` and `PadOf` come from `memRel?_sound`, `Mem.Wf` from LLVM2Lean's
own preservation lemmas, `ProvBound` from the table. The instance is `gep2_alloca`. Both results
are the states `MemExamples` relates on entry to `main`'s body.

The mutations: LLVM2Lean's block one byte short (`n × allocSize - 1`) no longer relates, and a
map that already holds the next allocation id (the G4 shape) is not `ProvBound`.

The proofs are `decide +kernel`: the kernel evaluates them, and no compiled code is trusted.
-/

namespace Equiv.Ops.MemAllocaExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca Store)
open Vellvm.Syntax.DynamicTypes (dtyp)
open Vellvm.Semantics.DynamicValues (dvalue)
open LLVM2Lean.IR (Mem Ty)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

def i64 : dtyp := .DTYPE_Base (.DTYPE_I 64)
def ptrT : dtyp := .DTYPE_Base .DTYPE_Pointer
def arr5 : dtyp := .DTYPE_Array false (N.ofNat 5) i64
def iv (n : Int) : dvalue :=
  .DVALUE_Base (.DVALUE_I 64 (Vellvm.Numeric.Integers.repr 64 (Z.ofInt n)))

def preV : memM dvalue := do
  let v ← handle_memoryM (Alloca ptrT (N.ofNat 0) none)
  handle_memoryM (Store (.DTYPE_Array false (N.ofNat 0) ptrT) v (.DVALUE_Array false []))
  let _ ← handle_memoryM (Alloca ptrT (N.ofNat 1) none)
  let g ← handle_memoryM (Alloca arr5 (N.ofNat 1) none)
  handle_memoryM (Store arr5 g (.DVALUE_Array false [iv 1, iv 2, iv 3, iv 4, iv 5]))
  handle_memoryM MemPush
  let va ← handle_memoryM (Alloca (.DTYPE_Struct true []) (N.ofNat 1) none)
  handle_memoryM (Store (.DTYPE_Struct true []) va (.DVALUE_Struct true []))
  pure va

def sPre : VState := final preV
def mPre : Mem := gep2L [1, 2, 3, 4, 5] true false
def preTab : List (N × Nat × Z) := [(N.ofNat 2, 2, Z.ofInt 8), (N.ofNat 3, 1, Z.ofInt 16)]
def μPre : MemMap := MemMap.ofList preTab gep2Size []

example : (runMem preV initial_state).isSome = true := by decide +kernel

theorem pre_memRel : MemRel μPre sPre mPre ∧ μPre.PadOf gep2Gs :=
  memRel?_sound (by decide +kernel)

theorem pre_prov : ProvBound μPre sPre := by
  refine ⟨fun aid e h => ?_, fun aid h => by cases h⟩
  have hm := PtrMap.ofList_mem h
  have : ∀ x ∈ preTab, x.1.toNat ≤ sPre.state_provenance.toNat := by decide +kernel
  exact this _ hm

theorem mPre_wf : mPre.Wf := by
  unfold mPre gep2L ok
  split
  · rename_i m h
    simp only [bind, Except.bind, ite_true, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i r hg
      split at h
      · cases h
      · rename_i r2 hf
        split at h
        · cases h
        · rename_i m3 hi
          cases h
          exact ((((Mem.Wf.empty.allocGlobal hg).allocFunc hf).initGlobal hi).pushFrame)
  · exact Mem.Wf.empty

theorem gep2_alloca :
    MemResultRel.Strict
      (fun (s', v) (q, m') => ∃ μ', μPre.Le μ' ∧ MemRel μ' s' m' ∧ ProvBound μ' s' ∧
        ValRel μ'.ι ptrT v (.ptr (.val q)))
      (runMemE (handle_memoryM (Alloca i64 (N.ofNat 1) none)) sPre)
      (Mem.alloca mPre ((N.ofNat 1).toNat * (Ty.int 64).allocSize) 8 false 0) :=
  alloca_agree μPre gep2Gs sPre mPre pre_memRel.1 mPre_wf pre_prov pre_memRel.2 i64 (.int 64)
    (tyRel?_sound (by decide +kernel)) (by decide) (by unfold StoreSizeAgree; decide +kernel)
    (N.ofNat 1) none 8 0 (by decide +kernel) (by decide +kernel)
    (fun h => absurd (congrArg Except.isOk h) (by decide +kernel))

/-- The two results are the states on entry to `gep2.ll`'s body, related by `gep2Tab`. -/
example : memRel? gep2Tab gep2Size [] gep2Gs (final gep2V)
    (ok ((Mem.alloca mPre 8 8 false 0).map Prod.snd)) = true := by decide +kernel

/-- Mutation: the wrong size, one byte short of `i64`'s. -/
example : memRel? gep2Tab gep2Size [] gep2Gs (final gep2V)
    (ok ((Mem.alloca mPre 7 8 false 0).map Prod.snd)) = false := by decide +kernel

/-- Mutation: a map that already holds the next allocation id (the G4 shape) is not `ProvBound`. -/
example : ¬ ProvBound (MemMap.ofList (preTab ++ [(N.ofNat 5, 2, Z.ofInt 8)]) gep2Size []) sPre := by
  intro h
  have := h.1 (N.ofNat 5) (2, Z.ofInt 8) (by decide +kernel)
  revert this; decide +kernel

end Equiv.Ops.MemAllocaExamples
