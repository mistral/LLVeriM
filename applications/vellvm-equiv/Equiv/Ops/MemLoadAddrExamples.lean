import Equiv.Ops.MemLoadAddr
import Equiv.Ops.MemLoadExamples

/-!
# Examples for `load_agree_scalar_addr`

`store ptr p, q; load i64 q` from `MemLoadExamples` (`ptrV`, `ptrL`): Vellvm's `p` is allocation 1
at address 4, `q` allocation 2 at address 8; LLVM2Lean's blocks 1 and 2 are at the oracle's answers.

* At the oracle `(4, 8)`, which reproduces Vellvm's layout, every hypothesis of
  `load_agree_scalar_addr` holds (`AddrAgree` included, `ptr_addr`), so Vellvm's `i64` load and
  LLVM2Lean's are related; LLVM2Lean reads 4 (`ptr_to_int p`).
* Mutation: at the all-zero oracle the block address is shifted (16), `AddrAgree` fails
  (`ptr_not_addr`, `MemLoadExamples`), and LLVM2Lean reads 16, not Vellvm's 4.
-/

namespace Equiv.Ops.LoadAddrExamples

open Equiv.Bridge Equiv.Ops Equiv.Bridge.MemExamples Equiv.Ops.LoadExamples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean.IR (Mem Ptr Byte Ty)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `ptrL c c2` is well formed whenever its operations succeed. -/
theorem ptrL_wf (c c2 : Nat) : (ptrL c c2).Wf := by
  unfold ptrL ok
  split
  · rename_i m h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r ha
      obtain ⟨p, m1⟩ := r
      split at h
      · cases h
      · rename_i r2 hb
        obtain ⟨q, m2⟩ := r2
        exact Mem.Wf.store (Mem.Wf.alloca (Mem.Wf.alloca Mem.Wf.empty.pushFrame ha) hb) h
  · exact Mem.Wf.empty

/-- **The `i64` load of the stored pointer under `AddrAgree`** (oracle `(4, 8)`): the theorem's
hypotheses hold on this real state, and its conclusion relates the two loads. -/
theorem ldA : LoadStrict μP (.DTYPE_I 64) (.int 64) (final ptrV) (ptrL 4 8) (Z.ofInt 8) (N.ofNat 2) 2
    (Z.ofInt 8) 8 :=
  load_agree_scalar_addr μP (final ptrV) (ptrL 4 8) ptr_rel (ptrL_wf 4 8) ptr_addr
    (.DTYPE_I 64) (.int 64) (.int _) (.inl ⟨_, rfl, by decide⟩) (by decide)
    (by unfold StoreSizeAgree; decide +kernel) (by decide) (Z.ofInt 8) (N.ofNat 2) 2 (Z.ofInt 8)
    (by decide +kernel) (by decide +kernel) 8 (accessOk_of _ _ _ _ _ _ _ rfl (by decide +kernel))
    (fun _ _ => rfl) (by decide +kernel)

/-- LLVM2Lean reads Vellvm's `ptr_to_int p = 4` at that oracle; at the shifted all-zero oracle,
where `AddrAgree` fails (`ptr_not_addr`), it reads 16: the failing hypothesis is `AddrAgree`. -/
example : lInt (Mem.loadU (ptrL 4 8) (.int 64) (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8) = some 4 ∧
    (¬ AddrAgree μP.ι (ptrL 0 0) ∧
      lInt (Mem.loadU (ptrL 0 0) (.int 64) (.val (blockPtr 2 (Z.ofInt 8) (Z.ofInt 8))) 8) = some 16) :=
  ⟨by decide +kernel, ptr_not_addr, by decide +kernel⟩

/-- The bytes read are fragments, so `load_agree_scalar` (`hnf`) does not apply. -/
example : ((ptrL 4 8).readBytes 2 0 8).all (fun b => !isFrag b) = false := by decide +kernel

end Equiv.Ops.LoadAddrExamples
