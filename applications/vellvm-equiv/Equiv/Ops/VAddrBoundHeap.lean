import Equiv.Ops.MemF3
import Equiv.Ops.MemFrames
import Equiv.Ops.HeapCallClose

/-!
# `VAddrBound` across the heap events of F4 (`malloc`, `free`)

`VAddrBound μ σ m` (`Ops/MemF3.lean`) says that each mapped block's Vellvm
address is positive with `base + size < 2^63`, and that Vellvm has no byte at address `0`. F3 keeps it
across `alloca` (`InstrF3.VAddrBound.alloca`) and across call push/pop (`VAddrBound.pushFrame`/`popFrame`).
F4 adds the heap:

* `VAddrBound.malloc`: Vellvm's `handle_malloc args 8` places the block at
  `next_key_with_alignment mem 8 ≥ 1` (`runMemE_malloc_bytes`). LLVM2Lean's block has exactly the
  `n` requested bytes (`Mem.malloc_fresh`). When `BadBoundMalloc`'s address disjunct fails
  (`addr + n < 2^62`), the new block ends below `2^63`. No byte lands at `0`.
* `VAddrBound.free`: `Mem.free` only marks a block freed and keeps its size. Vellvm's `Free` only
  deletes bytes (`read_free_block_memory`), and `free(null)` changes nothing.
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open LLVM2Lean.IR (Mem)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **`malloc` keeps `VAddrBound`** at `malloc_agree_ext`'s extension `μ.extend aid q.blk addr n`.
`hb` is the negation of `BadBoundMalloc`'s address disjunct: Vellvm's address plus the request
is `< 2^62`. -/
theorem VAddrBound.malloc {μ : MemMap} {σ σ' : VState} {m m' : Mem}
    {sz : positive} {x : Vellvm.Numeric.Integers.bit_int sz} {v : VPtr}
    {n c : Nat} {q : LLVM2Lean.IR.Ptr} {aid : N}
    (h : VAddrBound μ σ m)
    (hmapped : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, m.meta? b = some k)
    (hr : runMemE (handle_malloc [.DVALUE_I sz x] 8) σ = .raise_ret (σ', v))
    (hL : m.malloc .malloc n 16 true c = .ok (q, m')) (hq : q ≠ LLVM2Lean.IR.Ptr.null)
    (haid : μ.ι.blockOf aid = none)
    (hb : (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8).toInt + n < 2 ^ 62) :
    VAddrBound (μ.extend aid q.blk v.1 n) σ' m' := by
  rw [handle_malloc_I, runMemE_malloc_bytes] at hr
  injection hr with hr; injection hr with hσ hv
  subst hσ hv
  have hpos := Equiv.Sim.VMainF1.next_key_pos σ.state_memory_stack.Memory_stack_memory 8
  obtain ⟨-, hfresh, ⟨a, hk0⟩, hother, -, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hL hq
  refine ⟨fun y b base k hy hk => ?_, ?_⟩
  · by_cases hya : y = aid
    · subst hya
      simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, rfl⟩ := hy
      rw [hk0] at hk; cases hk
      simp only
      omega
    · have hy' : μ.ι.blockOf y = some (b, base) := by simpa [MemMap.extend, hya] using hy
      obtain ⟨k0, hk0'⟩ := hmapped _ _ _ hy'
      have hne : b ≠ q.blk := fun he => by rw [he, hfresh] at hk0'; cases hk0'
      rw [hother b hne] at hk
      exact h.base y b base k hy' hk
  · rw [read_allocHeap_out]
    · exact h.zero
    · intro j _ e
      have := congrArg Z.toInt e
      simp only [Z.toInt_ofInt] at this
      omega

/-- **`free` keeps `VAddrBound`**: Vellvm's `handle_free` either changes nothing (`free(null)`) or
deletes the bytes of one heap root (`VState.freeHeap`), and LLVM2Lean's `Mem.free` changes no
block's size. -/
theorem VAddrBound.free {μ : MemMap} {σ σ' : VState} {m m' : Mem}
    {addr : Z} {pr} {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr}
    (h : VAddrBound μ σ m)
    (hr : runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) σ = .raise_ret (σ', ()))
    (hL : m.free fam p = .ok m') : VAddrBound μ σ' m' := by
  have hbase : ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → m'.meta? b = some k →
      0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63 := by
    intro aid b base k hx hk
    unfold Mem.free at hL
    split at hL
    · cases hL
    · split at hL
      · cases hL; exact h.base aid b base k hx hk
      · cases hL
    · split at hL
      · cases hL; exact h.base aid b base k hx hk
      · split at hL
        · cases hL
        · split at hL; · cases hL
          split at hL; · cases hL
          split at hL; · cases hL
          cases hL
          simp only [Mem.setLive, LLVM2Lean.IR.Mem.meta?_modifyMeta] at hk
          split at hk
          · cases hk0 : m.meta? b with
            | none => rw [hk0] at hk; cases hk
            | some k0 =>
              rw [hk0] at hk; cases hk
              exact h.base aid b base k0 hx hk0
          · exact h.base aid b base k hx hk
  by_cases h0 : addr.toInt = 0
  · rw [Equiv.Ops.HeapSite.handle_free_zero σ addr pr h0] at hr
    cases hr
    exact ⟨hbase, h.zero⟩
  · cases hl : Vellvm.Utils.IntMaps.lookup addr (heapV σ) with
    | none =>
      obtain ⟨e, he⟩ := runMemE_free_none σ addr pr h0 hl
      rw [he] at hr; cases hr
    | some blk =>
      rw [runMemE_free_some σ addr pr h0 blk hl] at hr
      cases hr
      refine ⟨hbase, ?_⟩
      show read_byte_raw_mem (free_block_memory blk _) _ = none
      rw [read_free_block_memory]
      split
      · rfl
      · exact h.zero

end Equiv.Ops
