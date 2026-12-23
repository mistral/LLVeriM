import Equiv.Sim.InstrF4Mem
import Equiv.Sim.BlockSane4

/-!
# `memIntr_sim4_rest`'s case is impossible

`MemIntrSim4.IntrRestX` names a memory-intrinsic access that `InstrF3.BlockExcused` excuses but
`CodeSim4.IntrAccessX` does not. Through a `LivePtrB` pointer (a live stack, heap or global block,
which `ptrArg` gives for every accessed operand that is an allocation's pointer) no such access exists
under `MemF3` and `BlockSane4`:

* `¬ IntrAccessX` gives Vellvm's address range `[addr, addr + n) ⊆ [0, 2^64)`, the bytes inside
  Vellvm's allocation (`inAlloc`, for the four kinds `LivePtrB` allows: stack, heap, global,
  const), with `BadIntrAccess` reading `logG`, and no write to a `const` block;
* so the offset is in `[0, 2^64)` (`VAddrBound`: `0 < base`), the access does not pass Vellvm's size,
  and the block is not a function's;
* a stack or global block is alive and visible (`LiveStackPtr`, `GlobalPtr`), a heap block is not
  dead (`MemInv.heapNotDead`) and is visible (`BlockSane4`), and every mapped block has
  `0 < align` (`BlockSane4`), so it is aligned for `1`.

A freed heap block is no `BlockExcused` disjunct. It is not excused, so `memIntr_sim4` does not
send it to `memIntr_sim4_rest`.
-/

namespace Equiv.Sim.MemIntrRest4

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite in
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Bridge (MemMap VState)
open Equiv.Sim.InstrF3 (BlockExcused LiveStackPtr)
open Equiv.Sim.BlockSane4 (BlockSane4)

/-- **No excused-but-not-`IntrAccessX` access through a `LivePtrB` pointer** (the core of
`memIntr_sim4_rest`). -/
theorem not_rest_access {μ : MemMap} {σ : VState} {mem : LLVM2Lean.IR.Mem}
    (hM : Equiv.Ops.MemF3 μ σ mem) (hBK : BlockSane4 μ mem)
    {addr : Z} {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z} {k : LLVM2Lean.IR.BlockMeta}
    (hlp : Equiv.Sim.InstrF4Mem.LivePtrB μ mem (addr, some [aid]))
    (hι : μ.ι.blockOf aid = some (b, base)) (hk : mem.meta? b = some k)
    {n : Nat} {w : Bool} (hn : 0 < n)
    (hX : BlockExcused μ aid k (addr.toInt - base.toInt) n 1 w)
    (hY : ¬ Equiv.Sim.CodeSim4.IntrAccessX μ mem (Equiv.Ops.vptr (addr, some [aid])) n w) : False := by
  -- the block's kind and lifecycle, from `LivePtrB`
  have hkind : (k.kind = .stack ∧ k.live = .alive ∧ k.hidden = false) ∨
      (∃ fam, k.kind = .heap fam) ∨
      ((k.kind = .global ∨ k.kind = .const) ∧ k.live = .alive ∧ k.hidden = false) := by
    rcases hlp with ⟨a0, aid0, b0, base0, k0, heq, hι0, hk0, hs, hl, hh, -, -⟩ |
        ⟨a0, aid0, b0, base0, k0, fam, heq, hι0, hk0, hs, -⟩ |
        ⟨a0, aid0, b0, base0, k0, heq, hι0, hk0, hs, hl, hh, -⟩ <;>
    · simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [hι] at hι0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hι0)
      rw [hk] at hk0
      cases hk0
      first
        | exact .inl ⟨hs, hl, hh⟩
        | exact .inr (.inl ⟨fam, hs⟩)
        | exact .inr (.inr ⟨hs, hl, hh⟩)
  have hfour : k.kind = .stack ∨ (∃ fam, k.kind = .heap fam) ∨ k.kind = .global ∨ k.kind = .const := by
    rcases hkind with ⟨h, -⟩ | h | ⟨h | h, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hnotdead : k.live ≠ .dead := by
    rcases hkind with ⟨-, h, -⟩ | ⟨fam, h⟩ | ⟨-, h, -⟩
    · rw [h]; decide
    · exact hM.inv.heapNotDead b k fam hk h
    · rw [h]; decide
  have hvis : k.hidden = false := by
    rcases hkind with ⟨-, -, h⟩ | ⟨fam, h⟩ | ⟨-, -, h⟩
    · exact h
    · exact BlockSane4.heap_visible hBK hι hk h
    · exact h
  have hal := BlockSane4.align_pos hBK hι hk
  have hvb := hM.vab.base aid b base k hι hk
  -- `¬ IntrAccessX`'s three facts
  have hrange : 0 ≤ addr.toInt ∧ addr.toInt + (n : Int) ≤ 2 ^ 64 :=
    Classical.byContradiction fun h => hY ⟨addr, aid, b, base, k, rfl, hι, hk, .inl h⟩
  have hin : Equiv.Whole.RunHypF3.inAlloc (addr.toInt - base.toInt) n (μ.size aid) = true := by
    cases h : Equiv.Whole.RunHypF3.inAlloc (addr.toInt - base.toInt) n (μ.size aid)
    · exact absurd ⟨addr, aid, b, base, k, rfl, hι, hk, .inr (.inl ⟨hfour, h⟩)⟩ hY
    · rfl
  have hconst : w = true → k.kind ≠ .const := fun hw hc =>
    hY ⟨addr, aid, b, base, k, rfl, hι, hk, .inr (.inr ⟨hw, hc⟩)⟩
  simp only [Equiv.Whole.RunHypF3.inAlloc, Bool.and_eq_true, decide_eq_true_eq] at hin
  obtain ⟨hin0, hin1⟩ := hin
  have hnotfunc : k.kind ≠ .func := by
    rcases hfour with h | ⟨_, h⟩ | h | h <;> rw [h] <;> simp
  rcases hX with h | h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨hw, -, h⟩ | ⟨-, h⟩ | h | h
  · exact h ⟨hin0, by omega⟩
  · exact hnotdead h
  · rw [hvis] at h; cases h
  · exact h ⟨hal, Nat.mod_one _, Nat.mod_one _⟩
  · simp only [LLVM2Lean.IR.BlockMeta.readOnly, Bool.or_eq_true, beq_iff_eq] at h
    -- `readOnly` also holds on `.heap .libRO` (`IR/Memory/Mem.lean:220-221`), which
    -- `BlockSane4`'s family clause (c) refutes at a mapped block
    rcases h with (h | h) | h
    · exact hconst hw h
    · exact hnotfunc h
    · exact BlockSane4.not_libRO hBK hι hk h
  · omega
  · exact hnotfunc h
  · omega

/-- **`not_rest_access` at an operand value** in `ptrArg`'s shape: `poison`, empty provenance, or an
allocation's `LivePtrB` pointer. The first two are no `AccessExcused` pointer. -/
theorem not_rest_value {μ : MemMap} {σ : VState} {mem : LLVM2Lean.IR.Mem}
    (hM : Equiv.Ops.MemF3 μ σ mem) (hBK : BlockSane4 μ mem)
    {av : Vellvm.Semantics.DynamicValues.dvalue}
    (hp : (av = .DVALUE_Base .DVALUE_Poison ∨ ∃ addr : Z, av = Equiv.Ops.vptr (addr, some [])) ∨
      ∃ (addr : Z) (aid : N), av = Equiv.Ops.vptr (addr, some [aid]) ∧
        Equiv.Sim.InstrF4Mem.LivePtrB μ mem (addr, some [aid]))
    {n : Nat} {w : Bool} (hn : 0 < n)
    (hX : Equiv.Sim.InstrF3.AccessExcused μ mem av n 1 w)
    (hY : ¬ Equiv.Sim.CodeSim4.IntrAccessX μ mem av n w) : False := by
  obtain ⟨addr, aid, b, base, k, rfl, hι, hk, hX⟩ := hX
  rcases hp with (h | ⟨a', h⟩) | ⟨a', aid', h, hlp⟩
  · cases h
  · simp only [Equiv.Ops.vptr, Vellvm.Semantics.DynamicValues.dvalue.DVALUE_Base.injEq,
      Vellvm.Semantics.DynamicValues.dvalue_base.DVALUE_Pointer.injEq] at h
    cases h
  · simp only [Equiv.Ops.vptr, Vellvm.Semantics.DynamicValues.dvalue.DVALUE_Base.injEq,
      Vellvm.Semantics.DynamicValues.dvalue_base.DVALUE_Pointer.injEq] at h
    cases h
    exact not_rest_access hM hBK hlp hι hk hn hX hY

end Equiv.Sim.MemIntrRest4
