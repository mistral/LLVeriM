import Equiv.Ops.LiveBound
import Equiv.Ops.PtrFragCanonPres

/-!
# The memory invariant of F3 (`MemF3`), shared by `RelF3` and `InstrF3`

**Status: definitions and push/pop lemmas.**
`MemF3 μ σ m` is the invariant that F3's code step (`InstrF3.prefix_sim3`) takes and gives
back: `MemInv`, `SizeBound` and `NoCopy` (`Ops/LiveBound.lean`), `PtrFragCanon` (`Ops/PtrRun.lean`),
`VAddrBound`, `nofrag` and `padG`. `RelF3`'s `AtBlockF3`/`MidBlockF3` (and
`AtTermF3`) carry it in place of `MemInv ∧ SizeBound ∧ PtrFragCanon`, so a block's state can be
handed to `prefix_sim3` with no conversion.

It lives here, and not in `Sim/InstrF3.lean`, because `InstrF3` imports `RelF3`.

Function entry and exit keep every field (`MemF3.push`, `MemF3.pop`); `used`/`peak` are irrelevant
(`MemF3.setUsed`). Where each field is established at the program's entry:
(`MemInvInitMain.memInv_init_main0_pushed`).
-/

namespace Equiv.Ops
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open LLVM2Lean.IR (Mem)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- **Vellvm's addresses of the mapped blocks stay in `(0, 2^63)`** (`VAddrBound`):
every mapped allocation's
Vellvm base is positive and its LLVM2Lean block ends below `2^63`, and Vellvm has no byte at
address `0`. It keeps D-0045's `gep` base inside `(0, 2^63)` (`GepExcused`'s first disjunct) and
makes a store or load through Vellvm's `null` UB (no byte at `0`: `Write_byte`'s
`read_byte_raw`). `alloca` keeps it unless `MemBoundFails`' third disjunct (Vellvm's address plus
the request reaches `2^62`) excuses it: the base is `next_key_with_alignment … ≥ 1`
(`Handlers/Memory.lean:71`) and the block is at most twice the request (`SizeBound`). The
arithmetic: with `addr + req < 2^62`, `base + k.size ≤ addr + 2·req < 2^63`
(`InstrF3.VAddrBound.alloca`). -/
structure VAddrBound (μ : MemMap) (σ : VState) (m : Mem) : Prop where
  base : ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → m.meta? b = some k →
    0 < base.toInt ∧ base.toInt + k.size < 2 ^ 63
  zero : read_byte_raw_mem σ.state_memory_stack.Memory_stack_memory (Z.ofInt 0) = none

/-- **The memory invariant of F3's step**: `MemInv`, the `oom` bound's `SizeBound` and `NoCopy`
(`Ops/LiveBound.lean`), `PtrFragCanon`, `VAddrBound` and `nofrag`.

`nofrag`: **no stack byte is a pointer
fragment**. F3 stores only `memTyD` values (no `ptr`), so a stack block holds no `Byte.frag`;
`load_agree_leaves`' `hnf` premise needs it, and nothing else in `MemF3` gives it. `alloca` keeps
it (the new block reads as poison, `byteAt_alloca_self`), `store` keeps it (`encode` at a
`memTyD` type, `writeBytes_noFrag`), function entry and exit keep it (`MemF3.nofrag_pushFrame`,
`MemF3.nofrag_popFrame`: no byte changes), and at the program's entry there is no stack block.

Each field that the others do not imply has a mutation, a state where it alone fails
(`Equiv/Ops/MemF3Examples.lean`): `nc`, `vab` (both parts), `nofrag`, `padG`. -/
structure MemF3 (μ : MemMap) (σ : VState) (m : Mem) : Prop where
  inv : MemInv μ σ m
  sb : Equiv.Ops.LiveBound.SizeBound μ m
  nc : Equiv.Ops.LiveBound.NoCopy m
  canon : Equiv.Ops.PtrFragCanon μ σ m
  vab : VAddrBound μ σ m
  nofrag : ∀ b k, m.meta? b = some k → k.kind = .stack → ∀ o q j as, m.byteAt b o ≠ .frag q j as
  /-- **Padding only on existing non-stack blocks** (statement delta 5): `μ.pad` (global initialiser
  padding, `MemMap.PadOf`) names only blocks that exist and are not stack blocks, so a fresh
  `alloca` block has none (`LiveStackPtr`'s last conjunct). Kept by every step: `μ.pad` never
  changes (`MemMap.Le.pad`) and no block record changes kind. -/
  padG : ∀ b o, μ.pad b o = true → ∃ k, m.meta? b = some k ∧ k.kind ≠ .stack

/-- **A function entry keeps `VAddrBound`**: Vellvm's push adds an empty frame (no byte), and
LLVM2Lean's `pushFrame` keeps every block record. -/
theorem VAddrBound.pushFrame {μ : MemMap} {σ : VState} {m : Mem}
    (h : VAddrBound μ σ m) : VAddrBound μ σ.push m.pushFrame :=
  ⟨fun aid b base k hb hk => h.base aid b base k hb (by simpa using hk), h.zero⟩

/-- **A function exit keeps `VAddrBound`**: LLVM2Lean's `popFrame` only marks the frame's blocks
dead (their size unchanged, `meta?_popFrame`), and Vellvm's pop only deletes bytes
(`read_free_frame_memory`), so there is still no byte at `0`. -/
theorem VAddrBound.popFrame {μ : MemMap} {σ σ' : VState} {m m' : Mem}
    (h : VAddrBound μ σ m) (hL : m.popFrame = .ok m') (hV : σ.pop = some σ') :
    VAddrBound μ σ' m' := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hL
  refine ⟨fun aid b base k hb hk => ?_, ?_⟩
  · rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hL] at hk
    cases hk0 : m.meta? b with
    | none => rw [hk0] at hk; cases hk
    | some k0 =>
      rw [hk0] at hk
      have := h.base aid b base k0 hb hk0
      simp only [Option.map_some, Option.some.injEq] at hk
      split at hk <;> (subst hk; exact this)
  · have hz := h.zero
    unfold Equiv.Bridge.VState.pop at hV
    split at hV
    · cases hV
    cases hV
    show read_byte_raw_mem (free_frame_memory _ _) _ = none
    rw [Equiv.Bridge.read_free_frame_memory]
    split
    · rfl
    · exact hz

/-- **A function entry keeps `MemF3.nofrag`**: `pushFrame` changes no block record and no byte. -/
theorem MemF3.nofrag_pushFrame {m : Mem}
    (h : ∀ b k, m.meta? b = some k → k.kind = .stack → ∀ o q j as, m.byteAt b o ≠ .frag q j as) :
    ∀ b k, m.pushFrame.meta? b = some k → k.kind = .stack → ∀ o q j as,
      m.pushFrame.byteAt b o ≠ .frag q j as :=
  fun b k hk hs o q j as => h b k (by simpa using hk) hs o q j as

/-- **A function exit keeps `MemF3.nofrag`**: `popFrame` only marks the frame's blocks dead
(`meta?_popFrame`, the kind unchanged) and keeps every byte. -/
theorem MemF3.nofrag_popFrame {m m' : Mem}
    (h : ∀ b k, m.meta? b = some k → k.kind = .stack → ∀ o q j as, m.byteAt b o ≠ .frag q j as)
    (hL : m.popFrame = .ok m') :
    ∀ b k, m'.meta? b = some k → k.kind = .stack → ∀ o q j as, m'.byteAt b o ≠ .frag q j as := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hL
  intro b k hk hs o q j as
  have hby : m'.byteAt b o = m.byteAt b o := by
    unfold LLVM2Lean.IR.Mem.popFrame at hL; rw [hf] at hL
    simp only [Except.ok.injEq] at hL; subst hL
    simp [LLVM2Lean.IR.Mem.byteAt]
  rw [hby]
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hL] at hk
  cases hk0 : m.meta? b with
  | none => rw [hk0] at hk; cases hk
  | some k0 =>
    rw [hk0] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    refine h b k0 hk0 ?_ o q j as
    split at hk <;> (subst hk; simpa using hs)

/-- **`popFrame` keeps `padG`**: a block record stays, with its kind (`meta?_popFrame`). -/
theorem MemF3.padG_popFrame {μ : MemMap} {m m' : Mem}
    (h : ∀ b o, μ.pad b o = true → ∃ k, m.meta? b = some k ∧ k.kind ≠ .stack)
    (hL : m.popFrame = .ok m') :
    ∀ b o, μ.pad b o = true → ∃ k, m'.meta? b = some k ∧ k.kind ≠ .stack := by
  obtain ⟨fr, frs, hf, -⟩ := LLVM2Lean.IR.Mem.popFrame_eq_ok hL
  intro b o hp
  obtain ⟨k0, hk0, hs0⟩ := h b o hp
  rw [LLVM2Lean.IR.Mem.meta?_popFrame hf hL, hk0]
  simp only [Option.map_some, Option.some.injEq, exists_eq_left']
  split <;> simpa using hs0

/-- **A function entry keeps `MemF3`** (Vellvm's `push`, LLVM2Lean's `pushFrame`). -/
theorem MemF3.push {μ : MemMap} {σ : VState} {m : Mem} (h : MemF3 μ σ m) :
    MemF3 μ σ.push m.pushFrame where
  inv := h.inv.push
  sb := Equiv.Ops.LiveBound.SizeBound.push h.sb
  nc := Equiv.Ops.LiveBound.NoCopy.push h.nc
  canon := PtrFragCanon.push h.canon
  vab := h.vab.pushFrame
  nofrag := MemF3.nofrag_pushFrame h.nofrag
  padG := fun b o hp => by simpa using h.padG b o hp

/-- **A function exit keeps `MemF3`**: LLVM2Lean's `popFrame` succeeds, and Vellvm's pop
(`MemInv.pop`'s `σ'`) is the one that `VState.pop` computes. -/
theorem MemF3.pop {μ : MemMap} {σ σ' : VState} {m m' : Mem} (h : MemF3 μ σ m)
    (hL : m.popFrame = .ok m') (hV : σ.pop = some σ') (hI : MemInv μ σ' m') :
    MemF3 μ σ' m' where
  inv := hI
  sb := Equiv.Ops.LiveBound.SizeBound.pop h.sb hL
  nc := Equiv.Ops.LiveBound.NoCopy.pop h.nc hL
  canon := PtrFragCanon.pop h.inv.rel h.canon hV hL
  vab := h.vab.popFrame hL hV
  nofrag := MemF3.nofrag_popFrame h.nofrag hL
  padG := MemF3.padG_popFrame h.padG hL

end Equiv.Ops
