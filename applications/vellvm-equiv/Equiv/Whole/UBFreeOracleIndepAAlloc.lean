import Equiv.Whole.UBFreeOracleIndepBMemOps

/-!
# The allocation steps under the placement renaming

The relation between the two runs' memories is (B)'s `AddrRen` (`UBFreeOracleIndepB.lean:34`:
equal memories up to block addresses and the mark), the relation of (c2)
(`UBFreeOracleIndepAMemJ`) keeps too. (B) has the allocation step itself
(`AddrRen.alloc_sim`, `MemSim.alloc`); this file lifts it to the three memory requests of the
allocation steps (`memAccess`, `IR/Sem/Access.lean:288-292`):

| request | `Mem` operation | lemma | lift |
|---|---|---|---|
| `alloca` (`allocaStep`, `Sem/Step.lean:962`) | `Mem.alloca` (`Mem.lean:1497`) | `AddrRen.alloca_sim` | `RS.alloca` |
| `malloc` (`Libc.heapAlloc`, `Libc/Stdlib.lean:25`) | `Mem.malloc` (`Mem.lean:1631`) | `AddrRen.malloc_sim` | `RS.malloc` |
| `free` (`Libc.freeChecked`, `Libc/Base.lean:578`) | `Mem.free` (`Mem.lean:1656`) | `AddrRen.free_ren` | `RS.free` |

* `alloca` and `malloc` take the placement answer `c` (`chooseInt`) on each side; the two answers
  may differ (`c`, `c'`): the block is placed at an oracle-chosen address and the renaming is
  extended (`alloc_sim`). `alloca` also pushes the block on the top frame, which `AddrRen` keeps
  (the frames are not blinded, `AddrRen.frames`).
* `malloc`'s success bit `ok` (`Libc.allocOk`: `chooseInt != 1`, and `heapFits`) must be **the
  same** on both sides. That is what `LibOk` (`Defs.lean:205`, `o.int n ≠ 1`) gives (B)'s step
  invariant: `run_allocSucceeds_libOk` (at a `LibOk` oracle the bit is `true`). Rule 6 below
  (`not_mallocSim_ok`) shows the lemma is false with different bits.
* `Mem.free` reads no address, so it agrees at renamed memories (`free_ren`). The address *is* read
  before it, by `deallocArg` (`Libc/Base.lean:306`: a pointer whose address is 0 frees nothing).
  For a malloc'd root (offset 0) in a placed memory the address is the block's base, never 0, so
  `deallocArg` is the identity on both sides (`deallocArg_root`, `deallocArg_placed`). Rule 6
  (`dealloc_offset_needed`): at a nonzero offset the address can wrap to 0 on one side only.

**Status: statements and proofs**, sorry-free.
-/

namespace Equiv.Whole.UBFreeOracleIndepAAlloc

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Libc FVM.SemM
open Equiv.Whole.UBFreeOracleIndepB

set_option autoImplicit false

/-! ## Block-state updates -/

theorem blind_setLive (m : Mem) (b : BlockId) (l : Live) :
    Mem.blind (m.setLive b l) = (Mem.blind m).setLive b l := by
  simp only [Mem.blind, Mem.setLive, Mem.modifyMeta]
  congr 1
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_map, Array.getElem?_modify]
  split <;> cases (m.blocks[i]?) <;> rfl

/-- Renaming survives a change of one block's lifecycle state. -/
theorem AddrRen.setLive {m m' : Mem} (h : AddrRen m m') (b : BlockId) (l : Live) :
    AddrRen (m.setLive b l) (m'.setLive b l) := by
  unfold AddrRen at h ⊢
  rw [blind_setLive, blind_setLive, h]

/-- Renaming survives a change of the frames. -/
theorem AddrRen.setFrames {m m' : Mem} (h : AddrRen m m') (fs : List Frame) :
    AddrRen { m with frames := fs } { m' with frames := fs } := by
  have := congrArg (fun z : Mem => { z with frames := fs }) (show Mem.blind m = Mem.blind m' from h)
  exact this

/-! ## `alloca` -/

/-- **`alloca` at two placement answers** from renamed memories: the same outcome when it fails
for a reason other than `oom` (no frame, a size of `2^63` or more), `oom` on either side, or the
same pointer and renamed memories (the new block on the same top frame). -/
theorem AddrRen.alloca_sim {size align c c' : Nat} {d : Bool} :
    MemSim Eq (fun m => m.alloca size align d c) (fun m => m.alloca size align d c') := by
  intro m m' h
  have hf := h.frames
  dsimp only
  unfold Mem.alloca
  rw [← hf]
  cases m.frames with
  | nil => exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))
  | cons fr frs =>
    dsimp only
    by_cases hs : Mem.maxAlloc ≤ size
    · simp only [hs, ↓reduceIte]
      exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))
    · simp only [hs, ↓reduceIte]
      rcases alloc_ok_or_oom m size align .stack (if d then .dead else .alive) c false false 0 .all
          false with ⟨p, m1, h1⟩ | h1
      · rcases h.alloc_sim (c' := c') h1 with h2 | ⟨m1', h2, hr⟩
        · exact .inr (.inl (by rw [h2]; rfl))
        · exact .inr (.inr (.inr ⟨p, { m1 with frames := { fr with blks := p.blk :: fr.blks } :: frs },
            p, { m1' with frames := { fr with blks := p.blk :: fr.blks } :: frs },
            by rw [h1]; rfl, by rw [h2]; rfl, rfl, AddrRen.setFrames hr _⟩))
      · exact .inl (by rw [h1]; rfl)

/-! ## `malloc` -/

/-- **`malloc` at two placement answers, with the same success bit** `ok`, from renamed
memories: both null (the memories unchanged), or (B)'s allocation step. -/
theorem AddrRen.malloc_sim {fam : Fam} {size align c c' : Nat} {ok : Bool} :
    MemSim Eq (fun m => m.malloc fam size align ok c) (fun m => m.malloc fam size align ok c') := by
  intro m m' h
  unfold Mem.malloc
  by_cases hn : (!ok || decide (Mem.maxAlloc ≤ size)) = true
  · simp only [hn, ite_true]
    exact .inr (.inr (.inr ⟨_, _, _, _, rfl, rfl, rfl, h⟩))
  · simp only [hn]
    exact MemSim.alloc m m' h

/-- **`malloc`'s success bit at a `LibOk` oracle** (`o.int n ≠ 1`, `Defs.lean:205`):
`allocSucceeds` (`Libc/Base.lean:136`, `chooseInt != 1`) answers `true` at every tick. So the two
sides of a `malloc` pass the same bit to `Mem.malloc` when the heap cap is off (`heapFits` is then
`true`), which is `malloc_sim`'s premise. -/
theorem run_allocSucceeds_libOk {o : Orc} (hi : ∀ n, o.int n ≠ 1) (s : St) :
    (Libc.allocSucceeds : M Bool).run o s = .ret [] (.ok true, HasTicks.bump s .int) := by
  unfold Libc.allocSucceeds
  rw [run_bind_ok (run_choose _ _ _)]
  simp [Orc.get, hi]

/-! ## `free` -/

/-- **`Mem.free` at renamed memories**: the same error, or success at both with renamed memories.
`free` reads the block's offset, state and kind, none of which is an address. -/
theorem AddrRen.free_ren {m m' : Mem} (h : AddrRen m m') (fam : Fam) (p : PPtr) :
    (∃ e, m.free fam p = .error e ∧ m'.free fam p = .error e) ∨
      ∃ m1 m1', m.free fam p = .ok m1 ∧ m'.free fam p = .ok m1' ∧ AddrRen m1 m1' := by
  cases p with
  | poison => exact .inl ⟨_, rfl, rfl⟩
  | noprov a r s st =>
    by_cases ha : a = 0#64
    · exact .inr ⟨m, m', by simp [Mem.free, ha], by simp [Mem.free, ha], h⟩
    · exact .inl ⟨Mem.noprovFree, by simp [Mem.free, ha], by simp [Mem.free, ha]⟩
  | val q =>
    by_cases hq : q = Ptr.null
    · exact .inr ⟨m, m', by simp [Mem.free, hq], by simp [Mem.free, hq], h⟩
    · rcases h.meta?_eq q.blk with ⟨h1, h2⟩ | ⟨k, a, h1, h2⟩
      · left; simp [Mem.free, hq, h1, h2]
      · by_cases ho : q.off = 0#64
        · by_cases hl : k.live = .freed
          · left; simp [Mem.free, hq, h1, h2, ho, hl]
          · by_cases hk : k.kind = .heap fam
            · exact .inr ⟨_, _, by simp [Mem.free, hq, h1, ho, hl, hk],
                by simp [Mem.free, hq, h2, ho, hl, hk], AddrRen.setLive h q.blk .freed⟩
            · left; simp [Mem.free, hq, h1, h2, ho, hl, hk]
        · left; simp [Mem.free, hq, h1, h2, ho]

/-! ## Lifts to the step monad -/

theorem RS.alloca {size align c c' : Nat} {d : Bool} :
    RS Eq (LLVM2Lean.IR.liftMem (·.alloca size align d c) : M Ptr)
      (LLVM2Lean.IR.liftMem (·.alloca size align d c')) :=
  RS.liftMem AddrRen.alloca_sim

theorem RS.malloc {fam : Fam} {size align c c' : Nat} {ok : Bool} :
    RS Eq (LLVM2Lean.IR.liftMem (·.malloc fam size align ok c) : M Ptr)
      (LLVM2Lean.IR.liftMem (·.malloc fam size align ok c')) :=
  RS.liftMem AddrRen.malloc_sim

theorem RS.free (fam : Fam) (p : PPtr) :
    RS Eq (LLVM2Lean.IR.memWrite (·.free fam p) : M Unit) (LLVM2Lean.IR.memWrite (·.free fam p)) :=
  RS.memWrite fun _ _ h => AddrRen.free_ren h fam p

/-! ## `deallocArg` at a root -/

/-- At a block whose base address is not 0, `deallocArg` keeps a pointer at offset 0. -/
theorem deallocArg_root {k : Fixed} {q : Ptr} (hoff : q.off = 0) (hk : k.addr ≠ 0) :
    deallocArg (some k) (.val q) = .val q := by
  simp only [deallocArg, PPtr.addrF, hoff, Option.map_some, Option.some.injEq]
  exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hk (by simpa using h))

/-- In a placed memory (`Mem.Placed`, the invariant (B)'s `MemJ` and (c2)'s `MemJ4` carry), a
pointer at offset 0 of a non-null block is kept by `deallocArg` at the block's record, whatever
the block's address: the free goes to `Mem.free` unchanged on both sides. -/
theorem deallocArg_placed {m : Mem} (hP : m.Placed) {q : Ptr} (hb : q.blk ≠ 0) (hoff : q.off = 0)
    {k : Fixed} (hk : m.fixedOf q.blk = some k) : deallocArg (some k) (.val q) = .val q := by
  unfold Mem.fixedOf at hk
  cases hm : m.meta? q.blk with
  | none => rw [hm] at hk; cases hk
  | some k' =>
    rw [hm] at hk; cases hk
    apply deallocArg_root hoff
    intro h0
    have hs := (hP.base q.blk k' hm hb).nonnull
    exact hs (by simp [h0])

/-! ## Rule 6 (proved): where the premises are needed -/

namespace UBFreeOracleIndepAAllocExamples

/-- **`malloc` with different success bits is not simulated**: at the empty memory (renamed to
itself), `malloc` that fails (`ok = false`: null) and `malloc` that succeeds at the answer 16 (a
block) give different pointers, and neither runs out of memory. So `malloc_sim` needs the same
bit on both sides, which `LibOk` provides (`run_allocSucceeds_libOk`). -/
theorem malloc_false : Mem.empty.malloc .malloc 8 16 false 0 = .ok (Ptr.null, Mem.empty) := rfl

theorem malloc_true : ∃ m1, Mem.empty.malloc .malloc 8 16 true 16 = .ok (⟨1, 0, []⟩, m1) :=
  ⟨_, rfl⟩

theorem not_mallocSim_ok :
    ¬ MemSim Eq (fun m => m.malloc .malloc 8 16 false 0) (fun m => m.malloc .malloc 8 16 true 16) := by
  intro h
  obtain ⟨m1, h1⟩ := malloc_true
  rcases h Mem.empty Mem.empty (AddrRen.refl _) with h2 | h2 | ⟨e, h2, -⟩ |
      ⟨a, n1, b, n1', h2, h3, hab, -⟩
  · dsimp only at h2; rw [malloc_false] at h2; cases h2
  · dsimp only at h2; rw [h1] at h2; cases h2
  · dsimp only at h2; rw [malloc_false] at h2; cases h2
  · dsimp only at h2 h3; rw [malloc_false] at h2; rw [h1] at h3
    cases h2; cases h3
    exact absurd hab (by decide)

/-- At `LibOk`'s excluded answer `1` the success bit is `false`. -/
example : ((1 : Nat) != 1) = false := rfl

/-- A heap block of 8 bytes at address `a`. -/
def kH (a : BitVec 64) : Fixed := { size := 8, align := 1, addr := a, kind := .heap .malloc }

/-- **`deallocArg` at a nonzero offset reads the address**: a pointer at offset 8 into a block at
`2^64 - 8` has address 0 (wrapping) and frees nothing, while at the renamed address 16 it is kept.
So the two sides of a renaming can disagree at an interior pointer; at offset 0
(`deallocArg_root`) they cannot. -/
theorem dealloc_offset_needed :
    deallocArg (some (kH (0 - 8))) (.val ⟨1, 8, []⟩) = .val Ptr.null ∧
      deallocArg (some (kH 16)) (.val ⟨1, 8, []⟩) = .val ⟨1, 8, []⟩ := by
  constructor <;> decide

/-- The instance: at offset 0 both renamings keep the pointer. -/
example : deallocArg (some (kH (0 - 8))) (.val ⟨1, 0, []⟩) = .val ⟨1, 0, []⟩ ∧
    deallocArg (some (kH 16)) (.val ⟨1, 0, []⟩) = .val ⟨1, 0, []⟩ :=
  ⟨deallocArg_root rfl (by decide), deallocArg_root rfl (by decide)⟩

end UBFreeOracleIndepAAllocExamples

end Equiv.Whole.UBFreeOracleIndepAAlloc
