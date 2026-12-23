import Equiv.Whole.UBFreeOracleIndep

/-!
# Placement renaming (M1)

This is the proof of
`UBFreeOracleIndep.ubfreeL_of_zero_noalloc_stmt`.

## M1: the relation

Two `LibOk` oracles differ only in their placement answers (`chooseInt`). A placement answer
reaches the state in exactly two places: a new block's `Fixed.addr`, and the memory's `mark`, which
`newBlock` sets from the high-water mark. `Mem.blind` erases both, so `AddrRen m m'` holds when the
memories are equal except for those addresses. On the states, `St.blind` erases the same fields of
`s.mem`.

* `Mem.blind_alloc`: two successful `alloc`s with the same arguments, except the oracle answer,
  from `AddrRen` memories give the same pointer and `AddrRen` memories.
-/

namespace Equiv.Whole.UBFreeOracleIndepB

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-- A block's record with its address erased. -/
def BlockMeta.blind (k : BlockMeta) : BlockMeta := { k with addr := 0 }

/-- The memory with every block address and the address mark erased. -/
def Mem.blind (m : Mem) : Mem := { m with blocks := m.blocks.map BlockMeta.blind, mark := 0 }

/-- **Placement renaming**: equal memories except for the blocks' addresses (and the mark). -/
def AddrRen (m m' : Mem) : Prop := Mem.blind m = Mem.blind m'

/-- States equal except for their memories' addresses. -/
def St.blind (s : St) : St := s.setMem (Mem.blind s.mem)

def StRen (s s' : St) : Prop := St.blind s = St.blind s'

theorem AddrRen.refl (m : Mem) : AddrRen m m := rfl
theorem AddrRen.symm {m m' : Mem} (h : AddrRen m m') : AddrRen m' m := Eq.symm h
theorem AddrRen.trans {m m' m'' : Mem} (h : AddrRen m m') (h' : AddrRen m' m'') : AddrRen m m'' :=
  Eq.trans h h'

theorem AddrRen.size {m m' : Mem} (h : AddrRen m m') : m.blocks.size = m'.blocks.size := by
  have := congrArg (fun m => m.blocks.size) (show Mem.blind m = Mem.blind m' from h)
  simpa [Mem.blind] using this

theorem AddrRen.contents {m m' : Mem} (h : AddrRen m m') : m.contents = m'.contents := by
  simpa [Mem.blind] using congrArg (fun m : Mem => m.contents) (show Mem.blind m = Mem.blind m' from h)

theorem AddrRen.frames {m m' : Mem} (h : AddrRen m m') : m.frames = m'.frames := by
  simpa [Mem.blind] using congrArg (fun m : Mem => m.frames) (show Mem.blind m = Mem.blind m' from h)

/-- The block records agree except for the address. -/
theorem AddrRen.meta?_blind {m m' : Mem} (h : AddrRen m m') (b : BlockId) :
    (m.meta? b).map BlockMeta.blind = (m'.meta? b).map BlockMeta.blind := by
  have := congrArg (fun m => m.blocks[b]?) (show Mem.blind m = Mem.blind m' from h)
  simpa [Mem.blind, Mem.meta?] using this

theorem blind_push (m : Mem) (k : BlockMeta) (mk : Nat) :
    Mem.blind { m with blocks := m.blocks.push k, mark := mk } =
      { Mem.blind m with blocks := (Mem.blind m).blocks.push (BlockMeta.blind k) } := by
  simp [Mem.blind, Array.map_push]

/-- **Two allocations at different placement answers** from renamed memories: the same pointer
(the block count) and renamed memories. -/
theorem AddrRen.alloc {m m' m1 m1' : Mem} (h : AddrRen m m') {size align c c' : Nat} {kind : Kind}
    {live : Live} {u l : Bool} {sp : AddrSpace} {r : Region} {cp : Bool} {p p' : Ptr}
    (h1 : m.alloc size align kind live c u l sp r cp = .ok (p, m1))
    (h1' : m'.alloc size align kind live c' u l sp r cp = .ok (p', m1')) :
    p = p' ∧ AddrRen m1 m1' := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok h1
  obtain ⟨x', -, rfl, rfl⟩ := Mem.alloc_eq_ok h1'
  refine ⟨by rw [h.size], ?_⟩
  unfold AddrRen
  rw [blind_push, blind_push]
  unfold AddrRen at h
  rw [h]
  rfl

/-- `alloc` either succeeds or runs out of memory. -/
theorem alloc_ok_or_oom (m : Mem) (size align : Nat) (kind : Kind) (live : Live) (c : Nat) (u l : Bool)
    (sp : AddrSpace) (r : Region) (cp : Bool) :
    (∃ p m1, m.alloc size align kind live c u l sp r cp = .ok (p, m1)) ∨
      m.alloc size align kind live c u l sp r cp = .error .oom := by
  unfold Mem.alloc
  split
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr rfl

/-- **The simulation step of an allocation**: when one side's allocation succeeds, the other's
(at any answer) runs out of memory, or succeeds with the same pointer and renamed memories. -/
theorem AddrRen.alloc_sim {m m' m1 : Mem} (h : AddrRen m m') {size align c c' : Nat} {kind : Kind}
    {live : Live} {u l : Bool} {sp : AddrSpace} {r : Region} {cp : Bool} {p : Ptr}
    (h1 : m.alloc size align kind live c u l sp r cp = .ok (p, m1)) :
    m'.alloc size align kind live c' u l sp r cp = .error .oom ∨
      ∃ m1', m'.alloc size align kind live c' u l sp r cp = .ok (p, m1') ∧ AddrRen m1 m1' := by
  rcases alloc_ok_or_oom m' size align kind live c' u l sp r cp with ⟨p', m1', h1'⟩ | h1'
  · obtain ⟨rfl, hr⟩ := h.alloc h1 h1'
    exact .inr ⟨m1', h1', hr⟩
  · exact .inl h1'

/-- `allocGlobal` at two placement answers, from renamed memories. -/
theorem AddrRen.allocGlobal_sim {m m' m1 : Mem} (h : AddrRen m m') {size align c c' : Nat}
    {ro u : Bool} {sp : AddrSpace} {r : Region} {p : Ptr}
    (h1 : m.allocGlobal size align ro c u sp r = .ok (p, m1)) :
    m'.allocGlobal size align ro c' u sp r = .error .oom ∨
      ∃ m1', m'.allocGlobal size align ro c' u sp r = .ok (p, m1') ∧ AddrRen m1 m1' :=
  h.alloc_sim h1

/-- `allocFunc` at two placement answers, from renamed memories. -/
theorem AddrRen.allocFunc_sim {m m' m1 : Mem} (h : AddrRen m m') {c c' : Nat} {u l : Bool}
    {p : Ptr} (h1 : m.allocFunc c u l = .ok (p, m1)) :
    m'.allocFunc c' u l = .error .oom ∨
      ∃ m1', m'.allocFunc c' u l = .ok (p, m1') ∧ AddrRen m1 m1' :=
  h.alloc_sim h1

end Equiv.Whole.UBFreeOracleIndepB
