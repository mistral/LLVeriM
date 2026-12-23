import LLVM2Lean.IR.Memory.Addr
import LLVM2Lean.IR.Value.Int

/-!
# Tests for `LLVM2Lean.IR.Memory.Layout` and `LLVM2Lean.IR.Memory.Addr`

The decoder on concrete inputs, allocation under chosen oracle answers (the answer is the address
when admissible), the `oom` cases (no room; a dead block revived over another), and the address
theorems on instances.
-/

namespace LLVM2Lean.Tests.IR.Memory.Addr
open FVM
open LLVM2Lean.IR

/-! ## The decoder

On a layout with 64-bit addresses (`L64`) and on the memory's (`Mem.layout`, below `2 ^ 47`). -/

/-- A layout whose blocks may reach the end of the 64-bit address space. -/
def L64 : Layout.Cfg := { top := 2 ^ 64, maxAlign := 16 }

-- An admissible answer is the address.
#guard Layout.decode L64 [⟨16, 8⟩] 1 4 4 32 = some 32
-- `0` is never admissible (null): the bump pointer `floor`, rounded up to 16 (`maxAlign`).
#guard Layout.decode L64 [] 1 4 4 0 = some 16
#guard Layout.decode L64 [⟨16, 8⟩] 24 4 4 0 = some 32
#guard Layout.decode L64 [] 1 0 32 0 = some 32
-- Overlapping, misaligned: the bump pointer.
#guard Layout.decode L64 [⟨16, 8⟩] 24 4 4 20 = some 32
#guard Layout.decode L64 [⟨16, 8⟩] 24 4 4 6 = some 32
-- An alignment that does not divide 16: the default is a multiple of both.
#guard Layout.decode L64 [] 1 4 24 0 = some 48
-- Zero-size ranges overlap nothing, on either side.
#guard Layout.decode L64 [⟨16, 0⟩] 1 4 4 16 = some 16
#guard Layout.decode L64 [⟨16, 8⟩] 1 0 4 20 = some 20
-- The one-past address may not wrap (`x + size < 2⁶⁴`).
#guard Layout.decode L64 [] 1 4 1 (2 ^ 64 - 5) = some (2 ^ 64 - 5)
#guard Layout.decode L64 [] 1 4 1 (2 ^ 64 - 4) = some 16
-- Past the bump pointer's reach, the first fit after an occupied range.
#guard Layout.decode L64 [⟨1, 15⟩] (2 ^ 64) 4 4 0 = some 16
-- No admissible address at all: `none` (`oom`).
#guard Layout.decode L64 [⟨1, 2 ^ 64 - 2⟩] 1 1 1 0 = none
-- The memory's layout ends at `2 ^ 47`: the one-past address stays below it.
#guard Layout.decode Mem.layout [] 1 4 1 (2 ^ 47 - 5) = some (2 ^ 47 - 5)
#guard Layout.decode Mem.layout [] 1 4 1 (2 ^ 47 - 4) = some 16
#guard Layout.decode Mem.layout [] 1 4 1 (2 ^ 63) = some 16
#guard Layout.decode Mem.layout [⟨1, 2 ^ 47 - 2⟩] 1 1 1 0 = none

-- The decoder is a partial decoder onto the admissible addresses.
example (occ : List Layout.Range) (floor size align : Nat) :
    PartialDecoder (Layout.decode Mem.layout occ floor size align)
      (Layout.Admissible Mem.layout occ size align) :=
  Layout.decode_partial _ _ _ _ _
-- With an answer for every address, the decoder answers exactly when an address is admissible.
example (occ : List Layout.Range) (floor size align n : Nat) :
    (Layout.decode Mem.layout occ floor size align n).isSome ↔
      ∃ x, Layout.Admissible Mem.layout occ size align x :=
  (Layout.decode_partial _ _ _ _ _).isSome_iff n

/-! ## Allocation under chosen answers -/

def m0 : Mem := Mem.empty.pushFrame

/-- The addresses of two allocas placed by answers `c₁`, `c₂`. -/
def twoAllocas (c₁ c₂ : Nat) : Option (Option (BitVec 64) × Option (BitVec 64)) :=
  (do
    let (p, m) ← m0.alloca 4 4 false c₁
    let (q, m) ← m.alloca 4 4 false c₂
    pure (m.addrOf p, m.addrOf q)).toOption

-- The answer is the address; a second alive block cannot take the same range (bump instead).
#guard twoAllocas 4096 8192 = some (some 4096, some 8192)
#guard twoAllocas 4096 4096 = some (some 4096, some 4112)
-- The zero oracle bump-allocates at 16-byte boundaries.
#guard twoAllocas 0 0 = some (some 16, some 32)

-- A freed block's addresses may be reused.
#guard (do
    let (p, m) ← m0.malloc .malloc 16 16 true 4096
    let m ← m.free .malloc (.val p)
    let (q, m) ← m.malloc .malloc 16 16 true 4096
    pure (m.addrOf q)).toOption = some (some 4096)

-- `realloc` places the new block as if the old one were freed: it may stay in place.
#guard (do
    let (p, m) ← m0.malloc .malloc 16 16 true 4096
    let (q, m) ← m.realloc (.val p) 32 true 4096
    pure (q.blk != p.blk, m.addrOf q)).toOption = some (true, some 4096)

-- Zero-size blocks may share an address (functions, `stacksave` tokens).
#guard (do
    let (f, m) ← m0.allocFunc 64
    let (g, m) ← m.allocFunc 64
    pure (m.addrOf f, m.addrOf g)).toOption = some (some 64, some 64)

-- A block that starts dead may be overlapped; reviving it over an alive block is `oom` (that
-- layout is not admissible for the run). Under the bump pointer there is no clash.
#guard (do
    let (x, m) ← m0.alloca 4 4 true 4096
    let (_, m) ← m.alloca 4 4 false 4096
    m.lifetime true (.val x)) matches .error .oom
#guard (do
    let (x, m) ← m0.alloca 4 4 true 0
    let (_, m) ← m.alloca 4 4 false 0
    m.lifetime true (.val x)) matches .ok _

-- No room left: a block of `2⁶³ - 1` bytes does not fit below the target's top (`2⁴⁷`,
-- `Target.layout`), so the first allocation is already `oom`.
#guard (do
    let (_, m) ← m0.alloca (2 ^ 63 - 1) 1 false 1
    let (_, m) ← m.alloca (2 ^ 63 - 1) 1 false (2 ^ 63)
    m.alloca 1 1 false 0) matches .error .oom
-- A heap block of `2⁶³` bytes or more is still a failure (null), not `oom`.
#guard (m0.malloc .malloc (2 ^ 63) 16 true 0).toOption.map (·.1) = some Ptr.null

/-! ## Overlap by address, and a failed `realloc` -/

-- `memcpy` from a dead block into an alive one two bytes above it: overlapping addresses, UB
-- (`LangRef c46feed:16699-16701`): overlap is judged by address, not block by block.
#guard (do
    let (a, m) ← m0.alloca 8 1 true 4096
    let (b, m) ← m.alloca 8 1 true 4098
    let m ← m.lifetime true (.val b)
    m.memcpy (.val b) (.val a) 8) matches .error (.ub _)
-- Disjoint addresses, and equal ranges, stay defined.
#guard (do
    let (a, m) ← m0.alloca 8 1 true 4096
    let (b, m) ← m.alloca 8 1 true 4104
    let m ← m.lifetime true (.val b)
    m.memcpy (.val b) (.val a) 8) matches .ok _
#guard (do
    let (a, m) ← m0.alloca 8 1 false 0
    m.memcpy (.val a) (.val a) 8) matches .ok _

-- A failed `realloc` (`succeed = false`) returns null and leaves `p` alive and unchanged.
#guard (do
    let (p, m) ← m0.malloc .malloc 4 16 true 0
    let m := m.writeBytes p.blk 0 [.ofBits 7, .ofBits 8, .ofBits 9, .ofBits 10]
    let (q, m') ← m.realloc (.val p) 32 false 0
    pure (q == Ptr.null, m'.liveOf p.blk == Live.alive, m'.readBytes p.blk 0 4 == m.readBytes p.blk 0 4))
  matches .ok (true, true, true)
-- A growing `realloc` copies `min(size, n)` bytes; the tail is poison.
#guard (do
    let (p, m) ← m0.malloc .malloc 2 16 true 0
    let m := m.writeBytes p.blk 0 [.ofBits 7, .ofBits 8]
    let (q, m) ← m.realloc (.val p) 4 true 0
    pure (m.readBytes q.blk 0 4 == [Byte.ofBits 7, Byte.ofBits 8, Byte.poison, Byte.poison],
      m.liveOf p.blk == Live.freed)) matches .ok (true, true)
-- A lifetime marker on an alloca of an outer frame is UB.
#guard (do
    let (a, m) ← m0.alloca 4 4 false 0
    m.pushFrame.lifetime false (.val a)) matches .error (.ub _)

/-! ## The theorems on instances -/

-- The two ends of a 40-byte block are 40 apart, whatever the layout.
example (m : Mem) (b : BlockId) (a₁ a₂ : BitVec 64) (h₁ : m.addrOf ⟨b, 40, []⟩ = some a₁)
    (h₂ : m.addrOf ⟨b, 0, []⟩ = some a₂) : a₁ - a₂ = 40 := by
  simpa using Mem.sub_same_block (p := ⟨b, 40, []⟩) (q := ⟨b, 0, []⟩) rfl h₁ h₂

-- Within a block, the one-past pointer is above every in-bounds pointer.
example (m : Mem) (hw : m.Wf) (b : BlockId) (k : BlockMeta) (hk : m.meta? b = some k)
    (o : BitVec 64) (ho : o.toNat < k.size) :
    k.addr + o < k.addr + BitVec.ofNat 64 k.size := by
  have hs : (BitVec.ofNat 64 k.size).toNat = k.size := by
    have := hw.fits hk
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.size < 2 ^ 64)]
  rw [Mem.lt_same_block (p := ⟨b, o, []⟩) (q := ⟨b, BitVec.ofNat 64 k.size, []⟩) hw rfl hk
    (Nat.le_of_lt ho) (by show (BitVec.ofNat 64 k.size).toNat ≤ k.size; omega)]
  simp only [BitVec.lt_def, hs]; exact ho

-- Two distinct alive blocks never share an in-bounds address.
example (m : Mem) (hw : m.Wf) (p q : Ptr) (k k' : BlockMeta) (hne : p.blk ≠ q.blk)
    (hk : m.meta? p.blk = some k) (hk' : m.meta? q.blk = some k') (hl : k.live = .alive)
    (hl' : k'.live = .alive) (hp : p.off.toNat < k.size) (hq : q.off.toNat < k'.size) :
    m.addrOf p ≠ m.addrOf q := by
  rw [Mem.addrOf_eq hk, Mem.addrOf_eq hk']
  exact fun h => Mem.eq_distinct_alive hw hne hk hk' hl hl' hp hq (Option.some.inj h)

-- An `i32` slot of an 8-aligned block at an offset multiple of 4 is 4-aligned.
example (m : Mem) (hw : m.Wf) (p : Ptr) (k : BlockMeta) (hb : p.blk ≠ 0)
    (hk : m.meta? p.blk = some k) (ha : k.align = 8) (ho : 4 ∣ p.off.toNat)
    (hp : p.off.toNat ≤ k.size) : 4 ∣ (k.addr + p.off).toNat :=
  Mem.aligned_addr hw hb hk (by rw [ha]; decide) (by rw [ha]; decide) ho hp

-- Two answers, opposite orders.
example : Mem.twoBlocks 16 32 = some (16, 32) := Mem.cmp_both_outcomes.1
example : Mem.twoBlocks 32 16 = some (32, 16) := Mem.cmp_both_outcomes.2

-- Every admissible address is reached: the answer `x` itself.
example (m : Mem) (x : Nat) (hx : Layout.Admissible Mem.layout (m.rivals .alive) 4 4 x) :
    m.alloc 4 4 .global .alive x =
      .ok (m.newBlock { size := 4, align := 4, addr := BitVec.ofNat 64 x, kind := .global,
                        live := .alive }) :=
  Mem.alloc_complete (by simpa using hx)

/-! ## The target's address bound (`Target.layout`)

The reported case: a block placed at or above `2 ^ 63` has its address's sign bit set, so
`icmp samesign` of it against a small integer (null, a boxed scalar) is poison, a false positive in
safety proofs. Every layout now keeps blocks below `2 ^ 47` (x86-64 Linux). -/

-- An answer at `2 ^ 63`, or anywhere at or above `2 ^ 47`, is not admissible: the block goes to the
-- bump pointer instead.
#guard (match Mem.empty.malloc .malloc 8 8 true (2 ^ 63) with
  | .ok (p, m) => (m.addrOf p).map (·.toNat < 2 ^ 47)
  | .error _ => none) == some true
#guard (match Mem.empty.malloc .malloc 8 8 true (2 ^ 47) with
  | .ok (p, m) => (m.addrOf p).map (·.toNat)
  | .error _ => none) == some 16
-- Just below the bound the answer is taken, the block and its one-past pointer below it.
#guard (match Mem.empty.malloc .malloc 8 8 true (2 ^ 47 - 16) with
  | .ok (p, m) => (m.addrOf p).map (·.toNat)
  | .error _ => none) == some (2 ^ 47 - 16)
-- A block that cannot fit below the bound is out of memory.
#guard (match Mem.empty.malloc .malloc (2 ^ 47) 16 true 0 with
  | .error .oom => true
  | _ => false)

/-- **No block address has its sign bit set**, in any well-formed memory: `icmp samesign ult` of an
address inside a block (one-past included) and the boxed scalar `3` is never poison. -/
example (m : Mem) (hw : m.Wf) {p : Ptr} {k : BlockMeta} (hk : m.meta? p.blk = some k)
    (hp : p.off.toNat ≤ k.size) :
    ICmpPred.evalBits .ult true (k.addr + p.off) (3#64) ≠ .poison := by
  have h := Mem.Wf.msb_addr hw hk hp
  have h3 : (3#64).msb = false := by decide
  simp [ICmpPred.evalBits, h, h3]

/-! ## The bump-pointer case decides without the alive ranges (`Mem.place`) -/

-- 64 allocations with the all-zero oracle, each at the bump pointer, rounded up to 16.
def bump (n : Nat) : Option (List Nat) := Id.run do
  let mut m := Mem.empty
  let mut out := []
  for _ in [0:n] do
    match m.malloc .malloc 24 8 true 0 with
    | .ok (p, m') =>
      m := m'
      out := out ++ [((m.addrOf p).map (·.toNat)).getD 0]
    | .error _ => return none
  return some out

#guard bump 4 == some [16, 48, 80, 112]
#guard (bump 64).map (·.length) == some 64

-- The mark below the newest block and the high-water mark after three allocations.
#guard (match Mem.empty.malloc .malloc 24 8 true 0 with
  | .ok (_, m) => match m.malloc .malloc 24 8 true 0 with
    | .ok (_, m) => (m.mark, m.hwm)
    | .error _ => (0, 0)
  | .error _ => (0, 0)) == (40, 72)

-- An answer below the high-water mark that overlaps an alive block falls back to the slow path:
-- the first candidate, the bump pointer.
#guard (match Mem.empty.malloc .malloc 24 8 true 0 with
  | .ok (_, m) => match m.malloc .malloc 8 8 true 24 with
    | .ok (p, m) => (m.addrOf p).map (·.toNat)
    | .error _ => none
  | .error _ => none) == some 48

-- Below the mark, a free address is still taken (the slow path finds it admissible).
#guard (match Mem.empty.malloc .malloc 24 8 true 0 with
  | .ok (p, m) => match m.free .malloc (.val p) with
    | .ok m => match m.malloc .malloc 8 8 true 16 with
      | .ok (q, m) => (m.addrOf q).map (·.toNat)
      | .error _ => none
    | .error _ => none
  | .error _ => none) == some 16

/-- **The fast path is the decoder** under the mark's invariant (`Mem.place_eq_decode`). -/
example (m : Mem) (hw : m.Wf) (live : Live) (size align c : Nat) :
    m.place live size align c = Layout.decode Mem.layout (m.rivals live) m.floor size align c :=
  Mem.place_eq_decode hw.placed.marked live size align c

end LLVM2Lean.Tests.IR.Memory.Addr
