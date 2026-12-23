import LLVM2Lean.IR.Spec.Modifies

/-!
# Tests for `LLVM2Lean.IR.Spec.Modifies`

Write sets on literals; the cell part of the relation checked on concrete memories (a bounded
executable form of `Mem.WritesOnly`, `writesOnlyB`, which implies it: `writesOnlyB_sound`) after
stores, an `alloca`, `memset` and `memcpy`; its limits (an escape is admitted, the null block's at
the first external call included; a free is not); the laws, the frame lemmas (integer arrays, and
B2's linked list through `PtrChain`), writable destinations whatever they hold (`IntArrU`, on a
started `alloca` that loads poison), the states inside a writing call (`InCallW`, `InCallWR`: a
`ptrtoint` there, noted and marked writes under any caller, a reader that escapes) and the
call-site rule used for a caller's frame.
-/

namespace LLVM2Lean.Tests.IR.Logic.Modifies
open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

/-! ## Write sets -/

#guard WSet.covers [(1, 4, 8)] 1 4
#guard WSet.covers [(1, 4, 8)] 1 11
#guard !WSet.covers [(1, 4, 8)] 1 12
#guard !WSet.covers [(1, 4, 8)] 1 3
#guard !WSet.covers [(1, 4, 8)] 2 5
#guard WSet.covers [(2, 0, 1), (1, 4, 8)] 1 5
#guard !WSet.covers [] 0 0
-- An empty range covers nothing.
#guard !WSet.covers [(1, 4, 0)] 1 4

example : WSet.Sub [(1, 4, 4)] [(1, 0, 16)] :=
  WSet.Sub.single (List.mem_singleton_self _) rfl (by decide) (by decide)

-- Disjointness of one range from another: another block, or byte ranges apart.
example (a b : Ptr) (n l : Nat) (h : a.blk ≠ b.blk) :
    WSet.Avoids [(a.blk, a.off.toNat, n)] b.blk b.off.toNat l :=
  WSet.avoids_single (Or.inl h)

example (b : BlockId) (x n y l : Nat) (h : x + n ≤ y) : WSet.Avoids [(b, x, n)] b y l :=
  WSet.avoids_single (Or.inr (by omega))

/-! ## The cell part on concrete memories -/

/-- `BlockMeta.KeptOrEscaped`, decided. -/
def keptOrEscapedB (k k' : BlockMeta) : Bool := k' == k || k' == { k with escaped := true }

theorem keptOrEscapedB_iff {k k' : BlockMeta} : keptOrEscapedB k k' = true ↔ k.KeptOrEscaped k' := by
  simp [keptOrEscapedB, BlockMeta.KeptOrEscaped]

/-- `Mem.WritesOnly W m m'` checked on the blocks of `m` and the offsets below `bound`. -/
def writesOnlyB (W : WSet) (m m' : Mem) (bound : Nat) : Bool :=
  (List.range m.blocks.size).all fun b =>
    match m.meta? b, m'.meta? b with
    | some k, some k' => keptOrEscapedB k k' &&
        (List.range bound).all fun o => W.covers b o || m'.byteAt b o == m.byteAt b o
    | _, _ => false

/-- **The check is the relation**, given that the bytes from `bound` on are unchanged (so a change
to `Mem.WritesOnly` that the check does not follow breaks this proof, not only the `#guard`s). -/
theorem writesOnlyB_sound {W : WSet} {m m' : Mem} {bound : Nat} (h : writesOnlyB W m m' bound = true)
    (hb : ∀ b o, bound ≤ o → m'.byteAt b o = m.byteAt b o) : Mem.WritesOnly W m m' := by
  have hall : ∀ b k, m.meta? b = some k → ∃ k', m'.meta? b = some k' ∧ keptOrEscapedB k k' = true ∧
      ∀ o, o < bound → W.covers b o = false → m'.byteAt b o = m.byteAt b o := by
    intro b k hk
    have hlt : b < m.blocks.size := (Array.getElem?_eq_some_iff.mp (by simpa [Mem.meta?] using hk)).1
    have := List.all_eq_true.mp h b (List.mem_range.mpr hlt)
    rw [hk] at this
    cases hk' : m'.meta? b with
    | none => simp [hk'] at this
    | some k' =>
      simp only [hk', Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        beq_iff_eq] at this
      refine ⟨k', rfl, this.1, fun o ho hw => ?_⟩
      rcases this.2 o ho with hc | hc
      · rw [hw] at hc; cases hc
      · exact hc
  refine ⟨fun b k hk => ?_, fun b o hs hw => ?_⟩
  · obtain ⟨k', hk', hkb, -⟩ := hall b k hk
    exact ⟨k', hk', keptOrEscapedB_iff.mp hkb⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨-, -, -, hby⟩ := hall b k hk
    by_cases ho : o < bound
    · exact hby o ho hw
    · exact hb b o (by omega)

/-- A 16-byte `alloca` (block 1), then two `i32` stores at offsets 0 and 8: the memory before the
stores and after them. -/
def stored : Except Outcome (Mem × Mem) := do
  let (p, m) ← Mem.empty.pushFrame.alloca 16 4 false 0
  let m₁ ← m.store (.int 32) (.val p) (.int 32 (.val 7)) 4
  let m₂ ← m₁.store (.int 32) (.val (p.add 8)) (.int 32 (.val 9)) 4
  return (m, m₂)

-- The stores write exactly their bytes: `[0, 4)` and `[8, 12)` of block 1.
#guard match stored with | .ok (m, m₂) => writesOnlyB [(1, 0, 4), (1, 8, 4)] m m₂ 16 | _ => false
#guard match stored with | .ok (m, m₂) => writesOnlyB [(1, 0, 12)] m m₂ 16 | _ => false
-- A write set that misses one of them, or the block, is violated.
#guard match stored with | .ok (m, m₂) => !writesOnlyB [(1, 0, 4)] m m₂ 16 | _ => false
#guard match stored with | .ok (m, m₂) => !writesOnlyB [(1, 1, 11)] m m₂ 16 | _ => false
#guard match stored with | .ok (m, m₂) => !writesOnlyB [(2, 0, 16)] m m₂ 16 | _ => false
-- `alloca` writes nothing of the blocks that existed.
#guard match Mem.empty.pushFrame.alloca 16 4 false 0 with
  | .ok (_, m) => writesOnlyB [] Mem.empty.pushFrame m 16
  | _ => false

-- `llvm.memset` of 4 bytes at offset 4 and `llvm.memcpy` of the 8 bytes at offset 8 to offset 0
-- (`Mem.writesOnly_memset`, `Mem.writesOnly_memcpy`) write their destination ranges only; a set
-- that misses a changed byte is violated (the copy changes byte 0 only, 7 to 9: the other bytes
-- it copies are equal to those they replace).
#guard match stored with
  | .ok (_, m₂) => match m₂.memset (.val ⟨1, 4, []⟩) (.val 0) 4 with
    | .ok m₃ => writesOnlyB [(1, 4, 4)] m₂ m₃ 16 && !writesOnlyB [(1, 4, 3)] m₂ m₃ 16
    | _ => false
  | _ => false
#guard match stored with
  | .ok (_, m₂) => match m₂.memcpy (.val ⟨1, 0, []⟩) (.val ⟨1, 8, []⟩) 8 with
    | .ok m₃ => writesOnlyB [(1, 0, 8)] m₂ m₃ 16 && !writesOnlyB [(1, 4, 4)] m₂ m₃ 16
    | _ => false
  | _ => false

/-! ### The limits: an escape is admitted, a free is not -/

/-- A 16-byte `malloc` (block 1), and the memory before and after its `free`. -/
def freed : Except Outcome (Mem × Mem) := do
  let (p, m) ← Mem.empty.malloc .malloc 16 8 true 0
  let m' ← m.free .malloc (.val p)
  return (m, m')

-- A free changes the block's liveness: no write set admits it, the whole block's included.
#guard match freed with | .ok (m, m') => !writesOnlyB [(1, 0, 16)] m m' 16 | _ => false

-- `ptrtoint` marks its block escaped (`Mem.escape`, `StG.expose`): the metadata changes, and every
-- write set admits it, the empty one included.
#guard match stored with
  | .ok (m, _) => writesOnlyB [] m (m.escape 1) 16 && (m.escape 1).meta? 1 != m.meta? 1
  | _ => false

-- The escape step of an environment frame escapes the blocks the environment can name, the null
-- block included (`Addrs.named`, a root of every step), so the first external call of any run
-- changes block 0's metadata; every write set admits it.
#guard match Mem.empty.envEscape (fun _ => true) none [0] [] with
  | .ok m' => writesOnlyB [] Mem.empty m' 16 && m'.isEscaped 0 && !Mem.empty.isEscaped 0
  | _ => false

/-- **A free breaks every modifies clause**, whatever `W` (the documented limit). -/
theorem not_writesOnly_free (W : WSet) (m : Mem) (b : BlockId) (k : BlockMeta)
    (hk : m.meta? b = some k) (hl : k.live ≠ .freed) : ¬ Mem.WritesOnly W m (m.setLive b .freed) := by
  intro h
  obtain ⟨k', hk', e⟩ := h.blocks b k hk
  simp only [Mem.setLive, Mem.meta?_modifyMeta_self, hk, Option.map_some, Option.some.injEq] at hk'
  have := e.live
  rw [← hk'] at this
  exact hl this.symm

/-- **The escape step of an external call is inside every modifies clause** (`Mem.EscExt`). -/
example (W : WSet) (m m' : Mem) (live : Nat → Bool) (lim : Option Nat) (roots scan : List BlockId)
    (h : m.envEscape live lim roots scan = .ok m') : Mem.WritesOnly W m m' :=
  .of_escExt (Mem.escExt_envEscape h) W

/-! ## The laws, on instances -/

-- A callee that writes nothing (`St.Kept`), then one that writes `[(b, 0, 4)]`: together they write
-- only `[(b, 0, 4)]`, so an `int` of the caller at offset 4 or beyond, in block `b` or another,
-- keeps its value.
example (b : BlockId) (q : Ptr) (x : BitVec 32) (s₁ s₂ s₃ : St) (h₁ : St.Kept s₁ s₂)
    (h₂ : St.WritesOnly [(b, 0, 4)] s₂ s₃) (ho : 4 ≤ q.off.toNat)
    (hl : s₁.mem.load (.int 32) (.val q) 4 = .ok (.int 32 (.val x))) :
    s₃.mem.load (.int 32) (.val q) 4 = .ok (.int 32 (.val x)) :=
  (h₁.writesOnly.trans h₂).cells.load_int hl
    (WSet.Avoids.append (.nil _ _ _) (WSet.avoids_single (Or.inr (Or.inl (by omega)))))

-- Two writes to one array, in sequence, write only inside the array.
example (b : BlockId) (s₁ s₂ s₃ : St) (h₁ : St.WritesOnly [(b, 0, 4)] s₁ s₂)
    (h₂ : St.WritesOnly [(b, 4, 4)] s₂ s₃) : St.WritesOnly [(b, 0, 8)] s₁ s₃ :=
  (h₁.trans h₂).mono (WSet.Sub.append_of
    (WSet.Sub.single (List.mem_singleton_self _) rfl (by simp) (by simp))
    (WSet.Sub.single (List.mem_singleton_self _) rfl (by simp) (by simp)))

-- An integer load outside the write set reads the same value, across a store and an escape.
example (m m₁ : Mem) (q r : Ptr) (x y : BitVec 32)
    (hst : m.store (.int 32) (.val r) (.int 32 (.val y)) 4 = .ok m₁)
    (hl : m.load (.int 32) (.val q) 4 = .ok (.int 32 (.val x))) (hd : q.blk ≠ r.blk) :
    (m₁.escape q.blk).load (.int 32) (.val q) 4 = .ok (.int 32 (.val x)) :=
  ((Mem.writesOnly_store hst).trans (Mem.writesOnly_escape m₁ q.blk)).load_int hl
    (WSet.Avoids.append (WSet.avoids_single (Or.inl (Ne.symm hd))) (.nil _ _ _))

-- A pointer load outside the write set reads the same pointer, roots included, across a store
-- into the same block after it, when it is not poison.
example (m m₁ : Mem) (q : Ptr) (v : Val) (y : BitVec 32)
    (hst : m.store (.int 32) (.val (q.add 8)) (.int 32 (.val y)) 4 = .ok m₁)
    (hl : m.load .ptr (.val q) 8 = .ok v) (ho : q.off.toNat + 8 = (q.add 8).off.toNat)
    (hnd : ∀ k, m.meta? q.blk = some k → k.live ≠ .dead) (hv : v ≠ .ptr .poison) :
    m₁.load .ptr (.val q) 8 = .ok v :=
  (Mem.writesOnly_store hst).load_ptr_ok hl (WSet.avoids_single (Or.inr (Or.inr (by
    rw [show Ty.ptr.storeSize = 8 by decide]; omega)))) hnd hv

/-! ## Frames -/

-- An array in another block than the written one keeps its elements.
example (m m' : Mem) (a b : Ptr) (n : Nat) (ys : List (BitVec 32)) (hb : IntArr m 32 4 4 b ys)
    (hW : Mem.WritesOnly [(a.blk, a.off.toNat, n * 4)] m m') (hab : a.blk ≠ b.blk) :
    IntArr m' 32 4 4 b ys :=
  hb.writesOnly hW (by decide) (WSet.avoids_single (Or.inl hab))

-- In the same block, after the written range.
example (m m' : Mem) (a b : Ptr) (n : Nat) (ys : List (BitVec 32)) (hb : IntArrW m 32 4 4 b ys)
    (hW : Mem.WritesOnly [(a.blk, a.off.toNat, n * 4)] m m')
    (hoff : a.off.toNat + n * 4 ≤ b.off.toNat) : IntArrW m' 32 4 4 b ys :=
  hb.writesOnly hW (by decide) (WSet.avoids_single (Or.inr (Or.inl hoff)))

-- An array in another block than a `memcpy`'s destination keeps its elements, even if it is the
-- source.
example (m m' : Mem) (d c : Ptr) (n : Nat) (ys : List (BitVec 32)) (hc : IntArr m 32 4 4 c ys)
    (h : m.memcpy (.val d) (.val c) n = .ok m') (hdc : d.blk ≠ c.blk) : IntArr m' 32 4 4 c ys :=
  hc.writesOnly (Mem.writesOnly_memcpy h) (by decide) (WSet.avoids_single (Or.inl hdc))

-- A callee that runs `ptrtoint` on the caller's array (`StG.expose`) keeps it, with the empty
-- write set: the escape flag is not a fact the array reads.
example (s : St) (c : Ptr) (ys : List (BitVec 32)) (hc : IntArrW s.mem 32 4 4 c ys) :
    IntArrW (s.expose c).mem 32 4 4 c ys :=
  hc.writesOnly (St.writesOnlyR_expose s c).cells (by decide) (.nil _ _ _)

-- The caller's frame across a call that writes only inside `W`.
example (s s' : St) (b : Ptr) (ys : List (BitVec 32)) (W : WSet)
    (h : NoAllocaFrame (IntArrOrNull · 32 4 4 b ys) s) (hk : St.WritesOnly W s s')
    (hd : W.Avoids b.blk b.off.toNat (ys.length * 4)) :
    NoAllocaFrame (IntArrOrNull · 32 4 4 b ys) s' :=
  h.writesOnly (fun h => h.writesOnly hk.cells (by decide) hd) hk

/-! ## Destinations whatever they hold (`IntArrU`) -/

/-- A 16-byte `alloca` that starts dead (`allocaB … true`), then `llvm.lifetime.start` on it: the
stack array an idiomatic C caller passes to a writer. -/
def started : Except Outcome (Ptr × Mem) := do
  let (p, m) ← (Mem.empty.pushFrame).allocaB {} true 16 16 true 0
  let m₁ ← m.lifetime true (.val p)
  return (p, m₁)

-- Each of its four `i32` slots passes a write check (what `IntArrU` asks), yet each loads poison:
-- no `IntArrW` holds there (below).
#guard match started with
  | .ok (p, m) => (List.range 4).all fun i =>
      (match m.check (p.add (i * 4)) 4 4 .write with | .ok _ => true | .error _ => false) &&
      (match m.load (.int 32) (.val (p.add (i * 4))) 4 with
        | .ok (.int 32 .poison) => true | _ => false)
  | _ => false

-- So `IntArrW` fails on it, for every value list: its first element would load defined.
example (m : Mem) (p : Ptr) (y : BitVec 32) (ys : List (BitVec 32))
    (h : m.load (.int 32) (.val p) 4 = .ok (.int 32 .poison)) : ¬ IntArrW m 32 4 4 p (y :: ys) :=
  fun hw => by have := hw.1.load_head; rw [h] at this; cases this

-- A writer filling its destination from the start: two stores grow the written prefix from `[]`
-- (`IntArrU.intArrW_nil`, `IntArrW.store_snoc`), and the slots stay writable (`IntArrU.store`).
example (m m₁ m₂ : Mem) (p : Ptr) (x y : BitVec 32) (hu : IntArrU m 32 4 4 p 2)
    (h₁ : m.store (.int 32) (.val p) (.int 32 (.val x)) 4 = .ok m₁)
    (h₂ : m₁.store (.int 32) (.val (p.add 4)) (.int 32 (.val y)) 4 = .ok m₂) :
    IntArrW m₂ 32 4 4 p [x, y] ∧ IntArrU m₂ 32 4 4 p 2 :=
  have hw₁ := hu.intArrW_nil.store_snoc hu (by decide) (by decide) (x := x)
    (by simpa [Ptr.add_zero] using h₁)
  ⟨hw₁.store_snoc (hu.store h₁) (by simp) (by decide) (by simpa using h₂), (hu.store h₁).store h₂⟩

-- Every store succeeds into a slot (`IntArrU.store_ok`), and a modifies clause keeps the slots
-- writable whatever its write set (`IntArrU.writesOnly`).
example (m m' : Mem) (p : Ptr) (W : WSet) (hu : IntArrU m 32 4 4 p 4) (hW : Mem.WritesOnly W m m')
    (x : BitVec 32) :
    ∃ m'', m'.store (.int 32) (.val (p.add (3 * 4))) (.int 32 (.val x)) 4 = .ok m'' :=
  (hu.writesOnly hW).store_ok (by decide) (by decide) x

-- An initialised array is writable whatever it holds.
example (m : Mem) (p : Ptr) (ys : List (BitVec 32)) (h : IntArrW m 32 4 4 p ys) :
    IntArrU m 32 4 4 p ys.length :=
  .of_intArrW h

/-! ## Linked structures (`PtrChain`) -/

/-- B2's `LSeg` (`LLVM2Lean/Tests/Bench/B2/ListLen.lean`), verbatim: a null-terminated list of `k` nodes. -/
def LSeg' (m : Mem) : PPtr → Nat → Prop
  | p, 0 => p = .val Ptr.null
  | p, k + 1 => ∃ q : Ptr, p = .val q ∧ Room m q 16 ∧
      (∃ ad, m.addrOf q = some ad ∧ ad ≠ 0 ∧ q.tags = []) ∧
      ∃ nx, m.load .ptr (.val (q.add 8)) 8 = .ok (.ptr nx) ∧ LSeg' m nx k

/-- Its node predicate. -/
def LNode (m : Mem) (q : Ptr) : Prop :=
  Room m q 16 ∧ ∃ ad, m.addrOf q = some ad ∧ ad ≠ 0 ∧ q.tags = []

/-- `LSeg` is the chain of `LNode`s through offset 8. -/
theorem LSeg'.chain {m : Mem} : ∀ {p : PPtr} {k : Nat}, LSeg' m p k ↔ PtrChain LNode 8 8 m p k
  | _, 0 => Iff.rfl
  | _, _ + 1 => exists_congr fun _ => and_congr_right fun _ => by
    rw [LNode, and_assoc]
    exact and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ =>
      and_congr_right fun _ => LSeg'.chain

/-- **A list whose nodes are outside the written block is the same list after the call**: the
footprint as a chain of its own (no node in block `b`), joined to the list (`PtrChain.and`), then
framed (`PtrChain.writesOnly`: the links by `load_ptr_ok`, each node's room by `Room.writesOnly`,
its address by `addrOf_eq`). The list's nodes may sit in the written block outside its range too;
this footprint is the simplest. Its nodes are in no dead block, which the call may reuse. -/
theorem LSeg'.writesOnly {m m' : Mem} {b : BlockId} {x n : Nat} {p : PPtr} {k : Nat}
    (h : LSeg' m p k)
    (hf : PtrChain (fun m q => q.blk ≠ b ∧ ∀ k, m.meta? q.blk = some k → k.live ≠ .dead) 8 8 m p k)
    (hW : Mem.WritesOnly [(b, x, n)] m m') : LSeg' m' p k := by
  refine LSeg'.chain.mpr ((LSeg'.chain.mp h).and hf |>.writesOnly hW fun q hq => ?_)
  obtain ⟨⟨hr, ad, had, h0⟩, hb, hnd⟩ := hq
  obtain ⟨kk, hkk, -⟩ := hr.2
  exact ⟨⟨hr.writesOnly hW, ad, by rw [hW.addrOf_eq (by simp [hkk])]; exact had, h0⟩,
    WSet.avoids_single (Or.inl (Ne.symm hb)), hnd⟩

/-! ## Inside a call -/

-- A store into an array argument keeps the state inside a call that writes the array.
example (s₀ s : St) (a : Ptr) (xs : List (BitVec 32)) (i : Nat) (hi : i < xs.length) (x : BitVec 32)
    (m : Mem) (h : InCallW [(a.blk, a.off.toNat, xs.length * 4)] s₀ s)
    (harr : IntArr s.mem 32 4 4 a xs)
    (hst : s.mem.store (.int 32) (.val (a.add (i * 4))) (.int 32 (.val x)) 4 = .ok m) :
    InCallW [(a.blk, a.off.toNat, xs.length * 4)] s₀ (s.setMem m) :=
  h.store hst (harr.sub_elem (by decide) hi (Nat.le_refl _))

-- At a call's entry, a store of an `int` (its `storeSize` is 4 bytes) inside the write set keeps the
-- state inside the call.
example (cfg : SemCfg) (f : FnId) (fa : FnAttrs) (s₀ : St) (a : Ptr) (m : Mem) (x : BitVec 32)
    (hst : (enterSt cfg f fa s₀).mem.store (.int 32) (.val a) (.int 32 (.val x)) 4 = .ok m) :
    InCallW [(a.blk, a.off.toNat, 4)] s₀ ((enterSt cfg f fa s₀).setMem m) :=
  (InCallW.enter cfg f fa _ s₀).store hst (.refl _)

/-- Inside a call that writes `W`, a callee writing inside `W` keeps the caller inside its call,
and the caller's `ret` gives `St.WritesOnly W` to its own caller (`InCallW.exit`: the global part
by `St.GlobAbove.exit`). -/
example (W : WSet) (s₀ s s' : St) (m : Mem) (h : InCallW W s₀ s) (hk : St.WritesOnly W s s')
    (ht : TopFrameEmpty s'.mem) (hp : s'.mem.popFrame = .ok m) :
    St.WritesOnly (W ++ []) s₀
      (((s'.setMem m).setActive (s'.setMem m).active.tail).setActs (s'.setMem m).acts.tail) :=
  ((h.writesOnly hk (.refl W)).exit ht hp).mono (WSet.Sub.append_left W [])

/-- The global part, defined once (`IR/Spec/Call.lean`): inside a call (`St.GlobAbove`), after it
(`St.GlobKept`, which `St.StackKept` extends with the activation ids). -/
example (s₀ s : St) (m : Mem) (h : St.GlobAbove s₀ s) (hp : s.mem.popFrame = .ok m)
    (hk : St.StackKept s₀ s) : St.GlobKept s₀
      (((s.setMem m).setActive (s.setMem m).active.tail).setActs (s.setMem m).acts.tail) ∧
      St.GlobKept s₀ s :=
  ⟨h.exit hp, hk.toGlobKept⟩

-- The result of a call of a `void` function (a writer such as `add_all`) is the unit value.
example (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (checkAttrsAll "call result" [{}, {}] {} .unit) (Q .unit) Q E :=
  Spec.checkAttrsAll_unit _ _ rfl Q E

/-! ## Contracts at call sites -/

/-- **A modifies clause at a call site keeps the caller's facts outside it**
(`spec_of_contract_writes_total` with `IntArr.writesOnly`): a callee writing one `int` at `a`,
called with an array at `c` in another block, leaves the array as it was. -/
example (x : M Ret) (P : SemM.Assn St Event) (R : Ret) (a c : Ptr) (ys : List (BitVec 32))
    (Post : St → Prop)
    (h : ∀ s₀, Triple x (fun o s h => s = s₀ ∧ P o s h)
      (fun r _ s _ => r = R ∧ St.WritesOnly [(a.blk, a.off.toNat, 4)] s₀ s ∧ Post s)
      ((fun _ _ _ => False), DivPost.total))
    (hac : a.blk ≠ c.blk) (EU : Outcome → St → List Event → Prop) :
    Triple x (P ⊓ fun _ s _ => IntArr s.mem 32 4 4 c ys)
      (fun r _ s _ => r = R ∧ IntArr s.mem 32 4 4 c ys) (EU, DivPost.total) :=
  ⟨fun o s hist hp => by
    simp only [meet_apply_3] at hp
    exact (spec_of_contract_writes_total h (fun r _ s _ => r = R ∧ IntArr s.mem 32 4 4 c ys)
      EU).le_wp o s hist (by
        simp only [meet_apply_3]
        exact ⟨hp.1, fun s' _ hw _ => ⟨by trivial, hp.2.writesOnly hw.cells (by decide)
          (WSet.avoids_single (Or.inl hac))⟩⟩)⟩

/-! ## Rooted callees (default `-O1`): `St.WritesOnlyR` and `InCallWR` -/

/-- A rooted callee that writes nothing (`St.KeptR`), then one that writes inside `W`: together
they write inside `[] ++ W`, keep the stack and the ids fresh, and give the old relation. -/
example (W : WSet) (s₁ s₂ s₃ : St) (h₁ : St.KeptR s₁ s₂) (h₂ : St.WritesOnlyR W s₂ s₃)
    (hi : s₁.IdsBelow) :
    St.WritesOnly W s₁ s₃ ∧ s₃.IdsBelow ∧ s₃.untaggedFree = s₁.untaggedFree :=
  have h := (h₁.writesOnlyR.trans h₂).mono (WSet.Sub.append_of (.nil W) (.refl W))
  ⟨h.toWritesOnly, h.idsBelow hi, h.untaggedFree⟩

/-- Inside a caller `f` from `s₀` (`InCallWR`), a rooted call that writes inside the caller's
write set keeps it, and the caller's `ret` gives `St.WritesOnlyR` to its own caller. -/
example (f : FnId) (W : WSet) (s₀ s s' : St) (m : Mem) (h : InCallWR f W s₀ s)
    (hk : St.WritesOnlyR W s s') (ht : TopFrameEmpty s'.mem) (hp : s'.mem.popFrame = .ok m) :
    St.WritesOnlyR (W ++ []) s₀
      (((s'.setMem m).setActive (s'.setMem m).active.tail).setActs (s'.setMem m).acts.tail) :=
  ((h.writesOnlyR hk (.refl W)).exit ht hp).mono (WSet.Sub.append_left W [])

/-- A `ptrtoint` inside a rooted writer (Clang `-O1`'s pointer difference `e - b`: `StG.expose`)
keeps it inside its call, with its write set unchanged, up to its `ret`. -/
example (f : FnId) (W : WSet) (s₀ s : St) (q : Ptr) (m : Mem) (h : InCallWR f W s₀ s)
    (ht : TopFrameEmpty (s.expose q).mem) (hp : (s.expose q).mem.popFrame = .ok m) :
    St.WritesOnlyR W s₀ ((((s.expose q).setMem m).setActive ((s.expose q).setMem m).active.tail).setActs
      ((s.expose q).setMem m).acts.tail) :=
  (h.expose q).exit ht hp

/-- Inside a rooted writer (`InCallWR`): a store inside its write set, and a write its activation
notes (`StG.noteWriteVia`, a `writeonly` parameter), keep it inside the call. -/
example (f : FnId) (W : WSet) (s₀ s : St) (h : InCallWR f W s₀ s) (hu : s₀.untaggedFree = true)
    (m : Mem) (q : Ptr) (x : BitVec 32)
    (hst : s.mem.store (.int 32) (.val q) (.int 32 (.val x)) 4 = .ok m)
    (hW : WSet.Sub [(q.blk, q.off.toNat, (Ty.int 32).storeSize)] W) (ρ : Env) (lvl : Nat) :
    InCallWR f W s₀ ((s.noteWriteVia ρ lvl 4).setMem m) :=
  (h.noteWriteVia hu ρ lvl 4).store (by simpa using hst) hW

/-- **The same under a caller that restricts** (`InCallWR.noteWriteViaR`: the write's `ArgNoteR`
says the caller's activations let it pass, so they note nothing): `copy` under an `-O1` caller. -/
example (f : FnId) (W : WSet) (s₀ s : St) (h : InCallWR f W s₀ s) (i : Nat) (p : Ptr)
    (hn : ArgNoteR i p s) (m : Mem) (x : BitVec 32)
    (hst : s.mem.store (.int 32) (.val p) (.int 32 (.val x)) 4 = .ok m)
    (hW : WSet.Sub [(p.blk, p.off.toNat, (Ty.int 32).storeSize)] W) :
    InCallWR f W s₀ ((s.noteWriteVia ⟨[.ptr (.val p)]⟩ 0 4).setMem m) :=
  (h.noteWriteViaR hn rfl rfl 4).store (by simpa using hst) hW

/-- **A marked write under any caller** (`InCallWR.markWriteVia`: a store through an
`initializes` out-parameter, its `ArgMark` telling the caller's activations let it pass), then the
store itself. -/
example (f : FnId) (W : WSet) (s₀ s : St) (h : InCallWR f W s₀ s) (i : Nat) (p : Ptr)
    (hk : ArgMark i p s) (m : Mem) (x : BitVec 32)
    (hst : s.mem.store (.int 32) (.val p) (.int 32 (.val x)) 4 = .ok m)
    (hW : WSet.Sub [(p.blk, p.off.toNat, (Ty.int 32).storeSize)] W) :
    InCallWR f W s₀ ((s.markWriteVia ⟨[.ptr (.val p)]⟩ 0 4).setMem m) :=
  (h.markWriteVia hk rfl rfl rfl 4).store (by simpa using hst) hW

/-- **A reader that escapes a caller block** (Clang `-O1`'s `span_sum`: `ptrtoint` on its
arguments, `StG.expose`) has no `St.KeptR` contract (the escape flag changes a block's metadata);
its body leaves `InCallKept` for `InCallWR f []` and returns with `St.WritesOnlyR []`, the reader
relation that admits the escape. Its caller's arrays survive it (`IntArr.writesOnly`, `.nil`). -/
example (f : FnId) (s₀ s : St) (q : Ptr) (m : Mem) (c : Ptr) (ys : List (BitVec 32))
    (h : InCallKept f s₀ s) (ht : TopFrameEmpty (s.expose q).mem)
    (hp : (s.expose q).mem.popFrame = .ok m) (hc : IntArr s₀.mem 32 4 4 c ys) :
    let s' := (((s.expose q).setMem m).setActive ((s.expose q).setMem m).active.tail).setActs
      ((s.expose q).setMem m).acts.tail
    St.WritesOnlyR [] s₀ s' ∧ IntArr s'.mem 32 4 4 c ys :=
  have hk := (h.inCallWR.expose q).exit ht hp
  ⟨hk, hc.writesOnly hk.cells (by decide) (.nil _ _ _)⟩

/-- **A call with a modifies clause keeps what the next callee needs of the caller**
(`StG.CallerPasses.writesOnlyR`, from the kind a block keeps, `Mem.WritesOnly.kind`): `add_all`
then `sum` from an `-O1` caller. -/
example (s s' : St) (q : Ptr) (w : Bool) (W : WSet) (k : BlockMeta) (h : s.CallerPasses q w)
    (hk : St.WritesOnlyR W s s') (hq : s.mem.meta? q.blk = some k)
    (hen : s'.addrs.errno = s.addrs.errno) : s'.CallerPasses q w :=
  h.writesOnlyR hk hq

-- A store keeps every block's metadata (`Mem.meta?_store`), so the kind the exemptions read.
example (m m' : Mem) (q : Ptr) (x : BitVec 32) (b : BlockId)
    (h : m.store (.int 32) (.val q) (.int 32 (.val x)) 4 = .ok m') : m'.meta? b = m.meta? b :=
  Mem.meta?_store h b

end LLVM2Lean.Tests.IR.Logic.Modifies
