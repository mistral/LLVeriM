import Equiv.Whole.UBFreeOracleIndepBMemOps
import Equiv.Whole.UBFreeOracleIndepARen

/-!
# A weaker `MemJ` (frames, heap and dead blocks allowed)

(B)'s walk invariant `UBFreeOracleIndepB.MemJ A m` (`UBFreeOracleIndepBMem.lean:223`) has four
parts: `MemInv` (the layout invariant `Placed` and **every non-null block alive**), no pointer
fragment outside the argv blocks `A`, **no memory frame owns a block** and **no heap block**. The last
three fail with `alloca` and `malloc`: an `alloca` puts a block in the current frame, a pop
makes it dead (`endAll`), and `malloc` makes a heap block.

**Choice.** `MemJ4 A m` keeps exactly the two address-blind
parts that stay true with a stack and a heap: `Placed` and `noFrag`. It drops `alive`, `noFrame`
and `noHeap`. The two memories are still related block by block by (B)'s `AddrRen` (equal blind
memories: same block table up to the addresses, same contents, same frames), which already
relates frames, heap blocks and dead blocks; no separate region is needed. What `alive` gave (B),
`check_ren`'s `AllAlive`, is now asked of the **accessed pointer only**: it is `VLive`
(`UBFreeOracleIndepARoute.VLive`), which (A)'s invariant `InvOwn4` provides at every register,
through `check_ren_vlive`. `CFAvoid` (`UBFreeOracleIndepBMem.lean:351`) is unchanged: it
keeps registers away from the argv blocks, whose fragments are the addresses no step observes.

* `memJ_iff`: `MemJ A m ↔ MemJ4 A m ∧ AllAlive m ∧ no frame owns a block ∧ NoHeap m`. So with no
  frames, no heap and no dead block, `MemJ4` is `MemJ`; `MemJ.memJ4` is the forward half.
* Transport: `MemJ4.of_ren` (across `AddrRen`, given the renamed memory's own `Placed`),
  `MemJ4.writeBytes`, `MemJ4.maskUnread`, `MemJ4.stack` (any frames and stack counters).
* Leaves at a live pointer (`PLive m p := VLive m (.ptr p)`): `loadU_ren4`, `loadViaU_ren4`,
  `store_ren4`, `storeVia_ren4` (`loadU_ren` .. `storeVia_ren` with `AllAlive m` replaced by
  `PLive m p`), `loadUB_eq_of_memJ4`/`loadViaUB_eq_of_memJ4` (`loadUB_eq_of_memJ` needs only
  `noFrag`), and the leaf statements of (B)'s walk at `J := MemJ4 A ∧ PLive · p`:
  `loadLeaf4 : LoadLeaf4Stmt`, `storeLeaf4 : StoreLeaf4Stmt`.

`UBFreeOracleIndepAMemJExamples`: a memory with a frame that owns a block, a dead block
and a heap block is `MemJ4` and not `MemJ`; and at a memory with a dead block whose range an
alive block has taken, a load through the dead block is `reusedRead` at one layout and succeeds at
the renamed one, so the `PLive` premise of `loadU_ren4` cannot be dropped.
-/

namespace Equiv.Whole.UBFreeOracleIndepAMemJ

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole
open Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepARen

set_option autoImplicit false

/-! ## The invariant -/

/-- **The weaker walk invariant** ((c2)): the layout invariant, and no pointer fragment outside the
argv blocks `A`. Unlike `MemJ`, blocks may be dead, frames may own blocks and heap blocks may
exist. -/
structure MemJ4 (A : List BlockId) (m : Mem) : Prop where
  placed : m.Placed
  noFrag : ∀ b, b ∉ A → ∀ o, NotFrag (m.byteAt b o)

/-- A pointer that is live in `m` (`VLive` of the pointer value): a `.val` pointer into a block that
exists and is not dead, or `poison`; never a pointer without provenance. -/
def PLive (m : Mem) (p : PPtr) : Prop := VLive m (.ptr p)

/-- `MemJ` gives `MemJ4`. -/
theorem MemJ.memJ4 {A : List BlockId} {m : Mem} (hJ : MemJ A m) : MemJ4 A m :=
  ⟨hJ.inv.placed, hJ.noFrag⟩

/-- **`MemJ` is `MemJ4` with every block alive, no frame owning a block and no heap block.** -/
theorem memJ_iff (A : List BlockId) (m : Mem) :
    MemJ A m ↔ MemJ4 A m ∧ AllAlive m ∧ (∀ fr ∈ m.frames, fr.blks = []) ∧ Equiv.Ops.NoHeap m :=
  ⟨fun h => ⟨MemJ.memJ4 h, h.inv.alive, h.noFrame, h.noHeap⟩,
   fun ⟨h4, ha, hf, hh⟩ => ⟨⟨h4.placed, ha⟩, h4.noFrag, hf, hh⟩⟩

/-! ## Transport -/

/-- `MemJ4 A` transfers to a renamed memory that has its own layout invariant. -/
theorem MemJ4.of_ren {A : List BlockId} {m m' : Mem} (h : AddrRen m m') (hJ : MemJ4 A m)
    (hp : m'.Placed) : MemJ4 A m' where
  placed := hp
  noFrag b hb o := by
    have := hJ.noFrag b hb o
    simpa [Mem.byteAt, AddrRen.contents h] using this

/-- A write of bytes none of which is a fragment keeps `MemJ4`. -/
theorem MemJ4.writeBytes {A : List BlockId} {m : Mem} (hJ : MemJ4 A m) (b : BlockId) (o : Nat)
    {bs : List Byte} (hbs : ∀ x ∈ bs, NotFrag x) : MemJ4 A (m.writeBytes b o bs) where
  placed := placed_of_blocks (m := m) rfl rfl hJ.placed
  noFrag b' hb' o' := by
    rw [Mem.byteAt_writeBytes]
    split
    · exact hbs _ (List.getElem_mem _)
    · exact hJ.noFrag b' hb' o'

/-- `maskUnread` (poison writes) keeps `MemJ4`. -/
theorem MemJ4.maskUnread {A : List BlockId} {m : Mem} (hJ : MemJ4 A m) (p : PPtr) (ur : List Nat) :
    MemJ4 A (m.maskUnread p ur) := by
  unfold Mem.maskUnread
  split
  · exact hJ
  · split
    · exact foldl_inv (MemJ4 A) _ (fun m y h => h.writeBytes _ _ (by simp [NotFrag, Byte.poison])) _ _ hJ
    · exact hJ

/-- Any frames and stack counters keep `MemJ4` (no `noFrame` side condition, unlike `MemJ.stack`). -/
theorem MemJ4.stack {A : List BlockId} {m : Mem} (hJ : MemJ4 A m) (fs : List Frame) (u pk : Nat) :
    MemJ4 A { m with frames := fs, used := u, peak := pk } where
  placed := placed_of_blocks (m := m) rfl rfl hJ.placed
  noFrag b hb o := hJ.noFrag b hb o

/-! ## Liveness of the accessed pointer -/

/-- A live `.val` pointer's block, if it exists, is not dead. -/
theorem PLive.notDead {m : Mem} {q : Ptr} (h : PLive m (.val q)) :
    ∀ k, m.meta? q.blk = some k → k.live ≠ .dead := by
  intro k hk
  cases h with
  | ptr _ hl =>
    obtain ⟨k', hk', hl'⟩ := hl
    rw [hk] at hk'
    cases hk'
    exact hl'

/-- Liveness of a pointer reads only the block table. -/
theorem PLive.of_meta {m m1 : Mem} (hb : ∀ b, m1.meta? b = m.meta? b) {p : PPtr} (h : PLive m p) :
    PLive m1 p := by
  cases h with
  | ptr q hl => exact .ptr q (by rw [hb]; exact hl)
  | poison => exact .poison

/-- Liveness is address-blind: it transfers across `AddrRen`. -/
theorem PLive.of_ren {m m' : Mem} (h : AddrRen m m') {p : PPtr} (hp : PLive m p) : PLive m' p := by
  cases hp with
  | poison => exact .poison
  | ptr q hl =>
    obtain ⟨k, hk, hl⟩ := hl
    refine .ptr q ?_
    rcases h.meta?_eq q.blk with ⟨h1, -⟩ | ⟨k0, a, h1, h2⟩
    · rw [h1] at hk; cases hk
    · rw [h1] at hk; cases hk
      exact ⟨_, h2, hl⟩

theorem PLive.writeBytes {m : Mem} {p : PPtr} (h : PLive m p) (b : BlockId) (o : Nat)
    (bs : List Byte) : PLive (m.writeBytes b o bs) p :=
  h.of_meta fun _ => Mem.meta?_writeBytes ..

theorem PLive.maskUnread {m : Mem} {p : PPtr} (h : PLive m p) (p' : PPtr) (ur : List Nat) :
    PLive (m.maskUnread p' ur) p := by
  unfold Mem.maskUnread
  split
  · exact h
  · split
    · exact foldl_inv (fun mm => PLive mm p) _ (fun _ _ h => h.writeBytes _ _ _) _ _ h
    · exact h

/-! ## Leaves at a live pointer -/

/-- **`loadU` is blind at a live pointer** into a block without fragment bytes: `loadU_ren` with
`AllAlive m` replaced by `PLive m p`. -/
theorem loadU_ren4 {m m' : Mem} (h : AddrRen m m') {p : PPtr} (hl : PLive m p) (t : Ty) (a : Nat)
    (hnf : ∀ q, p = .val q → ∀ o, NotFrag (m.byteAt q.blk o)) :
    m'.loadU t p a = m.loadU t p a := by
  cases p with
  | noprov => rfl
  | poison => rfl
  | val q =>
    obtain ⟨ad, hc⟩ := check_ren_notDead h hl.notDead t.storeSize a .read
    simp only [Mem.loadU, Mem.deref, bind, Except.bind, pure, Except.pure]
    split <;> try rfl
    rw [hc]
    cases hk : m.check q t.storeSize a .read with
    | error e => rfl
    | ok k =>
      simp only [Except.map]
      have hb : m'.bytesOf { k with addr := ad } q t.storeSize = m.bytesOf k q t.storeSize := by
        simp only [Mem.bytesOf, h.readBytes]
      rw [hb]
      have hbs : ∀ x ∈ m.bytesOf k q t.storeSize, NotFrag x := by
        intro x hx
        simp only [Mem.bytesOf] at hx
        split at hx
        · simp only [Byte.poisons, List.mem_replicate] at hx
          rw [hx.2]; trivial
        · simp only [Mem.readBytes, List.mem_map] at hx
          obtain ⟨i, -, rfl⟩ := hx
          exact hnf q rfl _
      rw [loadRefusal_congr m'.fixedOf m.fixedOf t hbs]
      simp only [Mem.loadBytes, Mem.resolveByte]
      rw [loadBytesBy_congr t (r₁ := Fixed.resolveByte m'.fixedOf) (r₂ := Fixed.resolveByte m.fixedOf)
        (fun x hx => by rw [resolveByte_notFrag _ (hbs x hx), resolveByte_notFrag _ (hbs x hx)])]

theorem loadViaU_ren4 {m m' : Mem} (h : AddrRen m m') {p : PPtr} (hl : PLive m p) (sp : AccSpace)
    (t : Ty) (a : Nat) (hnf : ∀ q, p = .val q → ∀ o, NotFrag (m.byteAt q.blk o)) :
    m'.loadViaU sp t p a = m.loadViaU sp t p a := by
  unfold Mem.loadViaU
  split
  · exact loadU_ren4 h hl t a hnf
  · rw [spaceCheck_ren h.symm, loadU_ren4 h hl t a hnf]

/-- **`store` is blind at a live pointer**: `store_ren` with `AllAlive m` replaced by `PLive m p`. -/
theorem store_ren4 {m m' : Mem} (h : AddrRen m m') {p : PPtr} (hl : PLive m p) (t : Ty) (v : Val)
    (a : Nat) :
    (∃ e, m.store t p v a = .error e ∧ m'.store t p v a = .error e) ∨
      ∃ m1 m1', m.store t p v a = .ok m1 ∧ m'.store t p v a = .ok m1' ∧ AddrRen m1 m1' := by
  cases p with
  | noprov => exact .inl ⟨_, rfl, rfl⟩
  | poison => exact .inl ⟨_, rfl, rfl⟩
  | val q =>
    obtain ⟨ad, hc⟩ := check_ren_notDead h hl.notDead t.storeSize a .write
    simp only [Mem.store, Mem.deref, bind, Except.bind, pure, Except.pure]
    split
    · split
      · rw [hc]
        cases m.check q t.storeSize a .write with
        | error e => exact .inl ⟨_, rfl, rfl⟩
        | ok k => exact .inr ⟨_, _, rfl, rfl, h.writeBytes _ _ _⟩
      · exact .inl ⟨_, rfl, rfl⟩
    · exact .inl ⟨_, rfl, rfl⟩

theorem storeVia_ren4 {m m' : Mem} (h : AddrRen m m') {p : PPtr} (hl : PLive m p) (sp : AccSpace)
    (t : Ty) (v : Val) (a : Nat) :
    (∃ e, m.storeVia sp t p v a = .error e ∧ m'.storeVia sp t p v a = .error e) ∨
      ∃ m1 m1', m.storeVia sp t p v a = .ok m1 ∧ m'.storeVia sp t p v a = .ok m1' ∧
        AddrRen m1 m1' := by
  unfold Mem.storeVia
  split
  · exact store_ren4 h hl t v a
  · rw [← spaceCheck_ren h]
    cases m.spaceCheck sp p with
    | error e => exact .inl ⟨_, rfl, rfl⟩
    | ok u => exact store_ren4 h hl t v a

theorem notFrag_bytesOf4 {A : List BlockId} {m : Mem} (hJ : MemJ4 A m) (k : BlockMeta) (q : Ptr)
    (n : Nat) (hq : q.blk ∉ A) : ∀ x ∈ m.bytesOf k q n, NotFrag x := by
  intro x hx
  simp only [Mem.bytesOf] at hx
  split at hx
  · exact notFrag_poisons n x hx
  · simp only [Mem.readBytes, List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact hJ.noFrag _ hq _

/-- `loadUB_eq_of_memJ` under `MemJ4`: the address-capture bar refuses nothing outside `A`. -/
theorem loadUB_eq_of_memJ4 {A : List BlockId} {m : Mem} (hJ : MemJ4 A m) {p : PPtr}
    (hp : PAvoid A p) (bar : List (Nat × Nat)) (t : Ty) (a : Nat) :
    m.loadUB bar t p a = m.loadU t p a := by
  apply Mem.loadUB_of_unbarred
  intro q k hd _
  cases p with
  | val q' =>
    simp only [Mem.deref, Except.ok.injEq] at hd
    subst hd
    exact loadAddrBarred_notFrag bar t (notFrag_bytesOf4 hJ k q' _ (hp.1 q' rfl))
  | noprov => simp [Mem.deref] at hd
  | poison => simp [Mem.deref] at hd

theorem loadViaUB_eq_of_memJ4 {A : List BlockId} {m : Mem} (hJ : MemJ4 A m) {p : PPtr}
    (hp : PAvoid A p) (bar : List (Nat × Nat)) (sp : AccSpace) (t : Ty) (a : Nat) :
    m.loadViaUB bar sp t p a = m.loadViaU sp t p a := by
  unfold Mem.loadViaUB Mem.loadViaU
  split <;> simp only [loadUB_eq_of_memJ4 hJ hp]

/-! ## The leaf statements of (B)'s walk under `MemJ4` -/

/-- The walk's memory invariant at an access through `p`: `MemJ4 A` and `p` live. -/
def J4 (A : List BlockId) (p : PPtr) (m : Mem) : Prop := MemJ4 A m ∧ PLive m p

/-- `LoadLeafStmt` (`UBFreeOracleIndepBShares.lean:157`) with `MemJ A` replaced by `J4 A p`. -/
def LoadLeaf4Stmt : Prop :=
  ∀ (A : List BlockId) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) (ur : List Nat),
    Equiv.Corr.memTyL t = true → PAvoid A p →
      ReadBlind (J4 A p) (fun (mm : Mem) => (mm.maskUnread p ur).loadViaU sp t p a) ∧
      ∀ (mm : Mem) v, (mm.maskUnread p ur).loadViaU sp t p a = .ok v → VAvoid A v

/-- `StoreLeafStmt` (`UBFreeOracleIndepBShares.lean:164`) with `MemJ A` replaced by `J4 A p`. -/
def StoreLeaf4Stmt : Prop :=
  ∀ (A : List BlockId) (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat),
    Equiv.Corr.memTyL t = true → PAvoid A p →
      WriteBlind (J4 A p) (fun (mm : Mem) => (mm.storeVia sp t p v a).map fun m1 => ((), m1))

theorem loadLeaf4 : LoadLeaf4Stmt := by
  intro A sp t p a ur ht hp
  refine ⟨?_, ?_⟩
  · intro m m' hr hJ _hJ'
    have hr1 := hr.maskUnread p ur
    have hJ1 := hJ.1.maskUnread p ur
    have hl1 := hJ.2.maskUnread p ur
    show ResRelU Eq ((m.maskUnread p ur).loadViaU sp t p a) ((m'.maskUnread p ur).loadViaU sp t p a)
    rw [loadViaU_ren4 hr1 hl1 sp t a fun q hq o => hJ1.noFrag q.blk (hp.1 q hq) o]
    exact ResRelU.refl _
  · intro mm v hv
    obtain ⟨bs, rfl⟩ := loadViaU_ok_decode hv
    exact vavoid_decode A t ht bs

theorem storeLeaf4 : StoreLeaf4Stmt := by
  intro A sp t p v a ht _hp m m' hr hJ hJ'
  have hJw : ∀ {mm m1 : Mem}, J4 A p mm → mm.storeVia sp t p v a = .ok m1 → J4 A p m1 := by
    intro mm m1 hJm h
    obtain ⟨b, o, rfl⟩ := storeVia_ok_write h
    exact ⟨hJm.1.writeBytes b o (notFrag_encode t ht v), hJm.2.writeBytes b o _⟩
  rcases storeVia_ren4 hr hJ.2 sp t v a with ⟨e, h1, h2⟩ | ⟨m1, m1', h1, h2, hr1⟩
  · exact .inr (.inr (.inl ⟨e, e, by simp [h1, Except.map], by simp [h2, Except.map], OutRel.refl e⟩))
  · exact .inr (.inr (.inr ⟨(), m1, m1', by simp [h1, Except.map], by simp [h2, Except.map], hr1,
      hJw hJ h1, hJw hJ' h2⟩))

/-! ## Rule 6 (proved) -/

namespace UBFreeOracleIndepAMemJExamples

open UBFreeOracleIndepARenExamples

/-- An alive stack block owned by a frame, a dead stack block (a popped alloca) and an alive heap
block, at disjoint addresses. -/
def kS : BlockMeta := { size := 8, align := 1, addr := 16, kind := .stack, live := .alive }
def kH : BlockMeta := { size := 8, align := 1, addr := 64, kind := .heap .malloc, live := .alive }

def mS : Mem :=
  { blocks := #[BlockMeta.null, kS, kD, kH], contents := ∅, frames := [{ blks := [1], usedAt := 0 }] }

theorem mS_meta (b : BlockId) (k : BlockMeta) (h : mS.meta? b = some k) :
    (b = 0 ∧ k = BlockMeta.null) ∨ (b = 1 ∧ k = kS) ∨ (b = 2 ∧ k = kD) ∨ (b = 3 ∧ k = kH) := by
  simp only [mS, Mem.meta?] at h
  match b, h with
  | 0, h => cases h; simp
  | 1, h => cases h; simp
  | 2, h => cases h; simp
  | 3, h => cases h; simp
  | n+4, h => simp at h

theorem placed_mS : mS.Placed where
  null k h := by simp [mS, Mem.meta?] at h; subst h; exact ⟨rfl, rfl⟩
  base b k h hb := by
    rcases mS_meta b k h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hb
    all_goals decide
  disjoint b b' k k' hne h h' hl hl' := by
    rcases mS_meta b k h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases mS_meta b' k' h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | exact absurd rfl hne | (simp [kD] at hl; done) | (simp [kD] at hl'; done) | decide
  marked b k h hb := by
    rcases mS_meta b k h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- **Instance**: `mS` has a frame that owns a block, a dead block and a heap block, and is
`MemJ4`. -/
theorem memJ4_mS (A : List BlockId) : MemJ4 A mS :=
  ⟨placed_mS, fun _ _ _ => by simp [Mem.byteAt, mS, NotFrag, Byte.poison]⟩

/-- ... and is not `MemJ`: each of the three dropped parts fails. -/
theorem not_memJ_mS (A : List BlockId) : ¬ MemJ A mS := by
  intro h
  have := h.noFrame _ (List.mem_singleton_self _)
  simp at this

theorem not_allAlive_mS : ¬ AllAlive mS := by
  intro h
  have := h 2 kD rfl (by decide)
  simp [kD] at this

theorem not_noHeap_mS : ¬ Equiv.Ops.NoHeap mS :=
  fun h => h 3 kH .malloc rfl rfl

/-- **Mutation** (the `PLive` premise of `loadU_ren4`/`store_ren4` is needed): at (c1)'s `mR`
(block 1 dead, block 2 alive over its range) the pointer into the dead block is not live, and a
1-byte load through it is `reusedRead` at `mR` but succeeds at the renamed `mR'`. -/
theorem not_pLive_qD : ¬ PLive mR (.val qD) := not_vLive_qD

/-- The load through the dead block: `reusedRead`'s refusal at `mR`, a value at `mR'`. -/
theorem loadU_qD : (∃ e, mR.loadU (.int 8) (.val qD) 1 = .error e) ∧
    ∃ v, mR'.loadU (.int 8) (.val qD) 1 = .ok v :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem loadU_qD_differs :
    mR'.loadU (.int 8) (.val qD) 1 ≠ mR.loadU (.int 8) (.val qD) 1 := by
  obtain ⟨⟨e, he⟩, ⟨v, hv⟩⟩ := loadU_qD
  rw [he, hv]
  intro h
  cases h

/-- **`loadU_ren4` without `PLive` is false**: at `mR`/`mR'` and `qD`, the renaming holds, the
accessed block has no fragment byte (`mR` has no contents), the pointer is not live, and the
conclusion fails. -/
theorem mutation_loadU_ren4 : AddrRen mR mR' ∧ (∀ o, NotFrag (mR.byteAt qD.blk o)) ∧
    ¬ PLive mR (.val qD) ∧ mR'.loadU (.int 8) (.val qD) 1 ≠ mR.loadU (.int 8) (.val qD) 1 :=
  ⟨ren_mR, fun _ => by simp [Mem.byteAt, mR, NotFrag, Byte.poison], not_pLive_qD, loadU_qD_differs⟩

end UBFreeOracleIndepAMemJExamples

end Equiv.Whole.UBFreeOracleIndepAMemJ
