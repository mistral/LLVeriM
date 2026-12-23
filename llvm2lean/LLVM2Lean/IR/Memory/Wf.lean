import LLVM2Lean.IR.Memory.Laws

/-!
# The memory invariant (docs: memory, "The memory invariant and its laws")

`Mem.Wf m` is what contracts assume of the initial memory (docs: memory, "The memory invariant and
its laws"):

* `nonnull`: the null block exists, so a fresh block id is never `0` and a successful `malloc` is
  never the null pointer;
* `contents`: every stored byte lies inside an existing block (no stray bytes that a later
  allocation could inherit);
* `owned`: every block a frame owns exists, is a stack block, is not freed, and is no `byval`
  copy (`Fixed.copy`): frames reference live objects only, and the copies, which `freeCopy`
  frees by their mark, are never a frame's;
* `unique`: no block is owned twice, so popping one frame never frees another frame's block;
* `placed`: the layout invariant `Placed` (docs: pointers, "Admissible layouts and address reuse"):
  the null block is at 0, every other block has a base address that passes the static part of
  admissibility (`Layout.Static`), alive blocks are pairwise disjoint, and the mark bounds every
  block but the newest (`Marked`).

`Mem.empty` satisfies it (`Wf.empty`). Which operations preserve it:

* **here**, these operations of `Memory/Mem.lean` that return a memory: `store`, `alloca`,
  `pushFrame`, `popFrame`, `setFrameHidden`, `stacksave`, `stackrestore`, `lifetime`, `malloc`,
  `calloc`, `realloc`, `free`, `memcpy`, `memmove`, `memset`, `allocGlobal`, `allocFunc`,
  `initGlobal`, `escape`, and the `byval`/`dead_on_*` operations `allocCopy`, `poisonFrom`,
  `poisonRange`, `poisonArg`, `setHidden`; under a side condition, the primitives `writeBytes` (inside the block),
  `modifyMeta` (no move, resize, kind or copy-mark change, revival only where vacant), `markCopy`
  and `setLive` to `freed` (a block no frame owns); `setLive` to `dead` and `freeCopy`, which ends a
  block (dead, not freed), hold of any block (`setLive_dead`, `freeCopy`);
* **in `Sem/MemWf.lean`**, because they are defined in modules that import this one
  (`Memory/Budget.lean`, `Sem/Havoc.lean`, `Sem/State.lean`, `Sem/Callback.lean`): the budgeted
  operations (`Wf.charge`, `Wf.allocaB`, `Wf.pushFrameB`), `Wf.escapeVal`, and the environment's
  memory effects (`Wf.envEscape`, `Wf.closeFrom`, `Wf.havocBlock`, `Wf.havocAll`, `Wf.envFrees`,
  `Wf.envApply`, `Wf.envCall`; for `envEffects` as a step runs it, `ST.envEffects_wf` in
  `Sound/Mem.lean` and `wfK_envEffects` in `IR/CallKept/WfCall.lean`);
* **here and in `Sem/MemWf.lean`**, the poison writes of the access policy, under the bound their
  sites give: `Wf.poisonRun` and `Wf.foldl_poisonRun` (the `initializes` runs, inside the block by
  `initializesRuns_le`), `Wf.foldl_poisonAt` and `Wf.foldl_poisonBelow` (the masks); with no hypothesis, `Wf.finalize` (`ParamShadow.finalize`), `Wf.poisonMem`
  (`ParamAttrs.poisonMem`) and `Wf.markEnvFrags`; `Wf.maskUnread` (the `writable` store-back) and
  `Wf.maskCopied` under their masks' bound;
* **in `IR/CallKept/Local.lean`**, as computations that keep it (`WfK`): `poisonInitializes`,
  `finalizeInit`, `exitParams`, `unwindArgs`, `leave`, `checkEnvStep`, `envExcEffects` and module
  initialisation as a whole (`wfK_initModule`); `poisonInits`, the store-back request and
  `maskCopied` under their bounds (`kt_poisonInits_wf`, `kt_storeBack_wf`, `kt_maskCopied_wf`);
* **in `IR/CallKept/Wf{Inst,Intrinsic,Step,Call}.lean`**, every step of the semantics (every
  instruction, intrinsic, built-in and environment step), so a whole call: one started in a
  well-formed memory ends, if it returns or unwinds to its caller, in one (`Module.call_wf`).
-/

namespace LLVM2Lean.IR
open FVM
namespace Mem
open Std

/-- All the blocks the frames own. -/
def owned (m : Mem) : List BlockId := m.frames.flatMap (·.blks)

/-! ## The layout invariant (docs: pointers, "Admissible layouts and address reuse") -/

/-- An alive block's range is occupied. -/
theorem range_mem_occupied {m : Mem} {b : BlockId} {k : BlockMeta} (hk : m.meta? b = some k)
    (hl : k.live = .alive) : k.range ∈ m.occupied := by
  simp only [occupied, List.mem_map, List.mem_filter, Array.mem_toList_iff, decide_eq_true_eq]
  exact ⟨k, ⟨Array.mem_of_getElem? hk, hl⟩, rfl⟩

/-! ## The mark (`Mem.mark`, `Mem.hwm`) -/

/-- **The mark bounds every block but the newest**: each ends at or below `Mem.mark`. -/
def Marked (m : Mem) : Prop :=
  ∀ (b : Nat) k, m.meta? b = some k → b + 1 < m.blocks.size → k.addr.toNat + k.size ≤ m.mark

/-- **No block ends above the high-water mark** (`Mem.hwm`). -/
theorem Marked.le_hwm {m : Mem} (hm : m.Marked) {b : Nat} {k : BlockMeta}
    (hk : m.meta? b = some k) : k.addr.toNat + k.size ≤ m.hwm := by
  have hb : b < m.blocks.size := by
    rcases Nat.lt_or_ge b m.blocks.size with h' | h'
    · exact h'
    · simp [meta?, Array.getElem?_eq_none h'] at hk
  unfold hwm
  by_cases hl : b + 1 < m.blocks.size
  · have h1 := hm b k hk hl
    split
    · exact Nat.le_trans h1 (Nat.le_max_left _ _)
    · exact h1
  · have he : b = m.blocks.size - 1 := by omega
    have hback : m.blocks.back? = some k := by
      rw [Array.back?_eq_getElem?, ← he]; exact hk
    rw [hback]; exact Nat.le_max_right _ _

/-- The ranges a new block must avoid end at or below the high-water mark. -/
theorem Marked.rivals_le {m : Mem} (hm : m.Marked) (live : Live) :
    ∀ r ∈ m.rivals live, r.stop ≤ m.hwm := by
  intro r hr
  unfold rivals at hr
  split at hr
  · simp only [occupied, List.mem_map, List.mem_filter, Array.mem_toList_iff] at hr
    obtain ⟨k, ⟨hk, -⟩, rfl⟩ := hr
    obtain ⟨b, hb, hkb⟩ := Array.mem_iff_getElem.mp hk
    exact hm.le_hwm (b := b) (by simp [meta?, hb, hkb])
  · cases hr

/-- **The fast path is the decoder** (`Mem.place`): with the mark bounding the blocks, the address
of a new block is `Layout.decode`'s, whichever path decides it. -/
theorem place_eq_decode {m : Mem} (hm : m.Marked) (live : Live) (size align c : Nat) :
    m.place live size align c = Layout.decode layout (m.rivals live) m.floor size align c := by
  unfold place
  split
  · rename_i hs
    split
    · rename_i hc; exact (Layout.decode_above_mark (hm.rivals_le live) hs hc).symm
    · rfl
  · rename_i hs
    dsimp only
    split
    · rename_i hf; exact (Layout.decode_first_above_mark (hm.rivals_le live) hs hf.1 hf.2).symm
    · rfl

/-- A placed address is admissible, under `Marked`. -/
theorem place_spec {m : Mem} (hm : m.Marked) {live : Live} {size align c x : Nat}
    (h : m.place live size align c = some x) : Layout.Admissible layout (m.rivals live) size align x :=
  Layout.decode_spec (by rw [← place_eq_decode hm]; exact h)

/-- Changing records without moving or resizing a block keeps `Marked`. -/
theorem Marked.modifyMeta {m : Mem} (hm : m.Marked) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hf : ∀ k, (f k).size = k.size ∧ (f k).addr = k.addr) : (m.modifyMeta b f).Marked := by
  intro b' k h hb'
  rw [meta?_modifyMeta] at h
  simp only [size_modifyMeta] at hb'
  split at h
  · obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [(hf k₀).1, (hf k₀).2]; exact hm b' k₀ hk₀ hb'
  · exact hm b' k h hb'

theorem Marked.setLive {m : Mem} (hm : m.Marked) (b : BlockId) (l : Live) : (m.setLive b l).Marked :=
  hm.modifyMeta b fun _ => ⟨rfl, rfl⟩

/-- **The newest block at or above the mark is vacant** (`Mem.NewestVacant`). -/
theorem Marked.vacant {m : Mem} (hm : m.Marked) {b : Nat} {k : BlockMeta}
    (hk : m.meta? b = some k) (hn : m.NewestVacant b k) (hl : k.live ≠ .alive) : m.Vacant k := by
  obtain ⟨hn1, hn2⟩ := hn
  intro r hr
  simp only [occupied, List.mem_map, List.mem_filter, Array.mem_toList_iff, decide_eq_true_eq] at hr
  obtain ⟨k', ⟨hk', hl'⟩, rfl⟩ := hr
  obtain ⟨b', hb', hkb'⟩ := Array.mem_iff_getElem.mp hk'
  have hne : b' ≠ b := by
    rintro rfl
    have : k' = k := by simpa [meta?, hb', hkb'] using hk
    exact hl (this ▸ hl')
  have h1 : b' + 1 < m.blocks.size := by omega
  have h2 := hm b' k' (by simp [meta?, hb', hkb']) h1
  simp only [Layout.Disjoint, BlockMeta.range, Layout.Range.stop]
  omega

/-- **`lifetime.start`'s test is the vacancy test**, under `Marked`: the newest block at or above
the mark is vacant. -/
theorem Marked.revive_iff {m : Mem} (hm : m.Marked) {b : Nat} {k : BlockMeta}
    (hk : m.meta? b = some k) :
    (k.live = .alive ∨ m.NewestVacant b k ∨ m.Vacant k) ↔ (k.live = .alive ∨ m.Vacant k) := by
  constructor
  · rintro (h | h | h)
    · exact .inl h
    · by_cases hl : k.live = .alive
      · exact .inl hl
      · exact .inr (hm.vacant hk h hl)
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · exact .inr (.inr h)

/-- The layout invariant: the null block is empty at address 0, every other block has a base
address that passes the static part of admissibility (non-null, aligned, its one-past address
below the layout's `top`, `Layout.Static`), and alive blocks are pairwise disjoint, zero-size
blocks overlapping nothing (`Layout.Admissible`; docs: pointers, "Admissible layouts and address
reuse"). -/
structure Placed (m : Mem) : Prop where
  null : ∀ k, m.meta? 0 = some k → k.addr = 0 ∧ k.size = 0
  base : ∀ b k, m.meta? b = some k → b ≠ 0 →
    Layout.Static layout k.size (max k.align 1) k.addr.toNat
  disjoint : ∀ b b' k k', b ≠ b' → m.meta? b = some k → m.meta? b' = some k' →
    k.live = .alive → k'.live = .alive → Layout.Disjoint k.addr.toNat k.size k'.range
  /-- The mark bounds every block but the newest (`Marked`). -/
  marked : m.Marked

namespace Placed
variable {m : Mem}

theorem empty : Mem.empty.Placed where
  null k h := by simp [Mem.empty, meta?, BlockMeta.null] at h; subst h; exact ⟨rfl, rfl⟩
  base b k h hb := by
    simp only [Mem.empty, meta?, List.getElem?_toArray] at h
    match b, h with
    | 0, _ => exact absurd rfl hb
  disjoint b b' k k' hne h h' := by
    simp only [Mem.empty, meta?, List.getElem?_toArray] at h h'
    match b, b', h, h' with
    | 0, 0, _, _ => exact absurd rfl hne
  marked b k _ hb := by have : Mem.empty.blocks.size = 1 := rfl; omega

/-- Updating a block's metadata without moving or resizing it, making it alive only where it is
vacant. -/
theorem modifyMeta (hp : m.Placed) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hf : ∀ k, (f k).size = k.size ∧ (f k).addr = k.addr ∧ (f k).align = k.align)
    (hrev : ∀ k, m.meta? b = some k → (f k).live = .alive → k.live = .alive ∨ m.Vacant k) :
    (m.modifyMeta b f).Placed where
  null k h := by
    rw [meta?_modifyMeta] at h
    split at h
    · rename_i hb; subst hb
      obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨(hf k₀).2.1.trans (hp.null k₀ hk₀).1, (hf k₀).1.trans (hp.null k₀ hk₀).2⟩
    · exact hp.null k h
  base b' k h hb' := by
    rw [meta?_modifyMeta] at h
    split at h
    · obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [(hf k₀).1, (hf k₀).2.1, (hf k₀).2.2]; exact hp.base b' k₀ hk₀ hb'
    · exact hp.base b' k h hb'
  disjoint b₁ b₂ k₁ k₂ hne h₁ h₂ hl₁ hl₂ := by
    rw [meta?_modifyMeta] at h₁ h₂
    split at h₁ <;> split at h₂
    · rename_i e₁ e₂; exact absurd (e₁.symm.trans e₂) hne
    · rename_i e₁ _; subst e₁
      obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp h₁
      rw [(hf k₀).1, (hf k₀).2.1]
      rcases hrev k₀ hk₀ hl₁ with ha | hv
      · exact hp.disjoint _ _ _ _ hne hk₀ h₂ ha hl₂
      · exact hv _ (range_mem_occupied h₂ hl₂)
    · rename_i _ e₂; subst e₂
      obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp h₂
      simp only [BlockMeta.range, (hf k₀).1, (hf k₀).2.1]
      rcases hrev k₀ hk₀ hl₂ with ha | hv
      · exact hp.disjoint _ _ _ _ hne h₁ hk₀ hl₁ ha
      · exact Layout.Disjoint.symm (hv _ (range_mem_occupied h₁ hl₁))
    · exact hp.disjoint _ _ _ _ hne h₁ h₂ hl₁ hl₂
  marked := hp.marked.modifyMeta b fun k => ⟨(hf k).1, (hf k).2.1⟩

/-- The invariant depends only on the blocks and the mark. -/
theorem of_blocks {m' : Mem} (hp : m.Placed) (h : m'.blocks = m.blocks)
    (hk : m'.mark = m.mark := by rfl) : m'.Placed where
  null k hk := hp.null k (by simpa [meta?, h] using hk)
  base b k hk := hp.base b k (by simpa [meta?, h] using hk)
  disjoint b b' k k' hne hk hk' :=
    hp.disjoint b b' k k' hne (by simpa [meta?, h] using hk) (by simpa [meta?, h] using hk')
  marked b k hk' hb := by
    rw [hk]; exact hp.marked b k (by simpa [meta?, h] using hk') (by simpa [h] using hb)

/-- Changing only the lifecycle state, to anything but alive. -/
theorem setLive (hp : m.Placed) (b : BlockId) {l : Live} (hl : l ≠ .alive) :
    (m.setLive b l).Placed :=
  hp.modifyMeta b (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ h => absurd h hl)

theorem freeAll (hp : m.Placed) (bs : List BlockId) : (m.freeAll bs).Placed := by
  induction bs generalizing m with
  | nil => exact hp
  | cons b bs ih => exact ih (hp.setLive b (by decide))

theorem endAll (hp : m.Placed) (bs : List BlockId) : (m.endAll bs).Placed := by
  induction bs generalizing m with
  | nil => exact hp
  | cons b bs ih => exact ih (hp.setLive b (by decide))

/-- A block appended at an address the decoder gave keeps the invariant. -/
theorem push (hp : m.Placed) (hpos : 0 < m.blocks.size) {size align c x : Nat} {kind : Kind}
    {live : Live} {u l : Bool} {sp : AddrSpace} {r : Region} {cp sd : Bool}
    (hx : Layout.decode layout (m.rivals live) m.floor size (max align 1) c = some x) :
    ({ m with blocks := (m.blocks.push
        { size, align, addr := BitVec.ofNat 64 x, kind, space := sp, region := r, unnamed := u,
          label := l, copy := cp, startsDead := sd, live }), mark := m.hwm } : Mem).Placed := by
  have ha := Layout.decode_spec hx
  have hx' : (BitVec.ofNat 64 x).toNat = x := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Layout.decode_lt hx) layout_top_le)]
  refine ⟨fun k h => ?_, fun b k h hb => ?_, fun b₁ b₂ k₁ k₂ hne h₁ h₂ hl₁ hl₂ => ?_,
    fun b k h hb => ?_⟩
  · rw [meta?_push] at h
    split at h
    · rename_i h0; exact absurd h0 (Nat.ne_of_lt hpos)
    · exact hp.null k h
  · rw [meta?_push] at h
    split at h
    · cases h; rw [hx']; exact ha.toStatic
    · exact hp.base b k h hb
  · rw [meta?_push] at h₁ h₂
    have hocc : live = .alive → ∀ b k, m.meta? b = some k → k.live = .alive →
        Layout.Disjoint x size k.range := fun hl b k hk hlk =>
      ha.disjoint _ (by simp only [rivals, hl, ite_true]; exact range_mem_occupied hk hlk)
    split at h₁ <;> split at h₂
    · rename_i e₁ e₂; exact absurd (e₁.trans e₂.symm) hne
    · cases h₁; rw [hx']; exact hocc hl₁ _ _ h₂ hl₂
    · cases h₂
      have := Layout.Disjoint.symm (hocc hl₂ _ _ h₁ hl₁)
      simpa [BlockMeta.range, hx'] using this
    · exact hp.disjoint _ _ _ _ hne h₁ h₂ hl₁ hl₂
  · rw [meta?_push] at h
    simp only [Array.size_push] at hb
    split at h
    · rename_i he; subst he; omega
    · exact hp.marked.le_hwm h

end Placed

/-- The memory invariant. -/
structure Wf (m : Mem) : Prop where
  nonnull : 0 < m.blocks.size
  contents : ∀ b o, (b, o) ∈ m.contents → ∃ k, m.meta? b = some k ∧ o < k.size
  owned : ∀ fr ∈ m.frames, ∀ b ∈ fr.blks,
    ∃ k, m.meta? b = some k ∧ k.kind = .stack ∧ k.live ≠ .freed ∧ k.copy = false
  unique : m.owned.Nodup
  placed : m.Placed

/-! ## The byte store, as membership -/

theorem mem_writeList (c : Contents) (b : BlockId) (o : Nat) (bs : List Byte)
    (k : BlockId × Nat) :
    k ∈ writeList c b o bs ↔ (k.1 = b ∧ o ≤ k.2 ∧ k.2 < o + bs.length) ∨ k ∈ c := by
  rw [ExtTreeMap.mem_iff_isSome_getElem?, getElem?_writeList, ExtTreeMap.mem_iff_isSome_getElem?]
  split
  · rename_i h
    rw [List.getElem?_eq_getElem (by omega)]
    simp [h]
  · rename_i h; simp [h]

theorem mem_eraseRange {c : Contents} {b : BlockId} {o n : Nat}
    {k : BlockId × Nat} (h : k ∈ eraseRange c b o n) : k ∈ c := by
  induction n generalizing c o with
  | zero => exact h
  | succ n ih => exact (ExtTreeMap.mem_erase.mp (ih h)).2

theorem meta?_lt {m : Mem} {b : BlockId} {k : BlockMeta} (h : m.meta? b = some k) :
    b < m.blocks.size := by
  rcases Nat.lt_or_ge b m.blocks.size with h' | h'
  · exact h'
  · simp [meta?, Array.getElem?_eq_none h'] at h

theorem mem_owned {m : Mem} {b : BlockId} : b ∈ m.owned ↔ ∃ fr ∈ m.frames, b ∈ fr.blks := by
  simp [owned]

/-! ## Generic preservation lemmas -/

namespace Wf
variable {m : Mem}

theorem empty : Mem.empty.Wf where
  nonnull := by decide
  contents _ _ h := absurd h ExtTreeMap.not_mem_empty
  owned _ h := by simp [Mem.empty] at h
  unique := List.nodup_nil
  placed := Placed.empty

/-- Writing inside an existing block. -/
theorem writeBytes (hw : m.Wf) {b : BlockId} {o : Nat} {bs : List Byte} {k : BlockMeta}
    (hk : m.meta? b = some k) (hb : o + bs.length ≤ k.size) : (m.writeBytes b o bs).Wf where
  nonnull := hw.nonnull
  contents b' o' h := by
    rcases (mem_writeList _ _ _ _ _).mp h with ⟨rfl, h1, h2⟩ | h
    · exact ⟨k, hk, by simp at h2 ⊢; omega⟩
    · exact hw.contents b' o' h
  owned := hw.owned
  unique := hw.unique
  placed := hw.placed.of_blocks rfl

/-- Changing metadata without moving, resizing or freeing a block or changing its kind, and making
it alive only where it is vacant (`Placed.modifyMeta`). -/
theorem modifyMeta (hw : m.Wf) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hf : ∀ k, (f k).size = k.size ∧ (f k).kind = k.kind ∧ ((f k).live = .freed → k.live = .freed) ∧
      (f k).addr = k.addr ∧ (f k).align = k.align)
    (hrev : ∀ k, m.meta? b = some k → (f k).live = .alive → k.live = .alive ∨ m.Vacant k)
    (hc : ∀ k, (f k).copy = k.copy := by intro _; rfl) :
    (m.modifyMeta b f).Wf where
  nonnull := by simp [hw.nonnull]
  contents b' o' h := by
    obtain ⟨k, hk, ho⟩ := hw.contents b' o' h
    rw [meta?_modifyMeta]
    split
    · exact ⟨f k, by simp [hk], by rw [(hf k).1]; exact ho⟩
    · exact ⟨k, hk, ho⟩
  owned fr hfr b' hb' := by
    obtain ⟨k, hk, hs, hl, hcp⟩ := hw.owned fr hfr b' hb'
    rw [meta?_modifyMeta]
    split
    · exact ⟨f k, by simp [hk], by rw [(hf k).2.1, hs], fun h => hl ((hf k).2.2.1 h), by rw [hc k, hcp]⟩
    · exact ⟨k, hk, hs, hl, hcp⟩
  unique := hw.unique
  placed := hw.placed.modifyMeta b (fun k => ⟨(hf k).1, (hf k).2.2.2.1, (hf k).2.2.2.2⟩) hrev

/-- Freeing a block no frame owns. -/
theorem setLive_freed (hw : m.Wf) {b : BlockId} (hb : b ∉ m.owned) : (m.setLive b .freed).Wf where
  nonnull := by simp [setLive, hw.nonnull]
  contents b' o' h := by
    obtain ⟨k, hk, ho⟩ := hw.contents b' o' h
    simp only [setLive, meta?_modifyMeta]
    split
    · exact ⟨{ k with live := .freed }, by simp [hk], ho⟩
    · exact ⟨k, hk, ho⟩
  owned fr hfr b' hb' := by
    have hne : b ≠ b' := fun h => hb (mem_owned.mpr ⟨fr, hfr, h ▸ hb'⟩)
    simp only [setLive, meta?_modifyMeta_ne _ _ hne]
    exact hw.owned fr hfr b' hb'
  unique := hw.unique
  placed := hw.placed.setLive b (by decide)

/-- Ending a block (dead, not freed), owned or not: an owned block only has to be not freed. -/
theorem setLive_dead (hw : m.Wf) (b : BlockId) : (m.setLive b .dead).Wf :=
  hw.modifyMeta b (fun _ => ⟨rfl, rfl, fun h => by simp at h, rfl, rfl⟩) (fun _ _ h => by simp at h)

/-- Marking a block no frame owns as a `byval` copy. -/
theorem markCopy (hw : m.Wf) {b : BlockId} (hb : b ∉ m.owned) : (m.markCopy b).Wf where
  nonnull := by simp [Mem.markCopy, hw.nonnull]
  contents b' o' h := by
    obtain ⟨k, hk, ho⟩ := hw.contents b' o' h
    simp only [Mem.markCopy, meta?_modifyMeta]
    split
    · exact ⟨{ k with copy := true }, by simp [hk], ho⟩
    · exact ⟨k, hk, ho⟩
  owned fr hfr b' hb' := by
    have hne : b ≠ b' := fun h => hb (mem_owned.mpr ⟨fr, hfr, h ▸ hb'⟩)
    simp only [Mem.markCopy, meta?_modifyMeta_ne _ _ hne]
    exact hw.owned fr hfr b' hb'
  unique := hw.unique
  placed := hw.placed.modifyMeta b (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ _ h => .inl h)

/-- **A block marked as a copy is owned by no frame** (`owned`): what `freeCopy`'s guard, which
reads the mark, tells of the block. -/
theorem not_owned_of_copy (hw : m.Wf) {b : BlockId} (hc : m.copyAt b = true) : b ∉ m.owned :=
  fun ho => by
    obtain ⟨fr, hfr, hb⟩ := mem_owned.mp ho
    obtain ⟨k, hk, -, -, hk'⟩ := hw.owned fr hfr b hb
    simp [copyAt, hk, hk'] at hc

/-- Appending a block that keeps the layout invariant. -/
theorem push (hw : m.Wf) (k : BlockMeta) {mk : Nat}
    (hp : ({ m with blocks := m.blocks.push k, mark := mk } : Mem).Placed) :
    ({ m with blocks := m.blocks.push k, mark := mk } : Mem).Wf where
  nonnull := by simp
  contents b o h := by
    obtain ⟨k', hk, ho⟩ := hw.contents b o h
    exact ⟨k', by simp [meta?, Array.getElem?_push, Nat.ne_of_lt (meta?_lt hk)]; exact hk, ho⟩
  owned fr hfr b hb := by
    obtain ⟨k', hk, hs⟩ := hw.owned fr hfr b hb
    exact ⟨k', by simp [meta?, Array.getElem?_push, Nat.ne_of_lt (meta?_lt hk)]; exact hk, hs⟩
  unique := hw.unique
  placed := hp

/-- A block placed by the oracle's answer (`alloc`). -/
theorem alloc {m' : Mem} {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool} {p : Ptr} (hw : m.Wf)
    (h : m.alloc size align kind live c u l sp r cp = .ok (p, m')) :
    m'.Wf := by
  obtain ⟨x, hx, -, rfl⟩ := alloc_eq_ok h
  rw [place_eq_decode hw.placed.marked] at hx
  exact hw.push _ (hw.placed.push hw.nonnull hx)

/-- A fresh block id is not owned by any frame. -/
theorem size_not_owned (hw : m.Wf) : m.blocks.size ∉ m.owned := fun h => by
  obtain ⟨fr, hfr, hb⟩ := mem_owned.mp h
  obtain ⟨k, hk, -⟩ := hw.owned fr hfr _ hb
  exact Nat.lt_irrefl _ (meta?_lt hk)

end Wf

/-! ## The operations of `Memory/Mem.lean` preserve the invariant -/

namespace Wf
variable {m m' : Mem}

theorem store {t : Ty} {p : PPtr} {v : Val} {a : Nat} (hw : m.Wf) (h : m.store t p v a = .ok m') :
    m'.Wf := by
  obtain ⟨q, k, -, -, -, hc, rfl⟩ := store_eq_ok h
  rw [check_eq_ok_iff] at hc
  exact hw.writeBytes hc.2.1 (by rw [length_encode]; exact hc.2.2.2.2.2.1)

theorem pushFrame (hw : m.Wf) : m.pushFrame.Wf where
  nonnull := hw.nonnull
  contents := hw.contents
  owned fr hfr := by
    simp only [frames_pushFrame, List.mem_cons] at hfr
    rcases hfr with rfl | hfr
    · simp
    · exact hw.owned fr hfr
  unique := hw.unique
  placed := hw.placed.of_blocks rfl

theorem alloca {size align c : Nat} {d : Bool} {p : Ptr} (hw : m.Wf)
    (h : m.alloca size align d c = .ok (p, m')) : m'.Wf := by
  obtain ⟨fr, frs, x, hf, -, hx, rfl, rfl⟩ := alloca_eq_ok h
  rw [place_eq_decode hw.placed.marked] at hx
  have hp := hw.push _ (hw.placed.push (kind := .stack) (u := false) (l := false) (sp := 0)
    (r := .all) (cp := false) (sd := d) hw.nonnull hx)
  have hnew : m.blocks.size ∉ m.owned := hw.size_not_owned
  refine ⟨hp.nonnull, hp.contents, ?_, ?_, hp.placed.of_blocks rfl⟩
  · intro fr' hfr' b hb
    simp only [List.mem_cons] at hfr'
    rcases hfr' with rfl | hfr'
    · simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · refine ⟨{ size, align, addr := BitVec.ofNat 64 x, kind := .stack, startsDead := d,
                  live := if d then .dead else .alive }, by simp [meta?], rfl, ?_⟩
        cases d <;> simp
      · exact hp.owned fr (by simp [hf]) b hb
    · exact hp.owned fr' (by simp [hf, hfr']) b hb
  · have hu := hw.unique
    unfold Mem.owned at hu hnew ⊢
    rw [hf, List.flatMap_cons] at hu hnew
    show (m.blocks.size :: (fr.blks ++ frs.flatMap (·.blks))).Nodup
    exact List.nodup_cons.mpr ⟨hnew, hu⟩

theorem popFrame (hw : m.Wf) (h : m.popFrame = .ok m') : m'.Wf := by
  unfold Mem.popFrame at h
  split at h
  · cases h
  · rename_i fr frs hf
    cases h
    have hu := hw.unique
    unfold Mem.owned at hu
    rw [hf, List.flatMap_cons, List.nodup_append] at hu
    refine ⟨by simp [hw.nonnull], fun b o hb => ?_, fun fr' hfr' b hb => ?_, hu.2.1,
      (hw.placed.endAll fr.blks).of_blocks rfl⟩
    · obtain ⟨k, hk, ho⟩ := hw.contents b o (by simpa using hb)
      refine ⟨_, by show (m.endAll fr.blks).meta? b = _; rw [meta?_endAll, hk]; rfl, ?_⟩
      split <;> exact ho
    · obtain ⟨k, hk, hs, hl⟩ := hw.owned fr' (by simp [hf, hfr']) b hb
      have hnot : b ∉ fr.blks := fun h' =>
        hu.2.2 b h' b (by simp only [List.mem_flatMap]; exact ⟨fr', hfr', hb⟩) rfl
      exact ⟨k, by show (m.endAll fr.blks).meta? b = _; rw [meta?_endAll, hk]; simp [hnot],
        hs, hl⟩

/-- Hiding or revealing a list of blocks. -/
theorem foldl_hidden (bs : List BlockId) (hid : Bool) : ∀ {m : Mem}, m.Wf →
    (bs.foldl (fun m b => m.modifyMeta b fun k => { k with hidden := hid }) m).Wf := by
  induction bs with
  | nil => exact id
  | cons b bs ih =>
    exact fun hw => ih (hw.modifyMeta b (fun _ => ⟨rfl, rfl, id, rfl, rfl⟩) (fun _ _ h => .inl h))

theorem setFrameHidden (hw : m.Wf) (hid : Bool) : (m.setFrameHidden hid).Wf := by
  unfold Mem.setFrameHidden
  split
  · exact hw
  · exact foldl_hidden _ hid hw

theorem escape (hw : m.Wf) (b : BlockId) : (m.escape b).Wf :=
  hw.modifyMeta b (fun _ => ⟨rfl, rfl, id, rfl, rfl⟩) (fun _ _ h => .inl h)

theorem lifetime {start : Bool} {p : PPtr} (hw : m.Wf) (h : m.lifetime start p = .ok m') : m'.Wf := by
  cases p with
  | poison => cases h; exact hw
  | noprov _ => simp [Mem.lifetime, ub] at h
  | val q =>
    obtain ⟨fr, frs, k, -, hk, -, ⟨-, hrev⟩, rfl⟩ := lifetime_eq_ok h
    have hrev : start = true → k.live = .alive ∨ m.Vacant k := fun hs =>
      (hw.placed.marked.revive_iff hk).mp (hrev hs)
    cases start
    · exact hw.modifyMeta q.blk (f := fun k => { k with live := .dead })
        (fun k => ⟨rfl, rfl, (fun h => by cases h), rfl, rfl⟩) (fun _ _ h => by cases h)
    · have hm := hw.modifyMeta q.blk (f := fun k => { k with live := .alive })
        (fun k => ⟨rfl, rfl, (fun h => by cases h), rfl, rfl⟩)
        (fun k' hk' _ => by rw [hk] at hk'; cases hk'; exact hrev rfl)
      exact ⟨hm.nonnull, fun b o hb => hm.contents b o (mem_eraseRange hb), hm.owned, hm.unique,
        hm.placed.of_blocks rfl⟩

theorem free {fam : Fam} {p : PPtr} (hw : m.Wf) (h : m.free fam p = .ok m') : m'.Wf := by
  cases p with
  | poison => simp [Mem.free, ub] at h
  | noprov a =>
    simp only [Mem.free] at h
    split at h
    · cases h; exact hw
    · cases h
  | val q =>
    by_cases hq : q = Ptr.null
    · subst hq; simp at h; subst h; exact hw
    · obtain ⟨k, hk, -, -, hkind, rfl⟩ := free_eq_ok h hq
      refine hw.setLive_freed fun ho => ?_
      obtain ⟨fr, hfr, hb⟩ := mem_owned.mp ho
      obtain ⟨k', hk', hs, -⟩ := hw.owned fr hfr q.blk hb
      rw [hk] at hk'; cases hk'
      rw [hkind] at hs; cases hs

theorem malloc {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr} (hw : m.Wf)
    (h : m.malloc fam size align s c = .ok (p, m')) : m'.Wf := by
  unfold Mem.malloc at h
  split at h
  · cases h; exact hw
  · exact hw.alloc h

theorem calloc {k n c : Nat} {s : Bool} {p : Ptr} (hw : m.Wf) (h : m.calloc k n s c = .ok (p, m')) :
    m'.Wf := by
  simp only [Mem.calloc, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h; exact hw
  · split at h
    · cases h
    · rename_i r hres
      obtain ⟨q, m₁⟩ := r
      have hw₁ := hw.malloc hres
      split at h
      · cases h; exact hw₁
      · rename_i hq
        cases h
        obtain ⟨-, -, ⟨a, hk⟩, -⟩ := malloc_fresh hres hq
        exact hw₁.writeBytes hk (by simp)

theorem allocGlobal {size align c : Nat} {ro u : Bool} {p : Ptr} (hw : m.Wf)
    (h : m.allocGlobal size align ro c u = .ok (p, m')) : m'.Wf := hw.alloc h

theorem allocFunc {c : Nat} {u l : Bool} {p : Ptr} (hw : m.Wf)
    (h : m.allocFunc c u l = .ok (p, m')) : m'.Wf :=
  hw.alloc h

theorem initGlobal {b : BlockId} {t : Ty} {v : Val} (hw : m.Wf) (h : m.initGlobal b t v = .ok m') :
    m'.Wf := by
  unfold Mem.initGlobal at h
  split at h
  · cases h
  split at h
  · rename_i k hk
    split at h
    · rename_i hc
      cases h
      exact hw.writeBytes hk (by rw [length_encodeInit v hc.2, Nat.zero_add]; exact Nat.le_refl _)
    · cases h
  · cases h

@[simp] theorem length_bytesOf (m : Mem) (k : BlockMeta) (p : Ptr) (n : Nat) :
    (m.bytesOf k p n).length = n := by
  unfold bytesOf; split <;> simp

/-- A write that passed the access check of its range. -/
theorem writeBytes_of_check (hw : m.Wf) {p : Ptr} {n a : Nat} {acc : Access} {k : BlockMeta}
    {bs : List Byte} (hc : m.check p n a acc = .ok k) (hl : bs.length = n) :
    (m.writeBytes p.blk p.off.toNat bs).Wf := by
  rw [check_eq_ok_iff] at hc
  exact hw.writeBytes hc.2.1 (by rw [hl]; exact hc.2.2.2.2.2.1)

theorem memcpy {d s : PPtr} {len : Nat} (hw : m.Wf) (h : m.memcpy d s len = .ok m') : m'.Wf := by
  by_cases hl : len = 0
  · simp [Mem.memcpy, hl] at h; subst h; exact hw
  obtain ⟨d, s, rfl, rfl⟩ := memcpy_ok_val h hl
  obtain ⟨ks, kd, -, hd, -, -, rfl⟩ := memcpy_eq_ok h hl
  exact hw.writeBytes_of_check hd (by simp)

theorem memmove {d s : PPtr} {len : Nat} (hw : m.Wf) (h : m.memmove d s len = .ok m') : m'.Wf := by
  by_cases hl : len = 0
  · simp [Mem.memmove, hl] at h; subst h; exact hw
  obtain ⟨d, s, rfl, rfl⟩ := memmove_ok_val h hl
  obtain ⟨ks, kd, -, hd, rfl⟩ := memmove_eq_ok h hl
  exact hw.writeBytes_of_check hd (by simp)

theorem memset {d : PPtr} {v : PVal 8} {len : Nat} (hw : m.Wf) (h : m.memset d v len = .ok m') :
    m'.Wf := by
  by_cases hl : len = 0
  · simp [Mem.memset, hl, pure, Except.pure] at h; subst h; exact hw
  cases d with
  | poison => simp [Mem.memset, hl, deref, ub, bind, Except.bind] at h
  | noprov _ => simp [Mem.memset, hl, deref, bind, Except.bind] at h
  | val d =>
    simp only [Mem.memset, hl, ite_false, deref_val, bind, Except.bind, pure, Except.pure] at h
    cases hd : m.check d len 1 .write with
    | error e => simp [hd] at h
    | ok kd =>
      simp only [hd, Except.ok.injEq] at h
      subst h
      exact hw.writeBytes_of_check hd (by simp)

/-- Changing only the frames' `saves` and `usedAt` bookkeeping. -/
theorem frames_bookkeeping (hw : m.Wf) {fr : Frame} {frs : List Frame} (hf : m.frames = fr :: frs)
    (sv : List (BlockId × Nat)) (u : Nat) :
    ({ m with frames := { fr with saves := sv } :: frs, used := u } : Mem).Wf where
  nonnull := hw.nonnull
  contents := hw.contents
  owned fr' hfr' := by
    simp only [List.mem_cons] at hfr'
    rcases hfr' with rfl | hfr'
    · exact hw.owned fr (by simp [hf])
    · exact hw.owned fr' (by simp [hf, hfr'])
  unique := by
    have := hw.unique
    unfold Mem.owned at this ⊢
    rw [hf] at this
    exact this
  placed := hw.placed.of_blocks rfl

theorem stacksave {c : Nat} {p : Ptr} (hw : m.Wf) (h : m.stacksave c = .ok (p, m')) : m'.Wf := by
  unfold Mem.stacksave at h
  cases ha : m.alloca 0 1 false c with
  | error e => simp [ha, bind, Except.bind] at h
  | ok r =>
    obtain ⟨q, m₁⟩ := r
    have hw₁ := hw.alloca ha
    simp only [ha, bind, Except.bind] at h
    split at h
    · rename_i fr frs hf
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact (hw₁.frames_bookkeeping hf ((q.blk, m.used) :: fr.saves) m₁.used)
    · cases h

theorem stackrestore {tok : PPtr} (hw : m.Wf) (h : m.stackrestore tok = .ok m') : m'.Wf := by
  cases tok with
  | poison => simp [Mem.stackrestore, bind, Except.bind] at h
  | noprov _ => simp [Mem.stackrestore, bind, Except.bind] at h
  | val t =>
    simp only [Mem.stackrestore, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i fr frs hf
      split at h
      · rename_i u i _ _
        simp only [Except.ok.injEq] at h
        subst h
        have hu := hw.unique
        unfold Mem.owned at hu
        rw [hf, List.flatMap_cons, ← List.take_append_drop i fr.blks, List.append_assoc,
          List.nodup_append] at hu
        refine ⟨by simp [hw.nonnull], fun b o hb => ?_, fun fr' hfr' b hb => ?_, ?_,
          (hw.placed.endAll _).of_blocks rfl⟩
        · obtain ⟨k, hk, ho⟩ := hw.contents b o (by simpa using hb)
          refine ⟨_, by show (m.endAll _).meta? b = _; rw [meta?_endAll, hk]; rfl, ?_⟩
          split <;> exact ho
        · have hnot : b ∉ fr.blks.take i := fun h' => by
            simp only [List.mem_cons] at hfr'
            rcases hfr' with rfl | hfr'
            · exact hu.2.2 b h' b (List.mem_append_left _ hb) rfl
            · exact hu.2.2 b h' b (List.mem_append_right _
                (by simp only [List.mem_flatMap]; exact ⟨fr', hfr', hb⟩)) rfl
          have hold : ∃ fr'' ∈ m.frames, b ∈ fr''.blks := by
            simp only [List.mem_cons] at hfr'
            rcases hfr' with rfl | hfr'
            · exact ⟨fr, by simp [hf], List.mem_of_mem_drop hb⟩
            · exact ⟨fr', by simp [hf, hfr'], hb⟩
          obtain ⟨fr'', hfr'', hb''⟩ := hold
          obtain ⟨k, hk, hs, hl⟩ := hw.owned fr'' hfr'' b hb''
          exact ⟨k, by show (m.endAll _).meta? b = _; rw [meta?_endAll, hk]; simp [hnot], hs, hl⟩
        · unfold Mem.owned
          show (fr.blks.drop i ++ frs.flatMap (·.blks)).Nodup
          exact hu.2.1
      · simp at h

theorem realloc {p : PPtr} {n c : Nat} {s : Bool} {r : Ptr} (hw : m.Wf)
    (h : m.realloc p n s c = .ok (r, m')) : m'.Wf := by
  unfold Mem.realloc at h
  by_cases hnull : p = .val Ptr.null ∨ p = .noprov 0
  · simp only [hnull, ite_true, bind, Except.bind] at h
    exact hw.malloc h
  simp only [hnull, ite_false, bind, Except.bind] at h
  cases p with
  | poison => simp at h
  | noprov _ => simp at h
  | val q =>
    simp only [pure, Except.pure] at h
    split at h
    · rename_i k hk
      split at h
      · rename_i hc
        by_cases hn : n = 0
        · simp [hn] at h
        simp only [hn, ite_false] at h
        have hfree : q.blk ∉ m.owned := fun ho => by
          obtain ⟨fr, hfr', hb⟩ := mem_owned.mp ho
          obtain ⟨k', hk', hs', -⟩ := hw.owned fr hfr' q.blk hb
          rw [hk] at hk'; cases hk'
          rw [hc.2.1] at hs'; cases hs'
        have hw₀ := hw.setLive_freed hfree
        split at h
        · cases h
        · rename_i r' hres
          obtain ⟨r₁, m₁⟩ := r'
          have hw₁ := hw₀.malloc hres
          split at h
          · cases h; exact hw
          · rename_i hr
            cases h
            obtain ⟨-, -, ⟨a, hk₁⟩, -⟩ := malloc_fresh hres hr
            exact hw₁.writeBytes hk₁ (by simp only [length_readBytes, Nat.zero_add]; omega)
      · simp at h
    · simp at h

/-! ## `byval` copies and `dead_on_*` poisoning -/

/-- A `byval` copy: a fresh block holding at most its size in bytes. -/
theorem allocCopy {size align c : Nat} {bs : List Byte} {p : Ptr} (hw : m.Wf)
    (hl : bs.length ≤ size) (h : m.allocCopy size align bs c = .ok (p, m')) : m'.Wf := by
  unfold Mem.allocCopy at h
  cases h1 : m.alloc size align .stack .alive c with
  | error e => simp [h1, bind, Except.bind] at h
  | ok pm =>
    obtain ⟨p₁, m₁⟩ := pm
    simp only [h1, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨x, -, hp, hm⟩ := alloc_eq_ok h1
    have hw₁ := hw.alloc h1
    subst hp hm
    have hw₂ := hw₁.markCopy (b := m.blocks.size) hw.size_not_owned
    rw [markCopy_push] at hw₂ ⊢
    exact hw₂.writeBytes
      (k := { size, align, addr := BitVec.ofNat 64 x, kind := .stack, live := .alive, copy := true })
      (by simp [meta?]) (by simpa using hl)

/-- A fresh `byval` copy is owned by no frame. At the free, its mark says the same
(`allocCopy_copyAt`, `not_owned_of_copy`). -/
theorem allocCopy_not_owned {size align c : Nat} {bs : List Byte} {p : Ptr} (hw : m.Wf)
    (h : m.allocCopy size align bs c = .ok (p, m')) : p.blk ∉ m'.owned := by
  obtain ⟨x, -, rfl, rfl⟩ := allocCopy_eq_ok h
  exact hw.size_not_owned

/-- Ending a `byval` copy (dead, not freed, `setLive_dead`). -/
theorem freeCopy {v : Val} (hw : m.Wf) : (m.freeCopy v).Wf := by
  unfold Mem.freeCopy
  split
  · simp only [endAll, List.foldl_cons, List.foldl_nil]
    exact hw.setLive_dead _
  · exact hw

/-- Forgetting bytes keeps every remaining byte inside its block. -/
theorem poisonFrom {b : BlockId} {o : Nat} (hw : m.Wf) : (m.poisonFrom b o).Wf := by
  unfold Mem.poisonFrom
  split
  · exact { nonnull := hw.nonnull, contents := fun b' o' h => hw.contents b' o' (mem_eraseRange h),
            owned := hw.owned, unique := hw.unique, placed := hw.placed.of_blocks rfl }
  · exact hw

/-- Forgetting a range of bytes keeps every remaining byte inside its block. -/
theorem poisonRange {b : BlockId} {o n : Nat} (hw : m.Wf) : (m.poisonRange b o n).Wf :=
  { nonnull := hw.nonnull, contents := fun b' o' h => hw.contents b' o' (mem_eraseRange h),
    owned := hw.owned, unique := hw.unique, placed := hw.placed.of_blocks rfl }

theorem foldl_poisonRange (b : BlockId) :
    ∀ (rs : List (Nat × Nat)) {m : Mem}, m.Wf →
      (rs.foldl (fun m (oc : Nat × Nat) => m.poisonRange b oc.1 oc.2) m).Wf
  | [], _, hw => hw
  | _ :: rs, _, hw => foldl_poisonRange b rs hw.poisonRange

theorem poisonArg {n : Option Nat} {v : Val} (hw : m.Wf) : (m.poisonArg n v).Wf := by
  unfold Mem.poisonArg
  repeat' split
  all_goals first | exact hw | exact hw.poisonFrom | exact foldl_poisonRange _ _ hw

theorem setHidden {b : BlockId} {hid : Bool} (hw : m.Wf) : (m.setHidden b hid).Wf :=
  hw.modifyMeta b (fun _ => ⟨rfl, rfl, id, rfl, rfl⟩) (fun _ _ h => .inl h)

theorem setNoModRef {bs : List BlockId} {v : Bool} (hw : m.Wf) : (m.setNoModRef bs v).Wf := by
  unfold Mem.setNoModRef
  induction bs generalizing m with
  | nil => exact hw
  | cons b bs ih =>
    exact ih (hw.modifyMeta b (fun _ => ⟨rfl, rfl, id, rfl, rfl⟩) (fun _ _ h => .inl h))

/-! ## The poison writes of the access policy

The `initializes` writes and the masks write poison bytes with `writeBytes`, which checks nothing:
each keeps `Wf` when its bytes lie inside the block. The bound is the caller's: here it is a
hypothesis. It is discharged for the `initializes` runs where their offsets are computed
(`initializesRuns_le`, `ivGaps_le`: `Wf.finalize`, `wfK_poisonInitializes`), and for the masks at
the sites that compute them (`IR/Sem/MemWf.lean`'s section on the access
policy's writes lists them). -/

/-- **A run of poison bytes inside a block** (`CReq.poisonRun`, `poisonInitializes`; and the
`initializes` gaps of `ParamShadow.finalize`). -/
theorem poisonRun (hw : m.Wf) {b : BlockId} {o n : Nat} {k : BlockMeta} (hk : m.meta? b = some k)
    (h : o + n ≤ k.size) : (m.writeBytes b o (Byte.poisons n)).Wf :=
  hw.writeBytes hk (by simpa using h)

/-- **Runs of poison bytes inside a block**, one after the other. -/
theorem foldl_poisonRun {b : BlockId} {k : BlockMeta} :
    ∀ (rs : List (Nat × Nat)) {m : Mem}, m.Wf → m.meta? b = some k →
      (∀ r ∈ rs, r.1 + r.2 ≤ k.size) →
      (rs.foldl (fun m (oc : Nat × Nat) => m.writeBytes b oc.1 (Byte.poisons oc.2)) m).Wf
  | [], _, hw, _, _ => hw
  | (o, n) :: rs, _, hw, hk, hr =>
    foldl_poisonRun rs (hw.poisonRun hk (hr (o, n) (List.mem_cons_self ..)))
      (by rw [meta?_writeBytes]; exact hk) fun r h => hr r (List.mem_cons_of_mem _ h)

/-- **Poison bytes at listed offsets of a block, each inside it** (`Mem.maskUnread`'s write, the
`writable` store-back). -/
theorem foldl_poisonAt {b : BlockId} {k : BlockMeta} :
    ∀ (offs : List Nat) {m : Mem}, m.Wf → m.meta? b = some k → (∀ y ∈ offs, y < k.size) →
      (offs.foldl (fun m y => m.writeBytes b y [Byte.poison]) m).Wf
  | [], _, hw, _, _ => hw
  | y :: offs, _, hw, hk, hy =>
    foldl_poisonAt offs (hw.writeBytes hk (by simp only [List.length_singleton]; exact hy y (List.mem_cons_self ..)))
      (by rw [meta?_writeBytes]; exact hk) fun z h => hy z (List.mem_cons_of_mem _ h)

/-- **Poison bytes at the listed offsets below `size`, for `size` at most the block's**
(`CReq.poisonAt`). -/
theorem foldl_poisonBelow {b : BlockId} {k : BlockMeta} {size : Nat} (hs : size ≤ k.size) :
    ∀ (offs : List Nat) {m : Mem}, m.Wf → m.meta? b = some k →
      (offs.foldl (fun m y => if y < size then m.writeBytes b y [Byte.poison] else m) m).Wf
  | [], _, hw, _ => hw
  | y :: offs, _, hw, hk => by
    simp only [List.foldl_cons]
    refine foldl_poisonBelow hs offs ?_ ?_
    · split
      · exact hw.writeBytes hk (by simp; omega)
      · exact hw
    · split
      · rw [meta?_writeBytes]; exact hk
      · exact hk

end Wf

/-- **An `initializes` run lies inside the block** (`initializesRuns`): each run `(o, n)` ends at or
below `size`, so a write of it keeps `Mem.Wf` (`Wf.poisonRun`). -/
theorem _root_.LLVM2Lean.IR.initializesRuns_le {size st len : Nat} {r : Nat × Nat}
    (h : r ∈ initializesRuns size st len) : r.1 + r.2 ≤ size := by
  unfold initializesRuns at h
  obtain ⟨sh, -, hsh⟩ := List.mem_filterMap.mp h
  dsimp only at hsh
  split at hsh
  · cases hsh; dsimp only; omega
  · cases hsh

end Mem
end LLVM2Lean.IR
