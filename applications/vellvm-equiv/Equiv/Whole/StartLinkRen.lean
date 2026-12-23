import LLVM2Lean.IR.Memory

/-!
# The block renaming of the start link

The start link's simulation (`StartLinkRel`) relates a run of the unlinked module `m` to a run of
the linked module `lm = Start.link m`. The two runs place their blocks independently: no
address is paired (option (4), the address-free relation). The block ids differ: `initModule lm` makes more blocks
than `initModule m`, namely the extra globals of the link (errno, the C library's state,
`environ`), the start function, the start declarations and their labels. So every unlinked block `b` is the linked block `ren b`, for a
strictly monotone piecewise shift `ren` (`Cut.ren` in `StartLinkRel`). The linked blocks that are
no image are the **extras** (`extra`). They are alive, not heap blocks, and in no frame.

This is an **exact renaming**, not FVM's `MemRel` (`IR/Refine/Mem.lean`): `ObsSame` needs the same
end on both sides, so a linked value is the unlinked one with its block ids renamed (`renVal`),
and a linked byte is the renamed unlinked byte (`renByte`), poison for poison.

* `renPtr`, `renStamp`, `renPPtr`, `renByte`, `renVal`, `renFrame`: the renaming of each kind of
  value that holds block ids. `Root` holds none, so a pointer's tags are kept.
* `MemRen ren δ extra Z mU mL`: the linked memory `mL` is the unlinked memory `mU` renamed, plus
  the extras, with the start frame at the bottom of the stack (`δ` stack bytes more). `Z` lists the
  **exception cells**: argv's null terminator, which the unlinked setup writes as 8 zero data
  bytes (`argvSetupL`) and the start link as the null pointer's 8 fragments (`Start.startVec`).
  A load that reads a cell of `Z` is `StartLinkRel`'s obligation; the memory laws assume none.
* **Address-free** (option (4)): the renamed records are equal but for
  the address (`AddrRel`, `MemRen.meta`). This is sound for **F4 only**, whose programs cannot
  observe an address; every law that reads an address takes a premise that makes the read
  address-independent on each side: the reuse verdict (`check`'s reuse rule, equal when the block is
  not dead, `reused_of_rel_not_dead`), no fragment read as an integer (`NoFrag`, a load's fragment
  resolution), no address overlap on each side (`memcpy`, from that side's own `Mem.Placed`), and
  each side's own placement (`alloc`).

The memory laws (`check`, `load`, `store`, `free`, `memcpy`/`memmove`/`memset`,
`alloc`/`alloca`/`malloc`) follow in this file, each as `opL = (opU).map ren`.
-/

namespace Equiv.Whole.StartLinkRen

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-! ## The renaming of values -/

/-- A pointer into block `ren p.blk`, at the same offset, with the same roots (`Root` holds no
block id). -/
def renPtr (ren : BlockId → BlockId) (p : Ptr) : Ptr := { p with blk := ren p.blk }

/-- An `inttoptr` stamp with its exposed blocks renamed; the address is kept. -/
def renStamp (ren : BlockId → BlockId) (st : I2PStamp) : I2PStamp :=
  { st with exposed := st.exposed.map ren }

/-- A pointer value renamed: a provenance pointer by `renPtr`; an address without provenance keeps
its address, and its resolved pointer and stamp are renamed; poison is poison. -/
def renPPtr (ren : BlockId → BlockId) : PPtr → PPtr
  | .val p => .val (renPtr ren p)
  | .noprov a res sole st => .noprov a (res.map (renPtr ren)) sole (st.map (renStamp ren))
  | .poison => .poison

/-- A byte renamed: a pointer fragment by `renPtr`; data and unspecified bytes are kept. -/
def renByte (ren : BlockId → BlockId) : Byte → Byte
  | .frag p i as => .frag (renPtr ren p) i as
  | b => b

/-- A value renamed: its pointer leaves by `renPPtr`, its byte-type leaves by `renByte`. -/
def renVal (ren : BlockId → BlockId) : Val → Val
  | .int w v => .int w v
  | .ptr p => .ptr (renPPtr ren p)
  | .byte bs => .byte (bs.map (renByte ren))
  | .vec vs => .vec (vs.attach.map fun ⟨v, _⟩ => renVal ren v)
  | .agg vs => .agg (vs.attach.map fun ⟨v, _⟩ => renVal ren v)
  | .unit => .unit

/-- A frame renamed: its blocks by `ren`, and its stack marks (`usedAt`, the `stacksave` marks)
raised by the start frame's `δ` bytes. -/
def renFrame (ren : BlockId → BlockId) (δ : Nat) (fr : Frame) : Frame where
  blks := fr.blks.map ren
  usedAt := fr.usedAt + δ
  saves := fr.saves.map fun x => (ren x.1, x.2 + δ)

/-! ## The memory relation -/

/-- **Two block records equal but for the address**: the linked record `kL` of an unlinked block
`k` (`MemRen.meta`). -/
def AddrRel (k kL : BlockMeta) : Prop := { kL with addr := k.addr } = k

theorem AddrRel.rfl' (k : BlockMeta) : AddrRel k k := rfl

/-- **Two results related on success, equal on failure** (`check` on both sides, `AddrRel`). -/
def ExRel {ε α β : Type} (R : α → β → Prop) : Except ε α → Except ε β → Prop
  | .error e, .error e' => e = e'
  | .ok a, .ok b => R a b
  | _, _ => False

/-- **The linked memory is the unlinked one renamed, plus the extras** (module docstring).

* `ren` is strictly monotone with `ren 0 = 0`, and the next unlinked block is renamed to the next
  linked block (`next`): the extras all come before the run's blocks.
* **Address-free**: every renamed pair of block records is equal
  but for the address (`meta`, `AddrRel`), a block that does not exist included (`Option.Rel`). The
  two runs place their blocks independently; no address is paired.
* Bytes are renamed outside the exception cells `Z` (`bytes`); a cell of `Z` holds a zero data
  byte on the unlinked side and a fragment of the null pointer on the linked side (`zcell`).
* The written-cell keys agree everywhere (`keys`, unconditional: a `Z` cell is written on both
  sides). `byteAt` reads an absent key as poison, so `bytes` cannot see a key; `Mem.uninitAt`
  (CStr.lean:19) reads it (`readCStr`'s UB message), hence this field.
* Every linked block is an image or an extra (`cover`); an extra is no image (`extra_img`), is
  alive and no heap block (`extra_alive`), and lies in no frame (`extra_frame`).
* No layout fact is paired: each side carries its own `Mem.Placed` (the linked one from its
  well-formedness, the unlinked one from `MemPre`), outside this relation.
* The stack: the linked frames are the renamed unlinked ones above one start frame, which owns no
  block (the start function has no `alloca`); `used` is
  `δ` more, `peak` at least `δ` more; the `byval` copies are renamed, one frame deeper.
* The condition queues and joins are equal (both empty on F4..F6, which has no threads). -/
structure MemRen (ren : BlockId → BlockId) (δ : Nat) (extra : BlockId → Prop)
    (Z : List (BlockId × Nat)) (mU mL : Mem) : Prop where
  ren_zero : ren 0 = 0
  ren_mono : ∀ a b, a < b → ren a < ren b
  next : ren mU.blocks.size = mL.blocks.size
  «meta» : ∀ b, Option.Rel AddrRel (mU.meta? b) (mL.meta? (ren b))
  bytes : ∀ b o, (b, o) ∉ Z → mL.byteAt (ren b) o = renByte ren (mU.byteAt b o)
  zcell : ∀ b o, (b, o) ∈ Z →
    mU.byteAt b o = Byte.ofBits 0 ∧ ∃ i, mL.byteAt (ren b) o = .frag Ptr.null i 0
  keys : ∀ b o, mL.contents.contains (ren b, o) = mU.contents.contains (b, o)
  cover : ∀ b', b' < mL.blocks.size → (∃ b, b < mU.blocks.size ∧ ren b = b') ∨ extra b'
  extra_img : ∀ b b', extra b' → ren b ≠ b'
  extra_alive : ∀ b', extra b' →
    ∃ k, mL.meta? b' = some k ∧ k.live = .alive ∧ ∀ f, k.kind ≠ .heap f
  extra_frame : ∀ fr ∈ mL.frames, ∀ b' ∈ fr.blks, ¬ extra b'
  frames : ∃ sf : Frame, sf.blks = [] ∧ sf.saves = [] ∧
    mL.frames = mU.frames.map (renFrame ren δ) ++ [sf]
  used : mL.used = mU.used + δ
  peak : mU.peak + δ ≤ mL.peak
  copies : mL.copies = mU.copies.map fun x => (x.1 + 1, ren x.2)
  queues : mL.queues = mU.queues
  joins : mL.joins = mU.joins

/-! ## First facts -/

section
variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

theorem MemRen.ren_inj (h : MemRen ren δ extra Z mU mL) {a b : BlockId} (e : ren a = ren b) :
    a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · exact absurd e (Nat.ne_of_lt (h.ren_mono _ _ hab))
  · exact hab
  · exact absurd e.symm (Nat.ne_of_lt (h.ren_mono _ _ hab))

theorem MemRen.ren_eq_zero (h : MemRen ren δ extra Z mU mL) {b : BlockId} :
    ren b = 0 ↔ b = 0 :=
  ⟨fun e => h.ren_inj (e.trans h.ren_zero.symm), fun e => e ▸ h.ren_zero⟩

end

@[simp] theorem renPtr_blk (ren : BlockId → BlockId) (p : Ptr) : (renPtr ren p).blk = ren p.blk :=
  rfl
@[simp] theorem renPtr_off (ren : BlockId → BlockId) (p : Ptr) : (renPtr ren p).off = p.off := rfl
@[simp] theorem renPtr_tags (ren : BlockId → BlockId) (p : Ptr) : (renPtr ren p).tags = p.tags :=
  rfl

theorem renPtr_null {ren : BlockId → BlockId} (h : ren 0 = 0) : renPtr ren Ptr.null = Ptr.null := by
  simp [renPtr, Ptr.null, h]

@[simp] theorem renByte_poison (ren : BlockId → BlockId) : renByte ren Byte.poison = Byte.poison :=
  rfl
@[simp] theorem renByte_bits (ren : BlockId → BlockId) (v pm : BitVec 8) :
    renByte ren (.bits v pm) = .bits v pm := rfl

/-! ## Occupancy and the reuse rule -/

theorem lt_size_of_meta {m : Mem} {b : BlockId} {k : BlockMeta} (hk : m.meta? b = some k) :
    b < m.blocks.size := by
  have := congrArg Option.isSome hk
  simpa [Mem.meta?] using this

theorem mem_blocks_iff {m : Mem} {k : BlockMeta} :
    k ∈ m.blocks.toList ↔ ∃ b, m.meta? b = some k := by
  simp only [Array.mem_toList_iff, Mem.meta?, Array.mem_iff_getElem?]

theorem mem_occupied_iff {m : Mem} {r : Layout.Range} :
    r ∈ m.occupied ↔ ∃ b k, m.meta? b = some k ∧ k.live = .alive ∧ k.range = r := by
  simp only [Mem.occupied, List.mem_map, List.mem_filter, mem_blocks_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨⟨b, hb⟩, hl⟩, rfl⟩; exact ⟨b, k, hb, hl, rfl⟩
  · rintro ⟨b, k, hb, hl, rfl⟩; exact ⟨k, ⟨⟨b, hb⟩, hl⟩, rfl⟩

section
variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

/-- **A block's records on both sides**: both absent, or present and equal but for the address
(`AddrRel`). -/
theorem MemRen.meta_rel (h : MemRen ren δ extra Z mU mL) (b : BlockId) :
    (mU.meta? b = none ∧ mL.meta? (ren b) = none) ∨
      ∃ k kL, mU.meta? b = some k ∧ mL.meta? (ren b) = some kL ∧ AddrRel k kL := by
  have hm := h.meta b
  generalize mU.meta? b = oU at hm ⊢
  generalize mL.meta? (ren b) = oL at hm ⊢
  cases hm with
  | none => exact .inl ⟨rfl, rfl⟩
  | some hk => exact .inr ⟨_, _, rfl, rfl, hk⟩

theorem AddrRel.eq {k kL : BlockMeta} (h : AddrRel k kL) : k = { kL with addr := k.addr } :=
  (show { kL with addr := k.addr } = k from h).symm
theorem AddrRel.live {k kL : BlockMeta} (h : AddrRel k kL) : kL.live = k.live := by
  rw [h.eq]
theorem AddrRel.size {k kL : BlockMeta} (h : AddrRel k kL) : kL.size = k.size := by
  rw [h.eq]
theorem AddrRel.kind {k kL : BlockMeta} (h : AddrRel k kL) : kL.kind = k.kind := by
  rw [h.eq]

/-- **A linked alive range is a renamed unlinked block's, or an extra's.** -/
theorem MemRen.occupied_cases (h : MemRen ren δ extra Z mU mL) {r : Layout.Range}
    (hr : r ∈ mL.occupied) :
    (∃ b k kL, mU.meta? b = some k ∧ mL.meta? (ren b) = some kL ∧ AddrRel k kL ∧
        k.live = .alive ∧ kL.range = r) ∨
      ∃ b' k', extra b' ∧ mL.meta? b' = some k' ∧ k'.range = r := by
  obtain ⟨b', kL, hb', hl, rfl⟩ := mem_occupied_iff.mp hr
  rcases h.cover b' (lt_size_of_meta hb') with ⟨b, -, rfl⟩ | hx
  · rcases h.meta_rel b with ⟨-, h2⟩ | ⟨k, kL', h1, h2, hk⟩
    · rw [h2] at hb'; cases hb'
    · rw [h2] at hb'; cases hb'
      exact .inl ⟨b, k, kL, h1, h2, hk, hk.live ▸ hl, rfl⟩
  · exact .inr ⟨b', kL, hx, hb', rfl⟩

/-- **The reuse rule agrees on a block that is not dead**: it is false on both sides. -/
theorem reused_of_rel_not_dead {mU mL : Mem} {k kL : BlockMeta} (hk : AddrRel k kL)
    (hd : k.live ≠ .dead) : mL.reused kL = mU.reused k := by
  rw [Mem.reused_of_live_ne hd, Mem.reused_of_live_ne (hk.live ▸ hd)]

/-- The zero-size access rules read a pointer's offset and roots only. -/
theorem checkZero_ren (ren : BlockId → BlockId) (k : Fixed) (l : Mem.Liveness) (p : Ptr) (a : Nat)
    (acc : Mem.Access) : Mem.checkZero k l (renPtr ren p) a acc = Mem.checkZero k l p a acc := by
  rfl

/-- The zero-size access rules read no address. -/
theorem checkZero_addr (k : Fixed) (x : BitVec 64) (l : Mem.Liveness) (p : Ptr) (a : Nat)
    (acc : Mem.Access) : Mem.checkZero { k with addr := x } l p a acc = Mem.checkZero k l p a acc := by
  rfl

/-- **Access checks agree** on renamed pointers, up to the block's address (`AddrRel`): the same
rules on the same fields, given the same reuse verdict `hre` (`reused_of_rel_not_dead`: the
accessed block is not dead). -/
theorem MemRen.check_rel (h : MemRen ren δ extra Z mU mL) (p : Ptr) (n a : Nat)
    (acc : Mem.Access)
    (hre : ∀ k kL, mU.meta? p.blk = some k → mL.meta? (ren p.blk) = some kL →
      mL.reused kL = mU.reused k) :
    ExRel AddrRel (mU.check p n a acc) (mL.check (renPtr ren p) n a acc) := by
  unfold Mem.check
  rw [renPtr_blk]
  by_cases h0 : p.blk = 0
  · rw [ite_eq_left (h.ren_eq_zero.mpr h0), ite_eq_left h0]; rfl
  · rw [ite_eq_right (fun e => h0 (h.ren_eq_zero.mp e)), ite_eq_right h0]
    rcases h.meta_rel p.blk with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, hk⟩
    · rw [h1, h2]; rfl
    · have hr := hre k kL h1 h2
      have e := hk.eq
      rw [h1, h2]
      dsimp only
      rw [hr]
      generalize mU.reused k = r
      generalize k.addr = x at e
      subst e
      by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, checkZero_ren]
        erw [checkZero_addr kL.fixed x]
        cases Mem.checkZero kL.fixed _ p a acc <;> rfl
      · have ro : ({ kL with addr := x } : BlockMeta).readOnly = kL.readOnly := rfl
        have al : ({ kL with addr := x } : BlockMeta).alignsFor p a ↔ kL.alignsFor p a := Iff.rfl
        simp only [hn, ↓reduceIte, ro, al]
        repeat' split
        all_goals first | rfl | exact hk | contradiction

end

/-! ## Values and bytes under the renaming

`renVal`/`renByte` commute with `IR.encode`/`IR.decode` (decode needs `ren` injective, which
`MemRen.ren_injective` gives). -/

section
variable {ren : BlockId → BlockId}

/-! ## Bytes and values under the renaming -/

@[simp] theorem renVal_int (w : Nat) (v : PVal w) : renVal ren (.int w v) = .int w v := by
  rw [renVal]
@[simp] theorem renVal_ptr (p : PPtr) : renVal ren (.ptr p) = .ptr (renPPtr ren p) := by
  rw [renVal]
@[simp] theorem renVal_byte (bs : List Byte) : renVal ren (.byte bs) = .byte (bs.map (renByte ren)) := by
  rw [renVal]
@[simp] theorem renVal_vec (vs : List Val) : renVal ren (.vec vs) = .vec (vs.map (renVal ren)) := by
  simp [renVal]
@[simp] theorem renVal_agg (vs : List Val) : renVal ren (.agg vs) = .agg (vs.map (renVal ren)) := by
  simp [renVal]
@[simp] theorem renVal_unit : renVal ren .unit = .unit := by rw [renVal]

@[simp] theorem renByte_frag (p : Ptr) (i : Fin 8) (as : AddrSpace) :
    renByte ren (.frag p i as) = .frag (renPtr ren p) i as := rfl
@[simp] theorem renByte_unspec : renByte ren .unspec = .unspec := rfl

/-- The renaming keeps data bytes, so the raw view of a renamed string is the string's. -/
@[simp] theorem raw_map_renByte : ∀ bs : List Byte, Bytes.raw (bs.map (renByte ren)) = Bytes.raw bs
  | [] => rfl
  | .bits v pm :: bs => by simp [raw_map_renByte bs]
  | .frag .. :: _ => rfl
  | .unspec :: _ => rfl

theorem map_renByte_ofRaw (k v pm : Nat) : (Bytes.ofRaw k v pm).map (renByte ren) = Bytes.ofRaw k v pm := by
  induction k generalizing v pm <;> simp [Bytes.ofRaw, *]

@[simp] theorem map_renByte_poisons (n : Nat) :
    (Byte.poisons n).map (renByte ren) = Byte.poisons n := by
  simp [Byte.poisons, Byte.poison]

theorem map_renByte_pencode {w : Nat} (v : PVal w) : v.encode.map (renByte ren) = v.encode := by
  cases v <;> simp [PVal.encode, map_renByte_ofRaw]

@[simp] theorem PVal_decode_map (w : Nat) (bs : List Byte) :
    PVal.decode w (bs.map (renByte ren)) = PVal.decode w bs := by
  simp [PVal.decode]

theorem frags_map (p : Ptr) (as : AddrSpace) :
    (p.frags as).map (renByte ren) = (renPtr ren p).frags as := by
  simp [Ptr.frags_eq]

theorem renPtr_inj (hi : Function.Injective ren) : Function.Injective (renPtr ren) := by
  intro p q h
  have h1 := congrArg Ptr.blk h
  have h2 := congrArg Ptr.off h
  have h3 := congrArg Ptr.tags h
  simp only [renPtr_blk, renPtr_off, renPtr_tags] at h1 h2 h3
  cases p; cases q; cases hi h1; simp_all

theorem renByte_inj (hi : Function.Injective ren) : Function.Injective (renByte ren) := by
  intro a b h
  cases a <;> cases b <;> simp_all [renByte]
  exact renPtr_inj hi h.1

theorem map_renByte_eq_frags (hi : Function.Injective ren) {bs : List Byte} {p : Ptr}
    {as : AddrSpace} : bs.map (renByte ren) = (renPtr ren p).frags as ↔ bs = p.frags as := by
  rw [← frags_map]
  exact List.map_inj_right fun x y => @renByte_inj ren hi x y

theorem PPtr_decode_map (hi : Function.Injective ren) (bs : List Byte) (as : AddrSpace) :
    PPtr.decode (bs.map (renByte ren)) as = renPPtr ren (PPtr.decode bs as) := by
  match bs with
  | [] => simp [PPtr.decode, renPPtr]
  | .frag p i as' :: bs' =>
    have e := map_renByte_eq_frags hi (bs := .frag p i as' :: bs') (p := p) (as := as)
    simp only [List.map_cons, renByte_frag] at e ⊢
    simp only [PPtr.decode]
    by_cases h : Byte.frag p i as' :: bs' = p.frags as
    · rw [ite_eq_left (e.mpr h), ite_eq_left h]; rfl
    · rw [ite_eq_right (fun h' => h (e.mp h')), ite_eq_right h]; rfl
  | .bits v pm :: bs' =>
    simp only [List.map_cons, renByte_bits, PPtr.decode]
    have := raw_map_renByte (ren := ren) (.bits v pm :: bs')
    simp only [List.map_cons, renByte_bits] at this
    rw [this]
    split <;> rfl
  | .unspec :: bs' => simp [PPtr.decode, renPPtr]

theorem fit_map (n : Nat) (bs : List Byte) :
    Bytes.fit n (bs.map (renByte ren)) = (Bytes.fit n bs).map (renByte ren) := by
  simp [Bytes.fit, List.map_take]

theorem chunks_map (k : Nat) : ∀ (n : Nat) (bs : List Byte),
    Bytes.chunks k n (bs.map (renByte ren)) = (Bytes.chunks k n bs).map (List.map (renByte ren))
  | 0, _ => rfl
  | n + 1, bs => by simp only [Bytes.chunks, List.map_cons, List.map_take, ← List.map_drop, chunks_map k n]

theorem map_renVal_unpackLanes (w : Nat) : ∀ (n d m : Nat),
    (unpackLanes w n d m).map (renVal ren) = unpackLanes w n d m
  | 0, _, _ => rfl
  | n + 1, d, m => by simp [unpackLanes, map_renVal_unpackLanes w n]


theorem map_renVal_replicate (n : Nat) (v : Val) (hv : renVal ren v = v) :
    (List.replicate n v).map (renVal ren) = List.replicate n v := by
  simp [hv]

mutual
/-- **A load decodes the renamed bytes to the renamed value.** -/
theorem decode_map (hi : Function.Injective ren) :
    ∀ (t : Ty) (bs : List Byte), IR.decode t (bs.map (renByte ren)) = renVal ren (IR.decode t bs)
  | .void, _ => by simp [IR.decode]
  | .int w, bs => by simp [IR.decode]
  | .fp f, bs => by simp [IR.decode]
  | .ptr as, bs => by simp [IR.decode, PPtr_decode_map hi]
  | .byte w, bs => by simp [IR.decode, fit_map]
  | .vec n t, bs => by
    unfold IR.decode
    split
    · simp only [renVal_vec, chunks_map, decode_all_map hi t]
    · split
      · simp only [raw_map_renByte]
        split
        · simp [map_renVal_unpackLanes]
        · simp
      · simp only [renVal_vec, chunks_map, decode_all_map hi t]
  | .arr n t, bs => by
    simp only [IR.decode, renVal_agg, chunks_map]
    exact congrArg Val.agg (decode_allTake_map hi t _ _)
  | .struct p fs, bs => by
    simp only [IR.decode, renVal_agg]
    exact congrArg Val.agg (decodeFields_map hi p fs bs 0)
theorem decode_all_map (hi : Function.Injective ren) (t : Ty) : ∀ (cs : List (List Byte)),
    (cs.map (List.map (renByte ren))).map (IR.decode t) = (cs.map (IR.decode t)).map (renVal ren)
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, decode_map hi t c, decode_all_map hi t cs]
theorem decode_allTake_map (hi : Function.Injective ren) (t : Ty) (k : Nat) :
    ∀ (cs : List (List Byte)),
    (cs.map (List.map (renByte ren))).map (fun c => IR.decode t (c.take k)) =
      (cs.map fun c => IR.decode t (c.take k)).map (renVal ren)
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, ← List.map_take, decode_map hi t,
      decode_allTake_map hi t k cs]
theorem decodeFields_map (hi : Function.Injective ren) (p : Bool) :
    ∀ (fs : List Ty) (bs : List Byte) (off : Nat),
    decodeFields p fs (bs.map (renByte ren)) off = (decodeFields p fs bs off).map (renVal ren)
  | [], _, _ => rfl
  | t :: ts, bs, off => by
    simp only [decodeFields, List.map_cons, ← List.map_drop, ← List.map_take, decode_map hi t,
      decodeFields_map hi p ts]
end

theorem laneBits_ren (w : Nat) (v : Val) : laneBits w (renVal ren v) = laneBits w v := by
  cases v <;> simp [laneBits]

theorem packLanes_ren (w : Nat) : ∀ vs : List Val, packLanes w (vs.map (renVal ren)) = packLanes w vs
  | [] => rfl
  | v :: vs => by simp [packLanes, laneBits_ren, packLanes_ren w vs]

theorem PPtr_encode_ren (as : AddrSpace) (p : PPtr) :
    (renPPtr ren p).encode as = (p.encode as).map (renByte ren) := by
  cases p with
  | poison => exact (map_renByte_poisons 8).symm
  | _ => simp [renPPtr, PPtr.encode, frags_map, map_renByte_ofRaw]

theorem map_renByte_flatten (l : List (List Byte)) :
    l.flatten.map (renByte ren) = (l.map (List.map (renByte ren))).flatten := by
  simp [List.map_flatten]

mutual
/-- **A store of the renamed value writes the renamed bytes.** -/
theorem encode_ren : ∀ (t : Ty) (v : Val), IR.encode t (renVal ren v) = (IR.encode t v).map (renByte ren)
  | .int w, .int w' v => by simp only [renVal_int, IR.encode]; split <;> simp [map_renByte_pencode]
  | .fp f, .int w' v => by simp only [renVal_int, IR.encode]; split <;> simp [map_renByte_pencode]
  | .ptr as, .ptr p => by simp only [renVal_ptr, IR.encode, PPtr_encode_ren]
  | .byte w, .byte bs => by simp only [renVal_byte, IR.encode, List.length_map]; split <;> simp
  | .vec n t, .vec vs => by
    simp only [renVal_vec, IR.encode, List.length_map]
    split
    · split
      · rw [map_renByte_flatten, List.map_map, List.map_map]
        congr 1
        exact encode_all_ren t vs
      · split
        · simp [packLanes_ren, map_renByte_ofRaw]
        · simp
    · simp
  | .arr n t, .agg vs => by
    simp only [renVal_agg, IR.encode, List.length_map]
    split
    · rw [map_renByte_flatten, List.map_map, List.map_map]
      congr 1
      exact encode_arr_ren t vs
    · simp
  | .struct packed fs, .agg vs => by
    simp only [renVal_agg, IR.encode, List.length_map]
    split
    · simp [encodeFields_ren packed fs vs 0]
    · simp
  | .void, v => by cases v <;> simp [IR.encode]
  | .int _, .ptr _ | .int _, .byte _ | .int _, .vec _ | .int _, .agg _ | .int _, .unit
  | .fp _, .ptr _ | .fp _, .byte _ | .fp _, .vec _ | .fp _, .agg _ | .fp _, .unit
  | .ptr _, .int .. | .ptr _, .byte _ | .ptr _, .vec _ | .ptr _, .agg _ | .ptr _, .unit
  | .byte _, .int .. | .byte _, .ptr _ | .byte _, .vec _ | .byte _, .agg _ | .byte _, .unit
  | .vec .., .int .. | .vec .., .ptr _ | .vec .., .byte _ | .vec .., .agg _ | .vec .., .unit
  | .arr .., .int .. | .arr .., .ptr _ | .arr .., .byte _ | .arr .., .vec _ | .arr .., .unit
  | .struct .., .int .. | .struct .., .ptr _ | .struct .., .byte _ | .struct .., .vec _
  | .struct .., .unit => by
    simp only [renVal_int, renVal_ptr, renVal_byte, renVal_vec, renVal_agg, renVal_unit, IR.encode,
      map_renByte_poisons]
theorem encode_all_ren (t : Ty) : ∀ vs : List Val,
    vs.map (IR.encode t ∘ renVal ren) = vs.map (List.map (renByte ren) ∘ IR.encode t)
  | [] => rfl
  | v :: vs => by simp only [List.map_cons, Function.comp, encode_ren t v, encode_all_ren t vs]
theorem encode_arr_ren (t : Ty) : ∀ vs : List Val,
    vs.map ((fun v => IR.encode t v ++ Byte.poisons (t.allocSize - t.storeSize)) ∘ renVal ren) =
      vs.map (List.map (renByte ren) ∘ fun v => IR.encode t v ++ Byte.poisons (t.allocSize - t.storeSize))
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, Function.comp, encode_ren t v, List.map_append, map_renByte_poisons]
    exact congrArg _ (encode_arr_ren t vs)
theorem encodeFields_ren (packed : Bool) : ∀ (fs : List Ty) (vs : List Val) (off : Nat),
    encodeFields packed fs (vs.map (renVal ren)) off =
      (encodeFields packed fs vs off).map (renByte ren)
  | [], _, _ => rfl
  | t :: ts, vs, off => by
    have hh : (vs.map (renVal ren)).headD .unit = renVal ren (vs.headD .unit) := by
      cases vs <;> simp
    simp only [encodeFields, hh, encode_ren t, List.map_append, map_renByte_poisons, ← List.map_tail,
      encodeFields_ren packed ts]
end

theorem MemRen.ren_injective {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
    {mU mL : Mem} (h : MemRen ren δ extra Z mU mL) :
    Function.Injective ren := fun _ _ e => h.ren_inj e

end

section
variable {ren : BlockId → BlockId}

/-! ## Loads under the renaming -/

/-- **No byte of `bs` is a pointer fragment** (`NoFragReach`): a read of the bytes
then resolves no fragment to its block's address, which may differ on the two sides. -/
def NoFrag (bs : List Byte) : Prop :=
  ∀ b ∈ bs, ∀ r i as, b ≠ .frag r i as

@[simp] theorem argFrag_renByte (b : Byte) : (renByte ren b).argFrag = b.argFrag := by
  cases b <;> rfl

@[simp] theorem isUnspec_renByte (b : Byte) : (renByte ren b).isUnspec = b.isUnspec := by
  cases b <;> rfl

/-- `Fixed.resolveByte` gives no fragment, so the renaming keeps its answer. -/
@[simp] theorem renByte_resolveByte (fx : BlockId → Option Fixed) (b : Byte) :
    renByte ren (Fixed.resolveByte fx b) = Fixed.resolveByte fx b := by
  cases b with
  | frag p i as =>
    simp only [Fixed.resolveByte]
    split
    · rfl
    · split <;> rfl
  | _ => rfl

/-- **`Fixed.resolveByte` of a renamed byte**, when the two readers agree on its block. -/
theorem resolveByte_renByte {fxU fxL : BlockId → Option Fixed} {b : Byte}
    (hf : ∀ r i as, b = .frag r i as → fxL (ren r.blk) = fxU r.blk) :
    Fixed.resolveByte fxL (renByte ren b) = Fixed.resolveByte fxU b := by
  cases b with
  | frag p i as =>
    have e := hf p i as rfl
    simp only [renByte, Fixed.resolveByte, renPtr_blk, e]
    rfl
  | _ => rfl

theorem resolveMask_map {rU rL : Byte → Byte} :
    ∀ (ks : List Bool) {bs : List Byte}, (∀ b ∈ bs, rL (renByte ren b) = renByte ren (rU b)) →
      resolveMask rL ks (bs.map (renByte ren)) = (resolveMask rU ks bs).map (renByte ren)
  | k :: ks, b :: bs, hr => by
    simp only [List.map_cons, resolveMask,
      resolveMask_map ks fun b' hb' => hr b' (List.mem_cons_of_mem _ hb')]
    cases k <;> simp [hr b List.mem_cons_self]
  | [], bs, _ => by simp
  | _ :: _, [], _ => rfl

theorem ptrInOrder_map (hi : Function.Injective ren) (as : AddrSpace) (bs : List Byte) :
    Bytes.ptrInOrder as (bs.map (renByte ren)) = Bytes.ptrInOrder as bs := by
  match bs with
  | [] => rfl
  | .bits .. :: _ => rfl
  | .unspec :: _ => rfl
  | .frag p i as' :: bs' =>
    have e := map_renByte_eq_frags hi (bs := .frag p i as' :: bs') (p := p) (as := as)
    simp only [List.map_cons, renByte_frag] at e ⊢
    simp only [Bytes.ptrInOrder]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact e)

/-- **`loadBytesBy` commutes with the renaming**, when the readers do on the bytes read. -/
theorem loadBytesBy_map (hi : Function.Injective ren) {rU rL : Byte → Byte} (t : Ty)
    {bs : List Byte} (hr : ∀ b ∈ bs, rL (renByte ren b) = renByte ren (rU b)) :
    loadBytesBy rL t (bs.map (renByte ren)) = (loadBytesBy rU t bs).map (renByte ren) := by
  unfold loadBytesBy
  split
  · simp only [List.map_map]; exact List.map_congr_left fun b hb => hr b hb
  · simp only [List.map_map]; exact List.map_congr_left fun b hb => hr b hb
  · exact resolveMask_map _ hr
  · exact resolveMask_map _ hr
  · exact resolveMask_map _ hr
  · rw [ptrInOrder_map hi]
    split
    · rfl
    · simp only [List.map_map]
      apply List.map_congr_left
      intro b hb
      simp only [Function.comp_apply, argFrag_renByte]
      split
      · rfl
      · exact hr b hb
  · rfl
  · rfl

@[simp] theorem renByte_eq_poison (b : Byte) : renByte ren b = Byte.poison ↔ b = Byte.poison := by
  cases b <;> simp [renByte, Byte.poison]

theorem leafUnspec_map (lt : Ty) (lb : List Byte) :
    Bytes.leafUnspec lt (lb.map (renByte ren)) = Bytes.leafUnspec lt lb := by
  unfold Bytes.leafUnspec
  simp only [List.any_map, List.getLast?_map]
  have e1 : (Byte.isUnspec ∘ renByte ren) = Byte.isUnspec := funext fun b => by cases b <;> rfl
  rw [e1]
  rcases lb.getLast? with _ | (_ | _ | _) <;> cases lt <;> simp only [Option.map, renByte] <;>
    (congr; all_goals (funext b; cases b <;> rfl))

theorem unspecHit_map (t : Ty) (bs : List Byte) :
    Bytes.unspecHit t (bs.map (renByte ren)) = Bytes.unspecHit t bs := by
  unfold Bytes.unspecHit
  congr 1; funext x; obtain ⟨o, lt⟩ := x
  dsimp only
  rw [← List.map_drop, ← List.map_take, leafUnspec_map]

theorem any_map_congr {α β : Type} {f : α → β} {p : β → Bool} {q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p (f a) = q a) → (l.map f).any p = l.any q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.map_cons, List.any_cons, h a List.mem_cons_self,
      any_map_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The two readers agree on the renamed bytes of `bs`. -/
def ResAgree (ren : BlockId → BlockId) (fxU fxL : BlockId → Option Fixed) (bs : List Byte) :
    Prop :=
  ∀ b ∈ bs, Fixed.resolveByte fxL (renByte ren b) = Fixed.resolveByte fxU b

theorem ResAgree.sub {fxU fxL : BlockId → Option Fixed} {bs bs' : List Byte}
    (h : ResAgree ren fxU fxL bs) (hs : ∀ b ∈ bs', b ∈ bs) : ResAgree ren fxU fxL bs' :=
  fun b hb => h b (hs b hb)

theorem any_congr' {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.any p = l.any q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons, h a List.mem_cons_self,
      any_congr' fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem any_map_ren {g g' : Byte → Bool} {l : List Byte}
    (hg : ∀ b ∈ l, g (renByte ren b) = g' b) : (l.map (renByte ren)).any g = l.any g' := by
  rw [List.any_map]; exact any_congr' hg

theorem leafHidesAddr_map (hi : Function.Injective ren) {fxU fxL : BlockId → Option Fixed}
    (lt : Ty) {lb : List Byte} (h : ResAgree ren fxU fxL lb) :
    Fixed.leafHidesAddr fxL lt (lb.map (renByte ren)) = Fixed.leafHidesAddr fxU lt lb := by
  have hlast : (lb.map (renByte ren)).getLast?.map (Fixed.resolveByte fxL) =
      lb.getLast?.map (Fixed.resolveByte fxU) := by
    rw [List.getLast?_map]
    cases e : lb.getLast? with
    | none => rfl
    | some b => simp only [Option.map_some, Option.some.injEq]; exact h b (List.mem_of_getLast? e)
  have hpb : ∀ b ∈ lb, (match renByte ren b with
      | .bits _ pm => pm != 0 | .frag .. | .unspec => false) =
      (match b with | .bits _ pm => pm != 0 | .frag .. | .unspec => false) := by
    intro b _; cases b <;> rfl
  have hlost : ∀ b ∈ lb, (match renByte ren b with
      | .frag .. => Fixed.resolveByte fxL (renByte ren b) == Byte.poison | .bits .. | .unspec => false) =
      (match b with
      | .frag .. => Fixed.resolveByte fxU b == Byte.poison | .bits .. | .unspec => false) := by
    intro b hb; have := h b hb; cases b <;> simp_all [renByte]
  unfold Fixed.leafHidesAddr
  simp only [hlast]
  cases lt with
  | int w =>
    dsimp only
    rw [any_map_ren hpb, any_map_ren hlost]; rfl
  | fp f =>
    dsimp only
    rw [any_map_ren hpb, any_map_ren hlost]; rfl
  | vec n e =>
    cases e <;> dsimp only <;> first | exact any_map_ren hlost | simp only [ite_self]
  | ptr as =>
    dsimp only
    rw [any_map_ren hpb]
    congr 1
    match lb with
    | [] => rfl
    | .bits .. :: bs' => exact any_map_ren fun b _ => by cases b <;> rfl
    | .unspec :: bs' => exact any_map_ren fun b _ => by cases b <;> rfl
    | .frag p i as' :: bs' =>
      have e := map_renByte_eq_frags hi (bs := .frag p i as' :: bs') (p := p) (as := as)
      simp only [List.map_cons, renByte_frag] at e ⊢
      exact congrArg (!·) (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact e))
  | _ => dsimp only; simp only [ite_self]

end

section
variable {ren : BlockId → BlockId}

mutual
theorem admits_ren : ∀ (t : Ty) (v : Val), Ty.admits t (renVal ren v) = Ty.admits t v
  | .vec n t, .vec vs => by
    simp only [renVal_vec, Ty.admits, List.length_map, List.all_map]
    congr 1; exact all_admits_ren t vs
  | .arr n t, .agg vs => by
    simp only [renVal_agg, Ty.admits, List.length_map, List.all_map]
    congr 1; exact all_admits_ren t vs
  | .struct _ fs, .agg vs => by
    simp only [renVal_agg, Ty.admits]; exact admitsFields_ren fs vs
  | t, .int w v => by cases t <;> simp only [renVal_int]
  | t, .ptr p => by cases t <;> simp only [renVal_ptr, Ty.admits]
  | t, .byte bs => by cases t <;> simp only [renVal_byte, Ty.admits, List.length_map]
  | t, .unit => by cases t <;> simp only [renVal_unit]
  | .void, .vec vs | .int _, .vec vs | .fp _, .vec vs | .ptr _, .vec vs | .byte _, .vec vs
  | .arr _ _, .vec vs | .struct _ _, .vec vs => by simp only [renVal_vec, Ty.admits]
  | .void, .agg vs | .int _, .agg vs | .fp _, .agg vs | .ptr _, .agg vs | .byte _, .agg vs
  | .vec _ _, .agg vs => by simp only [renVal_agg, Ty.admits]
theorem all_admits_ren (t : Ty) : ∀ vs : List Val,
    (vs.all (Ty.admits t ∘ renVal ren)) = vs.all (Ty.admits t)
  | [] => rfl
  | v :: vs => by
    simp only [List.all_cons, Function.comp_apply, admits_ren t v, all_admits_ren t vs]
theorem admitsFields_ren : ∀ (fs : List Ty) (vs : List Val),
    Ty.admitsFields fs (vs.map (renVal ren)) = Ty.admitsFields fs vs
  | [], [] => rfl
  | t :: ts, v :: vs => by
    simp only [List.map_cons, Ty.admitsFields, admits_ren t v, admitsFields_ren ts vs]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
end

end

/-! ## Loads -/

section
variable {ren : BlockId → BlockId}
theorem ptrHidesAddr_map (hi : Function.Injective ren) {fxU fxL : BlockId → Option Fixed}
    (as : AddrSpace) {bs : List Byte} (h : ResAgree ren fxU fxL bs) :
    Fixed.ptrHidesAddr fxL as (bs.map (renByte ren)) = Fixed.ptrHidesAddr fxU as bs := by
  have hpb : ∀ b ∈ bs, (match renByte ren b with
      | .bits _ pm => pm != 0 | .frag .. | .unspec => false) =
      (match b with | .bits _ pm => pm != 0 | .frag .. | .unspec => false) := by
    intro b _; cases b <;> rfl
  have hlost : ∀ b ∈ bs, (match renByte ren b with
      | .frag .. => (renByte ren b).argFrag || Fixed.resolveByte fxL (renByte ren b) == Byte.poison
      | .bits .. | .unspec => false) =
      (match b with
      | .frag .. => b.argFrag || Fixed.resolveByte fxU b == Byte.poison
      | .bits .. | .unspec => false) := by
    intro b hb; have := h b hb
    cases b with
    | frag p i as' =>
      have ea := argFrag_renByte (ren := ren) (.frag p i as')
      simp only [renByte] at ea this ⊢; rw [ea, this]
    | _ => rfl
  unfold Fixed.ptrHidesAddr
  dsimp only
  rw [ptrInOrder_map hi, any_map_ren hpb, any_map_ren hlost]; rfl

theorem ResAgree.leaf {fxU fxL : BlockId → Option Fixed} {bs : List Byte}
    (h : ResAgree ren fxU fxL bs) (o n : Nat) : ResAgree ren fxU fxL ((bs.drop o).take n) :=
  h.sub fun _ hb => List.mem_of_mem_drop (List.mem_of_mem_take hb)

theorem loadHidesAddr_map (hi : Function.Injective ren) {fxU fxL : BlockId → Option Fixed}
    (t : Ty) {bs : List Byte} (h : ResAgree ren fxU fxL bs) :
    Fixed.loadHidesAddr fxL t (bs.map (renByte ren)) = Fixed.loadHidesAddr fxU t bs := by
  unfold Fixed.loadHidesAddr
  split
  · exact ptrHidesAddr_map hi _ h
  · apply any_congr'
    rintro ⟨o, lt⟩ _
    dsimp only
    rw [← List.map_drop, ← List.map_take, leafHidesAddr_map hi lt (h.leaf o _)]

theorem loadRefusal_map (hi : Function.Injective ren) {fxU fxL : BlockId → Option Fixed}
    (t : Ty) {bs : List Byte} (h : ResAgree ren fxU fxL bs) :
    Fixed.loadRefusal fxL t (bs.map (renByte ren)) = Fixed.loadRefusal fxU t bs := by
  unfold Fixed.loadRefusal
  rw [unspecHit_map, loadHidesAddr_map hi t h]

/-- **The readers agree on fragment-free bytes**, whatever the two memories' fixed fields. -/
theorem resAgree_of_noFrag {fxU fxL : BlockId → Option Fixed} {bs : List Byte} (h : NoFrag bs) :
    ResAgree ren fxU fxL bs := fun b hb =>
  resolveByte_renByte fun r i as e => absurd e (h b hb r i as)

variable {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

theorem MemRen.readBytes_ren (h : MemRen ren δ extra Z mU mL) {b : BlockId} {o n : Nat}
    (hz : ∀ i < n, (b, o + i) ∉ Z) :
    mL.readBytes (ren b) o n = (mU.readBytes b o n).map (renByte ren) := by
  simp only [Mem.readBytes, List.map_map]
  apply List.map_congr_left
  intro i hi
  exact h.bytes b (o + i) (hz i (List.mem_range.mp hi))

theorem MemRen.bytesOf_ren (h : MemRen ren δ extra Z mU mL) {k kL : BlockMeta}
    (hk : AddrRel k kL) {p : Ptr} {n : Nat} (hz : ∀ i < n, (p.blk, p.off.toNat + i) ∉ Z) :
    mL.bytesOf kL (renPtr ren p) n = (mU.bytesOf k p n).map (renByte ren) := by
  unfold Mem.bytesOf
  rw [hk.live]
  split
  · simp
  · exact h.readBytes_ren hz

theorem deref_renPPtr (p : PPtr) (n al : Nat) :
    Mem.deref (renPPtr ren p) n al = renPtr ren <$> Mem.deref p n al := by
  cases p <;> rfl

/-- **`loadU` under the renaming**: the linked load of the renamed pointer is the unlinked load,
renamed, when the reuse verdicts agree (`reused_of_rel_not_dead`), the bytes read avoid the
exception cells `Z`, and none of them is a pointer fragment (`NoFrag`). -/
theorem MemRen.loadU_ren (h : MemRen ren δ extra Z mU mL) (t : Ty) (p : PPtr) (a : Nat)
    (hre : ∀ q k kL, p = .val q → mU.meta? q.blk = some k → mL.meta? (ren q.blk) = some kL →
      mL.reused kL = mU.reused k)
    (hz : ∀ q, p = .val q → ∀ i < t.storeSize, (q.blk, q.off.toNat + i) ∉ Z)
    (hf : ∀ q k, p = .val q → mU.check q t.storeSize a .read = .ok k →
      NoFrag (mU.bytesOf k q t.storeSize)) :
    mL.loadU t (renPPtr ren p) a = renVal ren <$> mU.loadU t p a := by
  unfold Mem.loadU
  cases p with
  | poison => rfl
  | noprov => rfl
  | val q =>
    simp only [renPPtr, Mem.deref, bind, Except.bind, pure, Except.pure]
    cases t.storable
    · rfl
    · have hc := h.check_rel q t.storeSize a .read (fun k kL => hre q k kL rfl)
      simp only
      revert hc
      cases hcU : mU.check q t.storeSize a .read with
      | error e =>
        cases mL.check (renPtr ren q) t.storeSize a .read with
        | error e' => intro hc; cases hc; rfl
        | ok _ => intro hc; cases hc
      | ok k =>
        cases mL.check (renPtr ren q) t.storeSize a .read with
        | error e' => intro hc; cases hc
        | ok kL =>
          intro hk
          simp only
          have hbs := h.bytesOf_ren hk (hz q rfl)
          have hra : ResAgree ren mU.fixedOf mL.fixedOf _ := resAgree_of_noFrag (hf q k rfl hcU)
          rw [hbs, loadRefusal_map h.ren_injective t hra]
          cases Fixed.loadRefusal mU.fixedOf t (mU.bytesOf k q t.storeSize) with
          | some e => rfl
          | none =>
            simp only [Mem.loadBytes]
            rw [loadBytesBy_map h.ren_injective (rU := mU.resolveByte) (rL := mL.resolveByte) t
              (fun b hb => by
                simp only [Mem.resolveByte, renByte_resolveByte]; exact hra b hb),
              decode_map h.ren_injective]
            rfl

theorem loadAddrBarred_map (bar : List (Nat × Nat)) (t : Ty) (bs : List Byte) :
    Fixed.loadAddrBarred bar t (bs.map (renByte ren)) = Fixed.loadAddrBarred bar t bs := by
  unfold Fixed.loadAddrBarred
  congr 1
  apply any_congr'
  rintro ⟨o, lt⟩ _
  dsimp only
  rw [← List.map_drop, ← List.map_take]
  generalize (bs.drop o).take lt.storeSize = lb
  have hb : ∀ b ∈ lb, (match renByte ren b with
      | .frag p _ _ => p.barredBy bar | .bits .. | .unspec => false) =
      (match b with | .frag p _ _ => p.barredBy bar | .bits .. | .unspec => false) := by
    intro b _; cases b <;> rfl
  have hpb : ∀ b ∈ lb, (match renByte ren b with
      | .bits _ pm => pm != 0 | .frag .. | .unspec => false) =
      (match b with | .bits _ pm => pm != 0 | .frag .. | .unspec => false) := by
    intro b _; cases b <;> rfl
  unfold Fixed.leafAddrBarred
  dsimp only
  rw [any_map_ren hb, any_map_ren hpb]; rfl

/-- **`loadUB` under the renaming** (`MemRen.loadU_ren`; the capture bar reads roots only). -/
theorem MemRen.loadUB_ren (h : MemRen ren δ extra Z mU mL) (bar : List (Nat × Nat)) (t : Ty)
    (p : PPtr) (a : Nat)
    (hre : ∀ q k kL, p = .val q → mU.meta? q.blk = some k → mL.meta? (ren q.blk) = some kL →
      mL.reused kL = mU.reused k)
    (hz : ∀ q, p = .val q → ∀ i < t.storeSize, (q.blk, q.off.toNat + i) ∉ Z)
    (hf : ∀ q k, p = .val q → mU.check q t.storeSize a .read = .ok k →
      NoFrag (mU.bytesOf k q t.storeSize)) :
    mL.loadUB bar t (renPPtr ren p) a = renVal ren <$> mU.loadUB bar t p a := by
  unfold Mem.loadUB
  cases p with
  | poison => rfl
  | noprov => rfl
  | val q =>
    simp only [renPPtr, Mem.deref, bind, Except.bind, pure, Except.pure]
    cases t.storable
    · rfl
    · have hc := h.check_rel q t.storeSize a .read (fun k kL => hre q k kL rfl)
      simp only
      revert hc
      cases hcU : mU.check q t.storeSize a .read with
      | error e =>
        cases mL.check (renPtr ren q) t.storeSize a .read with
        | error e' => intro hc; cases hc; rfl
        | ok _ => intro hc; cases hc
      | ok k =>
        cases mL.check (renPtr ren q) t.storeSize a .read with
        | error e' => intro hc; cases hc
        | ok kL =>
          intro hk
          simp only
          have hbs := h.bytesOf_ren hk (hz q rfl)
          have hra : ResAgree ren mU.fixedOf mL.fixedOf _ := resAgree_of_noFrag (hf q k rfl hcU)
          rw [hbs, loadRefusal_map h.ren_injective t hra, loadAddrBarred_map]
          cases Fixed.loadRefusal mU.fixedOf t (mU.bytesOf k q t.storeSize) with
          | some e => rfl
          | none =>
            simp only
            cases Fixed.loadAddrBarred bar t (mU.bytesOf k q t.storeSize)
            · simp only [Bool.false_eq_true, ↓reduceIte, Mem.loadBytes]
              rw [loadBytesBy_map h.ren_injective (rU := mU.resolveByte) (rL := mL.resolveByte) t
                (fun b hb => by
                  simp only [Mem.resolveByte, renByte_resolveByte]; exact hra b hb),
                decode_map h.ren_injective]
              rfl
            · rfl

end

section StoreLaws

variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

/-- **The exception cells a write of `n` bytes at offset `o` of block `b` overwrites, removed.** -/
def zDrop (Z : List (BlockId × Nat)) (b : BlockId) (o n : Nat) : List (BlockId × Nat) :=
  Z.filter fun c => !(c.1 == b && decide (o ≤ c.2) && decide (c.2 < o + n))

theorem mem_zDrop {Z : List (BlockId × Nat)} {b : BlockId} {o n : Nat} {c : BlockId × Nat} :
    c ∈ zDrop Z b o n ↔ c ∈ Z ∧ ¬ (c.1 = b ∧ o ≤ c.2 ∧ c.2 < o + n) := by
  simp only [zDrop, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun ⟨e1, e2, e3⟩ => ?_⟩
    rcases h2 with (h2 | h2) | h2
    · exact h2 e1
    · exact h2 e2
    · exact h2 e3
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    by_cases e : c.1 = b
    · by_cases e2 : o ≤ c.2
      · exact .inr (fun e3 => h2 ⟨e, e2, e3⟩)
      · exact .inl (.inr e2)
    · exact .inl (.inl e)

theorem zDrop_sub {Z : List (BlockId × Nat)} {b : BlockId} {o n : Nat} {c : BlockId × Nat}
    (hc : c ∈ zDrop Z b o n) : c ∈ Z := (mem_zDrop.mp hc).1

/-- **A write keeps the relation**: the same bytes, renamed, at the renamed block; the exception
cells it overwrites leave `Z` (`zDrop`). -/
theorem MemRen.writeBytes (h : MemRen ren δ extra Z mU mL) (b : BlockId) (o : Nat)
    (bs : List Byte) :
    MemRen ren δ extra (zDrop Z b o bs.length) (mU.writeBytes b o bs)
      (mL.writeBytes (ren b) o (bs.map (renByte ren))) where
  ren_zero := h.ren_zero
  ren_mono := h.ren_mono
  next := h.next
  «meta» := h.meta
  bytes b' o' hz := by
    simp only [Mem.byteAt_writeBytes, List.length_map]
    by_cases hw : b = b' ∧ o ≤ o' ∧ o' < o + bs.length
    · obtain ⟨rfl, h1, h2⟩ := hw
      rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, h1, h2⟩), dite_eq_left_of_eq_true (eq_true ⟨rfl, h1, h2⟩),
        List.getElem_map]
    · have hne : ¬ (ren b = ren b' ∧ o ≤ o' ∧ o' < o + bs.length) := fun ⟨e, h1, h2⟩ =>
        hw ⟨h.ren_inj e, h1, h2⟩
      rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hw)]
      exact h.bytes b' o' fun hz' => hz (mem_zDrop.mpr ⟨hz', fun ⟨e, h1, h2⟩ => hw ⟨e.symm, h1, h2⟩⟩)
  zcell b' o' hz := by
    obtain ⟨hz, hw⟩ := mem_zDrop.mp hz
    have hw' : ¬ (b = b' ∧ o ≤ o' ∧ o' < o + bs.length) := fun ⟨e, h1, h2⟩ => hw ⟨e.symm, h1, h2⟩
    have hne : ¬ (ren b = ren b' ∧ o ≤ o' ∧ o' < o + (bs.map (renByte ren)).length) :=
      fun ⟨e, h1, h2⟩ => hw' ⟨h.ren_inj e, h1, by simpa using h2⟩
    simp only [Mem.byteAt_writeBytes]
    rw [dite_eq_right_of_eq_false (eq_false hne), dite_eq_right_of_eq_false (eq_false hw')]
    exact h.zcell b' o' hz
  keys b' o' := by
    have e1 := Mem.mem_writeList mU.contents b o bs (b', o')
    have e2 := Mem.mem_writeList mL.contents (ren b) o (bs.map (renByte ren)) (ren b', o')
    have hk := h.keys b' o'
    simp only [List.length_map] at e2
    simp only [Mem.writeBytes]
    rw [Bool.eq_iff_iff, Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.contains_iff_mem, e1, e2]
    rw [Bool.eq_iff_iff, Std.ExtTreeMap.contains_iff_mem, Std.ExtTreeMap.contains_iff_mem] at hk
    rw [hk]
    constructor
    · rintro (⟨e, h1, h2⟩ | hc)
      · exact .inl ⟨h.ren_inj e, h1, h2⟩
      · exact .inr hc
    · rintro (⟨e, h1, h2⟩ | hc)
      · exact .inl ⟨congrArg ren e, h1, h2⟩
      · exact .inr hc
  cover := h.cover
  extra_img := h.extra_img
  extra_alive := h.extra_alive
  extra_frame := h.extra_frame
  frames := h.frames
  used := h.used
  peak := h.peak
  copies := h.copies
  queues := h.queues
  joins := h.joins

/-- **`store` under the renaming**: the linked store of the renamed value at the renamed pointer
fails as the unlinked one, or succeeds into related memories, with the cells it writes out of `Z`. -/
theorem MemRen.store_ren (h : MemRen ren δ extra Z mU mL) (t : Ty) (p : PPtr) (v : Val) (a : Nat)
    (hre : ∀ q k kL, p = .val q → mU.meta? q.blk = some k → mL.meta? (ren q.blk) = some kL →
      mL.reused kL = mU.reused k) :
    ExRel (fun mU' mL' => ∃ q, p = .val q ∧
        MemRen ren δ extra (zDrop Z q.blk q.off.toNat t.storeSize) mU' mL')
      (mU.store t p v a) (mL.store t (renPPtr ren p) (renVal ren v) a) := by
  unfold Mem.store
  cases p with
  | poison => rfl
  | noprov => rfl
  | val q =>
    simp only [renPPtr, Mem.deref, bind, Except.bind, pure, Except.pure, admits_ren]
    cases t.storable
    · rfl
    · cases t.admits v
      · rfl
      · have hc := h.check_rel q t.storeSize a .write (fun k kL => hre q k kL rfl)
        simp only
        revert hc
        cases mU.check q t.storeSize a .write with
        | error e =>
          cases mL.check (renPtr ren q) t.storeSize a .write with
          | error e' => intro hc; cases hc; rfl
          | ok _ => intro hc; cases hc
        | ok k =>
          cases mL.check (renPtr ren q) t.storeSize a .write with
          | error e' => intro hc; cases hc
          | ok kL =>
            intro _
            refine ⟨q, rfl, ?_⟩
            have hw := h.writeBytes q.blk q.off.toNat (IR.encode t v)
            rw [← encode_ren] at hw
            simpa [renPtr, length_encode] using hw


end StoreLaws

section BulkLaws

variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

/-- **`llvm.memset` under the renaming**: its bytes are data or poison, which renaming keeps. -/
theorem MemRen.memset_ren (h : MemRen ren δ extra Z mU mL) (p : PPtr) (v : PVal 8) (len : Nat)
    (hre : ∀ q k kL, p = .val q → mU.meta? q.blk = some k → mL.meta? (ren q.blk) = some kL →
      mL.reused kL = mU.reused k) :
    ExRel (fun mU' mL' => (len = 0 ∧ mU' = mU ∧ mL' = mL) ∨ ∃ q, p = .val q ∧
        MemRen ren δ extra (zDrop Z q.blk q.off.toNat len) mU' mL')
      (mU.memset p v len) (mL.memset (renPPtr ren p) v len) := by
  unfold Mem.memset
  by_cases h0 : len = 0
  · subst h0; exact .inl ⟨rfl, rfl, rfl⟩
  · simp only [h0, ite_false, bind, Except.bind, pure, Except.pure]
    cases p with
    | poison => rfl
    | noprov => rfl
    | val q =>
      simp only [renPPtr, Mem.deref]
      have hc := h.check_rel q len 1 .write (fun k kL => hre q k kL rfl)
      revert hc
      cases mU.check q len 1 .write with
      | error e =>
        cases mL.check (renPtr ren q) len 1 .write with
        | error e' => intro hc; cases hc; rfl
        | ok _ => intro hc; cases hc
      | ok k =>
        cases mL.check (renPtr ren q) len 1 .write with
        | error e' => intro hc; cases hc
        | ok kL =>
          intro _
          refine .inr ⟨q, rfl, ?_⟩
          cases v with
          | val x =>
            have hw := h.writeBytes q.blk q.off.toNat (List.replicate len (Byte.ofBits x))
            rw [List.map_replicate, List.length_replicate] at hw
            exact hw
          | poison =>
            have hw := h.writeBytes q.blk q.off.toNat (List.replicate len Byte.poison)
            rw [List.map_replicate, List.length_replicate] at hw
            exact hw


/-- `bulkRefusal` of an error and of related check outcomes: the same error. -/
theorem bulkRefusal_rel {α β γ γ' : Type} {R : α → β → Prop} {R' : γ → γ' → Prop} (e : Outcome)
    {a : Except Outcome α} {b : Except Outcome β} (hab : ExRel R a b) :
    ExRel R' (Mem.bulkRefusal e a : Except Outcome γ) (Mem.bulkRefusal e b) := by
  cases a <;> cases b <;> simp only [ExRel] at hab
  · subst hab; rename_i x; cases e <;> cases x <;> simp [Mem.bulkRefusal, ExRel]
  · cases e <;> simp [Mem.bulkRefusal, ExRel]

/-- **`llvm.memmove` under the renaming**: the bytes read at the source, renamed, are written at
the renamed destination, when the reuse verdicts agree on both blocks, the source bytes avoid the
exception cells `Z`. -/
theorem MemRen.memmove_ren (h : MemRen ren δ extra Z mU mL) (dst src : PPtr) (len : Nat)
    (hre : ∀ q k kL, (dst = .val q ∨ src = .val q) → mU.meta? q.blk = some k →
      mL.meta? (ren q.blk) = some kL → mL.reused kL = mU.reused k)
    (hz : ∀ q, src = .val q → ∀ i < len, (q.blk, q.off.toNat + i) ∉ Z) :
    ExRel (fun mU' mL' => (len = 0 ∧ mU' = mU ∧ mL' = mL) ∨ ∃ q, dst = .val q ∧
        MemRen ren δ extra (zDrop Z q.blk q.off.toNat len) mU' mL')
      (mU.memmove dst src len) (mL.memmove (renPPtr ren dst) (renPPtr ren src) len) := by
  unfold Mem.memmove
  by_cases h0 : len = 0
  · subst h0; exact .inl ⟨rfl, rfl, rfl⟩
  · simp only [h0, ite_false]
    rw [deref_renPPtr, deref_renPPtr]
    cases hd : Mem.deref dst len 1 with
    | error e₁ =>
      cases hs : Mem.deref src len 1 with
      | error e₂ => rfl
      | ok s =>
        have hsrc : src = .val s := by cases src <;> simp_all [Mem.deref]
        simp only [Functor.map, Except.map]
        exact bulkRefusal_rel e₁ (h.check_rel s len 1 .read (fun k kL => hre s k kL (.inr hsrc)))
    | ok d =>
      have hdst : dst = .val d := by cases dst <;> simp_all [Mem.deref]
      cases hs : Mem.deref src len 1 with
      | error e₂ =>
        simp only [Functor.map, Except.map]
        exact bulkRefusal_rel e₂ (h.check_rel d len 1 .write (fun k kL => hre d k kL (.inl hdst)))
      | ok s =>
        have hsrc : src = .val s := by cases src <;> simp_all [Mem.deref]
        simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
        have hcd := h.check_rel d len 1 .write (fun k kL => hre d k kL (.inl hdst))
        have hcs := h.check_rel s len 1 .read (fun k kL => hre s k kL (.inr hsrc))
        revert hcd hcs
        cases mU.check d len 1 .write with
        | error e =>
          cases mL.check (renPtr ren d) len 1 .write with
          | error e' => intro hc _; cases hc; rfl
          | ok _ => intro hc; cases hc
        | ok kd =>
          cases mL.check (renPtr ren d) len 1 .write with
          | error e' => intro hc; cases hc
          | ok kdL =>
            intro _
            cases mU.check s len 1 .read with
            | error e =>
              cases mL.check (renPtr ren s) len 1 .read with
              | error e' => intro hc; cases hc; rfl
              | ok _ => intro hc; cases hc
            | ok ks =>
              cases mL.check (renPtr ren s) len 1 .read with
              | error e' => intro hc; cases hc
              | ok ksL =>
                intro hk
                refine .inr ⟨d, hdst, ?_⟩
                have hw := h.writeBytes d.blk d.off.toNat (mU.bytesOf ks s len)
                rw [← h.bytesOf_ren hk (hz s hsrc)] at hw
                have hl : (mU.bytesOf ks s len).length = len := by
                  unfold Mem.bytesOf; split <;> simp [Mem.readBytes, Byte.poisons]
                rw [hl] at hw
                exact hw


theorem check_ok_meta {m : Mem} {p : Ptr} {n a : Nat} {acc : Mem.Access} {k : BlockMeta}
    (hc : m.check p n a acc = .ok k) : m.meta? p.blk = some k := by
  unfold Mem.check at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · rename_i k' hk
      rw [hk]
      congr 1
      split at hc
      · revert hc; cases Mem.checkZero _ _ _ _ _ <;> intro hc <;> cases hc; rfl
      · repeat' (first | (split at hc; cases hc) | (split at hc))
        all_goals (first | (cases hc; rfl) | cases hc)

theorem copySrc_ok_meta {m : Mem} {kd k : BlockMeta} {d s : Ptr} {len : Nat}
    (hc : m.copySrc kd d s len = .ok k) : m.meta? s.blk = some k := by
  unfold Mem.copySrc at hc
  split at hc
  · rename_i hck; cases hc; exact check_ok_meta hck
  · split at hc
    · split at hc <;> cases hc
    · cases hc

/-- `copySrc` succeeds only through the source's read check. -/
theorem copySrc_ok_check {m : Mem} {kd k : BlockMeta} {d s : Ptr} {len : Nat}
    (hc : m.copySrc kd d s len = .ok k) : m.check s len 1 .read = .ok k := by
  unfold Mem.copySrc at hc
  split at hc
  · rename_i hck; cases hc; exact hck
  · split at hc
    · split at hc <;> cases hc
    · cases hc

/-- **No address overlap from one side's own layout** (`memcpy_ren`'s
`hoU`/`hoL`): on a memory with `Mem.Placed` (the per-side predicate g2 gives on the linked run and
`MemPre` on the unlinked one), once `memcpy`'s destination check and source check succeed and its
same-block test fails, the two ranges do not overlap in the address space. Same block: `addrOverlap`
is the same-block test. Different blocks: the destination is alive (write check); an alive source is
disjoint from it by `Placed.disjoint`, and a dead one is not reused (read check), so disjoint from
every occupied range, the destination's included. -/
theorem addrOverlap_false_of_placed {m : Mem} (hP : m.Placed) {d s : Ptr} {len : Nat}
    {kd ks : BlockMeta} (hd : m.check d len 1 .write = .ok kd)
    (hs : m.copySrc kd d s len = .ok ks)
    (hsame : ¬ (d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
      s.off.toNat < d.off.toNat + len)) :
    ¬ Mem.addrOverlap ks kd d s len := by
  intro hov
  obtain ⟨hne, h1, h2⟩ := hov
  obtain ⟨_, hmd, _, _, hw, hdb, _⟩ := Mem.check_eq_ok_iff.mp hd
  obtain ⟨_, hms, hfr, _, _, hsb, _, _, hre⟩ := Mem.check_eq_ok_iff.mp (copySrc_ok_check hs)
  obtain ⟨hal, _⟩ := hw rfl
  by_cases hb : s.blk = d.blk
  · rw [hb, hmd] at hms
    cases hms
    apply hsame
    refine ⟨hb.symm, ?_, by omega, by omega⟩
    intro e; exact hne (by rw [e])
  · have hdis : Layout.Disjoint ks.addr.toNat ks.size kd.range := by
      cases hl : ks.live with
      | alive => exact hP.disjoint _ _ _ _ hb hms hmd hl hal
      | freed => exact absurd hl hfr
      | dead =>
        have hr := hre rfl
        unfold Mem.reused at hr
        simp only [hl, beq_self_eq_true, Bool.true_and, List.any_eq_false] at hr
        have := hr _ (Mem.range_mem_occupied hmd hal)
        simpa using this
    simp only [Layout.Disjoint, Layout.Range.stop, BlockMeta.range] at hdis
    omega

/-- `addrOverlap_false_of_placed` in `memcpy_ren`'s `hoU` form. -/
theorem hoU_of_placed {mU : Mem} (hP : mU.Placed) (dst src : PPtr) (len : Nat) :
    ∀ d s kd ks, dst = .val d → src = .val s → mU.check d len 1 .write = .ok kd →
      mU.copySrc kd d s len = .ok ks →
      ¬ (d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
        s.off.toNat < d.off.toNat + len) →
      ¬ Mem.addrOverlap ks kd d s len :=
  fun _ _ _ _ _ _ hd hs hsame => addrOverlap_false_of_placed hP hd hs hsame

/-- `addrOverlap_false_of_placed` in `memcpy_ren`'s `hoL` form (the renaming is injective, so the
unlinked same-block test is the linked one). -/
theorem MemRen.hoL_of_placed (h : MemRen ren δ extra Z mU mL) (hP : mL.Placed) (dst src : PPtr)
    (len : Nat) :
    ∀ d s kdL ksL, dst = .val d → src = .val s →
      mL.check (renPtr ren d) len 1 .write = .ok kdL →
      mL.copySrc kdL (renPtr ren d) (renPtr ren s) len = .ok ksL →
      ¬ (d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
        s.off.toNat < d.off.toNat + len) →
      ¬ Mem.addrOverlap ksL kdL (renPtr ren d) (renPtr ren s) len := by
  intro d s kdL ksL _ _ hd hs hsame
  refine addrOverlap_false_of_placed hP hd hs ?_
  simpa only [renPtr_blk, renPtr_off, h.ren_injective.eq_iff] using hsame

/-- **`memcpy`'s source check under the renaming**, from a related destination record: the reuse
verdicts agree on the source block, and on each side a reused source block does not overlap the
destination in the address space (`hovU`, `hovL`; vacuous when the source is not dead, where the
reuse verdict is false). The addresses are each side's own. -/
theorem MemRen.copySrc_rel (h : MemRen ren δ extra Z mU mL) {kd kdL : BlockMeta} (d s : Ptr)
    (len : Nat)
    (hre : ∀ k kL, mU.meta? s.blk = some k → mL.meta? (ren s.blk) = some kL →
      mL.reused kL = mU.reused k)
    (hovU : ∀ k, mU.meta? s.blk = some k → mU.reused k = true → ¬ Mem.addrOverlap k kd d s len)
    (hovL : ∀ kL, mL.meta? (ren s.blk) = some kL → mL.reused kL = true →
      ¬ Mem.addrOverlap kL kdL (renPtr ren d) (renPtr ren s) len) :
    ExRel AddrRel (mU.copySrc kd d s len) (mL.copySrc kdL (renPtr ren d) (renPtr ren s) len) := by
  unfold Mem.copySrc
  have hc := h.check_rel s len 1 .read hre
  revert hc
  cases mU.check s len 1 .read with
  | ok k =>
    cases mL.check (renPtr ren s) len 1 .read with
    | ok kL => intro hc; exact hc
    | error _ => intro hc; cases hc
  | error e =>
    cases mL.check (renPtr ren s) len 1 .read with
    | ok _ => intro hc; cases hc
    | error e' =>
      intro hc; cases hc
      simp only [renPtr_blk]
      rcases h.meta_rel s.blk with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, _⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        have hU : ¬ (mU.reused k = true ∧ Mem.addrOverlap k kd d s len) :=
          fun ⟨hr, ho⟩ => hovU k h1 hr ho
        have hL : ¬ (mL.reused kL = true ∧
            Mem.addrOverlap kL kdL (renPtr ren d) (renPtr ren s) len) :=
          fun ⟨hr, ho⟩ => hovL kL h2 hr ho
        simp only [hU, hL, ite_false]
        rfl

/-- **`llvm.memcpy` under the renaming**: as `memmove_ren`, with no address overlap on either side,
each from that side's own layout: `hoU`/`hoL` after both checks succeed and the same-block test
fails (`addrOverlap_false_of_placed` from each side's `Mem.Placed`), `hrU`/`hrL` for a reused source
(`copySrc_rel`). -/
theorem MemRen.memcpy_ren (h : MemRen ren δ extra Z mU mL) (dst src : PPtr) (len : Nat)
    (hre : ∀ q k kL, (dst = .val q ∨ src = .val q) → mU.meta? q.blk = some k →
      mL.meta? (ren q.blk) = some kL → mL.reused kL = mU.reused k)
    (hrU : ∀ d s kd k, dst = .val d → src = .val s → mU.check d len 1 .write = .ok kd →
      mU.meta? s.blk = some k → mU.reused k = true → ¬ Mem.addrOverlap k kd d s len)
    (hrL : ∀ d s kdL kL, dst = .val d → src = .val s →
      mL.check (renPtr ren d) len 1 .write = .ok kdL → mL.meta? (ren s.blk) = some kL →
      mL.reused kL = true → ¬ Mem.addrOverlap kL kdL (renPtr ren d) (renPtr ren s) len)
    (hoU : ∀ d s kd ks, dst = .val d → src = .val s → mU.check d len 1 .write = .ok kd →
      mU.copySrc kd d s len = .ok ks →
      ¬ (d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
        s.off.toNat < d.off.toNat + len) →
      ¬ Mem.addrOverlap ks kd d s len)
    (hoL : ∀ d s kdL ksL, dst = .val d → src = .val s →
      mL.check (renPtr ren d) len 1 .write = .ok kdL →
      mL.copySrc kdL (renPtr ren d) (renPtr ren s) len = .ok ksL →
      ¬ (d.blk = s.blk ∧ d.off ≠ s.off ∧ d.off.toNat < s.off.toNat + len ∧
        s.off.toNat < d.off.toNat + len) →
      ¬ Mem.addrOverlap ksL kdL (renPtr ren d) (renPtr ren s) len)
    (hz : ∀ q, src = .val q → ∀ i < len, (q.blk, q.off.toNat + i) ∉ Z) :
    ExRel (fun mU' mL' => (len = 0 ∧ mU' = mU ∧ mL' = mL) ∨ ∃ q, dst = .val q ∧
        MemRen ren δ extra (zDrop Z q.blk q.off.toNat len) mU' mL')
      (mU.memcpy dst src len) (mL.memcpy (renPPtr ren dst) (renPPtr ren src) len) := by
  unfold Mem.memcpy
  by_cases h0 : len = 0
  · subst h0; exact .inl ⟨rfl, rfl, rfl⟩
  · simp only [h0, ite_false]
    rw [deref_renPPtr, deref_renPPtr]
    cases hd : Mem.deref dst len 1 with
    | error e₁ =>
      cases hs : Mem.deref src len 1 with
      | error e₂ => rfl
      | ok s =>
        have hsrc : src = .val s := by cases src <;> simp_all [Mem.deref]
        simp only [Functor.map, Except.map]
        exact bulkRefusal_rel e₁ (h.check_rel s len 1 .read (fun k kL => hre s k kL (.inr hsrc)))
    | ok d =>
      have hdst : dst = .val d := by cases dst <;> simp_all [Mem.deref]
      cases hs : Mem.deref src len 1 with
      | error e₂ =>
        simp only [Functor.map, Except.map]
        exact bulkRefusal_rel e₂ (h.check_rel d len 1 .write (fun k kL => hre d k kL (.inl hdst)))
      | ok s =>
        have hsrc : src = .val s := by cases src <;> simp_all [Mem.deref]
        simp only [Functor.map, Except.map, bind, Except.bind, pure, Except.pure]
        have hcd := h.check_rel d len 1 .write (fun k kL => hre d k kL (.inl hdst))
        revert hcd
        cases hkd : mU.check d len 1 .write with
        | error e =>
          cases mL.check (renPtr ren d) len 1 .write with
          | error e' => intro hc; cases hc; rfl
          | ok _ => intro hc; cases hc
        | ok kd =>
          cases hkdL : mL.check (renPtr ren d) len 1 .write with
          | error e' => intro hc; cases hc
          | ok kdL =>
            intro _
            dsimp only
            have hmd := check_ok_meta hkd
            have hmdL : mL.meta? (ren d.blk) = some kdL := check_ok_meta hkdL
            have hcs := h.copySrc_rel (kd := kd) (kdL := kdL) d s len
              (fun k kL => hre s k kL (.inr hsrc))
              (fun k h1 hr => hrU d s kd k hdst hsrc hkd h1 hr)
              (fun kL h2 hr => hrL d s kdL kL hdst hsrc hkdL h2 hr)
            revert hcs
            cases hks : mU.copySrc kd d s len with
            | error e =>
              cases mL.copySrc kdL (renPtr ren d) (renPtr ren s) len with
              | error e' => intro hc; cases hc; rfl
              | ok _ => intro hc; cases hc
            | ok ks =>
              cases hksL : mL.copySrc kdL (renPtr ren d) (renPtr ren s) len with
              | error e' => intro hc; cases hc
              | ok ksL =>
                intro hk
                dsimp only
                simp only [renPtr_blk, renPtr_off, h.ren_injective.eq_iff]
                have hm := copySrc_ok_meta hks
                have hmL : mL.meta? (ren s.blk) = some ksL := copySrc_ok_meta hksL
                split
                · rfl
                · rename_i hsame
                  rw [if_neg (hoU d s kd ks hdst hsrc hkd hks hsame),
                    if_neg (hoL d s kdL ksL hdst hsrc hkdL hksL hsame)]
                  · refine .inr ⟨d, hdst, ?_⟩
                    have hw := h.writeBytes d.blk d.off.toNat (mU.bytesOf ks s len)
                    rw [← h.bytesOf_ren hk (hz s hsrc)] at hw
                    have hl : (mU.bytesOf ks s len).length = len := by
                      unfold Mem.bytesOf; split <;> simp [Mem.readBytes, Byte.poisons]
                    rw [hl] at hw
                    exact hw

end BulkLaws

section FreeLaws

variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

theorem AddrRel.setLive {k kL : BlockMeta} (h : AddrRel k kL) (l : Live) :
    AddrRel { k with live := l } { kL with live := l } := by
  unfold AddrRel at *
  rw [← h]

/-- **A liveness change keeps the relation**: the same change at the renamed block (`free`,
`lifetime.end`, a stack end). -/
theorem MemRen.setLive (h : MemRen ren δ extra Z mU mL) (b : BlockId) (l : Live) :
    MemRen ren δ extra Z (mU.setLive b l) (mL.setLive (ren b) l) where
  ren_zero := h.ren_zero
  ren_mono := h.ren_mono
  next := by simpa [Mem.setLive] using h.next
  «meta» b' := by
    simp only [Mem.setLive, Mem.meta?_modifyMeta, h.ren_injective.eq_iff]
    split
    · have hm := h.meta b'
      generalize mU.meta? b' = oU at hm ⊢
      generalize mL.meta? (ren b') = oL at hm ⊢
      cases hm with
      | none => exact .none
      | some hk => exact .some (hk.setLive l)
    · exact h.meta b'
  bytes := h.bytes
  zcell := h.zcell
  keys := h.keys
  cover b' hb' := by
    simp only [Mem.setLive, Mem.size_modifyMeta] at hb' ⊢
    exact h.cover b' hb'
  extra_img := h.extra_img
  extra_alive b' he := by
    simp only [Mem.setLive, Mem.meta?_modifyMeta, h.extra_img b b' he, ite_false]
    exact h.extra_alive b' he
  extra_frame := h.extra_frame
  frames := h.frames
  used := h.used
  peak := h.peak
  copies := h.copies
  queues := h.queues
  joins := h.joins


/-- **`free` under the renaming**: the same verdict, and the related memories after it. The null
pointer is the null pointer renamed (`ren 0 = 0`); the verdict reads the block's record off its
address. -/
theorem MemRen.free_ren (h : MemRen ren δ extra Z mU mL) (fam : Fam) (p : PPtr) :
    ExRel (MemRen ren δ extra Z) (mU.free fam p) (mL.free fam (renPPtr ren p)) := by
  unfold Mem.free
  cases p with
  | poison => rfl
  | noprov a res sole st =>
    simp only [renPPtr]
    split
    · exact h
    · rfl
  | val q =>
    simp only [renPPtr]
    by_cases hn : q = Ptr.null
    · subst hn
      rw [renPtr_null h.ren_zero]
      simp only [ite_true]
      exact h
    · have hn' : renPtr ren q ≠ Ptr.null := by
        intro e
        apply hn
        have hb : ren q.blk = 0 := by simpa [Ptr.null] using congrArg Ptr.blk e
        have := h.ren_eq_zero.mp hb
        cases q; simp_all [renPtr, Ptr.null]
      simp only [hn, hn', ite_false, renPtr_blk, renPtr_off]
      rcases h.meta_rel q.blk with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, hk⟩
      · rw [h1, h2]; rfl
      · rw [h1, h2]
        simp only [hk.live, hk.kind]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · exact h.setLive q.blk .freed

end FreeLaws

section AllocLaws

variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

theorem hwm_push (m : Mem) (k : BlockMeta) :
    ({ m with blocks := m.blocks.push k, mark := m.hwm } : Mem).hwm =
      max m.hwm (k.addr.toNat + k.size) := by
  simp [Mem.hwm, Array.back?_push]

/-- **A new block keeps the relation**: the unlinked block `k` and the linked block `kL`, equal but
for the address, pushed on both sides. The two addresses are unrelated. Premise: the next ids stay
renamed (`hnext`; past initialisation `ren` is a shift). -/
theorem MemRen.push (h : MemRen ren δ extra Z mU mL) (k kL : BlockMeta) (hk : AddrRel k kL)
    (hnext : ren (mU.blocks.size + 1) = mL.blocks.size + 1) :
    MemRen ren δ extra Z
      { mU with blocks := mU.blocks.push k, mark := mU.hwm }
      { mL with blocks := mL.blocks.push kL, mark := mL.hwm } := by
  have hn := h.next
  have hne : ∀ b, b ≠ mU.blocks.size → ren b ≠ mL.blocks.size := fun b hb e =>
    hb (h.ren_inj (e.trans hn.symm))
  exact {
  ren_zero := h.ren_zero
  ren_mono := h.ren_mono
  next := by simpa using hnext
  «meta» := fun b => by
    simp only [Mem.meta?_push]
    by_cases hb : b = mU.blocks.size
    · subst hb
      simp only [hn, ↓reduceIte]; exact .some hk
    · simp only [hne b hb, hb, ↓reduceIte]; exact h.meta b
  bytes := h.bytes
  zcell := h.zcell
  keys := h.keys
  cover := fun b' hb' => by
    simp only [Array.size_push] at hb' ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb' | rfl
    · rcases h.cover b' hb' with ⟨b, hb, e⟩ | he
      · exact .inl ⟨b, by omega, e⟩
      · exact .inr he
    · exact .inl ⟨mU.blocks.size, by omega, hn⟩
  extra_img := h.extra_img
  extra_alive := fun b' he => by
    have : b' ≠ mL.blocks.size := fun e => h.extra_img _ b' he (hn.trans e.symm)
    simp only [Mem.meta?_push, this, ↓reduceIte]
    exact h.extra_alive b' he
  extra_frame := h.extra_frame
  frames := h.frames
  used := h.used
  peak := h.peak
  copies := h.copies
  queues := h.queues
  joins := h.joins }


/-- The record `alloc` gives a new block at address `x`. -/
abbrev allocMeta (size align : Nat) (kind : Kind) (live : Live) (unnamed label : Bool)
    (space : AddrSpace) (region : Region) (copy : Bool) (x : Nat) : BlockMeta :=
  { size, align, addr := BitVec.ofNat 64 x, kind, space, region, unnamed, label, copy,
    startsDead := live == .dead, live }

/-- **`alloc` under the renaming, at the placements**: when the unlinked placement gives `xU` and
the linked one `xL` (each side with its own oracle answer), both allocate, the new pointer is the
unlinked one renamed, and the memories are related (the two addresses are unrelated). The placements themselves (the linked answer, `place_self`, the
occupancy facts that make the unlinked placement succeed) are the caller's. -/
theorem MemRen.alloc_ren (h : MemRen ren δ extra Z mU mL) (size align : Nat) (kind : Kind)
    (live : Live) (cU cL : Nat) (unnamed label : Bool) (space : AddrSpace) (region : Region)
    (copy : Bool) {xU xL : Nat}
    (hU : mU.place live size (max align 1) cU = some xU)
    (hL : mL.place live size (max align 1) cL = some xL)
    (hnext : ren (mU.blocks.size + 1) = mL.blocks.size + 1)
 :
    ∃ pU mU' mL', mU.alloc size align kind live cU unnamed label space region copy = .ok (pU, mU') ∧
      mL.alloc size align kind live cL unnamed label space region copy = .ok (renPtr ren pU, mL') ∧
      pU.blk = mU.blocks.size ∧
      MemRen ren δ extra Z mU' mL' := by
  refine ⟨⟨mU.blocks.size, 0, []⟩,
    (mU.newBlock (allocMeta size align kind live unnamed label space region copy xU)).2,
    (mL.newBlock (allocMeta size align kind live unnamed label space region copy xL)).2,
    by simp only [Mem.alloc, hU]; rfl, ?_, rfl, ?_⟩
  · simp only [Mem.alloc, hL, Mem.newBlock, renPtr, h.next]
  · exact h.push (allocMeta size align kind live unnamed label space region copy xU)
      (allocMeta size align kind live unnamed label space region copy xL) rfl hnext



/-- **`malloc` under the renaming**: a null answer on both sides leaves the memories as they are;
otherwise `alloc_ren`. -/
theorem MemRen.malloc_ren (h : MemRen ren δ extra Z mU mL) (fam : Fam) (size align : Nat)
    (succeed : Bool) (cU cL : Nat) {xU xL : Nat}
    (hU : mU.place .alive size (max align 1) cU = some xU)
    (hL : mL.place .alive size (max align 1) cL = some xL)
    (hnext : ren (mU.blocks.size + 1) = mL.blocks.size + 1)
 :
    ∃ pU mU' mL', mU.malloc fam size align succeed cU = .ok (pU, mU') ∧
      mL.malloc fam size align succeed cL = .ok (renPtr ren pU, mL') ∧
      MemRen ren δ extra Z mU' mL' := by
  unfold Mem.malloc
  by_cases hs : (!succeed || Mem.maxAlloc ≤ size) = true
  · exact ⟨Ptr.null, mU, mL, by simp [hs], by simp [hs, renPtr_null h.ren_zero], h⟩
  · simp only [Bool.not_eq_true] at hs
    simp only [hs]
    obtain ⟨pU, mU', mL', h1, h2, -, h3⟩ := h.alloc_ren size align (.heap fam) .alive cU cL false
      false 0 .all false hU hL hnext
    exact ⟨pU, mU', mL', h1, h2, h3⟩

/-- **A frame change keeps the relation**: the unlinked frames `F` and the linked frames `F`
renamed over a start frame `sf` with no block and no save at the bottom. No renamed block is an
extra (`extra_img`). -/
theorem MemRen.setFrames (h : MemRen ren δ extra Z mU mL) (F : List Frame) (sf : Frame)
    (hb : sf.blks = []) (hs : sf.saves = []) :
    MemRen ren δ extra Z { mU with frames := F }
      { mL with frames := F.map (renFrame ren δ) ++ [sf] } where
  ren_zero := h.ren_zero
  ren_mono := h.ren_mono
  next := h.next
  «meta» := h.meta
  bytes := h.bytes
  zcell := h.zcell
  keys := h.keys
  cover := h.cover
  extra_img := h.extra_img
  extra_alive := h.extra_alive
  extra_frame fr hfr b' hb' he := by
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hfr
    rcases hfr with ⟨fr0, -, rfl⟩ | rfl
    · simp only [renFrame, List.mem_map] at hb'
      obtain ⟨b, -, rfl⟩ := hb'
      exact h.extra_img b _ he rfl
    · rw [hb] at hb'; cases hb'
  frames := ⟨sf, hb, hs, rfl⟩
  used := h.used
  peak := h.peak
  copies := h.copies
  queues := h.queues
  joins := h.joins

theorem alloc_frames {m m' : Mem} {size align : Nat} {kind : Kind} {live : Live} {c : Nat}
    {unnamed label : Bool} {space : AddrSpace} {region : Region} {copy : Bool} {p : Ptr}
    (h : m.alloc size align kind live c unnamed label space region copy = .ok (p, m')) :
    m'.frames = m.frames := by
  unfold Mem.alloc at h
  split at h
  · cases h; rfl
  · cases h

/-- **`alloca` under the renaming, at the placements**: as `alloc_ren`; the innermost unlinked
frame takes the new block and the innermost linked frame its renaming (the start frame stays at the
bottom). The unlinked side has a frame (`hfr`: the step runs inside `@main` or a callee). -/
theorem MemRen.alloca_ren (h : MemRen ren δ extra Z mU mL) (size align : Nat) (startsDead : Bool)
    (cU cL : Nat) {xU xL : Nat} (hfr : mU.frames ≠ [])
    (hU : mU.place (if startsDead then .dead else .alive) size (max align 1) cU = some xU)
    (hL : mL.place (if startsDead then .dead else .alive) size (max align 1) cL = some xL)
    (hnext : ren (mU.blocks.size + 1) = mL.blocks.size + 1)
 :
    ExRel (fun (rU : Ptr × Mem) (rL : Ptr × Mem) => rL.1 = renPtr ren rU.1 ∧
        rU.1.blk = mU.blocks.size ∧
        MemRen ren δ extra Z rU.2 rL.2)
      (mU.alloca size align startsDead cU) (mL.alloca size align startsDead cL) := by
  obtain ⟨sf, hsb, hss, hf⟩ := h.frames
  obtain ⟨pU, mU', mL', h1, h2, hb, h3⟩ := h.alloc_ren size align .stack
    (if startsDead then .dead else .alive) cU cL false false 0 .all false hU hL hnext
  unfold Mem.alloca
  cases hfU : mU.frames with
  | nil => exact absurd hfU hfr
  | cons fr frs =>
    rw [hfU] at hf
    simp only [List.map_cons, List.cons_append] at hf
    rw [hf]
    simp only
    split
    · rfl
    · simp only [bind, Except.bind, pure, Except.pure, h1, h2]
      refine ⟨rfl, hb, ?_⟩
      have h4 := h3.setFrames ({ fr with blks := pU.blk :: fr.blks } :: frs) sf hsb hss
      exact h4

end AllocLaws

section StackLaws

variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

/-- **The stack charge under the renaming, without a budget** (`SemCfg`'s `budget = none`, the
start link's configuration): both sides succeed, `used` stays `δ` apart and `peak` at least `δ`
apart. With a budget the linked side, `δ` bytes deeper, may overflow first; the start link has
none. -/
theorem MemRen.charge_ren (h : MemRen ren δ extra Z mU mL) (n : Nat) :
    ExRel (MemRen ren δ extra Z) (mU.charge none n) (mL.charge none n) := by
  unfold Mem.charge
  simp only [Option.all_none, ite_true]
  exact
  { ren_zero := h.ren_zero
    ren_mono := h.ren_mono
    next := h.next
    «meta» := h.meta
    bytes := h.bytes
    zcell := h.zcell
    keys := h.keys
    cover := h.cover
    extra_img := h.extra_img
    extra_alive := h.extra_alive
    extra_frame := h.extra_frame
    frames := h.frames
    used := by simp only [h.used]; omega
    peak := by simp only [h.used]; have := h.peak; omega
    copies := h.copies
    queues := h.queues
    joins := h.joins }

/-- **The charge with a budget**: equal verdicts when the linked side has room (`hB`); the linked
side is `δ` bytes deeper, so the unlinked side has room too. -/
theorem MemRen.charge_ren_some (h : MemRen ren δ extra Z mU mL) (b n : Nat)
    (hB : mL.used + n ≤ b) :
    ExRel (MemRen ren δ extra Z) (mU.charge (some b) n) (mL.charge (some b) n) := by
  have hU : mU.used + n ≤ b := by have := h.used; omega
  unfold Mem.charge
  simp only [Option.all_some, decide_eq_true_eq, hB, hU, ite_true]
  exact
  { ren_zero := h.ren_zero
    ren_mono := h.ren_mono
    next := h.next
    «meta» := h.meta
    bytes := h.bytes
    zcell := h.zcell
    keys := h.keys
    cover := h.cover
    extra_img := h.extra_img
    extra_alive := h.extra_alive
    extra_frame := h.extra_frame
    frames := h.frames
    used := by simp only [h.used]; omega
    peak := by simp only [h.used]; have := h.peak; omega
    copies := h.copies
    queues := h.queues
    joins := h.joins }


/-- **Ending blocks keeps the relation**: the same blocks, renamed (a frame's pop, a
`stackrestore`). -/
theorem MemRen.endAll (h : MemRen ren δ extra Z mU mL) (bs : List BlockId) :
    MemRen ren δ extra Z (mU.endAll bs) (mL.endAll (bs.map ren)) := by
  induction bs generalizing mU mL with
  | nil => exact h
  | cons b bs ih =>
    rw [List.map_cons, Mem.endAll_cons, Mem.endAll_cons]
    exact ih (h.setLive b .dead)

/-- **A frame and stack-depth change keeps the relation**: unlinked frames `F` and `used` `u`, the
linked frames `F` renamed over the start frame `sf`, and `used` `u + δ`; the peak is untouched. -/
theorem MemRen.setStack (h : MemRen ren δ extra Z mU mL) (F : List Frame) (sf : Frame) (u : Nat)
    (hb : sf.blks = []) (hs : sf.saves = []) :
    MemRen ren δ extra Z { mU with frames := F, used := u }
      { mL with frames := F.map (renFrame ren δ) ++ [sf], used := u + δ } where
  ren_zero := h.ren_zero
  ren_mono := h.ren_mono
  next := h.next
  «meta» := h.meta
  bytes := h.bytes
  zcell := h.zcell
  keys := h.keys
  cover := h.cover
  extra_img := h.extra_img
  extra_alive := h.extra_alive
  extra_frame := (h.setFrames F sf hb hs).extra_frame
  frames := ⟨sf, hb, hs, rfl⟩
  used := rfl
  peak := h.peak
  copies := h.copies
  queues := h.queues
  joins := h.joins

/-- **`popFrame` under the renaming** (a `ret` inside `main` or a callee): the unlinked side has a
frame of its own (`hfr`), so the linked side pops the renamed frame and keeps the start frame. -/
theorem MemRen.popFrame_ren (h : MemRen ren δ extra Z mU mL) (hfr : mU.frames ≠ []) :
    ExRel (MemRen ren δ extra Z) mU.popFrame mL.popFrame := by
  obtain ⟨sf, hsb, hss, hf⟩ := h.frames
  unfold Mem.popFrame
  cases hfU : mU.frames with
  | nil => exact absurd hfU hfr
  | cons fr frs =>
    rw [hfU] at hf
    simp only [List.map_cons, List.cons_append] at hf
    rw [hf]
    have h1 := (h.endAll fr.blks).setStack frs sf fr.usedAt hsb hss
    simp only [renFrame] at h1 ⊢
    exact h1

/-- **`pushFrame` under the renaming** (a call's new frame): the renamed frame's `usedAt` is the
linked `used`, `δ` above the unlinked one. -/
theorem MemRen.pushFrame_ren (h : MemRen ren δ extra Z mU mL) :
    MemRen ren δ extra Z mU.pushFrame mL.pushFrame := by
  obtain ⟨sf, hsb, hss, hf⟩ := h.frames
  have h1 := h.setStack ({ usedAt := mU.used } :: mU.frames) sf mU.used hsb hss
  have hu := h.used
  unfold Mem.pushFrame
  rw [hf, hu]
  simpa [renFrame] using h1

end StackLaws

end Equiv.Whole.StartLinkRen
