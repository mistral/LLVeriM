import LLVM2Lean.IR.Memory.Model.Instance

/-!
# How LLVM's operations move the observers of the generic view

The per-operation facts the laws of `Model.Laws` are assembled from, each a corollary of LLVM2Lean's
own memory laws (`IR/Memory/Laws.lean`, cited by name):

* transport of `cellOf`, `infoOf`, `globOf` across `writeBytes` (`getElem?_writeList`,
  `meta?_writeBytes`), appending a block (`Array.getElem?_push`) and `setLive`
  (`meta?_modifyMeta`, `meta?_modifyMeta_self`);
* inversion of a successful step (`store_eq_ok`, `alloca_eq_ok`, `alloc_eq_ok`, `free_eq_ok`,
  `free_null`);
* **two-run agreement** (the substance of `readDet`): from equal `glob`, two memories run `load`,
  `store`, `alloc`, `alloca`, `malloc` and `free` to the same error or to the same answer with
  agreeing effects (`check_congr`, `load_eq`, `readBytes_congr`, `check_eq_ok_iff`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## Transport of the observers -/

/-- An operation that keeps every block's size and the byte store keeps every cell. -/
theorem cellOf_eq_of_sizes {m m' : Mem}
    (hs : ∀ b, (m'.meta? b).map (·.size) = (m.meta? b).map (·.size))
    (hc : m'.contents = m.contents) : cellOf m' = cellOf m := by
  funext l
  have h := hs l.1
  unfold cellOf
  rw [hc]
  cases h₁ : m'.meta? l.1 <;> cases h₂ : m.meta? l.1 <;> simp_all

theorem sizes_setLive (m : Mem) (b : BlockId) (lv : Live) (b' : BlockId) :
    ((m.setLive b lv).meta? b').map (·.size) = (m.meta? b').map (·.size) := by
  simp only [Mem.setLive, Mem.meta?_modifyMeta]
  split <;> simp [Option.map_map, Function.comp_def]

/-- `setLive` keeps every cell (`meta?_modifyMeta`, `contents_modifyMeta`). -/
theorem cellOf_setLive (m : Mem) (b : BlockId) (lv : Live) : cellOf (m.setLive b lv) = cellOf m :=
  cellOf_eq_of_sizes (sizes_setLive m b lv) rfl

theorem infoOf_setLive_isSome (m : Mem) (b : BlockId) (lv : Live) (b' : BlockId) :
    (infoOf (m.setLive b lv) b').isSome = (infoOf m b').isSome := by
  simp only [infoOf, Mem.setLive, Mem.meta?_modifyMeta]
  split <;> cases m.meta? b' <;> simp

theorem infoOf_setLive_ne (m : Mem) {b b' : BlockId} (lv : Live) (h : b ≠ b') :
    infoOf (m.setLive b lv) b' = infoOf m b' := by
  simp only [infoOf, Mem.setLive, Mem.meta?_modifyMeta_ne _ _ h]

/-- The byte store after a write (`getElem?_writeList`). -/
theorem cellOf_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) (l : BlockId × Nat) :
    cellOf (m.writeBytes b o bs) l =
      match m.meta? l.1 with
      | some k => if l.2 < k.size then
          some (if cellsIn b o bs.length l then bs[l.2 - o]? else m.contents[l]?) else none
      | none => none := by
  have hc : (m.writeBytes b o bs).contents[l]? =
      if cellsIn b o bs.length l then bs[l.2 - o]? else m.contents[l]? :=
    Mem.getElem?_writeList m.contents b o bs l
  unfold cellOf
  rw [Mem.meta?_writeBytes, hc]
  try rfl

theorem cellOf_writeBytes_of_not (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte)
    (l : BlockId × Nat) (hl : ¬ cellsIn b o bs.length l) :
    cellOf (m.writeBytes b o bs) l = cellOf m l := by
  rw [cellOf_writeBytes]
  unfold cellOf
  cases m.meta? l.1 <;> simp [hl]

theorem cellOf_writeBytes_isSome (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte)
    (l : BlockId × Nat) : (cellOf (m.writeBytes b o bs) l).isSome = (cellOf m l).isSome := by
  rw [Bool.eq_iff_iff, cellOf_isSome, cellOf_isSome, Mem.meta?_writeBytes]

theorem meta?_size_none (m : Mem) : m.meta? m.blocks.size = none := by
  simp [Mem.meta?]

/-- After appending `K`, old blocks keep their records (`Array.getElem?_push`). -/
theorem meta?_of_push {m m' : Mem} {K : BlockMeta} (hb : m'.blocks = m.blocks.push K)
    (b : BlockId) : m'.meta? b = if b = m.blocks.size then some K else m.meta? b := by
  simp only [Mem.meta?, hb, Array.getElem?_push]

theorem meta?_push_old {m m' : Mem} {K : BlockMeta} (hb : m'.blocks = m.blocks.push K)
    {b : BlockId} (h : (m.meta? b).isSome) : m'.meta? b = m.meta? b := by
  rw [meta?_of_push hb, ite_eq_right]
  intro e
  subst e
  rw [meta?_size_none] at h
  cases h

theorem cellOf_push_old {m m' : Mem} {K : BlockMeta} (hb : m'.blocks = m.blocks.push K)
    (hc : m'.contents = m.contents) {l : BlockId × Nat} (h : (m.meta? l.1).isSome) :
    cellOf m' l = cellOf m l := by
  unfold cellOf
  rw [meta?_push_old hb h, hc]

/-- A cell of the appended block holds no byte (`Wf.contents`: no stray bytes). -/
theorem cellOf_push_new {m m' : Mem} {K : BlockMeta} (hw : m.HWf)
    (hb : m'.blocks = m.blocks.push K) (hc : m'.contents = m.contents) {l : BlockId × Nat}
    (hl : l.1 = m.blocks.size) : cellOf m' l = if l.2 < K.size then some none else none := by
  have hn : m.contents[l]? = none := getElem?_eq_none_of_meta?_none hw (by rw [hl]; exact meta?_size_none m)
  unfold cellOf
  rw [meta?_of_push hb, ite_eq_left hl, hc, hn]

/-- A cell created by appending a block lies in the appended block. -/
theorem created_push {m m' : Mem} {K : BlockMeta} (hb : m'.blocks = m.blocks.push K)
    (hc : m'.contents = m.contents) {l : BlockId × Nat} (h₁ : cellOf m l = none)
    (h₂ : (cellOf m' l).isSome) : l.1 = m.blocks.size ∧ m.meta? l.1 = none := by
  cases hm : m.meta? l.1 with
  | some k =>
    rw [cellOf_push_old hb hc (by simp [hm]), h₁] at h₂
    cases h₂
  | none =>
    refine ⟨?_, rfl⟩
    obtain ⟨k, hk, -⟩ := cellOf_isSome.mp h₂
    rw [meta?_of_push hb, hm] at hk
    by_cases hne : l.1 = m.blocks.size
    · exact hne
    · rw [ite_eq_right hne] at hk
      cases hk

/-- A record created by appending a block is the appended one. -/
theorem createdRec_push {m m' : Mem} {K : BlockMeta} (hb : m'.blocks = m.blocks.push K)
    {b : BlockId} (h₁ : infoOf m b = none) (h₂ : (infoOf m' b).isSome) : b = m.blocks.size := by
  by_cases hne : b = m.blocks.size
  · exact hne
  · simp only [infoOf, meta?_of_push hb, ite_eq_right hne] at h₂
    simp only [infoOf] at h₁
    rw [h₁] at h₂
    cases h₂

/-! ## The global part across a step -/

theorem blocks_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) :
    m₁.blocks.map normLive = m₂.blocks.map normLive := congrArg Glob.blocks hg

/-- Two memories with equal `glob` that agree on block `b` still have equal `glob` after
`setHidden b` (as `globOf_setLive`). -/
theorem globOf_setHidden {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) {b : BlockId}
    (hk : m₁.meta? b = m₂.meta? b) (h : Bool) :
    globOf (m₁.setHidden b h) = globOf (m₂.setHidden b h) := by
  have hb := blocks_eq_of_glob hg
  have hf : m₁.frames = m₂.frames := congrArg Glob.frames hg
  have hu : m₁.used = m₂.used := congrArg Glob.used hg
  have hp : m₁.peak = m₂.peak := congrArg Glob.peak hg
  have hc : m₁.copies = m₂.copies := congrArg Glob.copies hg
  simp only [globOf, Mem.setHidden, Mem.modifyMeta, hf, hu, hp, hc, Glob.mk.injEq, and_true]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_map, Array.getElem?_modify]
  split
  · rename_i h
    subst h
    simp only [Mem.meta?] at hk
    rw [hk]
  · have := congrArg (·[i]?) hb
    simpa using this

theorem sizes_setHidden (m : Mem) (b : BlockId) (h : Bool) (b' : BlockId) :
    ((m.setHidden b h).meta? b').map (·.size) = (m.meta? b').map (·.size) := by
  simp only [Mem.setHidden, Mem.meta?_modifyMeta]
  split <;> simp [Option.map_map, Function.comp_def]

/-- `setHidden` keeps every cell. -/
theorem cellOf_setHidden (m : Mem) (b : BlockId) (h : Bool) :
    cellOf (m.setHidden b h) = cellOf m :=
  cellOf_eq_of_sizes (sizes_setHidden m b h) rfl

/-- Two memories with equal `glob` that agree on block `b` still have equal `glob` after
`setLive b` (`Array.getElem?_modify`). -/
theorem globOf_setLive {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) {b : BlockId}
    (hk : m₁.meta? b = m₂.meta? b) (lv : Live) :
    globOf (m₁.setLive b lv) = globOf (m₂.setLive b lv) := by
  have hb := blocks_eq_of_glob hg
  have hf : m₁.frames = m₂.frames := congrArg Glob.frames hg
  have hu : m₁.used = m₂.used := congrArg Glob.used hg
  have hp : m₁.peak = m₂.peak := congrArg Glob.peak hg
  have hc : m₁.copies = m₂.copies := congrArg Glob.copies hg
  simp only [globOf, Mem.setLive, Mem.modifyMeta, hf, hu, hp, hc, Glob.mk.injEq, and_true]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_map, Array.getElem?_modify]
  split
  · rename_i h
    subst h
    simp only [Mem.meta?] at hk
    rw [hk]
  · have := congrArg (·[i]?) hb
    simpa using this

/-- `setLive` moves the global part within `GRel`: only the normalised lifecycle changes. -/
theorem grel_setLive (m : Mem) (b : BlockId) (lv : Live) :
    MemInst.GRel (globOf m) (globOf (m.setLive b lv)) where
  count := by simp [globOf, Mem.setLive, Mem.modifyMeta]
  static i k h := by
    simp only [globOf, Array.getElem?_map] at h
    obtain ⟨k₀, hk₀, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [globOf, Mem.setLive, Mem.modifyMeta, Array.getElem?_map, Array.getElem?_modify]
    split
    · exact ⟨normLive { k₀ with live := lv }, by rw [hk₀]; rfl, rfl, id⟩
    · exact ⟨normLive k₀, by rw [hk₀]; rfl, rfl, id⟩
  peak := Nat.le_refl _
  unowned _ _ h := h

/-- Appending a block moves the global part within `GRel`, if no existing unowned block becomes
owned (`hf`: the frames are unchanged, or register only the new block, `not_owned_cons`). -/
theorem grel_push {m m' : Mem} {K : BlockMeta} (hb : m'.blocks = m.blocks.push K)
    (hp : m'.peak = m.peak) (hf : ∀ b, b < m.blocks.size → b ∉ m.owned → b ∉ m'.owned) :
    MemInst.GRel (globOf m) (globOf m') where
  count := by simp [globOf, hb]
  static i k h := by
    refine ⟨k, ?_, rfl, id⟩
    have hi : i < m.blocks.size := by
      simp only [globOf, Array.getElem?_map] at h
      obtain ⟨k₀, hk₀, -⟩ := Option.map_eq_some_iff.mp h
      exact Mem.meta?_lt hk₀
    simp only [globOf, Array.getElem?_map, hb, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hi)] at h ⊢
    exact h
  peak := by simp [globOf, hp]
  unowned b hb := hf b (by simpa [globOf] using hb)

/-- A frame that registers the new block (`alloca`, `stacksave`) makes no existing unowned block
owned. -/
theorem not_owned_cons {m : Mem} {fr fr' : Frame} {frs : List Frame} (hf : m.frames = fr :: frs)
    (hb' : fr'.blks = m.blocks.size :: fr.blks) {b : BlockId} (hb : b < m.blocks.size)
    (ho : b ∉ m.owned) : b ∉ (fr' :: frs).flatMap (·.blks) := by
  simp only [Mem.owned, hf, List.flatMap_cons, List.mem_append, not_or] at ho
  simp only [List.flatMap_cons, List.mem_append, hb', List.mem_cons, not_or]
  exact ⟨⟨Nat.ne_of_lt hb, ho.1⟩, ho.2⟩

/-! ## Inversion of the steps -/

theorem withMem_eq_ok {α : Type} {m m' : Mem} {r : Except Outcome α} {v : α}
    (h : withMem m r = .ok (v, m')) : r = .ok v ∧ m' = m := by
  cases r with
  | error e => cases h
  | ok x =>
    simp only [withMem, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨by rw [h.1], h.2.symm⟩

theorem unitAns_eq_ok {m' : Mem} {r : Except Outcome Mem} {u : Unit}
    (h : unitAns r = .ok (u, m')) : r = .ok m' := by
  cases r with
  | error e => cases h
  | ok x =>
    simp only [unitAns, Except.ok.injEq, Prod.mk.injEq] at h
    rw [h.2]

/-- The block `alloc` appends (`alloc_eq_ok`): `malloc`'s and `alloca`'s without flags,
module initialisation's with them. -/
abbrev newMeta (size align x : Nat) (kind : Kind) (live : Live) (unnamed label : Bool := false)
    (space : AddrSpace := 0) (region : Region := .all) (copy : Bool := false) : BlockMeta :=
  { size, align, addr := BitVec.ofNat 64 x, kind, space, region, unnamed, label, copy,
    startsDead := live == .dead, live }

/-- The memory after an allocation appended `K` (`Mem.newBlock`): the block pushed, the mark raised
to the old high-water mark. -/
abbrev pushed (m : Mem) (K : BlockMeta) : Mem :=
  { m with blocks := m.blocks.push K, mark := m.hwm }

/-- What a successful `malloc` did: nothing (null), or append a heap block (`alloc_eq_ok`). -/
theorem malloc_ok {m m' : Mem} {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr}
    (h : m.malloc fam size align s c = .ok (p, m')) :
    m' = m ∨ ∃ x, m' = pushed m (newMeta size align x (.heap fam) .alive) := by
  unfold Mem.malloc at h
  split at h
  · cases h; exact Or.inl rfl
  · obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h
    exact Or.inr ⟨x, rfl⟩

/-- What a successful `free` did: nothing (`free(null)`), or free a heap block of the family
(`free_eq_ok`, `free_null`). -/
theorem free_ok {m m' : Mem} {fam : Fam} {p : PPtr} (h : m.free fam p = .ok m') :
    m' = m ∨ ∃ q k, p = .val q ∧ q ≠ Ptr.null ∧ m.meta? q.blk = some k ∧
      m' = m.setLive q.blk .freed := by
  cases p with
  | poison => simp [Mem.free, Mem.ub] at h
  | noprov a =>
    simp only [Mem.free] at h
    split at h
    · cases h; exact Or.inl rfl
    · cases h
  | val q =>
    by_cases hq : q = Ptr.null
    · subst hq; rw [Mem.free_null] at h; cases h; exact Or.inl rfl
    · obtain ⟨k, hk, -, -, -, rfl⟩ := Mem.free_eq_ok h hq
      exact Or.inr ⟨q, k, rfl, hq, hk, rfl⟩

/-! ## Two runs from equal global parts -/

/-- **Load agreement**: equal `glob`, the same record for the accessed block and the same
accessed cells give the same load (`check_congr`, `load_eq`, `check_eq_ok_iff`,
`readBytes_congr`; the pointee records an integer load reads are global,
`loadBytes_eq_of_glob`). -/
theorem load_congr {m₁ m₂ : Mem} {t : Ty} {q : Ptr} {a : Nat} (hg : globOf m₁ = globOf m₂)
    (hk : m₁.meta? q.blk = m₂.meta? q.blk)
    (hc : ∀ l, cellsIn q.blk q.off.toNat t.storeSize l → (cellOf m₁ l).isSome →
      cellOf m₁ l = cellOf m₂ l) :
    m₁.load t (.val q) a = m₂.load t (.val q) a := by
  have hck : m₂.check q t.storeSize a .read = m₁.check q t.storeSize a .read :=
    Mem.check_congr _ _ _ hk.symm (occupied_eq_of_glob hg).symm
  by_cases ht : t.storable = true
  · cases h₁ : m₁.check q t.storeSize a .read with
    | error e =>
      have h₂ : m₂.check q t.storeSize a .read = .error e := hck.trans h₁
      simp [Mem.load, ht, h₁, h₂, bind, Except.bind]
    | ok k =>
      have h₂ : m₂.check q t.storeSize a .read = .ok k := hck.trans h₁
      rw [Mem.load_eq ht h₁, Mem.load_eq ht h₂, loadBytes_eq_of_glob hg]
      obtain ⟨-, hk₁, -, -, -, hsz, -, -⟩ := Mem.check_eq_ok_iff.mp h₁
      have hb : m₁.bytesOf k q t.storeSize = m₂.bytesOf k q t.storeSize := by
        simp only [Mem.bytesOf]
        split
        · rfl
        · exact Mem.readBytes_congr fun i hi =>
            byteAt_eq_of_cellOf (o := q.off.toNat + i) hk₁ (hk.symm.trans hk₁) (by omega)
              (hc (q.blk, q.off.toNat + i)
                ⟨rfl, Nat.le_add_right _ _, by show q.off.toNat + i < q.off.toNat + t.storeSize; omega⟩
                (cellOf_isSome.mpr ⟨k, hk₁, by show q.off.toNat + i < k.size; omega⟩))
      rw [hb]
  · simp [Mem.load, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- **Agreement of the load the semantics runs** (`loadU`), from what `load_congr` asks: the same
bytes are read and the refusal reads the same records, which are global (`fixedOf_eq_of_glob`). -/
theorem loadU_congr {m₁ m₂ : Mem} {t : Ty} {q : Ptr} {a : Nat} (hg : globOf m₁ = globOf m₂)
    (hk : m₁.meta? q.blk = m₂.meta? q.blk)
    (hc : ∀ l, cellsIn q.blk q.off.toNat t.storeSize l → (cellOf m₁ l).isSome →
      cellOf m₁ l = cellOf m₂ l) :
    m₁.loadU t (.val q) a = m₂.loadU t (.val q) a := by
  have hck : m₂.check q t.storeSize a .read = m₁.check q t.storeSize a .read :=
    Mem.check_congr _ _ _ hk.symm (occupied_eq_of_glob hg).symm
  by_cases ht : t.storable = true
  · cases h₁ : m₁.check q t.storeSize a .read with
    | error e =>
      have h₂ : m₂.check q t.storeSize a .read = .error e := hck.trans h₁
      simp [Mem.loadU, ht, h₁, h₂, bind, Except.bind]
    | ok k =>
      have h₂ : m₂.check q t.storeSize a .read = .ok k := hck.trans h₁
      rw [Mem.loadU_eq ht h₁, Mem.loadU_eq ht h₂, loadBytes_eq_of_glob hg, fixedOf_eq_of_glob hg]
      obtain ⟨-, hk₁, -, -, -, hsz, -, -⟩ := Mem.check_eq_ok_iff.mp h₁
      have hb : m₁.bytesOf k q t.storeSize = m₂.bytesOf k q t.storeSize := by
        simp only [Mem.bytesOf]
        split
        · rfl
        · exact Mem.readBytes_congr fun i hi =>
            byteAt_eq_of_cellOf (o := q.off.toNat + i) hk₁ (hk.symm.trans hk₁) (by omega)
              (hc (q.blk, q.off.toNat + i)
                ⟨rfl, Nat.le_add_right _ _, by show q.off.toNat + i < q.off.toNat + t.storeSize; omega⟩
                (cellOf_isSome.mpr ⟨k, hk₁, by show q.off.toNat + i < k.size; omega⟩))
      rw [hb]
  · simp [Mem.loadU, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- **Store agreement**: the same error, or both write the same bytes at the same place
(`check_congr`; the step is `store`'s definition). -/
theorem store_congr {m₁ m₂ : Mem} {t : Ty} {q : Ptr} {v : Val} {a : Nat}
    (hk : m₁.meta? q.blk = m₂.meta? q.blk) :
    (∃ e, m₁.store t (.val q) v a = .error e ∧ m₂.store t (.val q) v a = .error e) ∨
    (m₁.store t (.val q) v a = .ok (m₁.writeBytes q.blk q.off.toNat (encode t v)) ∧
     m₂.store t (.val q) v a = .ok (m₂.writeBytes q.blk q.off.toNat (encode t v))) := by
  have hck : m₂.check q t.storeSize a .write = m₁.check q t.storeSize a .write :=
    Mem.check_congr_write _ _ hk.symm
  by_cases ht : t.storable = true
  · by_cases hv : t.admits v = true
    · cases h₁ : m₁.check q t.storeSize a .write with
      | error e =>
        have h₂ : m₂.check q t.storeSize a .write = .error e := hck.trans h₁
        exact Or.inl ⟨e, by simp [Mem.store, ht, hv, h₁, bind, Except.bind],
          by simp [Mem.store, ht, hv, h₂, bind, Except.bind]⟩
      | ok k =>
        have h₂ : m₂.check q t.storeSize a .write = .ok k := hck.trans h₁
        exact Or.inr ⟨by simp [Mem.store, ht, hv, h₁, bind, Except.bind, pure, Except.pure],
          by simp [Mem.store, ht, hv, h₂, bind, Except.bind, pure, Except.pure]⟩
    · exact Or.inl ⟨.illFormed "store of a value of the wrong type",
        by simp [Mem.store, ht, hv, bind, Except.bind, throw, throwThe, MonadExceptOf.throw],
        by simp [Mem.store, ht, hv, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]⟩
  · exact Or.inl ⟨.unsupported "store of a type without a memory layout",
      by simp [Mem.store, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw],
      by simp [Mem.store, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]⟩

/-- **Read-modify-write agreement**: from equal `glob`, the same record for the accessed block and
the same accessed cells, the same error, or the same result with both memories unchanged, or the
same result with the same bytes written at the same place on both (`load_congr`, `store_congr`;
the update reads the value loaded and the block records `Mem.fixedOf`, which are global:
`fixedOf_eq_of_glob`). -/
theorem rmw_congr {m₁ m₂ : Mem} {t : Ty} {q : Ptr} {a : Nat} {f : Mem.RmwUpd}
    (hg : globOf m₁ = globOf m₂) (hk : m₁.meta? q.blk = m₂.meta? q.blk)
    (hc : ∀ l, cellsIn q.blk q.off.toNat t.storeSize l → (cellOf m₁ l).isSome →
      cellOf m₁ l = cellOf m₂ l) :
    (∃ e, m₁.rmw t (.val q) a f = .error e ∧ m₂.rmw t (.val q) a f = .error e) ∨
    (∃ r, m₁.rmw t (.val q) a f = .ok (r, m₁) ∧ m₂.rmw t (.val q) a f = .ok (r, m₂)) ∨
    (∃ r x, m₁.rmw t (.val q) a f = .ok (r, m₁.writeBytes q.blk q.off.toNat (encode t x)) ∧
      m₂.rmw t (.val q) a f = .ok (r, m₂.writeBytes q.blk q.off.toNat (encode t x))) := by
  have hck : m₂.check q t.storeSize a .read = m₁.check q t.storeSize a .read :=
    Mem.check_congr _ _ _ hk.symm (occupied_eq_of_glob hg).symm
  have hl : m₁.load t (.val q) a = m₂.load t (.val q) a := load_congr hg hk hc
  have hlu : m₁.loadU t (.val q) a = m₂.loadU t (.val q) a := loadU_congr hg hk hc
  have hr : m₂.fixedOf = m₁.fixedOf := (fixedOf_eq_of_glob hg).symm
  have hh : m₂.hiddenAt q.blk = m₁.hiddenAt q.blk := by simp only [Mem.hiddenAt, hk]
  have hn : m₂.noModRefAt q.blk = m₁.noModRefAt q.blk := by simp only [Mem.noModRefAt, hk]
  simp only [Mem.rmw, Mem.deref, bind, Except.bind, hck, ← hl, hr, hh]
  split
  · -- A hidden block: the same read through the unhidden memories, the same update, an error.
    have hl' : (m₁.setHidden q.blk false).load t (.val q) a =
        (m₂.setHidden q.blk false).load t (.val q) a := by
      refine load_congr (globOf_setHidden hg hk false) ?_ ?_
      · simp only [Mem.setHidden, Mem.meta?_modifyMeta, ite_true, hk]
      · intro l hl hs
        rw [cellOf_setHidden] at hs ⊢
        rw [cellOf_setHidden]; exact hc l hl hs
    left
    cases h₁ : Mem.rmwHidden m₁ t (.val q) q a f with
    | ok x => exact absurd h₁ Mem.rmwHidden_ne_ok
    | error e =>
      refine ⟨e, rfl, ?_⟩
      rw [← h₁]
      simp only [Mem.rmwHidden, hl', hr, hn]
  cases m₁.check q t.storeSize a .read with
  | error e => exact Or.inl ⟨e, rfl, rfl⟩
  | ok k =>
    dsimp only
    cases m₁.load t (.val q) a with
    | error e => exact Or.inl ⟨e, rfl, rfl⟩
    | ok v =>
      dsimp only
      cases f m₁.fixedOf v with
      | error e => exact Or.inl ⟨e, rfl, rfl⟩
      | ok rw =>
        obtain ⟨r, w⟩ := rw
        dsimp only
        cases w with
        | none =>
          cases hu : m₁.loadU t (.val q) a with
          | error e => exact Or.inl ⟨e, by simp, by simp [← hlu, hu]⟩
          | ok _ =>
            exact Or.inr (Or.inl ⟨r, by simp [pure, Except.pure],
              by simp [← hlu, hu, pure, Except.pure]⟩)
        | some x =>
          rcases store_congr (t := t) (v := x) (a := a) hk with ⟨e, h₁, h₂⟩ | ⟨h₁, h₂⟩
          · refine Or.inl ⟨e, ?_, ?_⟩ <;> simp [h₁, h₂]
          · cases hu : m₁.loadU t (.val q) a with
            | error e => refine Or.inl ⟨e, ?_, ?_⟩ <;> simp [h₁, h₂, hu, ← hlu]
            | ok _ =>
              refine Or.inr (Or.inr ⟨r, x, ?_, ?_⟩) <;> simp [h₁, h₂, hu, ← hlu, pure, Except.pure]

/-- **The placement is global, under `Marked`**: the fast path is the decoder
(`Mem.place_eq_decode`), whose rivals (the alive ranges, in block-id order) and `floor` are global. -/
theorem place_eq_of_glob {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (hm₁ : m₁.Marked)
    (hm₂ : m₂.Marked) : m₁.place = m₂.place := by
  funext live size align c
  rw [Mem.place_eq_decode hm₁, Mem.place_eq_decode hm₂, rivals_eq_of_glob hg, floor_eq_of_glob hg]

/-- **Allocation agreement** (`alloc`): the same placement (`place_eq_of_glob`, from equal `glob`)
gives the same address; so the same `oom`, or the same block appended on both sides. -/
theorem alloc_congr {m₁ m₂ : Mem} (hp : m₁.place = m₂.place) {size align c : Nat} {kind : Kind}
    {live : Live} (u l : Bool := false) (s : AddrSpace := 0) (r : Region := .all)
    (cp : Bool := false) :
    (m₁.alloc size align kind live c u l s r cp = .error .oom ∧
      m₂.alloc size align kind live c u l s r cp = .error .oom) ∨
    ∃ x, m₁.alloc size align kind live c u l s r cp =
        .ok (⟨m₁.blocks.size, 0, []⟩, pushed m₁ (newMeta size align x kind live u l s r cp)) ∧
      m₂.alloc size align kind live c u l s r cp =
        .ok (⟨m₂.blocks.size, 0, []⟩, pushed m₂ (newMeta size align x kind live u l s r cp)) := by
  unfold Mem.alloc
  rw [hp]
  cases m₂.place live size (max align 1) c with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some x => exact Or.inr ⟨x, rfl, rfl⟩

/-- **`alloca` agreement**: frames are global, so both fail alike or both append the same block
and register it in the same frame. -/
theorem alloca_congr {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (hp : m₁.place = m₂.place)
    {size align c : Nat} {d : Bool} :
    (∃ e, m₁.alloca size align d c = .error e ∧ m₂.alloca size align d c = .error e) ∨
    ∃ x fr frs, m₁.frames = fr :: frs ∧
      m₁.alloca size align d c =
        .ok (⟨m₁.blocks.size, 0, []⟩,
          { m₁ with blocks := m₁.blocks.push (newMeta size align x .stack (if d then .dead else .alive)),
                    frames := { fr with blks := m₁.blocks.size :: fr.blks } :: frs,
                    mark := m₁.hwm }) ∧
      m₂.alloca size align d c =
        .ok (⟨m₂.blocks.size, 0, []⟩,
          { m₂ with blocks := m₂.blocks.push (newMeta size align x .stack (if d then .dead else .alive)),
                    frames := { fr with blks := m₂.blocks.size :: fr.blks } :: frs,
                    mark := m₂.hwm }) := by
  unfold Mem.alloca
  rw [← frames_eq_of_glob hg]
  cases hf : m₁.frames with
  | nil => exact Or.inl ⟨_, rfl, rfl⟩
  | cons fr frs =>
    by_cases hs : Mem.maxAlloc ≤ size
    · exact Or.inl ⟨.ub "alloca of 2^63 bytes or more", by simp [hs, Mem.ub], by simp [hs, Mem.ub]⟩
    · simp only [hs, ite_false]
      rcases alloc_congr hp (size := size) (align := align) (c := c) (kind := .stack)
        (live := if d then .dead else .alive) with ⟨h₁, h₂⟩ | ⟨x, h₁, h₂⟩
      · exact Or.inl ⟨.oom, by rw [h₁]; rfl, by rw [h₂]; rfl⟩
      · exact Or.inr ⟨x, fr, frs, rfl, by rw [h₁]; rfl, by rw [h₂]; rfl⟩

/-- **`malloc` agreement**: the null answer leaves both memories as they are; otherwise as
`alloc_congr`. -/
theorem malloc_congr {m₁ m₂ : Mem} (hp : m₁.place = m₂.place) {fam : Fam} {size align c : Nat}
    {s : Bool} :
    (m₁.malloc fam size align s c = .error .oom ∧ m₂.malloc fam size align s c = .error .oom) ∨
    (m₁.malloc fam size align s c = .ok (Ptr.null, m₁) ∧
      m₂.malloc fam size align s c = .ok (Ptr.null, m₂)) ∨
    ∃ x, m₁.malloc fam size align s c =
        .ok (⟨m₁.blocks.size, 0, []⟩, pushed m₁ (newMeta size align x (.heap fam) .alive)) ∧
      m₂.malloc fam size align s c =
        .ok (⟨m₂.blocks.size, 0, []⟩, pushed m₂ (newMeta size align x (.heap fam) .alive)) := by
  unfold Mem.malloc
  split
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rcases alloc_congr hp (size := size) (align := align) (c := c) (kind := .heap fam)
      (live := .alive) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- **`free` agreement**: the same error, both a no-op, or both free the same block
(`free`'s checks read only the freed block's record). -/
theorem free_congr {m₁ m₂ : Mem} {fam : Fam} {p : PPtr}
    (hk : ∀ q : Ptr, p = .val q → q ≠ Ptr.null → m₁.meta? q.blk = m₂.meta? q.blk) :
    (∃ e, m₁.free fam p = .error e ∧ m₂.free fam p = .error e) ∨
    (m₁.free fam p = .ok m₁ ∧ m₂.free fam p = .ok m₂) ∨
    ∃ q, p = .val q ∧ q ≠ Ptr.null ∧ m₁.free fam p = .ok (m₁.setLive q.blk .freed) ∧
      m₂.free fam p = .ok (m₂.setLive q.blk .freed) := by
  cases p with
  | poison => exact Or.inl ⟨_, rfl, rfl⟩
  | noprov a =>
    by_cases ha : a = 0#64
    · exact Or.inr (Or.inl ⟨by simp [Mem.free, ha], by simp [Mem.free, ha]⟩)
    · exact Or.inl ⟨Mem.noprovFree, by simp [Mem.free, ha], by simp [Mem.free, ha]⟩
  | val q =>
    by_cases hq : q = Ptr.null
    · subst hq; exact Or.inr (Or.inl ⟨Mem.free_null _ _, Mem.free_null _ _⟩)
    · have hkq := hk q rfl hq
      unfold Mem.free
      simp only [hq, ite_false]
      rw [← hkq]
      cases m₁.meta? q.blk with
      | none => exact Or.inl ⟨_, rfl, rfl⟩
      | some k =>
        simp only
        by_cases h1 : q.off = 0#64
        · by_cases h2 : k.live = .freed
          · exact Or.inl ⟨.ub "double free", by simp [h1, h2, Mem.ub], by simp [h1, h2, Mem.ub]⟩
          · by_cases h3 : k.kind = .heap fam
            · exact Or.inr (Or.inr ⟨q, rfl, hq, by simp [h1, h2, h3], by simp [h1, h2, h3]⟩)
            · exact Or.inl ⟨.ub "free of memory not allocated by this allocator family",
                by simp [h1, h2, h3, Mem.ub], by simp [h1, h2, h3, Mem.ub]⟩
        · exact Or.inl ⟨.ub "free of a pointer that is not the start of its block",
            by simp [h1, Mem.ub], by simp [h1, Mem.ub]⟩

end LLVM2Lean.IR.MemInst
