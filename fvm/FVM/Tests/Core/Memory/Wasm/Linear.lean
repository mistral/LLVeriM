import FVM.Core.Memory.Model
import FVM.Tests.Core.Memory.Wasm.Bytes

/-!
# Wasm linear memories as one `MemModel` instance

This file defines the instance and the step lemmas its laws use; the laws are proved in
`LinearLaws.lean`, concrete runs are in `LinearExamples.lean`. The specification's paths (`S3/`,
`doc/`) are as in `FVM/Tests/Core/Memory/Wasm.lean`.

**The instance.** The store's linear memories (Wasm 3.0, single-threaded), one block per memory
*address* (a position in the store's `MEMS`, not a module's memory index, which can alias;
`S3/4.0-execution.configurations.spectec:260`):
- `Blk := Nat` (memory address), `Loc := Nat × Nat` (address, byte offset), `Cell := UInt8`
  (a plain byte, with no undefined value and no provenance);
- `Info := Nat`, the **current size in pages**: the separable length record. `$growmem` rewrites
  the memory type's minimum together with the bytes (`S3/4.0:314-319`), and soundness ties
  `|BYTES| = min · 64Ki` (`S3/7.1:108-111`), so the mutable minimum *is* this record;
- `Γ := List MemType`, the global part: per allocated memory its address type and maximum (the
  immutable part of its type), and through the list's length the allocation count. The rely
  `GRel` lets it only grow at the end (`$allocmem` appends, `S3/4.4:37-39`);
- cells exist exactly below the length: `Store.cell` returns a byte only at offsets below
  `pages · 64Ki`, by construction. `Wf` says the allocated memories are exactly those below the
  allocation count.

**Operations** (`WOp`): `load`/`store` of 1, 2, 4 or 8 bytes, little-endian, at an effective
address the language has already computed (`i + OFFSET`, without wrap-around); `size`;
`grow a k ok` with the oracle's answer `ok` as an argument (success needs `ok` and the new size
within the maximum and the address type's bound; created cells are zero); `fill`; `copy` (all the
copied bytes are read in the pre-state, so overlapping copies within one memory and copies between
two memories are one rule); `alloc` (instantiation or the embedder only, not an instruction; in
WebAssembly its `k` is the type's minimum, which validation keeps within the maximum, and the
model does not check it).

**Errors.** Every out-of-bounds access is `WErr.trap` (`ErrKind.trap`), checked on the whole
range before anything is written (`S3/4.3:573-575`, `:589-592`). Nothing is `exhausted`: a
failed `grow` is an answer (`none`, which the language pushes as `-1`), and the model leaves out
implementation limits, past which an implementation may stop the computation with an error of its
own (`doc/appendix/implementation.rst:151-152`). The only `ub` is `WErr.noMem`, an operation on an
address no memory has. WebAssembly has no undefined behaviour, and no valid configuration names
such an address (the memory addresses of a module instance are typed in the store,
`S3/7.1:188`): the kind `ub` is the model's choice for a state that no valid configuration
reaches, so that a proof must exclude it, which ownership of the memory's length record or of one
of its cells does.

**Footprints** depend on the state: a nonempty in-bounds range reads (and, for writes, writes)
exactly its cells, and cell existence is part of what is read; otherwise the operation reads the
length records of the memories it names. `size` reads the length record; `grow` reads it and
writes it only when the oracle says `ok` (a failed grow needs the length at any permission);
`alloc` reads and writes nothing (it creates a block whose record did not exist). A footprint
names only items of the pre-state (`fp_exists`), the convention that keeps coverage possible
(docs: memory layer, "Footprints that name absent items"): the record of a memory that does not
exist is not named, and its absence is decided by the global part (`Wf`: memories exist exactly
below the allocation count), which is why `readDet` needs `Wf` on both sides (`pages_agree`).
-/

namespace FVM.Tests.Core.Memory.Wasm

open FVM.Memory

/-- A Wasm page: 64 KiB (`doc/exec/runtime.rst:318`). -/
def pageSize : Nat := 65536

/-- The address type of a memory (memory64). -/
inductive AddrType where
  | i32
  | i64
  deriving DecidableEq, Repr

/-- The page bound an address type imposes on `grow`: `2^(|at| - 16)` (`S3/4.0:314-319`). -/
def AddrType.pageBound : AddrType → Nat
  | .i32 => 2 ^ 16
  | .i64 => 2 ^ 48

/-- The immutable part of a memory type: the address type and the optional maximum, in pages.
The minimum is mutable and lives in the length record. -/
structure MemType where
  addr : AddrType
  max : Option Nat
  deriving DecidableEq, Repr

/-- The largest page count `grow` may reach. -/
def MemType.cap (t : MemType) : Nat :=
  match t.max with
  | some j => min j t.addr.pageBound
  | none => t.addr.pageBound

/-- The store's linear memories. `types` is the global part (its length is the allocation
count); `pages a` is memory `a`'s length record (`none`: no such memory); `data` is total, and
only offsets below the length are cells. -/
structure Store where
  types : List MemType
  pages : Nat → Option Nat
  data : Nat → Nat → UInt8

namespace Store

/-- A cell's content: a byte at offsets below the memory's length, nothing elsewhere. -/
def cell (m : Store) (l : Nat × Nat) : Option UInt8 :=
  match m.pages l.1 with
  | some p => if l.2 < p * pageSize then some (m.data l.1 l.2) else none
  | none => none

/-- The largest page count memory `a` may grow to (read from the global part). -/
def capOf (m : Store) (a : Nat) : Nat :=
  match m.types[a]? with
  | some t => t.cap
  | none => 0

/-- The range `[i, i + n)` of memory `a` is nonempty and in bounds. -/
def inb (m : Store) (a i n : Nat) : Bool :=
  match m.pages a with
  | some p => decide (0 < n) && decide (i + n ≤ p * pageSize)
  | none => false

/-- Write `f 0, …, f (n-1)` at offsets `i, …, i + n - 1` of memory `a`. -/
def write (m : Store) (a i n : Nat) (f : Nat → UInt8) : Store :=
  { m with data := fun b o => if b = a ∧ i ≤ o ∧ o < i + n then f (o - i) else m.data b o }

/-- Grow memory `a`, of `p` pages, by `k` zero pages. -/
def growTo (m : Store) (a p k : Nat) : Store :=
  { m with
    pages := fun b => if b = a then some (p + k) else m.pages b
    data := fun b o => if b = a ∧ p * pageSize ≤ o then 0 else m.data b o }

/-- Allocate a memory of type `t` and `k` zero pages at the next address (bytes past the
length are left as they were: they are not cells, and `grow` zeroes them when it creates them). -/
def alloc (m : Store) (t : MemType) (k : Nat) : Store where
  types := m.types ++ [t]
  pages := fun b => if b = m.types.length then some k else m.pages b
  data := fun b o => if b = m.types.length ∧ o < k * pageSize then 0 else m.data b o

end Store

/-- Errors: a failed bounds check traps; an operation on an address no memory has is `noMem`,
which no valid configuration issues (WebAssembly has no undefined behaviour); the model gives it
the kind `ub` (`WErr.kind`). -/
inductive WErr where
  | trap
  | noMem
  deriving DecidableEq, Repr

/-- Error classes: no `exhausted`. -/
def WErr.kind : WErr → ErrKind
  | .trap => .trap
  | .noMem => .ub

/-- The error of a failed check, from the length record. -/
def errOf : Option Nat → WErr
  | some _ => .trap
  | none => .noMem

/-- Linear-memory operations. Addresses are memory addresses, offsets are effective addresses
(`i + OFFSET`, computed by the language without wrap-around). -/
inductive WOp : Type → Type where
  /-- little-endian load of `w` bytes at `ea` -/
  | load (a ea : Nat) (w : Width) : WOp (BitVec (8 * w.bytes))
  /-- little-endian store of `w` bytes at `ea` -/
  | store (a ea : Nat) (w : Width) (v : BitVec (8 * w.bytes)) : WOp Unit
  /-- `memory.size`, in pages -/
  | size (a : Nat) : WOp Nat
  /-- `memory.grow` by `k` pages; `ok` is the oracle's answer; the old size or failure -/
  | grow (a k : Nat) (ok : Bool) : WOp (Option Nat)
  /-- `memory.fill`: `n` copies of `b` at `i` -/
  | fill (a i n : Nat) (b : UInt8) : WOp Unit
  /-- `memory.copy` of `n` bytes from `s` at `si` to `d` at `di`, the ranges may overlap -/
  | copy (d di s si n : Nat) : WOp Unit
  /-- allocate a memory of type `t` with `k` zero pages (instantiation or the embedder) -/
  | alloc (t : MemType) (k : Nat) : WOp Nat

/-- The handler. -/
def WOp.run : {β : Type} → WOp β → Store → Except WErr (β × Store)
  | _, .load a ea w, m =>
    match m.pages a with
    | some p =>
      if ea + w.bytes ≤ p * pageSize then .ok (decodeBV w.bytes (fun j => m.data a (ea + j)), m)
      else .error .trap
    | none => .error .noMem
  | _, .store a ea w v, m =>
    match m.pages a with
    | some p =>
      if ea + w.bytes ≤ p * pageSize then .ok ((), m.write a ea w.bytes (encodeBV v))
      else .error .trap
    | none => .error .noMem
  | _, .size a, m =>
    match m.pages a with
    | some p => .ok (p, m)
    | none => .error .noMem
  | _, .grow a k ok, m =>
    match m.pages a with
    | some p =>
      if ok = true ∧ p + k ≤ m.capOf a then .ok (some p, m.growTo a p k) else .ok (none, m)
    | none => .error .noMem
  | _, .fill a i n b, m =>
    match m.pages a with
    | some p => if i + n ≤ p * pageSize then .ok ((), m.write a i n (fun _ => b)) else .error .trap
    | none => .error .noMem
  | _, .copy d di s si n, m =>
    match m.pages d, m.pages s with
    | some pd, some ps =>
      if di + n ≤ pd * pageSize ∧ si + n ≤ ps * pageSize then
        .ok ((), m.write d di n (fun j => m.data s (si + j)))
      else .error .trap
    | _, _ => .error .noMem
  | _, .alloc t k, m => .ok (m.types.length, m.alloc t k)

/-- The cells `[i, i + n)` of memory `a`. -/
def range (a i n : Nat) (l : Nat × Nat) : Prop := l.1 = a ∧ i ≤ l.2 ∧ l.2 < i + n

instance (a i n : Nat) (l : Nat × Nat) : Decidable (range a i n l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The footprint of a bounds check that fails or covers no cell: the length records `r`. -/
def recFp (r : Nat → Prop) : Footprint Nat (Nat × Nat) :=
  ⟨fun _ => False, fun _ => False, r, fun _ => False⟩

/-- The length record of memory `a`, named only if that memory exists: a footprint names only
items of the pre-state (docs: memory layer, "Footprints that name absent items"). Whether a memory
exists is decided by the global part (`Wf`: the memories below the allocation count), not by a
footprint item. -/
def Store.lenRec (m : Store) (a : Nat) (b : Nat) : Prop := b = a ∧ (m.pages a).isSome

/-- Footprints, state-dependent: a nonempty in-bounds range reads (and, for writes, writes) its
cells; otherwise the operation reads the length records of the memories it names. Every item
named exists in the pre-state (`fp_exists`, `LinearLaws.lean`). -/
def WOp.fp : {β : Type} → WOp β → Store → Footprint Nat (Nat × Nat)
  | _, .load a ea w, m =>
    if m.inb a ea w.bytes then ⟨range a ea w.bytes, fun _ => False, fun _ => False, fun _ => False⟩
    else recFp (m.lenRec a)
  | _, .store a ea w _, m =>
    if m.inb a ea w.bytes then
      ⟨range a ea w.bytes, range a ea w.bytes, fun _ => False, fun _ => False⟩
    else recFp (m.lenRec a)
  | _, .size a, m => recFp (m.lenRec a)
  | _, .grow a _ ok, m =>
    ⟨fun _ => False, fun _ => False, m.lenRec a, fun b => ok = true ∧ m.lenRec a b⟩
  | _, .fill a i n _, m =>
    if m.inb a i n then ⟨range a i n, range a i n, fun _ => False, fun _ => False⟩
    else recFp (m.lenRec a)
  | _, .copy d di s si n, m =>
    if m.inb d di n && m.inb s si n then
      ⟨fun l => range d di n l ∨ range s si n l, range d di n, fun _ => False, fun _ => False⟩
    else recFp (fun b => m.lenRec d b ∨ m.lenRec s b)
  | _, .alloc _ _, _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩

/-- The invariant: the memories that exist are exactly those below the allocation count. -/
def WWf (m : Store) : Prop := ∀ a, (m.pages a).isSome ↔ a < m.types.length

/-- The empty store: no memory (the instance's `init`). -/
def Store.empty : Store := ⟨[], fun _ => none, fun _ _ => 0⟩

theorem wwf_empty : WWf Store.empty := fun a => by simp [Store.empty]

/-- **The Wasm linear-memory model.** -/
instance inst : MemModel Store Nat (Nat × Nat) UInt8 Nat (List MemType) WOp WErr where
  blkOf l := l.1
  run := WOp.run
  init := Store.empty
  cell? := Store.cell
  info? m a := m.pages a
  glob m := m.types
  fp := WOp.fp
  Wf := WWf
  GRel g g' := ∃ e, g' = g ++ e
  kind := WErr.kind

/-! ## Cells -/

namespace Store

theorem cell_isSome {m : Store} {l : Nat × Nat} :
    (m.cell l).isSome ↔ ∃ p, m.pages l.1 = some p ∧ l.2 < p * pageSize := by
  unfold cell
  cases h : m.pages l.1 with
  | none => simp
  | some p => by_cases hl : l.2 < p * pageSize <;> simp [hl]

theorem cell_eq_none {m : Store} {l : Nat × Nat} :
    m.cell l = none ↔ ∀ p, m.pages l.1 = some p → p * pageSize ≤ l.2 := by
  rw [← Option.not_isSome_iff_eq_none, cell_isSome]
  constructor
  · intro h p hp; exact Nat.le_of_not_lt fun hl => h ⟨p, hp, hl⟩
  · rintro h ⟨p, hp, hl⟩; exact absurd hl (Nat.not_lt_of_le (h p hp))

theorem cell_of_lt {m : Store} {l : Nat × Nat} {p : Nat} (h : m.pages l.1 = some p)
    (hl : l.2 < p * pageSize) : m.cell l = some (m.data l.1 l.2) := by
  simp [cell, h, hl]

/-- An existing cell holds the data. -/
theorem cell_eq_data {m : Store} {l : Nat × Nat} (hs : (m.cell l).isSome) :
    m.cell l = some (m.data l.1 l.2) := by
  obtain ⟨p, hp, hl⟩ := cell_isSome.1 hs; exact cell_of_lt hp hl

/-- Two states that agree on an existing cell agree on its data. -/
theorem data_eq_of_cell {m₁ m₂ : Store} {l : Nat × Nat} (h : m₁.cell l = m₂.cell l)
    (hs : (m₁.cell l).isSome) : m₁.data l.1 l.2 = m₂.data l.1 l.2 := by
  have h₂ : (m₂.cell l).isSome := h ▸ hs
  have := cell_eq_data hs; rw [h, cell_eq_data h₂] at this
  exact (Option.some.inj this).symm

/-- Cell existence depends on the length records only. -/
theorem cell_isSome_of_pages {m m' : Store} {l : Nat × Nat} (h : m'.pages = m.pages) :
    (m'.cell l).isSome = (m.cell l).isSome := by
  simp only [cell, h]
  cases m.pages l.1 with
  | none => rfl
  | some p => by_cases hl : l.2 < p * pageSize <;> simp [hl]

/-! ## The bounds check -/

theorem inb_iff {m : Store} {a i n : Nat} :
    m.inb a i n = true ↔ ∃ p, m.pages a = some p ∧ 0 < n ∧ i + n ≤ p * pageSize := by
  unfold inb
  cases h : m.pages a with
  | none => simp
  | some p => simp

theorem inb_of_pages {m₁ m₂ : Store} {a i n : Nat} (h : m₁.pages a = m₂.pages a) :
    m₂.inb a i n = m₁.inb a i n := by
  simp only [inb, h]

theorem lenRec_congr {m₁ m₂ : Store} {a : Nat} (h : m₁.pages a = m₂.pages a) :
    m₁.lenRec a = m₂.lenRec a := by
  unfold lenRec; rw [h]

/-- Two well-formed states with the same global part agree on a length record that the first
does not have; so agreement on the records named by `lenRec` gives agreement on the length. -/
theorem pages_agree {m₁ m₂ : Store} {a : Nat} (h₁ : WWf m₁) (h₂ : WWf m₂)
    (hg : m₁.types = m₂.types) (h : (m₁.pages a).isSome → m₁.pages a = m₂.pages a) :
    m₁.pages a = m₂.pages a := by
  cases hp : m₁.pages a with
  | some p => rw [← hp]; exact h (by rw [hp]; rfl)
  | none =>
    have hn : ¬ a < m₁.types.length := fun hl => by
      have := (h₁ a).2 hl; rw [hp] at this; cases this
    rw [hg] at hn
    have : (m₂.pages a).isSome = false := by
      cases hq : (m₂.pages a).isSome
      · rfl
      · exact absurd ((h₂ a).1 hq) hn
    exact (Option.not_isSome_iff_eq_none.1 (by rw [this]; decide)).symm

/-- The cells of an in-bounds range exist. -/
theorem cell_of_inb {m : Store} {a i n : Nat} {l : Nat × Nat} (h : m.inb a i n = true)
    (hl : range a i n l) : (m.cell l).isSome := by
  obtain ⟨p, hp, -, hb⟩ := inb_iff.1 h
  obtain ⟨rfl, -, hl2⟩ := hl
  exact cell_isSome.2 ⟨p, hp, Nat.lt_of_lt_of_le hl2 hb⟩

/-- A state that agrees with an in-bounds range is in bounds there too. -/
theorem inb_of_range {m₁ m₂ : Store} {a i n : Nat} (h : m₁.inb a i n = true)
    (hr : ∀ l, range a i n l → m₁.cell l = m₂.cell l) : m₂.inb a i n = true := by
  obtain ⟨p, hp, hn, hb⟩ := inb_iff.1 h
  have hl : range a i n (a, i + n - 1) := ⟨rfl, by omega, by simp; omega⟩
  have hs : (m₂.cell (a, i + n - 1)).isSome := (hr _ hl) ▸ cell_of_inb h hl
  obtain ⟨p₂, hp₂, hl₂⟩ := cell_isSome.1 hs
  exact inb_iff.2 ⟨p₂, hp₂, hn, by simp at hl₂; omega⟩

/-- An in-bounds check of an empty or absent range: nothing is in it. -/
theorem not_range_of_not_inb {m : Store} {a i n p : Nat} (hp : m.pages a = some p)
    (hb : i + n ≤ p * pageSize) (h : m.inb a i n = false) (l : Nat × Nat) : ¬ range a i n l := by
  have hn : n = 0 := by
    cases n with
    | zero => rfl
    | succ n =>
      have := inb_iff.2 ⟨p, hp, Nat.succ_pos _, hb⟩
      rw [h] at this; cases this
  rintro ⟨-, h1, h2⟩; omega

/-! ## Writes, growth and allocation, at cells -/

theorem cell_write {m : Store} {a i n : Nat} {f : Nat → UInt8} {l : Nat × Nat} :
    (m.write a i n f).cell l =
      if range a i n l then (m.cell l).map (fun _ => f (l.2 - i)) else m.cell l := by
  simp only [cell, write]
  cases h : m.pages l.1 with
  | none => simp
  | some p =>
    by_cases hr : l.1 = a ∧ i ≤ l.2 ∧ l.2 < i + n <;> by_cases hl : l.2 < p * pageSize <;>
      simp [range, hr, hl]

theorem cell_write_out {m : Store} {a i n : Nat} {f : Nat → UInt8} {l : Nat × Nat}
    (h : ¬ range a i n l) : (m.write a i n f).cell l = m.cell l := by
  rw [cell_write]; simp only [h, ↓reduceIte]

theorem cell_growTo_ne {m : Store} {a p k : Nat} {l : Nat × Nat} (h : l.1 ≠ a) :
    (m.growTo a p k).cell l = m.cell l := by
  simp [cell, growTo, h]

theorem cell_growTo_old {m : Store} {a p k : Nat} {l : Nat × Nat} (hp : m.pages a = some p)
    (hs : (m.cell l).isSome) : (m.growTo a p k).cell l = m.cell l := by
  by_cases h : l.1 = a
  · obtain ⟨p', hp', hl⟩ := cell_isSome.1 hs
    rw [h, hp] at hp'; cases hp'
    have hlt : l.2 < (p + k) * pageSize :=
      Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    simp [cell, growTo, h, hp, hl, hlt, Nat.not_le_of_lt hl]
  · exact cell_growTo_ne h

theorem cell_growTo_new {m : Store} {a p k : Nat} {l : Nat × Nat} (hp : m.pages a = some p)
    (h : l.1 = a) (hn : m.cell l = none) :
    (m.growTo a p k).cell l = if l.2 < (p + k) * pageSize then some 0 else none := by
  have hge : p * pageSize ≤ l.2 := cell_eq_none.1 hn p (h ▸ hp)
  simp [cell, growTo, h, hge]

theorem cell_alloc_ne {m : Store} {t : MemType} {k : Nat} {l : Nat × Nat}
    (h : l.1 ≠ m.types.length) : (m.alloc t k).cell l = m.cell l := by
  simp [cell, alloc, h]

theorem cell_alloc_eq {m : Store} {t : MemType} {k : Nat} {l : Nat × Nat}
    (h : l.1 = m.types.length) :
    (m.alloc t k).cell l = if l.2 < k * pageSize then some 0 else none := by
  by_cases hl : l.2 < k * pageSize <;> simp [cell, alloc, h, hl]

end Store

/-! ## Successful steps and failing checks, operation by operation -/

open Store

theorem run_load_inb {a ea : Nat} {w : Width} {m : Store} (h : m.inb a ea w.bytes = true) :
    WOp.run (.load a ea w) m = .ok (decodeBV w.bytes (fun j => m.data a (ea + j)), m) := by
  obtain ⟨p, hp, -, hb⟩ := inb_iff.1 h
  simp [WOp.run, hp, hb]

theorem run_load_not_inb {a ea : Nat} {w : Width} {m : Store} (h : m.inb a ea w.bytes = false) :
    WOp.run (.load a ea w) m = .error (errOf (m.pages a)) := by
  cases hp : m.pages a with
  | none => simp [WOp.run, hp, errOf]
  | some p =>
    have hb : ¬ ea + w.bytes ≤ p * pageSize := fun hb => by
      rw [inb_iff.2 ⟨p, hp, w.bytes_pos, hb⟩] at h; cases h
    simp [WOp.run, hp, hb, errOf]

theorem run_store_inb {a ea : Nat} {w : Width} {v : BitVec (8 * w.bytes)} {m : Store}
    (h : m.inb a ea w.bytes = true) :
    WOp.run (.store a ea w v) m = .ok ((), m.write a ea w.bytes (encodeBV v)) := by
  obtain ⟨p, hp, -, hb⟩ := inb_iff.1 h
  simp [WOp.run, hp, hb]

theorem run_store_not_inb {a ea : Nat} {w : Width} {v : BitVec (8 * w.bytes)} {m : Store}
    (h : m.inb a ea w.bytes = false) :
    WOp.run (.store a ea w v) m = .error (errOf (m.pages a)) := by
  cases hp : m.pages a with
  | none => simp [WOp.run, hp, errOf]
  | some p =>
    have hb : ¬ ea + w.bytes ≤ p * pageSize := fun hb => by
      rw [inb_iff.2 ⟨p, hp, w.bytes_pos, hb⟩] at h; cases h
    simp [WOp.run, hp, hb, errOf]

theorem run_load_ok {a ea : Nat} {w : Width} {m m' : Store} {v : BitVec (8 * w.bytes)}
    (h : WOp.run (.load a ea w) m = .ok (v, m')) : m' = m := by
  cases hi : m.inb a ea w.bytes
  · rw [run_load_not_inb hi] at h; cases h
  · rw [run_load_inb hi] at h; cases h; rfl

theorem run_store_ok {a ea : Nat} {w : Width} {x : BitVec (8 * w.bytes)} {m m' : Store} {v : Unit}
    (h : WOp.run (.store a ea w x) m = .ok (v, m')) :
    m.inb a ea w.bytes = true ∧ m' = m.write a ea w.bytes (encodeBV x) := by
  cases hi : m.inb a ea w.bytes
  · rw [run_store_not_inb hi] at h; cases h
  · rw [run_store_inb hi] at h; cases h; exact ⟨rfl, rfl⟩

theorem run_size_ok {a : Nat} {m m' : Store} {v : Nat} (h : WOp.run (.size a) m = .ok (v, m')) :
    m.pages a = some v ∧ m' = m := by
  cases hp : m.pages a <;> simp [WOp.run, hp] at h
  obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

theorem run_grow_ok {a k : Nat} {ok : Bool} {m m' : Store} {v : Option Nat}
    (h : WOp.run (.grow a k ok) m = .ok (v, m')) : ∃ p, m.pages a = some p ∧
      ((ok = true ∧ p + k ≤ m.capOf a ∧ v = some p ∧ m' = m.growTo a p k) ∨
       (¬ (ok = true ∧ p + k ≤ m.capOf a) ∧ v = none ∧ m' = m)) := by
  cases hp : m.pages a with
  | none => simp [WOp.run, hp] at h
  | some p =>
    refine ⟨p, rfl, ?_⟩
    simp only [WOp.run, hp] at h
    split at h
    next hc => cases h; exact .inl ⟨hc.1, hc.2, rfl, rfl⟩
    next hc => cases h; exact .inr ⟨hc, rfl, rfl⟩

theorem run_fill_ok {a i n : Nat} {b : UInt8} {m m' : Store} {v : Unit}
    (h : WOp.run (.fill a i n b) m = .ok (v, m')) : ∃ p, m.pages a = some p ∧
      i + n ≤ p * pageSize ∧ m' = m.write a i n (fun _ => b) := by
  cases hp : m.pages a with
  | none => simp [WOp.run, hp] at h
  | some p =>
    simp only [WOp.run, hp] at h
    split at h
    · cases h; exact ⟨p, rfl, ‹_›, rfl⟩
    · cases h

theorem run_copy_ok {d di s si n : Nat} {m m' : Store} {v : Unit}
    (h : WOp.run (.copy d di s si n) m = .ok (v, m')) : ∃ pd ps, m.pages d = some pd ∧
      m.pages s = some ps ∧ di + n ≤ pd * pageSize ∧ si + n ≤ ps * pageSize ∧
      m' = m.write d di n (fun j => m.data s (si + j)) := by
  cases hd : m.pages d with
  | none => simp [WOp.run, hd] at h
  | some pd =>
    cases hs : m.pages s with
    | none => simp [WOp.run, hd, hs] at h
    | some ps =>
      simp only [WOp.run, hd, hs] at h
      split at h
      next hc => cases h; exact ⟨pd, ps, rfl, rfl, hc.1, hc.2, rfl⟩
      next => cases h

theorem run_alloc_ok {t : MemType} {k : Nat} {m m' : Store} {v : Nat}
    (h : WOp.run (.alloc t k) m = .ok (v, m')) : v = m.types.length ∧ m' = m.alloc t k := by
  simp only [WOp.run] at h; cases h; exact ⟨rfl, rfl⟩

end FVM.Tests.Core.Memory.Wasm
