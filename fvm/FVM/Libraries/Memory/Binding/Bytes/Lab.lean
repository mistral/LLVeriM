import FVM.Libraries.Concurrency.Model.NoTear
import FVM.Libraries.Memory.Binding.DRF.Basic

/-!
# Byte labels: an access as one event per byte

An instance whose memory is an array of bytes per block reads and writes it per byte, so a binding
to the library's models judges an access byte by byte: one event per byte it touches, at a byte
location, with that byte's value. This module gives an access's label (`ILab`) and its byte labels
(`ILab.expand`), over the instance's modes `Md` (classified by `ModeClass`), blocks `Blk` and
bytes `V`, with the value of a byte no access wrote (`ByteInit`). It names nothing of an instance:
the byte binding of these modules (`Binding/Bytes/`) reads no language's syntax or memory.

* **Locations** (`AccLoc`): the bytes an access touches, a block, an offset and a size: a range,
  not a cell. Two accesses whose locations overlap without being the same bytes are a mixed-size
  pair (`AccLoc.mixed`). An instance that says how its pointers name a block and an offset and how
  many bytes its types take (`AccessPointer`) writes the location of an access of type `t` through
  `q` as `.of q t` (`AccLoc.of`).
* **Byte locations** (`ByteLoc`) are a block and an offset; a location of the models is one cell,
  so `Graph.Race`, coherence and reads-from compare single bytes.
* **Byte modes** (`ByteMode`) keep what the per-byte models would otherwise lose: the access's
  mode (`md`), its **group** (`grp`, shared by every byte of one access), the access's whole
  location (`acc`) and the byte's index in it (`idx`). No tearing tells the access of a byte by its
  group, its thread and its first byte's event (`Lab.aacc` with `ByteMode.group` and
  `ByteMode.idx`, `FVM.Libraries.Concurrency.Model.NoTear`), so a group may name several accesses:
  of other threads, or of one thread at other times. The whole location tells a byte of a
  two-byte access inside a four-byte one from a byte of the four-byte access itself.
* **The classification** the models read (`ModeClass (ByteMode Md Blk)`) is the access mode's: a
  byte is atomic, releases, acquires, is sequentially consistent or is untorn exactly when its
  access is, and a fence orders as its access mode says (`ModeClass.orders`). Two byte modes are
  **apart** when their access modes are (the instance's `ModeClass.apart`) or their accesses have
  different extents (`AccLoc.mixed`): reads-from between them does not synchronise (`RE.rfS`,
  `RC11.sw`) and the race rule counts them as a race (`Graph.ApartRace`). The sequentially
  consistent laws (`ScLaws`) of the access modes hold of the byte modes.
* **Values** are bytes. An access's label carries the bytes read and written as lists; byte `i`
  takes the list's `i`-th entry. A list shorter than the location gives `ByteInit.v₀` for the
  missing bytes.
* **Labels without a location** (fences, observable events, thread and barrier events) are one
  label each; a fence's mode keeps its group and has a location of size zero.

An access of size zero has no byte: it touches no memory, so it reads and writes nothing, and the
models see no event for it.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
/-- **The byte value no event gives**: it pads a list of bytes shorter than its location, and a
racing read reads it under a race rule. A byte no access wrote holds its own initial value instead
(`ByteInitAt.initAt`), which may differ. -/
class ByteInit (V : Type) where
  /-- the byte value no event gives -/
  v₀ : V

open ByteInit (v₀)

/-! ## Locations -/

/-- The bytes `[off, off + size)` of block `blk`. Written by field names,
`{ blk := b, off := o, size := n }`, or from a language's pointer and type (`AccLoc.of`): `off`
and `size` are both `Nat`, so a positional `⟨b, o, n⟩` that swaps them still builds. -/
structure AccLoc (Blk : Type) where
  /-- the block -/
  blk : Blk
  /-- the offset of the first byte -/
  off : Nat
  /-- the number of bytes -/
  size : Nat
  deriving DecidableEq, Repr, Inhabited

/-- **A language's pointers, as the location of an access reads them** (`AccLoc.of`): a pointer of
`P` names a block of `Blk` and a byte offset in it, and an access through it has a type of `T`,
which fixes how many bytes it touches. The pointer's type alone finds the instance (`T` and `Blk`
are output parameters), so `.of q t` elaborates with `t` written as a bare constructor, such as
`.int 32`. A language whose pointers are a type that another language may use as well, such as
`Nat`, wraps them in a structure of its own. -/
class AccessPointer (P : Type) (T Blk : outParam Type) where
  /-- the block the pointer points into -/
  blk : P → Blk
  /-- the pointer's offset in its block, in bytes -/
  off : P → Nat
  /-- the number of bytes an access of the type touches -/
  size : T → Nat

namespace AccLoc

variable {Blk : Type}

/-- **The location an access of type `t` through pointer `q` touches**: `q`'s block, from `q`'s
offset, as many bytes as `t` takes (`AccessPointer`). A language writes it `.of q t` where a
location is expected. -/
def of {P T : Type} [AccessPointer P T Blk] (q : P) (t : T) : AccLoc Blk :=
  { blk := AccessPointer.blk q, off := AccessPointer.off q, size := AccessPointer.size P t }

section
variable {P T : Type} [AccessPointer P T Blk]

/-- The block of an access's location is its pointer's. -/
@[simp] theorem of_blk (q : P) (t : T) : (AccLoc.of q t).blk = AccessPointer.blk q := rfl

/-- The offset of an access's location is its pointer's. -/
@[simp] theorem of_off (q : P) (t : T) : (AccLoc.of q t).off = AccessPointer.off q := rfl

/-- The size of an access's location is its type's. -/
@[simp] theorem of_size (q : P) (t : T) : (AccLoc.of q t).size = AccessPointer.size P t := rfl

end

/-- Byte `(b, o)` is one of the location's. -/
def Has (x : AccLoc Blk) (c : Blk × Nat) : Prop := c.1 = x.blk ∧ x.off ≤ c.2 ∧ c.2 < x.off + x.size

instance [DecidableEq Blk] (x : AccLoc Blk) (c : Blk × Nat) : Decidable (x.Has c) := by
  unfold Has; infer_instance

variable [DecidableEq Blk]

/-- Two locations share a byte. -/
def overlaps (x y : AccLoc Blk) : Bool :=
  x.blk == y.blk && x.off < y.off + y.size && y.off < x.off + x.size

/-- **Mixed-size**: the locations overlap without being the same bytes. The byte modes of two
accesses so placed are apart (`ByteMode.apart_def`). -/
def mixed (x y : AccLoc Blk) : Bool := x.overlaps y && x != y

theorem overlaps_comm (x y : AccLoc Blk) : x.overlaps y = y.overlaps x := by
  unfold overlaps
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1.symm, h3⟩, h2⟩

/-- Two locations that share a byte overlap. -/
theorem overlaps_of_has {x y : AccLoc Blk} {c : Blk × Nat} (hx : x.Has c) (hy : y.Has c) :
    x.overlaps y = true := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, h6⟩ := hy
  simp only [overlaps, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨h1.symm.trans h4, by omega⟩, by omega⟩

theorem not_mixed_self (x : AccLoc Blk) : x.mixed x = false := by simp [mixed]

/-- Two locations are a mixed-size pair in either order. -/
theorem mixed_comm (x y : AccLoc Blk) : x.mixed y = y.mixed x := by
  rw [mixed, mixed, overlaps_comm, bne_comm]

end AccLoc

/-! ## Labels -/

/-- **The label of an access**: the instance's modes `Md`, a location of blocks `Blk`, the bytes
`V` read and written as lists, and the observable payloads `O`. -/
abbrev ILab (Md Blk V O : Type) := Lab Md (AccLoc Blk) (List V) O

/-- A byte of memory: a block and an offset in it. -/
abbrev ByteLoc (Blk : Type) := Blk × Nat

/-- **The initial value of each byte**: what a byte no access wrote holds, so what a read with no
source reads and where the sequential memory starts (`SMem.init`). It may differ from byte to byte
(an instance's bookkeeping bytes may start at a value of their own); `ByteInit.v₀` stays the value
that pads a short list of bytes and that a racing read reads under a race rule (`initRead`). -/
class ByteInitAt (Blk V : Type) where
  /-- the initial value of a byte -/
  initAt : ByteLoc Blk → V

/-! ## Byte modes -/

/-- **The mode of a byte event**: the access's mode, its group, its whole location and the byte's
index in it. -/
structure ByteMode (Md Blk : Type) where
  /-- the mode of the access the byte belongs to -/
  md : Md
  /-- the group, shared by the bytes of one access; it may repeat across accesses -/
  grp : Nat
  /-- the location of the whole access -/
  acc : AccLoc Blk
  /-- the byte's index in the access's location -/
  idx : Nat
  deriving DecidableEq, Repr, Inhabited

namespace ByteMode

variable {Md Blk : Type} [ModeClass Md] [DecidableEq Blk]

/-- **The models classify a byte as its access**; two bytes are apart when their access modes are or
their accesses are a mixed-size pair (`AccLoc.mixed`). The access modes' test comes first, so that
for an instance with no apart modes the test is the extents' alone, definitionally. A byte also has
its access's kind, context synchronisation, instruction, coherence, bookkeeping, scope, place and
proxy, the proxies its mode bridges, whether it is untorn (`ModeClass.untorn`, which no tearing and
the binding's coherence keys read), and the pairs of access kinds a fence of its mode orders
(`ModeClass.orders`), so that a fence orders as its access mode says even where the language's
`orders` is not the one read from `rel`, `acq` and `sc`. `excl`, `deps` and `pair?` keep their
defaults, since dependencies and pairs name accesses by their position in the thread, not bytes. -/
instance : ModeClass (ByteMode Md Blk) where
  atomic m := ModeClass.atomic m.md
  rel m := ModeClass.rel m.md
  acq m := ModeClass.acq m.md
  sc m := ModeClass.sc m.md
  apart m m' := ModeClass.apart m.md m'.md || m.acc.mixed m'.acc
  kind m := ModeClass.kind m.md
  contextSynchronising m := ModeClass.contextSynchronising m.md
  instruction? m := ModeClass.instruction? m.md
  coherent m := ModeClass.coherent m.md
  bookkeeping m := ModeClass.bookkeeping m.md
  scope m := ModeClass.scope m.md
  place m := ModeClass.place m.md
  proxy m := ModeClass.proxy m.md
  bridges m := ModeClass.bridges m.md
  untorn m := ModeClass.untorn m.md
  orders m := ModeClass.orders m.md

/-- The group no tearing reads (`Graph.NoTear`, through `Lab.aacc`): every byte mode names one. -/
def group (m : ByteMode Md Blk) : Option Nat := some m.grp

@[simp] theorem atomic_eq (m : ByteMode Md Blk) :
    ModeClass.atomic m = ModeClass.atomic m.md := rfl
@[simp] theorem rel_eq (m : ByteMode Md Blk) : ModeClass.rel m = ModeClass.rel m.md := rfl
@[simp] theorem acq_eq (m : ByteMode Md Blk) : ModeClass.acq m = ModeClass.acq m.md := rfl
@[simp] theorem sc_eq (m : ByteMode Md Blk) : ModeClass.sc m = ModeClass.sc m.md := rfl
@[simp] theorem untorn_eq (m : ByteMode Md Blk) :
    ModeClass.untorn m = ModeClass.untorn m.md := rfl
@[simp] theorem orders_eq (m : ByteMode Md Blk) (k k' : AccKind) :
    ModeClass.orders m k k' = ModeClass.orders m.md k k' := rfl

/-- **At FVM's default, the byte modes' untorn modes are their atomic ones** too: a byte is untorn
exactly when its access is. -/
theorem untornAtomic (h : ModeClass.UntornAtomic Md) : ModeClass.UntornAtomic (ByteMode Md Blk) :=
  fun m => h m.md

/-- Two byte modes are apart when their access modes are or their extents differ. -/
theorem apart_def (m m' : ByteMode Md Blk) :
    ModeClass.apart m m' = (ModeClass.apart m.md m'.md || m.acc.mixed m'.acc) := rfl

/-- **Apartness of byte modes is symmetric** when that of the access modes is: extents differ in
either order. -/
instance [ModeClass.ApartSymm Md] : ModeClass.ApartSymm (ByteMode Md Blk) :=
  ⟨fun m m' => by
    rw [apart_def, apart_def, ModeClass.ApartSymm.apart_comm m.md, AccLoc.mixed_comm]⟩

/-- **With no apart access modes, two byte modes are apart exactly when their extents differ.** -/
theorem apart_eq_of_noApart (h : ∀ a b : Md, ModeClass.apart a b = false)
    (m m' : ByteMode Md Blk) : ModeClass.apart m m' = m.acc.mixed m'.acc := by
  rw [apart_def, h, Bool.false_or]

/-- Two byte modes at one cell whose accesses are both atomic (as the models see them) but of
different extents: a mixed-size pair of atomics. Their modes are apart, so the race rule counts
two such bytes unordered by happens-before as a race (`Graph.ApartRace`). -/
def mixed (m m' : ByteMode Md Blk) : Bool :=
  ModeClass.atomic m && ModeClass.atomic m' && m.acc.mixed m'.acc

/-- A mixed-size pair of atomics is apart. -/
theorem apart_of_mixed {m m' : ByteMode Md Blk} (h : m.mixed m' = true) :
    ModeClass.apart m m' = true := by
  simp only [mixed, Bool.and_eq_true] at h
  rw [apart_def, h.2, Bool.or_true]

/-- **The laws of a sequentially consistent byte mode** (`ScLaws`) are its access mode's. The
graph-level DRF-SC theorems (`sc_of_rc11`, `rc11_iff_sc`, `FVM.Libraries.Memory.Binding.DRF.Graph`)
then apply to byte labels, on a graph of their fragment (`Graph.ScSync`): every synchronising byte
is sequentially consistent, and no two atomic bytes at one cell are apart. -/
instance [ScLaws Md] : ScLaws (ByteMode Md Blk) where
  sc_atomic m h := ScLaws.sc_atomic m.md h
  sc_rel m h := ScLaws.sc_rel m.md h
  sc_acq m h := ScLaws.sc_acq m.md h

end ByteMode

/-- The labels of the per-byte models: byte modes, byte locations, a byte as the value. -/
abbrev BLab (Md Blk V O : Type) := Lab (ByteMode Md Blk) (ByteLoc Blk) V O

section
variable {Blk : Type}

/-- Byte `i` of a location: its block, at offset `off + i`. -/
def AccLoc.byte (x : AccLoc Blk) (i : Nat) : ByteLoc Blk := (x.blk, x.off + i)

/-- The location's byte at index `i < size` is one of its bytes. -/
theorem AccLoc.has_byte (x : AccLoc Blk) {i : Nat} (h : i < x.size) : x.Has (x.byte i) :=
  ⟨rfl, Nat.le_add_right _ _, by simp [byte]; omega⟩

/-- Every byte of a location is at some index below its size. -/
theorem AccLoc.byte_of_has {x : AccLoc Blk} {c : ByteLoc Blk} (h : x.Has c) :
    ∃ i, i < x.size ∧ x.byte i = c := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨c.2 - x.off, by omega, ?_⟩
  obtain ⟨b, o⟩ := c
  simp only at h1 h2
  simp [byte, h1]
  omega

end

/-! ## Expansion -/

section
variable {Md Blk V O : Type} [Inhabited Blk] [ByteInit V]

/-- **The byte labels of an access's label**, in group `g`: an access of `size` bytes gives `size`
labels, byte `i` at `x.byte i` with the `i`-th byte read and written (`ByteInit.v₀` past the
list's end); a label without a location gives itself, a fence keeping its mode in group `g` at a
location of size zero. -/
def ILab.expand (g : Nat) : ILab Md Blk V O → List (BLab Md Blk V O)
  | .rd m x v => (List.range x.size).map fun i => .rd ⟨m, g, x, i⟩ (x.byte i) (v.getD i v₀)
  | .wr m x v => (List.range x.size).map fun i => .wr ⟨m, g, x, i⟩ (x.byte i) (v.getD i v₀)
  | .upd m x vr vw => (List.range x.size).map fun i =>
      .upd ⟨m, g, x, i⟩ (x.byte i) (vr.getD i v₀) (vw.getD i v₀)
  | .fence m => [.fence ⟨m, g, { blk := default, off := 0, size := 0 }, 0⟩]
  | .obs o => [.obs o]
  | .spawn t k => [.spawn t k]
  | .join t => [.join t]
  | .early t => [.early t]
  | .rejoin t => [.rejoin t]
  | .detach t => [.detach t]
  | .arrive b n k => [.arrive b n k]
  | .leave b n d => [.leave b n d]
  | .drop b n k => [.drop b n k]

/-- The number of byte labels of a label: its location's size for an access, one otherwise. -/
def ILab.width : ILab Md Blk V O → Nat
  | .rd _ x _ | .wr _ x _ | .upd _ x _ _ => x.size
  | _ => 1

/-- An access gives one byte label per byte it touches, any other label one. -/
theorem ILab.expand_length (g : Nat) (l : ILab Md Blk V O) :
    (ILab.expand g l).length = l.width := by
  cases l <;> simp [ILab.expand, ILab.width]

/-- **The byte labels touch exactly the access's bytes**: a cell is the location of one of the
byte labels iff the label accesses a location that has it. -/
theorem ILab.expand_loc_has (g : Nat) (l : ILab Md Blk V O) (c : ByteLoc Blk) :
    (∃ b ∈ ILab.expand g l, b.loc? = some c) ↔ ∃ x, l.loc? = some x ∧ x.Has c := by
  cases l with
  | rd m x v | wr m x v | upd m x v _ =>
    simp only [ILab.expand, List.mem_map, List.mem_range, Lab.loc?, Option.some.injEq,
      exists_eq_left']
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, h⟩
      obtain rfl : x.byte i = c := Option.some.inj h
      exact x.has_byte hi
    · intro h
      obtain ⟨i, hi, rfl⟩ := AccLoc.byte_of_has h
      exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩
  | _ => simp [ILab.expand, Lab.loc?]

/-- **Every byte label keeps the access's mode and names group `g`**. -/
theorem ILab.expand_mode (g : Nat) (l : ILab Md Blk V O) :
    ∀ b ∈ ILab.expand g l, ∀ m, b.mode? = some m → l.mode? = some m.md ∧ m.grp = g := by
  cases l <;> simp +contextual [ILab.expand, Lab.mode?]

/-- The byte labels read and write as the access does: a byte label reads (writes) iff the access
does. -/
theorem ILab.expand_kind (g : Nat) (l : ILab Md Blk V O) :
    ∀ b ∈ ILab.expand g l, b.isR = l.isR ∧ b.isW = l.isW := by
  cases l <;> simp +contextual [ILab.expand, Lab.isR, Lab.isW]

/-- **The bytes read come back**: when the list read has the location's size, the byte labels'
values read, in order, are that list. -/
theorem ILab.expand_rvals (g : Nat) {m : Md} {x : AccLoc Blk} {v : List V}
    (hv : v.length = x.size) :
    (ILab.expand (O := O) g (.rd m x v)).filterMap Lab.rval? = v := by
  simp only [ILab.expand, List.filterMap_map]
  apply List.ext_getElem <;> simp [Lab.rval?, hv, Function.comp_def]
  intro i _ h; rw [List.getElem?_eq_getElem (by omega)]; rfl

/-- The bytes written come back likewise. -/
theorem ILab.expand_wvals (g : Nat) {m : Md} {x : AccLoc Blk} {v : List V}
    (hv : v.length = x.size) :
    (ILab.expand (O := O) g (.wr m x v)).filterMap Lab.wval? = v := by
  simp only [ILab.expand, List.filterMap_map]
  apply List.ext_getElem <;> simp [Lab.wval?, hv, Function.comp_def]
  intro i _ h; rw [List.getElem?_eq_getElem (by omega)]; rfl

end

end FVM.Memory.Binding
