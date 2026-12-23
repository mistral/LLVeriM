import LLVM2Lean.IR.Memory.DataLayout
import LLVM2Lean.IR.Memory.Byte

/-!
# Encoding values as bytes (docs: memory, "Encoding values as bytes")

`encode t v` is the byte string a `store t v` writes and `decode t bs` the value a `load t` reads
from `bs`. Both follow the x86-64 Linux layout (`Memory.DataLayout`): little endian, `t.storeSize`
bytes.

| type | `encode` | `decode` |
|---|---|---|
| `iN`, FP (bits, docs: floating point, "Values are their bits") | `N` bits zero-extended to whole bytes (`LangRef c46feed:12569-12576`); poison ⇒ poison bytes | any poison bit, any pointer fragment, or a nonzero excess bit (`LangRef c46feed:12475-12479`) ⇒ poison |
| `bN` (`N` a multiple of 8) | the bytes as they are | the bytes as they are |
| `ptr addrspace(s)` | `.val p`: the 8 fragments of `p` at space `s`; `.noprov a`: the data bits of `a`; poison ⇒ poison bytes | the 8 fragments of one `p` at space `s`, in order ⇒ `p`; 8 defined data bytes ⇒ `noprov` of their value; otherwise poison (fragments stored at another space included) |
| `<n x T>` | lanes packed without padding, lane 0 lowest (`LangRef c46feed:4951-4967`) | lane-wise; for sub-byte lanes a lane is poison iff one of its bits is |
| `[n x T]` | elements at stride `T.allocSize`; the bytes after each element's store size are padding | element-wise, padding ignored (`LangRef c46feed:12480-12483`) |
| struct | fields at their offsets; padding is poison | field-wise, padding ignored |

**Bytes of another kind than the type read** follow, by analogy, `bitcast`'s rules for a value of
the byte type `bN` (`LangRef c46feed:13675-13698`). LangRef's `load` describes loading a value at a
type other than the one used to store it in the `bitcast` section (`LangRef c46feed:12485-12486`),
which says how pointer bits and poison bits read at another type only for a byte-type source: from
any other type, `bitcast` converts a pointer to a pointer or a byte only
(`LangRef c46feed:13664-13668`). The semantics applies those rules to the `iN`, floating-point and
`ptr` loads of whatever bytes memory holds, so a poison bit makes a scalar poison (`:13683-13684`,
`:13694-13695`), and:
* **Pointers read as integers**: `decode` gives poison; a *scalar* integer load reads the address
  bytes instead (`Mem.loadBytes`; the byte type's rule, `LangRef c46feed:13692-13698`, since every
  block has an address, docs: memory, "Pointer bytes read as an integer"), so `decode` itself is
  layout-free and the laws keep it. Integer and floating-point leaves of aggregates and vectors read
  them the same way (`Ty.intMask`, `resolveMask`).
* **Integer bytes read as a pointer** give a pointer without provenance, the byte type's rule for
  bits that are not those of one pointer in order (`LangRef c46feed:13681-13690`), the same result
  as `inttoptr` (docs: pointers, "inttoptr: an address without provenance"); an access through it is
  `unsupported` (UB at address 0, `Mem.noprovAccess`), so it is no more defined than LLVM. Fragments
  that are mixed, misordered or of different pointers have the address of their bits under that
  rule: `decode` gives poison, but a pointer load first reads each fragment as its address byte
  (`Mem.loadBytes`), so the load gives that address without provenance, as `bitcast` does. A
  pointer leaf of an aggregate or a vector of such fragments, and a parameter's fragments, stay
  poison there, and the load the semantics runs answers `unsupported` (`Mem.loadU`,
  `Fixed.loadHidesAddr`).

**Padding** is written as poison, LangRef's `undef` (`LangRef c46feed:12579`) read as poison
(docs: readings of LangRef, "undef read as poison"); in a global's initial value it is zero, as are
the bytes past the value to the block's size, unless the initialiser is `undef` or `poison` in every
byte (`encodeInit`).

Ill-typed values (rejected by the checker, `Ty.admits`) encode as poison bytes of the right length,
so `length_encode` holds unconditionally. Vectors whose total width is not a whole number of bytes
have an unspecified memory layout (`LangRef c46feed:5003-5006`) and are not `Ty.storable`: `load` and
`store` reject them as `unsupported`.
-/

namespace LLVM2Lean.IR

/-- The padding at the end of a struct: its store size minus the end of its last field. -/
def Ty.tailPad (t : Ty) : Nat :=
  match t with
  | .struct packed fs => t.storeSize - (Ty.layoutFields packed fs 0 1).1
  | _ => 0

/-! ## Scalars -/

/-- The bytes of an `iN` payload: `N` bits zero-extended to `⌈N/8⌉` bytes, or poison bytes. -/
def PVal.encode {w : Nat} : PVal w → List Byte
  | .val b => Bytes.ofRaw ((w + 7) / 8) b.toNat 0
  | .poison => Byte.poisons ((w + 7) / 8)

/-- Read an `iN` payload: defined iff every bit is defined data and the excess bits above `N` are
zero (`LangRef c46feed:12475-12479`: a non-byte-sized load "behaves like a byte-sized load followed
by a `trunc nuw`"). -/
def PVal.decode (w : Nat) (bs : List Byte) : PVal w :=
  match Bytes.raw bs with
  | some (v, 0) => if v < 2 ^ w then .val (BitVec.ofNat w v) else .poison
  | _ => .poison

/-- The 8 little-endian fragments of a pointer stored at type `ptr addrspace(as)`. -/
def Ptr.frags (p : Ptr) (as : AddrSpace := 0) : List Byte :=
  (List.finRange 8).map fun i => Byte.frag p i as

/-- **A pointer that keeps no integer provenance** (`PPtr.noprov`'s `res`, `sole` and `st` at their
defaults): what a store and a reload give back unchanged (`PPtr.decode_encode`). A store writes an
address without provenance as data bytes, so the reload has nothing resolved (docs: pointers,
"inttoptr: an address without provenance"). -/
def PPtr.resFree : PPtr → Bool
  | .noprov _ r s st => r.isNone && !s && st.isNone
  | _ => true

mutual
/-- **A value whose pointer leaves keep no integer provenance** (`PPtr.resFree`): the values a
store and a reload give back unchanged (`decode_encode`). -/
def Val.resFree : Val → Bool
  | .ptr p => p.resFree
  | .vec vs => Val.resFreeList vs
  | .agg vs => Val.resFreeList vs
  | _ => true
/-- `Val.resFree` on every value of a list. -/
def Val.resFreeList : List Val → Bool
  | [] => true
  | v :: vs => v.resFree && Val.resFreeList vs
end

theorem Val.resFreeList_iff : ∀ {vs : List Val}, Val.resFreeList vs = true ↔ ∀ v ∈ vs, v.resFree = true
  | [] => by simp [Val.resFreeList]
  | v :: vs => by simp [Val.resFreeList, Val.resFreeList_iff (vs := vs)]

/-- The bytes of a pointer value stored at type `ptr addrspace(as)`. -/
def PPtr.encode (as : AddrSpace := 0) : PPtr → List Byte
  | .val p => p.frags as
  | .noprov a .. => Bytes.ofRaw 8 a.toNat 0
  | .poison => Byte.poisons 8

/-- Read a pointer at type `ptr addrspace(as)`: the fragments of one pointer stored at that
space, in order, give it back with its provenance; defined data bytes give an address without
provenance (`bitcast`'s rule for a byte-type value, `LangRef c46feed:13681-13690`, applied to
loads by analogy: the module doc); anything else is poison (a poison bit, fragments whose
address would need the layout, or the fragments of a pointer stored at another space, whose bits
mean another address there). A scalar pointer load gives fragments their address first
(`Mem.loadBytes`). -/
def PPtr.decode (bs : List Byte) (as : AddrSpace := 0) : PPtr :=
  match bs with
  | .frag p _ _ :: _ => if bs = p.frags as then .val p else .poison
  | _ =>
    match Bytes.raw bs with
    | some (a, 0) => .noprov (BitVec.ofNat 64 a)
    | _ => .poison

/-! ## Sub-byte vector lanes -/

/-- One lane of `<n x iw>` as `(data, mask)`; a lane of the wrong shape is poison. -/
def laneBits (w : Nat) : Val → Nat × Nat
  | .int w' (.val b) => if w' = w then (b.toNat, 0) else (0, 2 ^ w - 1)
  | _ => (0, 2 ^ w - 1)

/-- Lanes packed without padding, lane 0 in the low bits (`LangRef c46feed:4961-4964`). -/
def packLanes (w : Nat) : List Val → Nat × Nat
  | [] => (0, 0)
  | v :: vs => ((laneBits w v).1 + 2 ^ w * (packLanes w vs).1,
                (laneBits w v).2 + 2 ^ w * (packLanes w vs).2)

/-- `n` lanes of width `w` from packed data `d` and mask `m`; a lane with a poison bit is poison. -/
def unpackLanes (w : Nat) : Nat → Nat → Nat → List Val
  | 0, _, _ => []
  | n + 1, d, m =>
    .int w (if m % 2 ^ w = 0 then .val (BitVec.ofNat w d) else .poison) ::
      unpackLanes w n (d / 2 ^ w) (m / 2 ^ w)

/-! ## Typed encoding and decoding -/

mutual
/-- The bytes `store t v` writes: `t.storeSize` of them (`length_encode`). -/
def encode : Ty → Val → List Byte
  | .int w, .int w' v => if w' = w then v.encode else Byte.poisons ((w + 7) / 8)
  | .fp f, .int w' v => if w' = f.width then v.encode else Byte.poisons ((f.width + 7) / 8)
  | .ptr as, .ptr p => p.encode as
  | .byte w, .byte bs => if bs.length = (w + 7) / 8 then bs else Byte.poisons ((w + 7) / 8)
  | .vec n t, .vec vs =>
    if vs.length = n then
      if t.bits % 8 = 0 then (vs.map (encode t)).flatten
      else match t with
        | .int w => Bytes.ofRaw ((n * w + 7) / 8) (packLanes w vs).1 (packLanes w vs).2
        | _ => Byte.poisons ((n * t.bits + 7) / 8)
    else Byte.poisons ((n * t.bits + 7) / 8)
  | .arr n t, .agg vs =>
    if vs.length = n then
      (vs.map fun v => encode t v ++ Byte.poisons (t.allocSize - t.storeSize)).flatten
    else Byte.poisons (n * t.allocSize)
  | .struct packed fs, .agg vs =>
    if vs.length = fs.length then
      encodeFields packed fs vs 0 ++ Byte.poisons (Ty.struct packed fs).tailPad
    else Byte.poisons (Ty.struct packed fs).storeSize
  | t, _ => Byte.poisons t.storeSize
/-- Struct fields from offset `off`: alignment padding, the field, its tail padding. -/
def encodeFields (packed : Bool) : List Ty → List Val → Nat → List Byte
  | [], _, _ => []
  | t :: ts, vs, off =>
    let o := alignTo off (t.fieldAlign packed)
    Byte.poisons (o - off) ++ encode t (vs.headD .unit) ++
      Byte.poisons (t.allocSize - t.storeSize) ++ encodeFields packed ts vs.tail (o + t.allocSize)
end

mutual
/-- The value `load t` reads from `t.storeSize` bytes. -/
def decode : Ty → List Byte → Val
  | .void, _ => .unit
  | .int w, bs => .int w (PVal.decode w bs)
  | .fp f, bs => .int f.width (PVal.decode f.width bs)
  | .ptr as, bs => .ptr (PPtr.decode bs as)
  | .byte w, bs => .byte (Bytes.fit ((w + 7) / 8) bs)
  | .vec n t, bs =>
    if t.bits % 8 = 0 then .vec ((Bytes.chunks t.storeSize n bs).map (decode t))
    else match t with
      | .int w =>
        match Bytes.raw bs with
        | some (d, m) => .vec (unpackLanes w n d m)
        | none => .vec (List.replicate n (.int w .poison))
      | _ => .vec ((Bytes.chunks t.storeSize n bs).map (decode t))
  | .arr n t, bs => .agg ((Bytes.chunks t.allocSize n bs).map fun c => decode t (c.take t.storeSize))
  | .struct packed fs, bs => .agg (decodeFields packed fs bs 0)
/-- Struct fields from offset `off`; `bs` starts at `off`. -/
def decodeFields (packed : Bool) : List Ty → List Byte → Nat → List Val
  | [], _, _ => []
  | t :: ts, bs, off =>
    let o := alignTo off (t.fieldAlign packed)
    let rest := bs.drop (o - off)
    decode t (rest.take t.storeSize) :: decodeFields packed ts (rest.drop t.allocSize) (o + t.allocSize)
end

/-! ## Which values and types memory handles -/

mutual
/-- `v` is a value of type `t` (floating-point values are their bits, docs: floating point, "Values
are their bits"). The checker guarantees it for every stored value; `store` checks it and fails with
`illFormed` otherwise. -/
def Ty.admits : Ty → Val → Bool
  | .void, .unit => true
  | .int w, .int w' _ => w' == w
  | .fp f, .int w' _ => w' == f.width
  | .ptr _, .ptr _ => true
  | .byte w, .byte bs => bs.length == (w + 7) / 8
  | .vec n t, .vec vs => vs.length == n && vs.all (Ty.admits t)
  | .arr n t, .agg vs => vs.length == n && vs.all (Ty.admits t)
  | .struct _ fs, .agg vs => Ty.admitsFields fs vs
  | _, _ => false
def Ty.admitsFields : List Ty → List Val → Bool
  | [], [] => true
  | t :: ts, v :: vs => Ty.admits t v && Ty.admitsFields ts vs
  | _, _ => false
end

/-- Element types of vectors (`LangRef c46feed:5018-5020`: integer, floating-point or pointer). -/
def Ty.isVecElt : Ty → Bool
  | .int w => 0 < w
  | .fp _ | .ptr _ => true
  | _ => false

mutual
/-- Types with a specified memory layout: sized (not `void`), `iN` with `N ≥ 1`, `bN` with `N` a
positive multiple of 8 (the widths the semantics supports), and non-empty vectors
(`LangRef c46feed:5022-5023`) whose total width is a whole number of bytes
(`LangRef c46feed:5003-5006`). `load` and `store` of any other type are `unsupported`. -/
def Ty.storable : Ty → Bool
  | .void => false
  | .int w => 0 < w
  | .byte w => 0 < w && w % 8 == 0
  | .fp _ | .ptr _ => true
  | .vec n t => 0 < n && t.isVecElt && n * t.bits % 8 == 0
  | .arr _ t => Ty.storable t
  | .struct _ fs => Ty.storableFields fs
def Ty.storableFields : List Ty → Bool
  | [] => true
  | t :: ts => Ty.storable t && Ty.storableFields ts
end

mutual
/-- The all-poison value of a type: what a load from uninitialised or dead memory gives. -/
def Ty.poison : Ty → Val
  | .void => .unit
  | .int w => .int w .poison
  | .fp f => .int f.width .poison
  | .ptr _ => .ptr .poison
  | .byte w => .byte (Byte.poisons ((w + 7) / 8))
  | .vec n t => .vec (List.replicate n (Ty.poison t))
  | .arr n t => .agg (List.replicate n (Ty.poison t))
  | .struct _ fs => .agg (Ty.poisonFields fs)
def Ty.poisonFields : List Ty → List Val
  | [] => []
  | t :: ts => Ty.poison t :: Ty.poisonFields ts
end

/-! ## Round trips

`length_encode`: a store writes exactly `t.storeSize` bytes. `decode_encode`: loading at the type
a value was stored at gives it back, at every type with a memory layout, poison values and poison
lanes included. The pieces: `PVal.decode_encode` (`iN`, FP), `PPtr.decode_encode` (all three
pointer forms, `noprov` included), `unpackLanes_packLanes` (sub-byte vector lanes), and the
chunking lemmas for arrays and struct fields. -/

@[simp] theorem length_poisons (n : Nat) : (Byte.poisons n).length = n := by simp [Byte.poisons]

@[simp] theorem PVal.length_encode {w : Nat} (v : PVal w) : v.encode.length = (w + 7) / 8 := by
  cases v <;> simp [PVal.encode]

@[simp] theorem Ptr.length_frags (p : Ptr) (as : AddrSpace) : (p.frags as).length = 8 := by
  simp [Ptr.frags]

@[simp] theorem PPtr.length_encode (p : PPtr) (as : AddrSpace) : (p.encode as).length = 8 := by
  cases p <;> simp [PPtr.encode]

theorem length_flatten_const {k : Nat} {l : List (List Byte)} (h : ∀ x ∈ l, x.length = k) :
    l.flatten.length = l.length * k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h x (by simp), ih fun y hy => h y (by simp [hy]), Nat.succ_mul, Nat.add_comm]

theorem Ty.layoutFields_fst (packed : Bool) : ∀ (fs : List Ty) (off al al' : Nat),
    (Ty.layoutFields packed fs off al).1 = (Ty.layoutFields packed fs off al').1
  | [], _, _, _ => rfl
  | _ :: ts, _, _, _ => Ty.layoutFields_fst packed ts _ _ _

theorem Ty.le_layoutFields (packed : Bool) : ∀ (fs : List Ty) (off al : Nat),
    off ≤ (Ty.layoutFields packed fs off al).1
  | [], _, _ => Nat.le_refl _
  | t :: ts, off, al => by
    simp only [Ty.layoutFields]
    have := le_alignTo off (if packed then 1 else (Ty.layout t).align)
    have := Ty.le_layoutFields packed ts
      (alignTo off (if packed then 1 else (Ty.layout t).align) + (Ty.layout t).allocSize)
      (max al (if packed then 1 else (Ty.layout t).align))
    omega

theorem Ty.layoutFields_le_storeSize (packed : Bool) (fs : List Ty) :
    (Ty.layoutFields packed fs 0 1).1 ≤ (Ty.struct packed fs).storeSize := by
  rw [Ty.storeSize_struct]; exact le_alignTo _ _

mutual
/-- `store t v` writes exactly `t.storeSize` bytes, whatever `v` is. -/
theorem length_encode : ∀ (t : Ty) (v : Val), (encode t v).length = t.storeSize
  | .void, v => by cases v <;> simp [encode] <;> rfl
  | .int w, v => by
    cases v <;> simp only [encode] <;> (try split) <;> (try subst_vars) <;> simp
  | .fp f, v => by
    cases v <;> simp only [encode] <;> (try split) <;> (try subst_vars) <;> simp
  | .ptr _, v => by cases v <;> simp [encode] <;> rfl
  | .byte w, v => by
    cases v <;> simp only [encode] <;> (try split) <;> simp [Ty.storeSize_byte] <;> omega
  | .vec n t, v => by
    cases v with
    | vec vs =>
      simp only [encode, Ty.storeSize_vec]
      split
      · rename_i hn
        split
        · rename_i h8
          rw [length_flatten_const (k := t.storeSize) (by
            intro x hx; simp only [List.mem_map] at hx
            obtain ⟨v, -, rfl⟩ := hx; exact length_encode t v)]
          simp only [List.length_map, hn, Ty.storeSize, Layout.storeSize]
          change n * ((t.bits + 7) / 8) = (n * t.bits + 7) / 8
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h8
          rw [hk, Nat.mul_left_comm]
          have e1 : (8 * k + 7) / 8 = k := by omega
          have e2 : (8 * (n * k) + 7) / 8 = n * k := by omega
          rw [e1, e2]
        · split <;> simp
      · simp
    | _ => simp [encode]
  | .arr n t, v => by
    cases v with
    | agg vs =>
      simp only [encode, Ty.storeSize_arr]
      split
      · rename_i hn
        rw [length_flatten_const (k := t.allocSize) (by
          intro x hx; simp only [List.mem_map] at hx
          obtain ⟨v, -, rfl⟩ := hx
          simp only [List.length_append, length_encode t v, length_poisons]
          have := Ty.storeSize_le_allocSize t; omega)]
        simp [hn]
      · simp
    | _ => simp [encode]
  | .struct packed fs, v => by
    cases v with
    | agg vs =>
      simp only [encode]
      split
      · have h := length_encodeFields packed fs vs 0 1
        have := Ty.layoutFields_le_storeSize packed fs
        simp only [List.length_append, length_poisons, Ty.tailPad]
        omega
      · simp
    | _ => simp [encode]
/-- The fields of a struct span from `off` to the end of the last field. -/
theorem length_encodeFields (packed : Bool) : ∀ (fs : List Ty) (vs : List Val) (off al : Nat),
    (encodeFields packed fs vs off).length + off = (Ty.layoutFields packed fs off al).1
  | [], _, _, _ => by simp [encodeFields, Ty.layoutFields]
  | t :: ts, vs, off, al => by
    simp only [encodeFields, Ty.layoutFields, List.length_append, length_poisons, length_encode t]
    have h := length_encodeFields packed ts vs.tail
      (alignTo off (t.fieldAlign packed) + t.allocSize) (max al (if packed then 1 else (Ty.layout t).align))
    have h1 := le_alignTo off (t.fieldAlign packed)
    have h2 := Ty.storeSize_le_allocSize t
    simp only [Ty.fieldAlign, Ty.abiAlign, Ty.allocSize] at h h1 h2 ⊢
    omega
end

theorem two_pow_le_byte_pow (w : Nat) : 2 ^ w ≤ 256 ^ ((w + 7) / 8) := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem PVal.decode_of_raw {w : Nat} {bs : List Byte} {v m : Nat} (h : Bytes.raw bs = some (v, m))
    (hm : m ≠ 0) : PVal.decode w bs = .poison := by
  unfold PVal.decode; rw [h]; split <;> simp_all

theorem PVal.decode_of_raw_none {w : Nat} {bs : List Byte} (h : Bytes.raw bs = none) :
    PVal.decode w bs = .poison := by
  unfold PVal.decode; rw [h]

/-- The round trip at `iN`, `N ≥ 1` (`i0` has no poison encoding: zero bytes). -/
theorem PVal.decode_encode {w : Nat} (hw : 0 < w) (v : PVal w) : PVal.decode w v.encode = v := by
  cases v with
  | val b =>
    have hb : b.toNat < 256 ^ ((w + 7) / 8) := Nat.lt_of_lt_of_le b.isLt (two_pow_le_byte_pow w)
    simp only [PVal.decode, PVal.encode,
      Bytes.raw_ofRaw_of_lt hb (Nat.pow_pos (by decide) : 0 < 256 ^ ((w + 7) / 8))]
    simp [b.isLt, BitVec.ofNat_toNat]
  | poison =>
    have : 256 ≤ 256 ^ ((w + 7) / 8) := by
      have := Nat.pow_le_pow_right (n := 256) (by decide) (show 1 ≤ (w + 7) / 8 by omega)
      simpa using this
    exact PVal.decode_of_raw (Bytes.raw_poisons _) (by omega)


theorem Ptr.frags_eq (p : Ptr) (as : AddrSpace) : p.frags as =
    [.frag p 0 as, .frag p 1 as, .frag p 2 as, .frag p 3 as, .frag p 4 as, .frag p 5 as,
      .frag p 6 as, .frag p 7 as] := rfl

theorem PPtr.decode_frags (p : Ptr) (as : AddrSpace) : PPtr.decode (p.frags as) as = .val p := by
  rw [Ptr.frags_eq]; simp only [PPtr.decode, ← Ptr.frags_eq]; simp

/-- Bytes without fragments decode through their raw view. -/
theorem PPtr.decode_of_raw {bs : List Byte} {r : Nat × Nat} {as : AddrSpace}
    (h : Bytes.raw bs = some r) :
    PPtr.decode bs as = if r.2 = 0 then .noprov (BitVec.ofNat 64 r.1) else .poison := by
  obtain ⟨a, m⟩ := r
  match bs, h with
  | [], h => simp at h; simp [PPtr.decode, ← h.1, ← h.2]
  | .bits v pm :: bs, h =>
    simp only [PPtr.decode, h]; split <;> simp_all

theorem PPtr.decode_encode (p : PPtr) (as : AddrSpace) (hr : p.resFree = true) :
    PPtr.decode (p.encode as) as = p := by
  cases p with
  | val p => exact PPtr.decode_frags p as
  | noprov a r s st =>
    simp only [PPtr.resFree, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hr
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hr
    rw [PPtr.encode, PPtr.decode_of_raw (Bytes.raw_ofRaw_of_lt (by have := a.isLt; omega) (by decide))]
    simp
  | poison => rw [PPtr.encode, PPtr.decode_of_raw (Bytes.raw_poisons 8)]; simp

def LaneOk (w : Nat) (v : Val) : Prop := ∃ x : PVal w, v = .int w x

theorem laneBits_lt {w : Nat} {v : Val} (h : LaneOk w v) :
    (laneBits w v).1 < 2 ^ w ∧ (laneBits w v).2 < 2 ^ w := by
  obtain ⟨x, rfl⟩ := h
  have : 0 < 2 ^ w := Nat.pow_pos (by decide)
  cases x with
  | val b => simp [laneBits, b.isLt]; omega
  | poison => simp [laneBits]; omega

theorem packLanes_lt {w : Nat} : ∀ {vs : List Val}, (∀ v ∈ vs, LaneOk w v) →
    (packLanes w vs).1 < 2 ^ (vs.length * w) ∧ (packLanes w vs).2 < 2 ^ (vs.length * w)
  | [], _ => by simp [packLanes]
  | v :: vs, h => by
    obtain ⟨h1, h2⟩ := laneBits_lt (h v (by simp))
    obtain ⟨h3, h4⟩ := packLanes_lt (vs := vs) fun u hu => h u (by simp [hu])
    simp only [packLanes, List.length_cons, Nat.succ_mul, Nat.pow_add]
    generalize 2 ^ (vs.length * w) = A at h3 h4 ⊢
    generalize 2 ^ w = B at h1 h2 ⊢
    constructor
    · have : B * ((packLanes w vs).1 + 1) ≤ B * A := Nat.mul_le_mul_left B h3
      rw [Nat.mul_comm A B]; rw [Nat.mul_add, Nat.mul_one] at this; omega
    · have : B * ((packLanes w vs).2 + 1) ≤ B * A := Nat.mul_le_mul_left B h4
      rw [Nat.mul_comm A B]; rw [Nat.mul_add, Nat.mul_one] at this; omega

theorem unpackLanes_packLanes {w : Nat} (hw : 0 < w) : ∀ {vs : List Val}, (∀ v ∈ vs, LaneOk w v) →
    unpackLanes w vs.length (packLanes w vs).1 (packLanes w vs).2 = vs
  | [], _ => rfl
  | v :: vs, h => by
    obtain ⟨h1, h2⟩ := laneBits_lt (h v (by simp))
    have hB : 0 < 2 ^ w := Nat.pow_pos (by decide)
    simp only [List.length_cons, unpackLanes, packLanes]
    rw [Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h1,
      Nat.div_eq_of_lt h2, Nat.zero_add, Nat.zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h2, unpackLanes_packLanes hw fun u hu => h u (by simp [hu])]
    obtain ⟨x, rfl⟩ := h v (by simp)
    have h2w : 2 ^ w - 1 ≠ 0 := by
      have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hw); omega
    cases x with
    | val b =>
      have : BitVec.ofNat w (b.toNat + 2 ^ w * (packLanes w vs).1) = b := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
      simp [laneBits, this]
    | poison => simp [laneBits, h2w]


theorem Ty.bits_mod_eight_of_isVecElt {t : Ty} (h : t.isVecElt = true) (h8 : t.bits % 8 ≠ 0) :
    ∃ w, t = .int w ∧ 0 < w := by
  cases t with
  | int w => exact ⟨w, rfl, by simpa [Ty.isVecElt] using h⟩
  | fp f => cases f <;> simp [Ty.bits, Ty.layout, FTy.width] at h8
  | ptr => simp [Ty.bits, Ty.layout] at h8
  | _ => simp [Ty.isVecElt] at h

theorem take_encode_pad (t : Ty) (v : Val) (k : Nat) :
    (encode t v ++ Byte.poisons k).take t.storeSize = encode t v := by
  rw [List.take_left' (length_encode t v)]

theorem Ty.storable_of_isVecElt {t : Ty} (h : t.isVecElt = true) : t.storable = true := by
  cases t <;> simp_all [Ty.isVecElt, Ty.storable]

theorem laneOk_of_admits {w : Nat} {v : Val} (h : (Ty.int w).admits v = true) : LaneOk w v := by
  cases v with
  | int w' x =>
    simp only [Ty.admits, beq_iff_eq] at h
    subst h; exact ⟨x, rfl⟩
  | _ => simp [Ty.admits] at h

theorem admitsFields_length : ∀ (fs : List Ty) (vs : List Val), Ty.admitsFields fs vs = true →
    vs.length = fs.length
  | [], [], _ => rfl
  | _ :: fs, _ :: vs, h => by
    simp only [Ty.admitsFields, Bool.and_eq_true] at h
    simp [admitsFields_length fs vs h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.admitsFields] at h

mutual
/-- **Round trip.** Loading at the type a value was stored at gives the value back, at every type
with a memory layout, poison included. -/
theorem decode_encode : ∀ (t : Ty) (v : Val), t.storable = true → t.admits v = true →
    v.resFree = true → decode t (encode t v) = v
  | .void, _, hs, _, _ => by simp [Ty.storable] at hs
  | .int w, .int w' x, hs, ha, _ => by
    simp only [Ty.storable, decide_eq_true_eq] at hs
    simp only [Ty.admits, beq_iff_eq] at ha
    subst ha
    simp [encode, decode, PVal.decode_encode hs]
  | .fp f, .int w' x, _, ha, _ => by
    simp only [Ty.admits, beq_iff_eq] at ha
    subst ha
    have : 0 < f.width := by cases f <;> decide
    simp [encode, decode, PVal.decode_encode this]
  | .ptr _, .ptr p, _, _, hr => by simp [encode, decode, PPtr.decode_encode _ _ hr]
  | .byte w, .byte bs, _, ha, _ => by
    simp only [Ty.admits, beq_iff_eq] at ha
    simp [encode, decode, ha, Bytes.fit_of_length]
  | .vec n t, .vec vs, hs, ha, hr => by
    simp only [Ty.storable, Bool.and_eq_true, beq_iff_eq] at hs
    simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha
    obtain ⟨hn, hall⟩ := ha
    subst hn
    by_cases h8 : t.bits % 8 = 0
    · simp only [encode, decode, ite_true, h8]
      have := Bytes.chunks_flatten (k := t.storeSize) (vs.map (encode t)) []
        (by intro x hx; simp only [List.mem_map] at hx; obtain ⟨v, -, rfl⟩ := hx; exact length_encode t v)
      simp only [List.append_nil, List.length_map] at this
      rw [this, List.map_map]
      congr 1
      conv => rhs; rw [← List.map_id vs]
      apply List.map_congr_left
      intro v hv
      exact decode_encode t v (Ty.storable_of_isVecElt hs.1.2) (hall v hv)
        (Val.resFreeList_iff.mp hr v hv)
    · obtain ⟨w, rfl, hw⟩ := Ty.bits_mod_eight_of_isVecElt hs.1.2 h8
      have hl : ∀ v ∈ vs, LaneOk w v := fun v hv => laneOk_of_admits (hall v hv)
      obtain ⟨h1, h2⟩ := packLanes_lt hl
      have hle := two_pow_le_byte_pow (vs.length * w)
      simp only [Ty.bits_int] at h8
      simp only [encode, decode, ite_true, h8, ite_false, Ty.bits_int]
      rw [Bytes.raw_ofRaw_of_lt (Nat.lt_of_lt_of_le h1 hle) (Nat.lt_of_lt_of_le h2 hle)]
      simp only [unpackLanes_packLanes hw hl]
  | .arr n t, .agg vs, hs, ha, hr => by
    simp only [Ty.storable] at hs
    simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha
    obtain ⟨hn, hall⟩ := ha
    subst hn
    simp only [encode, decode, ite_true]
    have := Bytes.chunks_flatten (k := t.allocSize)
      (vs.map fun v => encode t v ++ Byte.poisons (t.allocSize - t.storeSize)) []
      (by
        intro x hx; simp only [List.mem_map] at hx; obtain ⟨v, -, rfl⟩ := hx
        simp only [List.length_append, length_encode, length_poisons]
        have := Ty.storeSize_le_allocSize t; omega)
    simp only [List.append_nil, List.length_map] at this
    rw [this, List.map_map]
    congr 1
    conv => rhs; rw [← List.map_id vs]
    apply List.map_congr_left
    intro v hv
    simp only [Function.comp_apply, take_encode_pad, id]
    exact decode_encode t v hs (hall v hv) (Val.resFreeList_iff.mp hr v hv)
  | .struct packed fs, .agg vs, hs, ha, hr => by
    simp only [Ty.storable] at hs
    simp only [Ty.admits] at ha
    have hlen := admitsFields_length fs vs ha
    simp only [encode, decode, hlen, ite_true]
    rw [decodeFields_encodeFields packed fs vs 0 _ hs ha hr]
  | .int _, .ptr _, _, ha, _ | .int _, .byte _, _, ha, _ | .int _, .vec _, _, ha, _ | .int _, .agg _, _, ha, _
  | .int _, .unit, _, ha, _ | .fp _, .ptr _, _, ha, _ | .fp _, .byte _, _, ha, _ | .fp _, .vec _, _, ha, _
  | .fp _, .agg _, _, ha, _ | .fp _, .unit, _, ha, _ | .ptr _, .int .., _, ha, _ | .ptr _, .byte _, _, ha, _
  | .ptr _, .vec _, _, ha, _ | .ptr _, .agg _, _, ha, _ | .ptr _, .unit, _, ha, _
  | .byte _, .int .., _, ha, _ | .byte _, .ptr _, _, ha, _ | .byte _, .vec _, _, ha, _
  | .byte _, .agg _, _, ha, _ | .byte _, .unit, _, ha, _
  | .vec .., .int .., _, ha, _ | .vec .., .ptr _, _, ha, _ | .vec .., .byte _, _, ha, _
  | .vec .., .agg _, _, ha, _ | .vec .., .unit, _, ha, _
  | .arr .., .int .., _, ha, _ | .arr .., .ptr _, _, ha, _ | .arr .., .byte _, _, ha, _
  | .arr .., .vec _, _, ha, _ | .arr .., .unit, _, ha, _
  | .struct .., .int .., _, ha, _ | .struct .., .ptr _, _, ha, _ | .struct .., .byte _, _, ha, _
  | .struct .., .vec _, _, ha, _ | .struct .., .unit, _, ha, _ => by simp [Ty.admits] at ha
/-- The fields of a struct round-trip from any offset, whatever follows them. -/
theorem decodeFields_encodeFields (packed : Bool) : ∀ (fs : List Ty) (vs : List Val) (off : Nat)
    (rest : List Byte), Ty.storableFields fs = true → Ty.admitsFields fs vs = true →
    Val.resFreeList vs = true → decodeFields packed fs (encodeFields packed fs vs off ++ rest) off = vs
  | [], [], _, _, _, _, _ => by simp [decodeFields]
  | t :: ts, v :: vs, off, rest, hs, ha, hr => by
    simp only [Val.resFreeList, Bool.and_eq_true] at hr
    simp only [Ty.storableFields, Bool.and_eq_true] at hs
    simp only [Ty.admitsFields, Bool.and_eq_true] at ha
    have hle := le_alignTo off (t.fieldAlign packed)
    have hsa := Ty.storeSize_le_allocSize t
    simp only [encodeFields, decodeFields, List.headD_cons, List.tail_cons, List.append_assoc]
    rw [List.drop_left' (by simp)]
    have hpad : (encode t v ++ (Byte.poisons (t.allocSize - t.storeSize) ++
        (encodeFields packed ts vs (alignTo off (t.fieldAlign packed) + t.allocSize) ++ rest))).take
        t.storeSize = encode t v := List.take_left' (length_encode t v)
    have hdrop : (encode t v ++ (Byte.poisons (t.allocSize - t.storeSize) ++
        (encodeFields packed ts vs (alignTo off (t.fieldAlign packed) + t.allocSize) ++ rest))).drop
        t.allocSize = encodeFields packed ts vs (alignTo off (t.fieldAlign packed) + t.allocSize) ++ rest := by
      rw [← List.append_assoc]
      exact List.drop_left' (by simp [length_encode]; omega)
    rw [hpad, hdrop, decode_encode t v hs.1 ha.1 hr.1,
      decodeFields_encodeFields packed ts vs _ rest hs.2 ha.2 hr.2]
  | [], _ :: _, _, _, _, ha, _ | _ :: _, [], _, _, _, ha, _ => by simp [Ty.admitsFields] at ha
end

/-! ## Poison -/

/-- One poison bit makes an `iN` load poison (`bitcast`'s rule for a byte-type value,
`LangRef c46feed:13694-13695`, applied to loads by analogy: the module doc). -/
theorem decode_int_poison_bit {w : Nat} {bs : List Byte} {v m : Nat}
    (h : Bytes.raw bs = some (v, m)) (hm : m ≠ 0) : decode (.int w) bs = .int w .poison := by
  simp [decode, PVal.decode_of_raw h hm]

/-- A pointer fragment read as an integer is poison (docs: memory, "Encoding values as bytes"). -/
theorem decode_int_frag {w : Nat} (bs₁ bs₂ : List Byte) (p : Ptr) (i : Fin 8) (as : AddrSpace) :
    decode (.int w) (bs₁ ++ .frag p i as :: bs₂) = .int w .poison := by
  have : Bytes.raw (bs₁ ++ .frag p i as :: bs₂) = none := by
    induction bs₁ with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [ih]
  simp [decode, PVal.decode_of_raw_none this]

/-! ## Integer leaves (`Mem.loadBytes`)

A load resolves the pointer fragments it reads as integer bits to their address bytes
(`Mem.loadBytes`, `Mem.resolveByte`): at a scalar integer or floating-point type, and at the integer
and floating-point leaves of a vector, an array or a structure. `Ty.intMask` says which bytes of a
value of type `t` those leaves hold, in `encode`'s layout; `resolveMask` applies a byte map at them
only. A store never writes a fragment there (`resolveMask_encode`). -/

/-- An integer or floating-point type: its bytes are integer bits. -/
def Ty.intLike : Ty → Bool
  | .int _ | .fp _ => true
  | _ => false

mutual
/-- **The scalar leaves of a value of type `t` placed at `off`**, in `encode`'s layout: each leaf's
offset and type (an integer, floating-point, pointer or byte type; each lane of a vector whose lanes
are whole bytes, the whole vector otherwise), the elements of an array and the fields of a
structure. -/
def Ty.leaves : Ty → Nat → List (Nat × Ty)
  | .arr n t, off => (List.range n).flatMap fun i => Ty.leaves t (off + i * t.allocSize)
  | .struct packed fs, off => Ty.leavesFields packed fs off 0
  | .vec n t, off =>
    if t.bits % 8 = 0 then (List.range n).map fun i => (off + i * t.storeSize, t)
    else [(off, .vec n t)]
  | t, off => [(off, t)]
/-- `Ty.leaves` over struct fields, the struct at `base`, the next field from `off` in it. -/
def Ty.leavesFields (packed : Bool) : List Ty → Nat → Nat → List (Nat × Ty)
  | [], _, _ => []
  | t :: ts, base, off =>
    let o := alignTo off (t.fieldAlign packed)
    Ty.leaves t (base + o) ++ Ty.leavesFields packed ts base (o + t.allocSize)
end

mutual
/-- **The integer bytes of a value of type `t`** (`length_intMask`: `t.storeSize` of them, in
`encode`'s layout): `true` at the bytes of an integer or floating-point leaf, the lanes of a vector,
the elements of an array and the fields of a structure included; `false` at a pointer or byte-type
leaf and at padding. -/
def Ty.intMask : Ty → List Bool
  | .arr n t =>
    (List.replicate n (Ty.intMask t ++ List.replicate (t.allocSize - t.storeSize) false)).flatten
  | .struct packed fs =>
    Ty.intMaskFields packed fs 0 ++ List.replicate (Ty.struct packed fs).tailPad false
  | .vec n t => List.replicate (Ty.vec n t).storeSize t.intLike
  | t => List.replicate t.storeSize t.intLike
/-- `Ty.intMask` over struct fields from offset `off` (`encodeFields`'s layout). -/
def Ty.intMaskFields (packed : Bool) : List Ty → Nat → List Bool
  | [], _ => []
  | t :: ts, off =>
    let o := alignTo off (t.fieldAlign packed)
    List.replicate (o - off) false ++ Ty.intMask t ++ List.replicate (t.allocSize - t.storeSize) false ++
      Ty.intMaskFields packed ts (o + t.allocSize)
end

/-- **`r` applied to the bytes the mask marks**: byte `i` of `bs` is mapped when `ks[i]` is `true`;
the bytes past the mask are left alone. -/
def resolveMask (r : Byte → Byte) : List Bool → List Byte → List Byte
  | k :: ks, b :: bs => (if k then r b else b) :: resolveMask r ks bs
  | _, bs => bs

@[simp] theorem resolveMask_nil_left (r : Byte → Byte) (bs : List Byte) : resolveMask r [] bs = bs := by
  cases bs <;> rfl

@[simp] theorem length_resolveMask (r : Byte → Byte) :
    ∀ (ks : List Bool) (bs : List Byte), (resolveMask r ks bs).length = bs.length
  | _ :: ks, _ :: bs => by simp [resolveMask, length_resolveMask r ks bs]
  | [], bs => by simp
  | _ :: _, [] => rfl

theorem resolveMask_append (r : Byte → Byte) :
    ∀ {ks₁ : List Bool} {bs₁ : List Byte}, ks₁.length = bs₁.length → ∀ (ks₂ : List Bool)
      (bs₂ : List Byte), resolveMask r (ks₁ ++ ks₂) (bs₁ ++ bs₂) =
        resolveMask r ks₁ bs₁ ++ resolveMask r ks₂ bs₂
  | [], [], _, _, _ => by simp
  | _ :: ks, _ :: bs, h, ks₂, bs₂ => by
    simp only [List.cons_append, resolveMask]
    rw [resolveMask_append r (by simpa using h)]
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h

/-- A mask changes no byte that `r` fixes. -/
theorem resolveMask_of_fixed (r : Byte → Byte) :
    ∀ (ks : List Bool) (bs : List Byte), (∀ b ∈ bs, r b = b) → resolveMask r ks bs = bs
  | _ :: ks, b :: bs, h => by
    simp only [resolveMask, resolveMask_of_fixed r ks bs fun x hx => h x (by simp [hx])]
    split
    · rw [h b (by simp)]
    · rfl
  | [], bs, _ => by simp
  | _ :: _, [], _ => rfl

theorem resolveMask_false (r : Byte → Byte) :
    ∀ (n : Nat) (bs : List Byte), resolveMask r (List.replicate n false) bs = bs
  | 0, bs => by simp
  | _ + 1, [] => rfl
  | n + 1, b :: bs => by simp [List.replicate_succ, resolveMask, resolveMask_false r n bs]

/-- A byte map that fixes data bytes (`Mem.resolveByte` does) fixes the bytes `ofRaw` gives. -/
theorem ofRaw_fixed {r : Byte → Byte} (hr : ∀ v pm, r (.bits v pm) = .bits v pm) :
    ∀ (k d pm : Nat), ∀ b ∈ Bytes.ofRaw k d pm, r b = b
  | 0, _, _, _, h => by simp [Bytes.ofRaw] at h
  | k + 1, d, pm, b, h => by
    simp only [Bytes.ofRaw, List.mem_cons] at h
    rcases h with rfl | h
    · exact hr _ _
    · exact ofRaw_fixed hr k _ _ b h

theorem poisons_fixed {r : Byte → Byte} (hr : ∀ v pm, r (.bits v pm) = .bits v pm) (n : Nat) :
    ∀ b ∈ Byte.poisons n, r b = b := by
  intro b hb
  simp only [Byte.poisons, List.mem_replicate] at hb
  rw [hb.2]; exact hr _ _

theorem pencode_fixed {r : Byte → Byte} (hr : ∀ v pm, r (.bits v pm) = .bits v pm) {w : Nat}
    (x : PVal w) : ∀ b ∈ x.encode, r b = b := by
  cases x
  · exact ofRaw_fixed hr _ _ _
  · exact poisons_fixed hr _

/-- An integer-like type's bytes hold no fragment: a data-fixing map fixes them. -/
theorem encode_fixed_intLike {r : Byte → Byte} (hr : ∀ v pm, r (.bits v pm) = .bits v pm)
    {t : Ty} (ht : t.intLike = true) (v : Val) : ∀ b ∈ encode t v, r b = b := by
  cases t <;> simp only [Ty.intLike, Bool.false_eq_true] at ht
  all_goals
    cases v <;> simp only [encode] <;> (try split) <;>
      first | exact pencode_fixed hr _ | exact poisons_fixed hr _

theorem encode_vec_fixed {r : Byte → Byte} (hr : ∀ v pm, r (.bits v pm) = .bits v pm) {n : Nat}
    {t : Ty} (ht : t.intLike = true) (v : Val) : ∀ b ∈ encode (.vec n t) v, r b = b := by
  cases v with
  | vec vs =>
    simp only [encode]
    split
    · split
      · intro b hb
        simp only [List.mem_flatten, List.mem_map] at hb
        obtain ⟨_, ⟨x, -, rfl⟩, hb⟩ := hb
        exact encode_fixed_intLike hr ht x b hb
      · split
        · exact ofRaw_fixed hr _ _ _
        · exact poisons_fixed hr _
    · exact poisons_fixed hr _
  | _ => exact poisons_fixed hr _

private theorem sum_replicate_nat (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

mutual
/-- `t.intMask` has `t.storeSize` entries, the length of `encode t v`. -/
theorem length_intMask : ∀ (t : Ty), (Ty.intMask t).length = t.storeSize
  | .arr n t => by
    simp only [Ty.intMask, List.length_flatten, List.map_replicate, sum_replicate_nat,
      List.length_append, length_intMask t, List.length_replicate, Ty.storeSize_arr]
    have := Ty.storeSize_le_allocSize t
    rw [Nat.add_sub_cancel' this]
  | .struct packed fs => by
    simp only [Ty.intMask, List.length_append, List.length_replicate, Ty.tailPad]
    have h := length_intMaskFields packed fs 0 1
    have := Ty.layoutFields_le_storeSize packed fs
    omega
  | .vec n t => by simp [Ty.intMask]
  | .void => by simp [Ty.intMask]
  | .int _ => by simp [Ty.intMask]
  | .fp _ => by simp [Ty.intMask]
  | .ptr _ => by simp [Ty.intMask]
  | .byte _ => by simp [Ty.intMask]
/-- The fields' mask spans from `off` to the end of the last field (`length_encodeFields`). -/
theorem length_intMaskFields (packed : Bool) : ∀ (fs : List Ty) (off al : Nat),
    (Ty.intMaskFields packed fs off).length + off = (Ty.layoutFields packed fs off al).1
  | [], _, _ => by simp [Ty.intMaskFields, Ty.layoutFields]
  | t :: ts, off, al => by
    simp only [Ty.intMaskFields, Ty.layoutFields, List.length_append, List.length_replicate,
      length_intMask t]
    have h := length_intMaskFields packed ts
      (alignTo off (t.fieldAlign packed) + t.allocSize) (max al (if packed then 1 else (Ty.layout t).align))
    have h1 := le_alignTo off (t.fieldAlign packed)
    have h2 := Ty.storeSize_le_allocSize t
    simp only [Ty.fieldAlign, Ty.abiAlign, Ty.allocSize] at h h1 h2 ⊢
    omega
end

/-- An array's elements one after the other, each with its padding. -/
theorem resolveMask_arr {r : Byte → Byte} (t : Ty) (ih : ∀ v, resolveMask r (Ty.intMask t) (encode t v) = encode t v) :
    ∀ (vs : List Val), resolveMask r
      (List.replicate vs.length (Ty.intMask t ++ List.replicate (t.allocSize - t.storeSize) false)).flatten
      (vs.map fun v => encode t v ++ Byte.poisons (t.allocSize - t.storeSize)).flatten =
        (vs.map fun v => encode t v ++ Byte.poisons (t.allocSize - t.storeSize)).flatten
  | [] => by simp
  | v :: vs => by
    simp only [List.length_cons, List.replicate_succ, List.flatten_cons, List.map_cons]
    have hl : (Ty.intMask t ++ List.replicate (t.allocSize - t.storeSize) false).length =
        (encode t v ++ Byte.poisons (t.allocSize - t.storeSize)).length := by
      simp [length_intMask, length_encode]
    rw [resolveMask_append r hl, resolveMask_arr t ih vs,
      resolveMask_append r (by simp [length_intMask, length_encode]), ih v, resolveMask_false]

mutual
/-- **A store's bytes hold no fragment at an integer leaf**: a data-fixing map at the integer bytes
(`Ty.intMask`) gives `encode t v` back. -/
theorem resolveMask_encode {r : Byte → Byte} (hr : ∀ v pm, r (.bits v pm) = .bits v pm) :
    ∀ (t : Ty) (v : Val), resolveMask r (Ty.intMask t) (encode t v) = encode t v
  | .arr n t, v => by
    cases v with
    | agg vs =>
      simp only [Ty.intMask, encode]
      split
      · rename_i hn
        subst hn
        exact resolveMask_arr t (resolveMask_encode hr t) vs
      · exact resolveMask_of_fixed r _ _ (poisons_fixed hr _)
    | _ => exact resolveMask_of_fixed r _ _ (poisons_fixed hr _)
  | .struct packed fs, v => by
    cases v with
    | agg vs =>
      simp only [Ty.intMask, encode]
      split
      · have h1 := length_intMaskFields packed fs 0 1
        have h2 := length_encodeFields packed fs vs 0 1
        rw [resolveMask_append r (by omega), resolveMaskFields_encode hr packed fs vs 0,
          resolveMask_false]
      · exact resolveMask_of_fixed r _ _ (poisons_fixed hr _)
    | _ => exact resolveMask_of_fixed r _ _ (poisons_fixed hr _)
  | .vec n t, v => by
    simp only [Ty.intMask]
    cases ht : t.intLike
    · exact resolveMask_false r _ _
    · exact resolveMask_of_fixed r _ _ (encode_vec_fixed hr ht v)
  | .int w, v => resolveMask_of_fixed r _ _ (encode_fixed_intLike hr rfl v)
  | .fp f, v => resolveMask_of_fixed r _ _ (encode_fixed_intLike hr rfl v)
  | .ptr _, v => resolveMask_false r _ _
  | .byte _, v => resolveMask_false r _ _
  | .void, v => resolveMask_false r _ _
/-- `resolveMask_encode` over struct fields from offset `off`. -/
theorem resolveMaskFields_encode {r : Byte → Byte} (hr : ∀ v pm, r (.bits v pm) = .bits v pm)
    (packed : Bool) : ∀ (fs : List Ty) (vs : List Val) (off : Nat),
    resolveMask r (Ty.intMaskFields packed fs off) (encodeFields packed fs vs off) =
      encodeFields packed fs vs off
  | [], _, _ => by simp [Ty.intMaskFields, encodeFields]
  | t :: ts, vs, off => by
    simp only [Ty.intMaskFields, encodeFields, List.append_assoc]
    rw [resolveMask_append r (by simp), resolveMask_false,
      resolveMask_append r (by simp [length_intMask, length_encode]), resolveMask_encode hr t,
      resolveMask_append r (by simp), resolveMask_false, resolveMaskFields_encode hr packed ts]
end

/-- A map that fixes every byte of the string fixes it under any mask. -/
theorem resolveMask_poisons {r : Byte → Byte} (hr : r Byte.poison = Byte.poison) (ks : List Bool)
    (n : Nat) : resolveMask r ks (Byte.poisons n) = Byte.poisons n :=
  resolveMask_of_fixed r ks _ fun b hb => by
    simp only [Byte.poisons, List.mem_replicate] at hb; rw [hb.2, hr]

/-! ## Global initialisers -/

mutual
/-- Byte `i` of a `t` in memory is padding: no part of the value covers it. A struct's bytes
before a field (its alignment) and after its last field, and an array element's bytes past its
store size (the element's tail, up to its allocation size); vectors are bit-packed and scalars
cover their store size, so they have none. -/
def Ty.isPad : Ty → Nat → Bool
  | .arr _ t, i => t.storeSize ≤ i % t.allocSize || t.isPad (i % t.allocSize)
  | .struct packed fs, i => Ty.isPadFields packed fs 0 i
  | _, _ => false
/-- `Ty.isPad` over struct fields placed from offset `off` (`encodeFields`). -/
def Ty.isPadFields (packed : Bool) : List Ty → Nat → Nat → Bool
  | [], off, i => off ≤ i
  | t :: ts, off, i =>
    let o := alignTo off (t.fieldAlign packed)
    if i < o then true
    else if i < o + t.storeSize then t.isPad (i - o)
    else if i < o + t.allocSize then true
    else Ty.isPadFields packed ts (o + t.allocSize) i
end

/-- **The bytes a global's initialiser `v : t` gives its block**: `encode t v` with the padding
(`Ty.isPad`) zero rather than poison, and zero past the value, to the block's `size`. LangRef gives
no rule for the padding of an initialiser (only a `store` fills padding "with undef",
`LangRef c46feed:12579-12580`), and `zeroinitializer` "is always exactly equivalent to using explicit
zero initializers" (`LangRef c46feed:5325-5329`), so one rule must serve every initialiser; LLVM's is
zero: the code generator emits zero padding (`AsmPrinter`), and the optimizer folds a load of a
constant global's padding to zero (`ReadDataFromGlobal`, "Reading type padding, return zero",
`ConstantFolding.cpp:547-549` at `llvmorg-23.1.3`). Poison padding made a C struct passed by value
from a zero-initialised global poison (GCC torture `921117-1`, where llubi and codegen read 0).
An initialiser that is poison in every byte (`undef` or `poison`, `undef` read as poison,
`Val.poisonOf`; LLVM makes an aggregate of poison elements `poison`) is poison in every byte of the
block, padding and tail included: the value is undefined in every byte, padding included, and LLVM
folds a load from a constant global so initialised to `undef` or `poison` before it would read
padding (`ConstantFoldLoadFromUniformValue`, first in `ConstantFoldLoadFromConstPtr`). Zero there
would make the semantics more defined than LLVM. -/
def encodeInit (t : Ty) (v : Val) (size : Nat) : List Byte :=
  if (encode t v).all (· == Byte.poison) then Byte.poisons size else
  (encode t v).mapIdx (fun i b => if t.isPad i then Byte.ofBits 0 else b) ++
    List.replicate (size - t.storeSize) (Byte.ofBits 0)

theorem length_encodeInit {t : Ty} (v : Val) {size : Nat} (h : t.storeSize ≤ size) :
    (encodeInit t v size).length = size := by
  unfold encodeInit
  split
  · simp
  · simp [length_encode]; omega

end LLVM2Lean.IR
