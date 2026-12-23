import LLVM2Lean.IR.Basic

/-!
# Memory bytes (docs: memory, "Bytes")

A byte of memory (`Byte`, in `LLVM2Lean.IR.Basic` because values of the byte type hold bytes too) is
eight data bits with a per-bit poison mask, one of the eight little-endian fragments of a pointer,
or an unspecified byte (`Byte.unspec`). Fragments keep provenance exact through memory: a pointer
stored and reloaded keeps its block, and an out-of-bounds pointer laundered through memory stays
out of bounds of *its* block (docs: memory, "Bytes").

The per-bit mask is what LangRef's byte type `bN` needs (each bit an integer bit, part of a pointer
value, or `poison`, `LangRef c46feed:4764-4768`): a value of type `bN` is its bytes (`Val.byte`), and
`memcpy` keeps it too, while typed loads collapse it (per lane for a vector). A poison bit makes the
whole `iN` poison: `bitcast`'s rule for a value of the byte type (`LangRef c46feed:13694-13695`),
which the semantics applies to typed loads by analogy. LangRef's `load` describes a load at a type
other than the stored one in the `bitcast` section (`LangRef c46feed:12485-12486`), whose rules for
pointer and poison bits are given for a byte-type source only (from another type a pointer converts
only to a pointer or a byte, `LangRef c46feed:13664-13668`; `LLVM2Lean.IR.Memory.Encode`).
Uninitialised memory is poison (docs: readings of LangRef, "undef read as poison"), so an absent
byte reads as `Byte.poison`.

This file also gives the *raw view* of a byte string as two little-endian naturals, the data bits
and the poison mask, which is how integers, floating-point values and vectors are encoded
(`LLVM2Lean.IR.Memory.Encode`).
-/

namespace LLVM2Lean.IR

namespace Bytes

/-- The raw little-endian view of a byte string: `(data, mask)` as naturals, or `none` if a pointer
fragment occurs (a fragment has no data bits without an address layout, docs: memory, "Bytes") or an
unspecified byte (`Byte.unspec`: its bits are no value the semantics chooses). -/
def raw : List Byte → Option (Nat × Nat)
  | [] => some (0, 0)
  | .bits v pm :: bs => (raw bs).map fun r => (v.toNat + 256 * r.1, pm.toNat + 256 * r.2)
  | .frag .. :: _ => none
  | .unspec :: _ => none

@[simp] theorem raw_nil : raw [] = some (0, 0) := rfl

@[simp] theorem raw_bits (v pm : BitVec 8) (bs : List Byte) :
    raw (.bits v pm :: bs) = (raw bs).map fun r => (v.toNat + 256 * r.1, pm.toNat + 256 * r.2) :=
  rfl

@[simp] theorem raw_frag (p : Ptr) (i : Fin 8) (as : AddrSpace) (bs : List Byte) :
    raw (.frag p i as :: bs) = none :=
  rfl

@[simp] theorem raw_unspec (bs : List Byte) : raw (.unspec :: bs) = none := rfl

private theorem mod_pow_succ (x k : Nat) : x % 256 ^ (k + 1) = x % 256 + 256 * (x / 256 % 256 ^ k) := by
  rw [Nat.pow_succ', Nat.mod_mul]

/-- Reading back the raw view of `k` bytes gives the data and mask modulo `256 ^ k`. -/
theorem raw_ofRaw (k v pm : Nat) : raw (ofRaw k v pm) = some (v % 256 ^ k, pm % 256 ^ k) := by
  induction k generalizing v pm with
  | zero => simp [ofRaw, Nat.mod_one]
  | succ k ih => simp [ofRaw, ih, BitVec.toNat_ofNat, mod_pow_succ]

theorem raw_ofRaw_of_lt {k v pm : Nat} (hv : v < 256 ^ k) (hpm : pm < 256 ^ k) :
    raw (ofRaw k v pm) = some (v, pm) := by
  rw [raw_ofRaw, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hpm]

/-- The raw view of `k` bytes is bounded by `256 ^ k`. -/
theorem raw_lt {bs : List Byte} {v pm : Nat} (h : raw bs = some (v, pm)) :
    v < 256 ^ bs.length ∧ pm < 256 ^ bs.length := by
  induction bs generalizing v pm with
  | nil => simp at h; simp [← h.1, ← h.2]
  | cons b bs ih =>
    cases b with
    | frag | unspec => simp at h
    | bits x m =>
      simp only [raw_bits, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨r, q⟩, hr, rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih hr
      have := x.isLt; have := m.isLt
      simp only [List.length_cons, Nat.pow_succ']
      constructor <;> omega

/-- A byte string that is entirely poison has an all-ones mask. -/
theorem raw_poisons (n : Nat) : raw (Byte.poisons n) = some (0, 256 ^ n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Byte.poisons, List.replicate_succ, Byte.poison] at ih ⊢
    rw [raw_bits, ih]
    have h1 : (0xFF : BitVec 8).toNat = 255 := rfl
    have h0 : (0 : BitVec 8).toNat = 0 := rfl
    have := Nat.pow_pos (n := n) (show 0 < 256 by decide)
    simp only [Option.map_some, h0, h1, Nat.pow_succ', Option.some.injEq, Prod.mk.injEq]
    refine ⟨trivial, ?_⟩
    generalize 256 ^ n = a at this ⊢
    omega

/-- `n` chunks of `k` bytes. -/
def chunks (k : Nat) : Nat → List Byte → List (List Byte)
  | 0, _ => []
  | n + 1, bs => bs.take k :: chunks k n (bs.drop k)

/-- Chunking a concatenation of `k`-byte strings gives them back. -/
theorem chunks_flatten {k : Nat} : ∀ (xs : List (List Byte)) (rest : List Byte),
    (∀ x ∈ xs, x.length = k) → chunks k xs.length (xs.flatten ++ rest) = xs
  | [], _, _ => rfl
  | x :: xs, rest, h => by
    have hx := h x (by simp)
    simp only [List.length_cons, chunks, List.flatten_cons, List.append_assoc]
    rw [List.take_left' hx, List.drop_left' hx,
      chunks_flatten xs rest fun y hy => h y (by simp [hy])]

/-- `bs` cut, or padded with poison, to `n` bytes. A load reads exactly the bytes of its type, so
this only makes `decode` at a byte type give a value of that type from any byte string. -/
def fit (n : Nat) (bs : List Byte) : List Byte := bs.take n ++ Byte.poisons (n - bs.length)

@[simp] theorem length_fit (n : Nat) (bs : List Byte) : (fit n bs).length = n := by
  simp [fit]; omega

theorem fit_of_length {n : Nat} {bs : List Byte} (h : bs.length = n) : fit n bs = bs := by
  subst h; simp [fit]

/-- The pointers whose fragments occur in `bs`, one entry per fragment: what a value of a byte type
holding them lets reach (escape, `Val.ptrBlocks`; the environment's pointers, `Val.ptrLeaves`). -/
def ptrs (bs : List Byte) : List Ptr := bs.filterMap fun
  | .frag p .. => some p
  | .bits .. | .unspec => none

/-! ## Bit ranges (`bitextract`, `bitinsert`) -/

/-- The bits `[off, off + n)` of a byte string without pointer fragments, as `⌈n/8⌉` bytes whose
bits from `n` up are defined zeros: each bit keeps its kind (integer or poison). Poison bytes if a
fragment occurs: the semantics resolves fragments to their address bits first
(`Bytes.resolveR`). -/
def extractRaw (bs : List Byte) (off n : Nat) : List Byte :=
  match raw bs with
  | some (v, pm) => ofRaw ((n + 7) / 8) (v / 2 ^ off % 2 ^ n) (pm / 2 ^ off % 2 ^ n)
  | none => Byte.poisons ((n + 7) / 8)

/-- `bs` with its bits `[off, off + n)` replaced by the low `n` bits of `ins`, both without pointer
fragments: every other bit keeps its kind (integer or poison). Poison bytes if a fragment
occurs. -/
def insertRaw (bs : List Byte) (off n : Nat) (ins : List Byte) : List Byte :=
  match raw bs, raw ins with
  | some (v, pm), some (x, xm) =>
    let put (a b : Nat) : Nat :=
      a / 2 ^ (off + n) * 2 ^ (off + n) + b % 2 ^ n * 2 ^ off + a % 2 ^ off
    ofRaw bs.length (put v x) (put pm xm)
  | _, _ => Byte.poisons bs.length

@[simp] theorem length_extractRaw (bs : List Byte) (off n : Nat) :
    (extractRaw bs off n).length = (n + 7) / 8 := by
  unfold extractRaw; split <;> simp

@[simp] theorem length_insertRaw (bs : List Byte) (off n : Nat) (ins : List Byte) :
    (insertRaw bs off n ins).length = bs.length := by
  unfold insertRaw; split <;> simp

end Bytes

end LLVM2Lean.IR
