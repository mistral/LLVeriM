/-!
# Little-endian byte codecs for the Wasm linear-memory instance

Wasm loads and stores are little-endian: a load reads the `$size(nt)/8` bytes of the memory that
start at its effective address, `i + ao.OFFSET`
(`S3/4.3-execution.instructions.spectec:439-442`), and the specification orders a number's bytes
little-endian (`doc/exec/numerics.rst:204-213`; the specification's paths as in
`FVM/Tests/Core/Memory/Wasm.lean`). This file shows:

1. `leByte v j`, the `j`-th little-endian byte of a natural `v`, and `leDecode f n`, the natural
   whose little-endian bytes are `f 0, …, f (n-1)`.
2. `leDecode_leByte`: decoding the first `n` bytes of `v` gives `v % 256 ^ n`.
3. `leDecode_congr`: decoding reads only the first `n` bytes (the codec's read footprint).
4. The bit-vector codec of an `n`-byte access, `decodeBV`/`encodeBV`, and its round trip
   `decodeBV_encodeBV` (decoding the bytes a store writes gives the stored value; the instance's
   load after a store is shown by example, `LinearExamples.lean`).
5. `Width`: the access sizes 1, 2, 4 and 8 bytes.

The codecs use Lean's core only; the instance of the memory interface is in `Linear.lean`.
-/

namespace FVM.Tests.Core.Memory.Wasm

/-- The `j`-th little-endian byte of `v`. -/
def leByte (v j : Nat) : UInt8 := UInt8.ofNat (v / 256 ^ j)

/-- The natural whose little-endian bytes are `f 0, …, f (n-1)`. -/
def leDecode (f : Nat → UInt8) : Nat → Nat
  | 0 => 0
  | n + 1 => (f 0).toNat + 256 * leDecode (fun j => f (j + 1)) n

/-- Decoding reads only the first `n` bytes. -/
theorem leDecode_congr {f g : Nat → UInt8} {n : Nat} (h : ∀ j, j < n → f j = g j) :
    leDecode f n = leDecode g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [leDecode]
    rw [h 0 (Nat.succ_pos _), ih (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]

theorem leByte_succ (v j : Nat) : leByte v (j + 1) = leByte (v / 256) j := by
  simp only [leByte, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- Decoding the first `n` little-endian bytes of `v` gives `v` modulo `256 ^ n`. -/
theorem leDecode_leByte (v n : Nat) : leDecode (leByte v) n = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [leDecode, Nat.mod_one]
  | succ n ih =>
    simp only [leDecode]
    have hs : (fun j => leByte v (j + 1)) = leByte (v / 256) := funext (leByte_succ v)
    rw [hs, ih, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]
    simp [leByte]

/-- The access sizes of Wasm's integer loads and stores (8, 16, 32 and 64 bits). -/
inductive Width where
  | b1
  | b2
  | b4
  | b8
  deriving DecidableEq, Repr

/-- The number of bytes of an access. -/
def Width.bytes : Width → Nat
  | .b1 => 1
  | .b2 => 2
  | .b4 => 4
  | .b8 => 8

theorem Width.bytes_pos (w : Width) : 0 < w.bytes := by cases w <;> decide

/-- The value of an `n`-byte little-endian access whose bytes are `f 0, …, f (n-1)`. -/
def decodeBV (n : Nat) (f : Nat → UInt8) : BitVec (8 * n) := BitVec.ofNat (8 * n) (leDecode f n)

/-- The bytes an `n`-byte little-endian store of `v` writes (byte `j` at offset `j`). -/
def encodeBV {n : Nat} (v : BitVec (8 * n)) : Nat → UInt8 := leByte v.toNat

/-- **Round trip**: decoding the bytes of a store returns the stored value. -/
theorem decodeBV_encodeBV {n : Nat} (v : BitVec (8 * n)) : decodeBV n (encodeBV v) = v := by
  apply BitVec.eq_of_toNat_eq
  have hlt : v.toNat < 256 ^ n := by
    have := v.isLt; rwa [Nat.pow_mul] at this
  simp only [decodeBV, encodeBV, BitVec.toNat_ofNat, leDecode_leByte, Nat.mod_eq_of_lt hlt]
  exact Nat.mod_eq_of_lt v.isLt

/-- `decodeBV` reads only the first `n` bytes. -/
theorem decodeBV_congr {n : Nat} {f g : Nat → UInt8} (h : ∀ j, j < n → f j = g j) :
    decodeBV n f = decodeBV n g := by
  simp only [decodeBV, leDecode_congr h]

/-- A concrete check: the 4-byte little-endian encoding of `0x04030201`. -/
example : (List.range 4).map (encodeBV (n := 4) 0x04030201#32) = [1, 2, 3, 4] := by decide

/-- And its decoding. -/
example : decodeBV 4 (fun j => (j + 1).toUInt8) = 0x04030201#32 := by decide

end FVM.Tests.Core.Memory.Wasm
