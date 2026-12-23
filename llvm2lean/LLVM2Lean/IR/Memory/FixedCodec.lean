import LLVM2Lean.IR.Memory.Mem

/-!
# A block's fixed fields, encoded in its id

(docs: memory model and atomic orderings, "The heaps the semantics runs over")

The fields of a block set when it is allocated (`Fixed`: address, size, alignment, kind, address
space, region and the four flags) never change afterwards. A heap may encode them in the block ids
it makes, so that the fields of any block a thread holds a pointer to are a pure function of the
pointer: no access to memory reads them, and nothing a thread does races with them. The guessing
heap (`IR/Concurrency/Bind/Guess.lean`) makes its ids so (`GThread.alloc`, at the position
`blockPos` of the thread's code and its index among the thread's blocks) and reads the fixed fields
from the id (`GThread.rd`).

* **The record as a number** (`Fixed.enc`, `Fixed.dec`, `Fixed.dec_enc`): the fields as the digits
  of a mixed-radix number, the address first, each field below its radix (`Fixed.Fits`: the size,
  the alignment, the address space and the region's index below `2 ^ 64`, which every block a
  module allocates meets); the encoding is below `fixedRadix` (`Fixed.enc_lt`), and the decoder,
  total, inverts it. Decoding takes divisions and remainders by powers of two only, which the kernel
  evaluates on big numbers.
* **The ids** (`BlockId.ofFixed p k`): a block with fixed fields `k` and a position `p` among the
  blocks of its heap (a heap gives each block it makes its own position) is
  `Fixed.enc k + fixedRadix * p + 1`, so `0` stays the null block. An id gives back its fields
  (`BlockId.fixed_ofFixed`), and ids of different positions differ (`BlockId.ofFixed_inj`).
-/

namespace LLVM2Lean.IR
open FVM

/-! ## Digits -/

namespace Codec

/-- The last digit of a number in radix `R`. -/
theorem mod_digit {f r R : Nat} (h : f < R) : (f + R * r) % R = f := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

/-- The other digits of a number in radix `R`. -/
theorem div_digit {f r R : Nat} (h : f < R) : (f + R * r) / R = r := by
  have hR : 0 < R := by omega
  rw [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt h, Nat.zero_add]

/-- A number with its last digit below `R` and its other digits below `S` is below `R * S`. -/
theorem digit_lt {f r R S : Nat} (h : f < R) (hr : r < S) : f + R * r < R * S := by
  have : R * r + R ≤ R * S := by
    rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left _ hr
  omega

end Codec

open Codec

/-! ## The fields -/

/-- The code of an allocation family. -/
def Fam.enc : Fam → Nat
  | .malloc => 0 | .new => 1 | .newArr => 2 | .newAligned => 3 | .newArrAligned => 4 | .exc => 5
  | .lib => 6 | .libRO => 7

/-- The family of a code (`Fam.dec_enc`). -/
def Fam.dec : Nat → Fam
  | 0 => .malloc | 1 => .new | 2 => .newArr | 3 => .newAligned | 4 => .newArrAligned | 5 => .exc
  | 6 => .lib | _ => .libRO

@[simp] theorem Fam.dec_enc (f : Fam) : Fam.dec f.enc = f := by cases f <;> rfl

theorem Fam.enc_lt (f : Fam) : f.enc < 8 := by cases f <;> decide

/-- The code of a block's kind, below `16`. -/
def Kind.enc : Kind → Nat
  | .stack => 0 | .global => 1 | .const => 2 | .func => 3 | .heap f => f.enc + 4

/-- The kind of a code (`Kind.dec_enc`). -/
def Kind.dec : Nat → Kind
  | 0 => .stack | 1 => .global | 2 => .const | 3 => .func | n + 4 => .heap (Fam.dec n)

@[simp] theorem Kind.dec_enc (k : Kind) : Kind.dec k.enc = k := by
  cases k with
  | heap f => show Kind.heap (Fam.dec f.enc) = _; rw [Fam.dec_enc]
  | _ => rfl

theorem Kind.enc_lt (k : Kind) : k.enc < 16 := by
  cases k with
  | heap f => have := f.enc_lt; show f.enc + 4 < 16; omega
  | _ => decide

/-- The code of a region: a tag below `4` and the group's or the thread's index. -/
def Region.enc : Region → Nat
  | .all => 0
  | .group g => 1 + 4 * g
  | .thread t => 2 + 4 * t

/-- The region of a code (`Region.dec_enc`). -/
def Region.dec (n : Nat) : Region :=
  match n % 4 with
  | 0 => .all
  | 1 => .group (n / 4)
  | _ => .thread (n / 4)

@[simp] theorem Region.dec_enc (r : Region) : Region.dec r.enc = r := by
  cases r with
  | all => rfl
  | group g =>
    simp only [Region.enc, Region.dec, mod_digit (show 1 < 4 by decide),
      div_digit (show 1 < 4 by decide)]
  | thread t =>
    simp only [Region.enc, Region.dec, mod_digit (show 2 < 4 by decide),
      div_digit (show 2 < 4 by decide)]

/-! ## The record -/

/-- **The fields of a record below their radix**: the size, the alignment, the address space and
the region's index below `2 ^ 64`. -/
structure Fixed.Fits (k : Fixed) : Prop where
  size : k.size < 2 ^ 64
  align : k.align < 2 ^ 64
  space : k.space < 2 ^ 64
  region : k.region.enc < 2 ^ 66

instance (k : Fixed) : Decidable k.Fits :=
  decidable_of_iff (k.size < 2 ^ 64 ∧ k.align < 2 ^ 64 ∧ k.space < 2 ^ 64 ∧
      k.region.enc < 2 ^ 66)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

/-- The radix of the record's code: `fixedRadix` bounds the code of every record whose fields fit
(`Fixed.enc_lt`). -/
def fixedRadix : Nat := 2 ^ 330

/-- **The code of a block's fixed fields**: the address, the size, the alignment, the kind, the
address space, the region and the four flags, as digits from the last. -/
def Fixed.enc (k : Fixed) : Nat :=
  k.addr.toNat + 2 ^ 64 * (k.size + 2 ^ 64 * (k.align + 2 ^ 64 * (k.kind.enc + 16 *
    (k.space + 2 ^ 64 * (k.region.enc + 2 ^ 66 * (k.unnamed.toNat + 2 * (k.label.toNat + 2 *
      (k.copy.toNat + 2 * k.startsDead.toNat))))))))

/-- **The fixed fields of a code**, total (`Fixed.dec_enc`). -/
def Fixed.dec (n : Nat) : Fixed :=
  let n₁ := n / 2 ^ 64
  let n₂ := n₁ / 2 ^ 64
  let n₃ := n₂ / 2 ^ 64
  let n₄ := n₃ / 16
  let n₅ := n₄ / 2 ^ 64
  let n₆ := n₅ / 2 ^ 66
  let n₇ := n₆ / 2
  let n₈ := n₇ / 2
  let n₉ := n₈ / 2
  { addr := BitVec.ofNat 64 (n % 2 ^ 64), size := n₁ % 2 ^ 64, align := n₂ % 2 ^ 64,
    kind := Kind.dec (n₃ % 16), space := n₄ % 2 ^ 64, region := Region.dec (n₅ % 2 ^ 66),
    unnamed := n₆ % 2 == 1, label := n₇ % 2 == 1, copy := n₈ % 2 == 1,
    startsDead := n₉ % 2 == 1 }

private theorem toNat_lt_two (b : Bool) : b.toNat < 2 := by cases b <;> decide

private theorem toNat_beq (b : Bool) : (b.toNat == 1) = b := by cases b <;> rfl

private theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

/-- **The decoder inverts the encoder** on the records whose fields fit. -/
theorem Fixed.dec_enc {k : Fixed} (h : k.Fits) : Fixed.dec k.enc = k := by
  obtain ⟨size, align, addr, kind, space, region, unnamed, label, copy, startsDead⟩ := k
  obtain ⟨hs, ha, hsp, hr⟩ := h
  simp only at hs ha hsp hr
  have hk := kind.enc_lt
  have hu := toNat_lt_two unnamed
  have hl := toNat_lt_two label
  have hc := toNat_lt_two copy
  have hd := toNat_lt_two startsDead
  -- `unfold`: making `Fixed.enc`'s equation lemma here (`simp only [Fixed.enc]`) takes more than
  -- half the default heartbeats.
  unfold Fixed.enc
  simp only [Fixed.dec, mod_digit addr.isLt, div_digit addr.isLt, mod_digit hs,
    div_digit hs, mod_digit ha, div_digit ha, mod_digit hk, div_digit hk, mod_digit hsp,
    div_digit hsp, mod_digit hr, div_digit hr, mod_digit hu, div_digit hu, mod_digit hl,
    div_digit hl, mod_digit hc, div_digit hc, Nat.mod_eq_of_lt hd, Kind.dec_enc,
    Region.dec_enc, toNat_beq, ofNat_toNat64]

set_option exponentiation.threshold 400 in
/-- **The code of a record whose fields fit is below `fixedRadix`.** -/
theorem Fixed.enc_lt {k : Fixed} (h : k.Fits) : k.enc < fixedRadix := by
  obtain ⟨hs, ha, hsp, hr⟩ := h
  have hk := k.kind.enc_lt
  have hu := toNat_lt_two k.unnamed
  have hl := toNat_lt_two k.label
  have hc := toNat_lt_two k.copy
  have hd := toNat_lt_two k.startsDead
  have h₉ : k.copy.toNat + 2 * k.startsDead.toNat < 2 * 2 := digit_lt hc hd
  have h₈ := digit_lt hl h₉
  have h₇ := digit_lt hu h₈
  have h₆ := digit_lt hr h₇
  have h₅ := digit_lt hsp h₆
  have h₄ := digit_lt hk h₅
  have h₃ := digit_lt ha h₄
  have h₂ := digit_lt hs h₃
  have h₁ := digit_lt k.addr.isLt h₂
  unfold Fixed.enc fixedRadix
  exact Nat.lt_of_lt_of_le h₁ (Nat.le_of_eq (by decide))

/-! ## Block ids -/

/-- **The block with fixed fields `k` at position `p`** among the blocks of its heap: the record's
code, the position above it, plus one, so `0` stays the null block. -/
def BlockId.ofFixed (p : Nat) (k : Fixed) : BlockId := k.enc + fixedRadix * p + 1

/-- **The fixed fields of a block id** (`BlockId.fixed_ofFixed`): the record whose code is the id's
last digit in radix `fixedRadix`. -/
def BlockId.fixed (b : BlockId) : Fixed := Fixed.dec ((b - 1) % fixedRadix)

/-- **An id gives back its block's fixed fields.** -/
@[simp] theorem BlockId.fixed_ofFixed (p : Nat) {k : Fixed} (h : k.Fits) :
    (BlockId.ofFixed p k).fixed = k := by
  simp only [BlockId.ofFixed, BlockId.fixed, Nat.add_sub_cancel, mod_digit (Fixed.enc_lt h),
    Fixed.dec_enc h]

theorem BlockId.ofFixed_ne_null (p : Nat) (k : Fixed) : BlockId.ofFixed p k ≠ 0 :=
  Nat.succ_ne_zero _

/-- **Ids of different positions or records differ.** -/
theorem BlockId.ofFixed_inj {p p' : Nat} {k k' : Fixed} (h₁ : k.Fits) (h₁' : k'.Fits)
    (h : BlockId.ofFixed p k = BlockId.ofFixed p' k') : p = p' ∧ k = k' := by
  have h' : k.enc + fixedRadix * p + 1 = k'.enc + fixedRadix * p' + 1 := h
  have he : k.enc + fixedRadix * p = k'.enc + fixedRadix * p' := by omega
  have hm := congrArg (· % fixedRadix) he
  have hd := congrArg (· / fixedRadix) he
  simp only [mod_digit (Fixed.enc_lt h₁), mod_digit (Fixed.enc_lt h₁'),
    div_digit (Fixed.enc_lt h₁), div_digit (Fixed.enc_lt h₁')] at hm hd
  refine ⟨hd, ?_⟩
  rw [← Fixed.dec_enc h₁, ← Fixed.dec_enc h₁', hm]

end LLVM2Lean.IR
