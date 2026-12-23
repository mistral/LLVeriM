import Equiv.Bridge.Num
import Vellvm.Semantics.VellvmIntegers
import LLVM2Lean.IR.Value.Int

/-!
# Bridge: Vellvm's machine integers against `BitVec` and LLVM2Lean's `PVal`

Vellvm's `iN` values are `Integers.bit_int sz` (`Vellvm/Numeric/Integers.lean`): a Rocq integer
`intval` with `0 ≤ intval < 2^sz`, and `sz : positive`. LLVM2Lean's are `PVal w`
(`LLVM2Lean/IR/Basic.lean:115`): `val (b : BitVec w)` or `poison`.

This file gives:

* `toBV sz : bit_int sz → BitVec sz.toNat` and its inverse `ofBV sz`, a bijection
  (`toBV_ofBV`, `ofBV_toBV`, `toBV_injective`, `toBV_surjective`);
* the relation `IntRel sz x b` (`toBV sz x = b`), its checker `intCheck` with `intCheck_sound`, and
  `PIntRel` towards a defined `PVal` (Vellvm's poison is a `dvalue`, related by the types-and-values
  bridge);
* homomorphism lemmas: every `Integers` operation that `eval_int_op` / `eval_icmp` use, as the
  `BitVec` operation of LLVM2Lean's `IBinOp.bits` / `ICmpPred.bits`;
* the flag facts: Vellvm's overflow / exactness / shift-range tests, as LLVM2Lean's
  `IBinOp.poisonCond` / `IBinOp.ubDec` tests, written in the form `eval_int_op` uses them
  (`Vellvm/Semantics/DynamicValues.lean:602-724`);
* a non-vacuity example on a corpus constant, and mutation tests.

The kernel cannot evaluate 64-bit Rocq integers well: every proof goes through
`Z.toInt` (`Equiv.Bridge.Num`) and `Int`/`BitVec` lemmas.

Names: `Z`, `N`, `positive` are Rocq's. `Integers.add` etc. are Vellvm's; `BitVec` operations are
Lean's. Only `Vellvm.Numeric` is opened (to write `Integers.…`).
-/

namespace Equiv.Bridge.Int

open Vellvm.Numeric
open LLVM2Lean.IR (PVal ICmpPred IBinOp)

/-! ## Normalisation modulo `2^sz` on `Int` -/

theorem P_mod_two_p_toInt (p : positive) (n : Nat) :
    (Integers.P_mod_two_p p n).toInt = ((p.toNat % 2 ^ n : Nat) : Int) := by
  induction n generalizing p with
  | zero => simp [Integers.P_mod_two_p, Nat.mod_one]
  | succ m ih =>
    cases p with
    | xH =>
      simp only [Integers.P_mod_two_p, Pos.toNat_xH]
      rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]; rfl
    | xO q =>
      simp only [Integers.P_mod_two_p, Z.toInt_double, ih, Pos.toNat_xO, Nat.pow_succ]
      rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_mod_mul_left]; push_cast; rfl
    | xI q =>
      simp only [Integers.P_mod_two_p, Z.toInt_succ_double, ih, Pos.toNat_xI, Nat.pow_succ]
      have h := Nat.div_add_mod q.toNat (2 ^ m)
      have hl := Nat.mod_lt q.toNat (Nat.two_pow_pos m)
      have : (2 * q.toNat + 1) % (2 ^ m * 2) = 2 * (q.toNat % 2 ^ m) + 1 := by
        conv => lhs; rw [← h]
        rw [show 2 * (2 ^ m * (q.toNat / 2 ^ m) + q.toNat % 2 ^ m) + 1
            = 2 ^ m * 2 * (q.toNat / 2 ^ m) + (2 * (q.toNat % 2 ^ m) + 1) by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ m)]; omega,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [this]; push_cast; rfl

theorem natwordsize_eq (sz : positive) : Integers.natwordsize sz = sz.toNat := by
  rw [Integers.natwordsize, Integers.pos_to_nat_memo_eq, Integers.to_nat_toNat]

theorem modulus_toInt' (sz : positive) : (Integers.modulus sz).toInt = 2 ^ sz.toNat := by
  rw [Integers.modulus_toInt, natwordsize_eq]

theorem Z_mod_modulus_toInt (sz : positive) (z : Z) :
    (Integers.Z_mod_modulus sz z).toInt = z.toInt % 2 ^ sz.toNat := by
  have hM : (0 : Int) < 2 ^ sz.toNat := Int.pow_pos (by decide)
  cases z with
  | Z0 => simp [Integers.Z_mod_modulus]
  | Zpos p =>
    simp only [Integers.Z_mod_modulus, P_mod_two_p_toInt, natwordsize_eq, Z.toInt_Zpos]
    push_cast; rfl
  | Zneg p =>
    simp only [Integers.Z_mod_modulus]
    have hr := P_mod_two_p_toInt p (Integers.natwordsize sz)
    rw [natwordsize_eq] at hr
    have h := Nat.div_add_mod p.toNat (2 ^ sz.toNat)
    have hl := Nat.mod_lt p.toNat (Nat.two_pow_pos sz.toNat)
    generalize p.toNat / 2 ^ sz.toNat = q at h
    generalize hrr : p.toNat % 2 ^ sz.toNat = r at h hl hr
    simp only [Z.toInt_Zneg]
    rw [← h]
    have hr' : (Integers.P_mod_two_p p (Integers.natwordsize sz)).toInt = r := by
      rw [natwordsize_eq]; exact hr
    split
    · next _ he _ =>
      have : r = 0 := by rw [he] at hr'; simp at hr'; omega
      subst this
      push_cast
      rw [Int.add_zero, Int.neg_mul_eq_mul_neg, Int.mul_emod_right]; rfl
    · next _ hne _ =>
      have hr0 : r ≠ 0 := by
        intro e; apply hne; apply Z.toInt_inj; rw [hr', e]; rfl
      simp only [Z.toInt_sub', modulus_toInt', hr']
      have : -(((2 ^ sz.toNat * q + r : Nat)) : Int)
          = ((2 : Int) ^ sz.toNat - r) + 2 ^ sz.toNat * (-(q : Int) - 1) := by
        rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; push_cast; omega
      have hl' : (r : Int) < 2 ^ sz.toNat := by exact_mod_cast hl
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-! ## The bijection -/

/-- The bits of a Vellvm machine integer: its unsigned value, modulo `2^sz`. -/
def toBV (sz : positive) (x : Integers.bit_int sz) : BitVec sz.toNat :=
  BitVec.ofNat sz.toNat (Integers.unsigned sz x).toInt.toNat

/-- The Vellvm machine integer of some bits, through Vellvm's own `repr`. -/
def ofBV (sz : positive) (b : BitVec sz.toNat) : Integers.bit_int sz :=
  Integers.repr sz (Z.ofInt b.toNat)

theorem unsigned_range (sz : positive) (x : Integers.bit_int sz) :
    0 ≤ (Integers.unsigned sz x).toInt ∧ (Integers.unsigned sz x).toInt < 2 ^ sz.toNat := by
  obtain ⟨v, h1, h2⟩ := x
  simp only [Integers.unsigned]
  rw [Z.lt_iff_toInt'] at h1 h2
  rw [modulus_toInt'] at h2
  simp at h1
  omega

theorem unsigned_toInt (sz : positive) (x : Integers.bit_int sz) :
    (Integers.unsigned sz x).toInt = (toBV sz x).toNat := by
  have := unsigned_range sz x
  simp only [toBV, BitVec.toNat_ofNat]
  have h2 : (Integers.unsigned sz x).toInt.toNat < 2 ^ sz.toNat := by
    have : ((2 ^ sz.toNat : Nat) : Int) = 2 ^ sz.toNat := by push_cast; rfl
    omega
  rw [Nat.mod_eq_of_lt h2]; omega

theorem ext_unsigned (sz : positive) {x y : Integers.bit_int sz}
    (h : (Integers.unsigned sz x).toInt = (Integers.unsigned sz y).toInt) : x = y := by
  obtain ⟨v, _⟩ := x; obtain ⟨w, _⟩ := y
  have : v = w := Z.toInt_inj h
  subst this; rfl

theorem toBV_inj (sz : positive) {x y : Integers.bit_int sz} : toBV sz x = toBV sz y ↔ x = y := by
  constructor
  · intro h; apply ext_unsigned; rw [unsigned_toInt, unsigned_toInt, h]
  · rintro rfl; rfl

theorem unsigned_repr_toInt (sz : positive) (z : Z) :
    (Integers.unsigned sz (Integers.repr sz z)).toInt = z.toInt % 2 ^ sz.toNat :=
  Z_mod_modulus_toInt sz z

theorem toBV_repr (sz : positive) (z : Z) :
    toBV sz (Integers.repr sz z) = BitVec.ofInt sz.toNat z.toInt := by
  apply BitVec.eq_of_toNat_eq
  apply Int.ofNat_inj.1
  rw [← unsigned_toInt, unsigned_repr_toInt, BitVec.toNat_ofInt]
  have hp : (0:Int) < 2 ^ sz.toNat := Int.pow_pos (by decide)
  have : (0:Int) ≤ z.toInt % 2 ^ sz.toNat := Int.emod_nonneg _ (by omega)
  push_cast; omega

theorem toBV_eq_ofInt (sz : positive) (x : Integers.bit_int sz) :
    toBV sz x = BitVec.ofInt sz.toNat (Integers.unsigned sz x).toInt := by
  rw [unsigned_toInt]; simp

/-- The same map written on the field `intval` (the form of the placeholder `intToBV`). -/
theorem toBV_eq_ofInt_intval (sz : positive) (x : Integers.bit_int sz) :
    toBV sz x = BitVec.ofInt sz.toNat x.intval.toInt := toBV_eq_ofInt sz x

theorem toBV_ofBV (sz : positive) (b : BitVec sz.toNat) : toBV sz (ofBV sz b) = b := by
  rw [ofBV, toBV_repr, Z.toInt_ofInt]; simp
theorem ofBV_toBV (sz : positive) (x : Integers.bit_int sz) : ofBV sz (toBV sz x) = x :=
  (toBV_inj sz).1 (toBV_ofBV sz _)

theorem toBV_injective (sz : positive) : Function.Injective (toBV sz) :=
  fun _ _ h => (toBV_inj sz).1 h
theorem toBV_surjective (sz : positive) : Function.Surjective (toBV sz) :=
  fun b => ⟨ofBV sz b, toBV_ofBV sz b⟩

/-! ## The relation and its checker -/

/-- A Vellvm machine integer denotes a bit vector of the same width. -/
def IntRel (sz : positive) (x : Integers.bit_int sz) (b : BitVec sz.toNat) : Prop := toBV sz x = b

/-- A Vellvm machine integer denotes a defined LLVM2Lean value of the same width. -/
def PIntRel (sz : positive) (x : Integers.bit_int sz) (v : PVal sz.toNat) : Prop :=
  v = .val (toBV sz x)

/-- Checker of `IntRel`. -/
def intCheck (sz : positive) (x : Integers.bit_int sz) (b : BitVec sz.toNat) : Bool :=
  toBV sz x == b

/-- Checker of `PIntRel`. -/
def pintCheck (sz : positive) (x : Integers.bit_int sz) (v : PVal sz.toNat) : Bool :=
  v == .val (toBV sz x)

theorem intCheck_sound {sz : positive} {x : Integers.bit_int sz} {b : BitVec sz.toNat}
    (h : intCheck sz x b = true) : IntRel sz x b := by
  simpa [intCheck, IntRel] using h
theorem intCheck_iff (sz : positive) (x : Integers.bit_int sz) (b : BitVec sz.toNat) :
    intCheck sz x b = true ↔ IntRel sz x b := by
  simp [intCheck, IntRel]
theorem pintCheck_sound {sz : positive} {x : Integers.bit_int sz} {v : PVal sz.toNat}
    (h : pintCheck sz x v = true) : PIntRel sz x v := by
  simpa [pintCheck, PIntRel] using h
theorem pintCheck_iff (sz : positive) (x : Integers.bit_int sz) (v : PVal sz.toNat) :
    pintCheck sz x v = true ↔ PIntRel sz x v := by
  simp [pintCheck, PIntRel]

instance (sz : positive) (x : Integers.bit_int sz) (b : BitVec sz.toNat) :
    Decidable (IntRel sz x b) := inferInstanceAs (Decidable (_ = _))
instance (sz : positive) (x : Integers.bit_int sz) (v : PVal sz.toNat) :
    Decidable (PIntRel sz x v) := inferInstanceAs (Decidable (_ = _))

/-- `IntRel` is a function both ways. -/
theorem IntRel.functional {sz : positive} {x : Integers.bit_int sz} {b b' : BitVec sz.toNat}
    (h : IntRel sz x b) (h' : IntRel sz x b') : b = b' := h ▸ h'
theorem IntRel.injective {sz : positive} {x x' : Integers.bit_int sz} {b : BitVec sz.toNat}
    (h : IntRel sz x b) (h' : IntRel sz x' b) : x = x' :=
  (toBV_inj sz).1 (h.trans h'.symm)

/-! ## Widths and bounds -/

theorem half_two_power_pos_memo_eq (w : positive) :
    Integers.half_two_power_pos_memo w = two_power_pos w / 2 := by
  unfold Integers.half_two_power_pos_memo
  repeat' split
  all_goals first
    | rfl
    | (rename_i h; rw [(Pos.eqb_eq _ _).1 h]; decide +kernel)

theorem half_modulus_toInt (sz : positive) :
    (Integers.half_modulus sz).toInt = 2 ^ (sz.toNat - 1) := by
  have hp := Pos.toNat_pos sz
  rw [Integers.half_modulus, half_two_power_pos_memo_eq]
  show (Z.div _ _).toInt = _
  rw [Equiv.Bridge.Num.Z_div_toInt_of_nonneg _ _ (by decide), Integers.two_power_pos_toInt,
    Integers.to_nat_toNat]
  obtain ⟨k, hk⟩ : ∃ k, sz.toNat = k + 1 := ⟨sz.toNat - 1, by omega⟩
  rw [hk, Int.pow_succ]
  simp only [Nat.add_sub_cancel]
  exact Int.mul_ediv_cancel _ (by decide)
theorem max_unsigned_toInt (sz : positive) :
    (Integers.max_unsigned sz).toInt = 2 ^ sz.toNat - 1 := by
  simp [Integers.max_unsigned, modulus_toInt']
theorem max_signed_toInt (sz : positive) :
    (Integers.max_signed sz).toInt = 2 ^ (sz.toNat - 1) - 1 := by
  simp [Integers.max_signed, half_modulus_toInt]
theorem min_signed_toInt (sz : positive) :
    (Integers.min_signed sz).toInt = -2 ^ (sz.toNat - 1) := by
  simp [Integers.min_signed, half_modulus_toInt]
theorem zwordsize_toInt (sz : positive) : (Integers.zwordsize sz).toInt = sz.toNat := rfl

/-! ## Conversions -/

theorem signed_toInt (sz : positive) (x : Integers.bit_int sz) :
    (Integers.signed sz x).toInt = (toBV sz x).toInt := by
  have hp := Pos.toNat_pos sz
  have hm := modulus_toInt' sz
  have hh := half_modulus_toInt sz
  have h2 : (2 : Int) ^ sz.toNat = 2 * 2 ^ (sz.toNat - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  have hu := unsigned_toInt sz x
  have hlt := (toBV sz x).isLt
  rw [BitVec.toInt_eq_toNat_cond]
  unfold Integers.signed
  simp only
  rcases Rocqlib.zlt (Integers.unsigned sz x) (Integers.half_modulus sz) with h | h
  · rw [Z.lt_iff_toInt] at h
    have hc : 2 * (toBV sz x).toNat < 2 ^ sz.toNat := by
      have : ((2 * (toBV sz x).toNat : Nat) : Int) < ((2 ^ sz.toNat : Nat) : Int) := by
        push_cast; omega
      exact_mod_cast this
    simp only [hc, ↓reduceIte]
    exact hu
  · have h' : ¬ (Integers.unsigned sz x).toInt < (Integers.half_modulus sz).toInt :=
      fun e => h ((Z.lt_iff_toInt _ _).2 e)
    have hc : ¬ 2 * (toBV sz x).toNat < 2 ^ sz.toNat := by
      intro e
      have : ((2 * (toBV sz x).toNat : Nat) : Int) < ((2 ^ sz.toNat : Nat) : Int) := by
        exact_mod_cast e
      push_cast at this; omega
    simp only [hc, ↓reduceIte]
    rw [Z.toInt_sub', hu, hm]; push_cast; rfl
theorem toBV_mkint (sz : positive) (z : Z) (h) :
    toBV sz (Integers.mkint z h) = BitVec.ofInt sz.toNat z.toInt := toBV_eq_ofInt sz _
/-- `trunc` and `zext` (Vellvm: `repr` of the unsigned value at the new width). -/
theorem toBV_repr_unsigned (sz sz' : positive) (x : Integers.bit_int sz) :
    toBV sz' (Integers.repr sz' (Integers.unsigned sz x)) = (toBV sz x).setWidth sz'.toNat := by
  rw [toBV_repr, unsigned_toInt, BitVec.ofInt_natCast, BitVec.ofNat_toNat]
/-- `sext` (and `trunc`) (Vellvm: `repr` of the signed value at the new width). -/
theorem toBV_repr_signed (sz sz' : positive) (x : Integers.bit_int sz) :
    toBV sz' (Integers.repr sz' (Integers.signed sz x)) = (toBV sz x).signExtend sz'.toNat := by
  rw [toBV_repr, signed_toInt]; rfl

theorem toBV_zero (sz : positive) : toBV sz (Integers.zero sz) = 0 := by
  rw [Integers.zero, toBV_repr]; rfl
theorem toBV_one (sz : positive) : toBV sz (Integers.one sz) = 1 := by
  rw [Integers.one, toBV_repr]; rfl
theorem toBV_mone (sz : positive) : toBV sz (Integers.mone sz) = -1 := by
  rw [Integers.mone, toBV_repr]; simp [BitVec.ofInt_neg]

/-! ## Arithmetic and logic (LLVM2Lean: `IBinOp.bits`) -/

section Ops
variable (sz : positive) (x y : Integers.bit_int sz)


theorem toBV_neg : toBV sz (Integers.neg sz x) = - toBV sz x := by
  rw [Integers.neg, toBV_repr, Z.toInt_neg, unsigned_toInt, BitVec.ofInt_neg, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem toBV_add : toBV sz (Integers.add sz x y) = toBV sz x + toBV sz y := by
  rw [Integers.add, toBV_repr, Z.toInt_add', unsigned_toInt, unsigned_toInt, BitVec.ofInt_add]
  simp
theorem toBV_sub : toBV sz (Integers.sub sz x y) = toBV sz x - toBV sz y := by
  rw [Integers.sub, toBV_repr, Z.toInt_sub', unsigned_toInt, unsigned_toInt, Int.sub_eq_add_neg,
    BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  simp
theorem toBV_mul : toBV sz (Integers.mul sz x y) = toBV sz x * toBV sz y := by
  rw [Integers.mul, toBV_repr, Z.toInt_mul', unsigned_toInt, unsigned_toInt, BitVec.ofInt_mul]
  simp
/-- Both sides divide by `0` as `0`. -/
theorem toBV_divu : toBV sz (Integers.divu sz x y) = (toBV sz x).udiv (toBV sz y) := by
  rw [Integers.divu, toBV_repr]
  show BitVec.ofInt _ (Z.div _ _).toInt = _
  rw [Equiv.Bridge.Num.Z_div_toInt_of_nonneg _ _ (by rw [unsigned_toInt]; omega),
    unsigned_toInt, unsigned_toInt, ← Int.natCast_ediv, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.udiv_eq, BitVec.toNat_udiv, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (toBV sz x).isLt
/-- Both sides take `x % 0` as `x`. -/
theorem toBV_modu : toBV sz (Integers.modu sz x y) = (toBV sz x).umod (toBV sz y) := by
  rw [Integers.modu, toBV_repr]
  show BitVec.ofInt _ (Z.modulo _ _).toInt = _
  rw [Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [unsigned_toInt]; omega),
    unsigned_toInt, unsigned_toInt, ← Int.natCast_emod, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.umod_eq, BitVec.toNat_umod, Nat.mod_eq_of_lt]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (toBV sz x).isLt
/-- Both sides divide by `0` as `0`, and wrap `INT_MIN / -1` to `INT_MIN`. -/
theorem toBV_divs : toBV sz (Integers.divs sz x y) = (toBV sz x).sdiv (toBV sz y) := by
  rw [Integers.divs, toBV_repr, Equiv.Bridge.Num.Z_quot_toInt, signed_toInt, signed_toInt]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv]
/-- Both sides take `x % 0` as `x`. -/
theorem toBV_mods : toBV sz (Integers.mods sz x y) = (toBV sz x).srem (toBV sz y) := by
  rw [Integers.mods, toBV_repr, Equiv.Bridge.Num.Z_rem_toInt, signed_toInt, signed_toInt,
    ← BitVec.toInt_srem, BitVec.ofInt_toInt]
theorem toBV_and : toBV sz (Integers.and sz x y) = toBV sz x &&& toBV sz y := by
  rw [Integers.and, toBV_repr, Equiv.Bridge.Num.Z_land_toInt_of_nonneg _ _ (unsigned_range sz x).1
    (unsigned_range sz y).1, unsigned_toInt, unsigned_toInt, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_and, Int.toNat_natCast]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (toBV sz x).isLt)
theorem toBV_or : toBV sz (Integers.or sz x y) = toBV sz x ||| toBV sz y := by
  rw [Integers.or, toBV_repr, Equiv.Bridge.Num.Z_lor_toInt_of_nonneg _ _ (unsigned_range sz x).1
    (unsigned_range sz y).1, unsigned_toInt, unsigned_toInt, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_or, Int.toNat_natCast]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow (toBV sz x).isLt (toBV sz y).isLt)
theorem toBV_xor : toBV sz (Integers.xor sz x y) = toBV sz x ^^^ toBV sz y := by
  rw [Integers.xor, toBV_repr, Equiv.Bridge.Num.Z_lxor_toInt_of_nonneg _ _ (unsigned_range sz x).1
    (unsigned_range sz y).1, unsigned_toInt, unsigned_toInt, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_xor, Int.toNat_natCast]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (toBV sz x).isLt (toBV sz y).isLt)
theorem toBV_not : toBV sz (Integers.not sz x) = ~~~ toBV sz x := by
  rw [Integers.not, toBV_xor, toBV_mone]
  simp [BitVec.neg_one_eq_allOnes, BitVec.xor_allOnes]
/-- Any amount: both sides give `0` from `sz` on. -/
theorem toBV_shl : toBV sz (Integers.shl sz x y) = toBV sz x <<< (toBV sz y).toNat := by
  rw [Integers.shl, toBV_repr, Equiv.Bridge.Num.Z_shiftl_toInt_of_nonneg _ _
    (unsigned_range sz y).1, unsigned_toInt, unsigned_toInt, Int.toNat_natCast,
    ← Int.natCast_shiftLeft, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft]
theorem toBV_shru : toBV sz (Integers.shru sz x y) = toBV sz x >>> (toBV sz y).toNat := by
  rw [Integers.shru, toBV_repr, Equiv.Bridge.Num.Z_shiftr_toInt_of_nonneg _ _
    (unsigned_range sz y).1, unsigned_toInt, unsigned_toInt, Int.toNat_natCast,
    ← Int.natCast_shiftRight, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (toBV sz x).isLt)
theorem toBV_shr :
    toBV sz (Integers.shr sz x y) = (toBV sz x).sshiftRight (toBV sz y).toNat := by
  rw [Integers.shr, toBV_repr, Equiv.Bridge.Num.Z_shiftr_toInt_of_nonneg _ _
    (unsigned_range sz y).1, unsigned_toInt, signed_toInt, Int.toNat_natCast]
  rw [← BitVec.toInt_sshiftRight, BitVec.ofInt_toInt]
end Ops

/-! ## Comparisons (LLVM2Lean: `ICmpPred.bits`) -/

/-- The signed `icmp` predicate of a Vellvm comparison (`Integers.cmp`). -/
def sPred : Integers.comparison → ICmpPred
  | .Ceq => .eq | .Cne => .ne | .Clt => .slt | .Cle => .sle | .Cgt => .sgt | .Cge => .sge

/-- The unsigned `icmp` predicate of a Vellvm comparison (`Integers.cmpu`). -/
def uPred : Integers.comparison → ICmpPred
  | .Ceq => .eq | .Cne => .ne | .Clt => .ult | .Cle => .ule | .Cgt => .ugt | .Cge => .uge

section Cmp
variable (sz : positive) (x y : Integers.bit_int sz)

theorem eq_bits : Integers.eq sz x y = (toBV sz x == toBV sz y) := by
  unfold Integers.eq
  split
  · rename_i h _; simp [(toBV_inj sz).2 (ext_unsigned sz (congrArg Z.toInt h))]
  · rename_i h _
    have : toBV sz x ≠ toBV sz y := fun e => h (congrArg (Integers.unsigned sz) ((toBV_inj sz).1 e))
    simp [this]
theorem lt_bits : Integers.lt sz x y = (toBV sz x).slt (toBV sz y) := by
  unfold Integers.lt
  rw [BitVec.slt_eq_decide, ← signed_toInt, ← signed_toInt]
  split
  · rename_i h _; simp [(Z.lt_iff_toInt _ _).1 h]
  · rename_i h _; simp [(Z.ge_iff_toInt _ _).1 h]
theorem ltu_bits : Integers.ltu sz x y = (toBV sz x).ult (toBV sz y) := by
  unfold Integers.ltu
  rw [BitVec.ult_eq_decide]
  have hx := unsigned_toInt sz x; have hy := unsigned_toInt sz y
  split
  · rename_i h _; have := (Z.lt_iff_toInt _ _).1 h; simp; omega
  · rename_i h _; have := (Z.ge_iff_toInt _ _).1 h; simp; omega
theorem cmp_bits (c : Integers.comparison) :
    Integers.cmp sz c x y = (sPred c).bits (toBV sz x) (toBV sz y) := by
  cases c <;> simp only [Integers.cmp, sPred, ICmpPred.bits, eq_bits, lt_bits, BitVec.sle,
    BitVec.slt, bne] <;> simp <;> rw [Bool.eq_iff_iff] <;> simp <;> omega
theorem cmpu_bits (c : Integers.comparison) :
    Integers.cmpu sz c x y = (uPred c).bits (toBV sz x) (toBV sz y) := by
  cases c <;> simp only [Integers.cmpu, uPred, ICmpPred.bits, eq_bits, ltu_bits, BitVec.ule,
    BitVec.ult, bne] <;> simp <;> rw [Bool.eq_iff_iff] <;> simp <;> omega
/-- Vellvm's `samesign` (`VInt_Bounded`) is equality of the sign bits (LLVM2Lean:
`ICmpPred.evalBits` poisons on `x.msb != y.msb`). -/
theorem samesign_bits :
    Vellvm.Semantics.VellvmIntegers.VInt.samesign x y = ((toBV sz x).msb == (toBV sz y).msb) := by
  show (((Integers.cmp sz _ x _) && (Integers.cmp sz _ y _)) || _) = _
  simp only [cmp_bits, sPred, ICmpPred.bits, toBV_zero, BitVec.sle, BitVec.slt, BitVec.msb_eq_toInt]
  by_cases hx : (toBV sz x).toInt < 0 <;> by_cases hy : (toBV sz y).toInt < 0 <;> simp [hx, hy] <;> omega


variable (sz : positive) (x : Integers.bit_int sz) in
/-- `negative x` is `1` on a negative `x`, else `0`. -/
theorem toBV_negative :
    toBV sz (Integers.negative sz x) = if (toBV sz x).msb then 1 else 0 := by
  rw [Integers.negative, lt_bits, toBV_zero, BitVec.slt_eq_decide, BitVec.msb_eq_toInt]
  by_cases h : (toBV sz x).toInt < 0 <;> simp [h, toBV_one, toBV_zero]

/-- `or disjoint` (Vellvm tests `or = xor`, LLVM2Lean `x &&& y != 0`). -/
theorem or_disjoint_bits (sz : positive) (x y : Integers.bit_int sz) :
    Integers.eq sz (Integers.or sz x y) (Integers.xor sz x y) = (toBV sz x &&& toBV sz y == 0) := by
  rw [eq_bits, toBV_or, toBV_xor, Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor
  · intro h; ext i hi
    have := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor] at this
    simp only [← BitVec.getLsbD_eq_getElem]
    cases hx : (toBV sz x).getLsbD i <;> cases hy : (toBV sz y).getLsbD i <;> simp_all
  · intro h; ext i hi
    have := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_and] at this
    simp only [← BitVec.getLsbD_eq_getElem]
    cases hx : (toBV sz x).getLsbD i <;> cases hy : (toBV sz y).getLsbD i <;> simp_all

end Cmp

/-! ## Flags: overflow, exactness, shift range, division UB

Each lemma is the Vellvm test of `eval_int_op`, in the form it is written there, against the
LLVM2Lean test of `IBinOp.poisonCond` / `IBinOp.ubDec`. -/

private theorem sz_ne_zero (sz : positive) : sz.toNat ≠ 0 := by
  have := Pos.toNat_pos sz; omega

private theorem eq_one_ite (sz : positive) (c : Bool) :
    Integers.eq sz (if c then Integers.one sz else Integers.zero sz) (Integers.one sz) = c := by
  cases c <;> simp [eq_bits, toBV_one, toBV_zero, sz_ne_zero]

private theorem unsigned_zero_toInt (sz : positive) : (Integers.unsigned sz (Integers.zero sz)).toInt = 0 := by
  rw [unsigned_toInt, toBV_zero]; rfl
private theorem signed_zero_toInt (sz : positive) : (Integers.signed sz (Integers.zero sz)).toInt = 0 := by
  rw [signed_toInt, toBV_zero]; simp

private theorem proj_zle (a b : Z) :
    Rocqlib.proj_sumbool (Rocqlib.zle a b) = decide (a.toInt ≤ b.toInt) := by
  rcases h : Rocqlib.zle a b with h' | h'
  · simp [Rocqlib.proj_sumbool, (Z.le_iff_toInt _ _).1 h']
  · have := (Z.gt_iff_toInt _ _).1 h'
    simp [Rocqlib.proj_sumbool]; omega

private theorem eq_one_ite' (sz : positive) (c : Bool) :
    Integers.eq sz (if c then Integers.zero sz else Integers.one sz) (Integers.one sz) = !c := by
  cases c <;> simp [eq_bits, toBV_one, toBV_zero, sz_ne_zero]

private theorem Z_mul_toInt_local (a b : Z) : (Z.mul a b).toInt = a.toInt * b.toInt :=
  Equiv.Bridge.Num.Z_mul_toInt a b

private theorem Z_zero_toInt : (0 : Z).toInt = 0 := rfl

private theorem toInt_neg_one_bv {n : Nat} (hn : 0 < n) : (-1 : BitVec n).toInt = -1 := by
  have : (-1 : BitVec n) = BitVec.allOnes n := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]
    have h1 : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]
  rw [this, BitVec.toInt_allOnes]; simp [hn]

section Flags
variable (sz : positive) (x y : Integers.bit_int sz)

/-- `add nuw`. -/
theorem add_carry_bits :
    Integers.eq sz (Integers.add_carry sz x y (Integers.zero sz)) (Integers.one sz)
      = (toBV sz x).uaddOverflow (toBV sz y) := by
  have hm := modulus_toInt' sz
  have hx := unsigned_toInt sz x; have hy := unsigned_toInt sz y
  have hz := unsigned_zero_toInt sz
  unfold Integers.add_carry
  rw [BitVec.uaddOverflow]
  rcases Rocqlib.zlt _ _ with h | h
  · rw [Z.lt_iff_toInt] at h; simp only [Z.toInt_add'] at h
    have : ¬ (toBV sz x).toNat + (toBV sz y).toNat ≥ 2 ^ sz.toNat := by
      intro e; have : (((toBV sz x).toNat + (toBV sz y).toNat : Nat) : Int) ≥ ((2 ^ sz.toNat : Nat) : Int) := by exact_mod_cast e
      push_cast at this; omega
    simp [this, eq_bits, toBV_zero, toBV_one, sz_ne_zero]
  · rw [Z.ge_iff_toInt] at h; simp only [Z.toInt_add'] at h
    have : (toBV sz x).toNat + (toBV sz y).toNat ≥ 2 ^ sz.toNat := by
      have : (((toBV sz x).toNat + (toBV sz y).toNat : Nat) : Int) ≥ ((2 ^ sz.toNat : Nat) : Int) := by push_cast; omega
      exact_mod_cast this
    simp [this, eq_bits]
/-- `add nsw`. -/
theorem add_overflow_bits :
    Integers.eq sz (Integers.add_overflow sz x y (Integers.zero sz)) (Integers.one sz)
      = (toBV sz x).saddOverflow (toBV sz y) := by
  unfold Integers.add_overflow
  simp only [proj_zle, Z.toInt_add', signed_toInt, toBV_zero, min_signed_toInt,
    max_signed_toInt, ← Bool.decide_and, eq_one_ite', BitVec.saddOverflow]
  rw [Bool.eq_iff_iff]; simp; omega
/-- `sub nuw`. -/
theorem sub_borrow_bits :
    Integers.eq sz (Integers.sub_borrow sz x y (Integers.zero sz)) (Integers.one sz)
      = (toBV sz x).usubOverflow (toBV sz y) := by
  have hx := unsigned_toInt sz x; have hy := unsigned_toInt sz y
  have hz := unsigned_zero_toInt sz
  unfold Integers.sub_borrow
  rw [BitVec.usubOverflow]
  rcases Rocqlib.zlt _ _ with h | h
  · rw [Z.lt_iff_toInt] at h; simp only [Z.toInt_sub', hx, hy, hz] at h
    have : (toBV sz x).toNat < (toBV sz y).toNat := by simp at h; omega
    simp [this, eq_bits]
  · rw [Z.ge_iff_toInt] at h; simp only [Z.toInt_sub', hx, hy, hz] at h
    have : ¬ (toBV sz x).toNat < (toBV sz y).toNat := by simp at h; omega
    simp [this, eq_bits, toBV_zero, toBV_one, sz_ne_zero]
/-- `sub nsw`. -/
theorem sub_overflow_bits :
    Integers.eq sz (Integers.sub_overflow sz x y (Integers.zero sz)) (Integers.one sz)
      = (toBV sz x).ssubOverflow (toBV sz y) := by
  unfold Integers.sub_overflow
  simp only [proj_zle, Z.toInt_sub', signed_toInt, toBV_zero, min_signed_toInt,
    max_signed_toInt, ← Bool.decide_and, eq_one_ite', BitVec.ssubOverflow]
  rw [Bool.eq_iff_iff]; simp; omega
/-- `mul nuw`. -/
theorem mul_nuw_bits :
    Z.gtb (Z.mul (Integers.unsigned sz x) (Integers.unsigned sz y))
        (Integers.unsigned sz (Integers.mul sz x y))
      = (toBV sz x).umulOverflow (toBV sz y) := by
  have hx := unsigned_toInt sz x; have hy := unsigned_toInt sz y
  have hm := unsigned_toInt sz (Integers.mul sz x y)
  rw [Equiv.Bridge.Num.Z_gtb_toInt, Z_mul_toInt_local, hx, hy, hm, toBV_mul, BitVec.umulOverflow,
    BitVec.toNat_mul]
  have hp : 0 < 2 ^ sz.toNat := Nat.two_pow_pos _
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, ge_iff_le]
  rw [← Int.natCast_mul, Int.ofNat_lt]
  constructor
  · intro h; apply Classical.byContradiction; intro h'
    rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · intro h
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) h
/-- `mul nsw`. -/
theorem mul_nsw_bits :
    (Z.gtb (Integers.min_signed sz) (Z.mul (Integers.signed sz x) (Integers.signed sz y))
        || Z.gtb (Z.mul (Integers.signed sz x) (Integers.signed sz y)) (Integers.max_signed sz))
      = (toBV sz x).smulOverflow (toBV sz y) := by
  rw [Equiv.Bridge.Num.Z_gtb_toInt, Equiv.Bridge.Num.Z_gtb_toInt, Z_mul_toInt_local, signed_toInt, signed_toInt,
    min_signed_toInt, max_signed_toInt, BitVec.smulOverflow]
  rw [Bool.eq_iff_iff]; simp; omega

/-- Shift amount out of range (`shl`, `lshr`, `ashr`). -/
theorem shift_oor_bits :
    Z.geb (Integers.unsigned sz y) (Zpos sz) = IBinOp.shiftOOR (toBV sz y) := by
  rw [Equiv.Bridge.Num.Z_geb_toInt, unsigned_toInt, IBinOp.shiftOOR]
  show decide (((sz.toNat : Nat) : Int) ≤ _) = _
  simp
/-- `shl nuw`, amount in range. -/
theorem shl_nuw_bits (h : (toBV sz y).toNat < sz.toNat) :
    Z.gtb (Z.shiftl (Integers.unsigned sz x) (Integers.unsigned sz y))
        (Integers.unsigned sz (Integers.shl sz x y))
      = ((toBV sz x <<< (toBV sz y).toNat) >>> (toBV sz y).toNat != toBV sz x) := by
  have hy0 := (unsigned_range sz y).1
  rw [Equiv.Bridge.Num.Z_gtb_toInt, Equiv.Bridge.Num.Z_shiftl_toInt_of_nonneg _ _ hy0,
    unsigned_toInt, unsigned_toInt, unsigned_toInt, toBV_shl, Int.toNat_natCast]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, bne_iff_ne, ne_eq, BitVec.toNat_eq, BitVec.toNat_ushiftRight,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Int.shiftLeft_eq]
  generalize (toBV sz y).toNat = k at *
  generalize (toBV sz x).toNat = a
  obtain ⟨w, hw⟩ : ∃ w, sz.toNat = k + w := ⟨sz.toNat - k, by omega⟩
  rw [hw, Nat.pow_add, Nat.mul_comm a, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have hP : 0 < 2 ^ k := Nat.two_pow_pos _
  have hm := Nat.mod_le a (2 ^ w)
  have e : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by norm_cast
  rw [e, ← Int.natCast_mul, Int.ofNat_lt, Nat.mul_comm (2 ^ k), Nat.mul_lt_mul_right hP]
  omega
private theorem nsw_aux (H L Q P : Nat) (hH : H < P) (hL : L < 2 * Q) (hQ : 0 < Q) (c : Bool)
    (hc : c = decide (P * Q ≤ P * L)) :
    ((((2 * Q * H + L : Nat) : Int) / ((2 * Q : Nat) : Int) = ((if c then 1 else 0 : Nat) : Int) * ((P : Int) - 1)) ↔
    ((if 2 * (P * L) < P * (2 * Q) then ((P * L : Nat) : Int) else ((P * L : Nat) : Int) - ((P * (2 * Q) : Nat) : Int)) / (P : Int)
      = if 2 * (2 * Q * H + L) < P * (2 * Q) then ((2 * Q * H + L : Nat) : Int)
        else ((2 * Q * H + L : Nat) : Int) - ((P * (2 * Q) : Nat) : Int))) := by
  have hP : 0 < P := by omega
  have hdiv : ((2 * Q * H + L : Nat) : Int) / ((2 * Q : Nat) : Int) = H := by
    rw [← Int.natCast_ediv]; congr 1
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hL]; simp
  rw [hdiv]
  have hX : Q * H + Q ≤ Q * P := by
    have := Nat.mul_le_mul_left Q (show H + 1 ≤ P by omega)
    rw [Nat.mul_add] at this; omega
  have hX0 : Q * H = 0 ↔ H = 0 := by
    constructor
    · intro e; rcases Nat.mul_eq_zero.1 e with e | e <;> omega
    · intro e; simp [e]
  have hX1 : Q * H + Q = Q * P ↔ H = P - 1 := by
    constructor
    · intro e
      have : Q * (H + 1) = Q * P := by rw [Nat.mul_add]; omega
      have := Nat.eq_of_mul_eq_mul_left hQ this; omega
    · intro e; subst e; rw [← Nat.mul_succ]; congr 1; omega
  have e1 : 2 * (2 * Q * H + L) = 2 * L + 4 * (Q * H) := by rw [Nat.mul_assoc]; omega
  have e2 : P * (2 * Q) = 2 * (Q * P) := by rw [Nat.mul_left_comm, Nat.mul_comm P]
  have e3 : 2 * Q * H + L = L + 2 * (Q * H) := by rw [Nat.mul_assoc]; omega
  rw [e1, e2, e3]
  have hPm : ((P - 1 : Nat) : Int) = (P : Int) - 1 := by omega
  by_cases hLQ : Q ≤ L
  · have hc' : c = true := by rw [hc]; simp [Nat.mul_le_mul_left P hLQ]
    have h1 : ¬ 2 * (P * L) < 2 * (Q * P) := by
      have := Nat.mul_le_mul_left P hLQ; rw [Nat.mul_comm Q]; omega
    have h2 : ((P * L : Nat) : Int) - ((2 * (Q * P) : Nat) : Int) = P * ((L : Int) - 2 * Q) := by
      push_cast; rw [Int.mul_sub]; congr 1
      rw [Int.mul_comm (Q : Int), Int.mul_left_comm]
    simp only [h1, ite_false]
    rw [h2, Int.mul_ediv_cancel_left _ (by omega), hc']
    simp only [ite_true, Int.natCast_one, Int.one_mul]
    generalize Q * H = X at *
    generalize Q * P = Y at *
    split <;> omega
  · have hc' : c = false := by
      rw [hc]; simp; exact Nat.mul_lt_mul_of_pos_left (by omega) hP
    have h1 : 2 * (P * L) < 2 * (Q * P) := by
      rw [Nat.mul_comm Q]; have := Nat.mul_lt_mul_of_pos_left (show L < Q by omega) hP; omega
    simp only [h1, ite_true]
    rw [Int.natCast_mul, Int.mul_ediv_cancel_left _ (by omega), hc']
    simp only [Bool.false_eq_true, ite_false, Int.natCast_zero, Int.zero_mul]
    generalize Q * H = X at *
    generalize Q * P = Y at *
    split <;> omega
/-- `shl nsw`, amount in range. -/
theorem shl_nsw_bits (h : (toBV sz y).toNat < sz.toNat) :
    (!(Z.eqb (Z.shiftr (Integers.unsigned sz x) (Zpos sz - Integers.unsigned sz y))
        (Integers.unsigned sz (Integers.negative sz (Integers.shl sz x y))
          * (Z.pow 2 (Integers.unsigned sz y) - 1))))
      = ((toBV sz x <<< (toBV sz y).toNat).sshiftRight (toBV sz y).toNat != toBV sz x) := by
  have hy0 := (unsigned_range sz y).1
  have hpw := Equiv.Bridge.Num.Z_pow_toInt (2 : Z) _ hy0
  have hsub : (Zpos sz - Integers.unsigned sz y).toInt = sz.toNat - (toBV sz y).toNat := by
    rw [Z.toInt_sub', unsigned_toInt]; rfl
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Num.Z_shiftr_toInt_of_nonneg _ _ (by
      rw [hsub]; omega), hsub, Z.toInt_mul', Z.toInt_sub', hpw]
  simp only [unsigned_toInt, toBV_negative, toBV_shl, Int.toNat_natCast, Int.shiftRight_eq_div_pow]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, ne_eq, ← BitVec.toInt_inj,
    BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have e2 : Z.toInt 2 = 2 := rfl
  have e1 : Z.toInt 1 = 1 := rfl
  have hw := Pos.toNat_pos sz
  rw [e2, e1, BitVec.msb_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hone : (1 : BitVec sz.toNat).toNat = 1 := by
    have := Nat.one_lt_two_pow (n := sz.toNat) (by omega)
    show 1 % 2 ^ sz.toNat = 1
    exact Nat.mod_eq_of_lt this
  have hb : ∀ c : Bool, (if c = true then (1 : BitVec sz.toNat) else 0).toNat
      = if c = true then 1 else 0 := by
    intro c; cases c
    · rfl
    · exact hone
  rw [hb]
  have ha := (toBV sz x).isLt
  generalize (toBV sz y).toNat = k at *
  generalize (toBV sz x).toNat = a at *
  obtain ⟨n, hn⟩ : ∃ n, sz.toNat = k + n := ⟨sz.toNat - k, by omega⟩
  rw [hn] at ha ⊢
  have hn1 : (↑(k + n) - ↑k : Int).toNat = n := by omega
  rw [hn1, Nat.add_sub_assoc (by omega), Nat.pow_add, Nat.pow_add, Nat.mul_comm a,
    Nat.mul_mod_mul_left]
  have hL := Nat.mod_lt a (Nat.two_pow_pos n)
  have hH : a / 2 ^ n < 2 ^ k := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).2
    (by rw [Nat.pow_add] at ha; exact ha)
  have hdm := Nat.div_add_mod a (2 ^ n)
  generalize a / 2 ^ n = H at *
  generalize a % 2 ^ n = L at *
  subst hdm
  have hQ : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hP := Nat.two_pow_pos k
  have hQ' := Nat.two_pow_pos (n - 1)
  have e : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by norm_cast
  rw [e]
  generalize 2 ^ (n - 1) = Q' at *
  generalize 2 ^ n = Q at *
  generalize 2 ^ k = P at *
  subst hQ
  exact not_congr (nsw_aux H L Q' P hH hL hQ' _ rfl)
/-- `lshr exact`, amount in range. -/
theorem lshr_exact_bits (_h : (toBV sz y).toNat < sz.toNat) :
    (!(Z.eqb (Integers.unsigned sz x % Z.pow 2 (Integers.unsigned sz y)) 0))
      = ((toBV sz x >>> (toBV sz y).toNat) <<< (toBV sz y).toNat != toBV sz x) := by
  have hy0 := (unsigned_range sz y).1
  show (!(Z.eqb (Z.modulo _ _) 0)) = _
  have hpw := Equiv.Bridge.Num.Z_pow_toInt (2 : Z) _ hy0
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _
    (by rw [hpw]; exact Int.le_of_lt (Int.pow_pos (by decide))), hpw]
  rw [unsigned_toInt, unsigned_toInt, Int.toNat_natCast, Z_zero_toInt]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, ne_eq, BitVec.toNat_eq,
    BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  generalize (toBV sz y).toNat = k at *
  have ha := (toBV sz x).isLt
  generalize (toBV sz x).toNat = a at *
  have e2 : Z.toInt 2 = 2 := rfl
  have e : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by norm_cast
  rw [e2, e, ← Int.natCast_emod, Int.natCast_eq_zero]
  have hd := Nat.mod_add_div' a (2 ^ k)
  generalize a / 2 ^ k * 2 ^ k = m at *
  generalize a % 2 ^ k = r at *
  rw [Nat.mod_eq_of_lt (by omega)]
  omega
private theorem bv_toNat_int {n : Nat} (b : BitVec n) : (b.toNat : Int) = b.toInt % 2 ^ n := by
  conv => lhs; rw [← BitVec.ofInt_toInt (x := b)]
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (by
    have := Nat.two_pow_pos n; omega))]
  simp
private theorem exact_aux (s P W : Int) (hPW : P ∣ W) :
    (s / P % W * P) % W = s % W ↔ s % P = 0 := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  constructor
  · intro h
    have := congrArg (· % P) h
    simp only [Int.emod_emod_of_dvd _ hPW, Int.mul_emod_left] at this
    exact this.symm
  · intro h
    rw [Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h)]
/-- `ashr exact`, amount in range. -/
theorem ashr_exact_bits (h : (toBV sz y).toNat < sz.toNat) :
    (!(Z.eqb (Integers.unsigned sz x % Z.pow 2 (Integers.unsigned sz y)) 0))
      = (((toBV sz x).sshiftRight (toBV sz y).toNat) <<< (toBV sz y).toNat != toBV sz x) := by
  have hy0 := (unsigned_range sz y).1
  show (!(Z.eqb (Z.modulo _ _) 0)) = _
  have hpw := Equiv.Bridge.Num.Z_pow_toInt (2 : Z) _ hy0
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _
    (by rw [hpw]; exact Int.le_of_lt (Int.pow_pos (by decide))), hpw]
  rw [unsigned_toInt, unsigned_toInt, Int.toNat_natCast, Z_zero_toInt]
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, ne_eq, BitVec.toNat_eq,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hb := bv_toNat_int ((toBV sz x).sshiftRight (toBV sz y).toNat)
  have ha := bv_toNat_int (toBV sz x)
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow] at hb
  generalize (toBV sz y).toNat = k at *
  generalize ((toBV sz x).sshiftRight k).toNat = b at *
  generalize (toBV sz x).toNat = a at *
  generalize (toBV sz x).toInt = s at *
  have e2 : Z.toInt 2 = 2 := rfl
  have e : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by norm_cast
  have hdvd : (2 ^ k : Nat) ∣ 2 ^ sz.toNat := Nat.pow_dvd_pow 2 (Nat.le_of_lt h)
  rw [e2, e, ← Int.natCast_emod, Int.natCast_eq_zero]
  apply not_congr
  have key : ((a % 2 ^ k : Nat) : Int) = 0 ↔ ((b * 2 ^ k % 2 ^ sz.toNat : Nat) : Int) = a := by
    have hdvd' : (2 : Int) ^ k ∣ 2 ^ sz.toNat := by exact_mod_cast hdvd
    rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul, hb, ha]
    push_cast
    rw [Int.emod_emod_of_dvd _ hdvd']
    exact (exact_aux s (2 ^ k) (2 ^ sz.toNat) (by exact_mod_cast hdvd)).symm
  exact_mod_cast key
/-- `udiv exact`. -/
theorem udiv_exact_bits :
    (!(Z.eqb (Integers.unsigned sz x % Integers.unsigned sz y) 0))
      = ((toBV sz x).umod (toBV sz y) != 0) := by
  have hy := unsigned_toInt sz y
  show (!(Z.eqb (Z.modulo _ _) 0)) = _
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by omega), hy,
    unsigned_toInt, Z_zero_toInt, ← Int.natCast_emod]
  rw [Bool.eq_iff_iff]
  simp [BitVec.toNat_eq, BitVec.umod_eq]
  omega
/-- `sdiv exact` (Vellvm tests the floor remainder `%`, LLVM2Lean the truncated `srem`: the same
divisibility). -/
theorem sdiv_exact_bits :
    (!(Z.eqb (Integers.signed sz x % Integers.signed sz y) 0))
      = ((toBV sz x).srem (toBV sz y) != 0) := by
  show (!(Z.eqb (Z.modulo _ _) 0)) = _
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Num.Z_modulo_toInt, signed_toInt, signed_toInt]
  rw [Z_zero_toInt, Bool.eq_iff_iff]
  simp only [bne, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ← BitVec.toInt_inj,
    BitVec.toInt_srem]
  rw [← Int.dvd_iff_fmod_eq_zero, show (BitVec.toInt (0 : BitVec sz.toNat)) = 0 by simp,
    ← Int.dvd_iff_tmod_eq_zero]

/-- Division by zero (`udiv`, `urem`). -/
theorem unsigned_eqb_zero : Z.eqb (Integers.unsigned sz y) 0 = (toBV sz y == 0) := by
  rw [Equiv.Bridge.Num.Z_eqb_toInt, unsigned_toInt]
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
/-- Division by zero (`sdiv`, `srem`). -/
theorem signed_eqb_zero : Z.eqb (Integers.signed sz y) 0 = (toBV sz y == 0) := by
  rw [Equiv.Bridge.Num.Z_eqb_toInt, signed_toInt]
  rw [Bool.eq_iff_iff]; simp [← BitVec.toInt_inj]
/-- Signed division overflow (`sdiv`, `srem`): `INT_MIN / -1`. -/
theorem sdiv_overflow_bits :
    (Z.eqb (Integers.min_signed sz) (Integers.signed sz x) && Z.eqb (Integers.signed sz y) (-1))
      = (toBV sz x == BitVec.intMin sz.toNat && toBV sz y == -1) := by
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Num.Z_eqb_toInt, signed_toInt, signed_toInt, min_signed_toInt]
  have hp := Pos.toNat_pos sz
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, ← BitVec.toInt_inj, BitVec.toInt_intMin_of_pos hp,
    toInt_neg_one_bv hp, show (-1 : Z).toInt = -1 from rfl]
  omega

end Flags

/-! ## Non-vacuity and mutation tests

The constants `9223372036854775807` (`INT64_MAX`) and `1` of `add nsw` in the corpus program
`../../llvm2lean/corpus/stage0/checker/fold-assoc-nsw-wrap.ll`, line 8, as Vellvm's
dump writes them (`data/vellvm-ocaml/…/fold-assoc-nsw-wrap.ll.v.ast`: `repr` of the
literal). -/

/-- `INT64_MAX` on Vellvm's side. -/
abbrev int64Max : Integers.bit_int 64 := Integers.repr 64 (Z.ofInt 9223372036854775807)
/-- `1` at `i64` on Vellvm's side. -/
abbrev int64One : Integers.bit_int 64 := Integers.repr 64 (Z.ofInt 1)

private theorem toBV_repr_ofInt (z : Int) :
    toBV 64 (Integers.repr 64 (Z.ofInt z)) = BitVec.ofInt 64 z := by
  rw [toBV_repr, Z.toInt_ofInt]; rfl
private theorem toBV_int64Max : toBV 64 int64Max = BitVec.ofInt 64 9223372036854775807 :=
  toBV_repr_ofInt _
private theorem toBV_int64One : toBV 64 int64One = 1 := toBV_repr_ofInt _

example : intCheck 64 int64Max (BitVec.ofInt 64 9223372036854775807) = true :=
  (intCheck_iff _ _ _).2 toBV_int64Max
example : IntRel 64 int64Max (BitVec.ofInt 64 9223372036854775807) := toBV_int64Max
example : PIntRel 64 int64Max (.val (BitVec.ofInt 64 9223372036854775807)) := by
  rw [PIntRel, toBV_int64Max]
/-- The wrapped sum is `INT64_MIN` on both sides. -/
example : IntRel 64 (Integers.add 64 int64Max int64One) (BitVec.intMin 64) := by
  unfold IntRel; rw [toBV_add, toBV_int64Max, toBV_int64One]
  show (BitVec.ofInt 64 9223372036854775807 : BitVec 64) + 1 = BitVec.intMin 64; decide
/-- `add nsw` overflows on both sides. -/
example : Integers.eq 64 (Integers.add_overflow 64 int64Max int64One (Integers.zero 64))
    (Integers.one 64) = true := by
  rw [add_overflow_bits, toBV_int64Max, toBV_int64One]
  show (BitVec.ofInt 64 9223372036854775807 : BitVec 64).saddOverflow 1 = true; decide
example : (toBV 64 int64Max).saddOverflow (toBV 64 int64One) = true := by
  rw [toBV_int64Max, toBV_int64One]
  show (BitVec.ofInt 64 9223372036854775807 : BitVec 64).saddOverflow 1 = true; decide

/-- Mutation: another constant is rejected. -/
example : ¬ IntRel 64 int64Max (BitVec.ofInt 64 9223372036854775806) := by
  unfold IntRel; rw [toBV_int64Max]
  show ¬ (BitVec.ofInt 64 9223372036854775807 : BitVec 64) = BitVec.ofInt 64 9223372036854775806
  decide
/-- Mutation: the sign (`INT64_MIN` for `INT64_MAX`) is rejected. -/
example : ¬ IntRel 64 int64Max (BitVec.ofInt 64 (-9223372036854775808)) := by
  unfold IntRel; rw [toBV_int64Max]
  show ¬ (BitVec.ofInt 64 9223372036854775807 : BitVec 64) = BitVec.ofInt 64 (-9223372036854775808)
  decide
/-- Mutation: poison is rejected. -/
example : ¬ PIntRel 64 int64Max .poison := by
  unfold PIntRel; intro h; cases h
/-- Mutation: the opcode (`sub` for `add`) is rejected. -/
example : ¬ IntRel 64 (Integers.sub 64 int64Max int64One) (BitVec.intMin 64) := by
  unfold IntRel; rw [toBV_sub, toBV_int64Max, toBV_int64One]
  show ¬ (BitVec.ofInt 64 9223372036854775807 : BitVec 64) - 1 = BitVec.intMin 64; decide
/-- Mutation: the flag (`nuw` for `nsw`). With `nsw` the corpus `add` is poison on LLVM2Lean's
side; with `nuw` instead it is not, on either side. -/
example : IBinOp.poisonCond .add { nsw := true } (toBV 64 int64Max) (toBV 64 int64One) = true := by
  rw [toBV_int64Max, toBV_int64One]
  show IBinOp.poisonCond .add { nsw := true } (BitVec.ofInt 64 9223372036854775807 : BitVec 64) 1
    = true
  decide
example : IBinOp.poisonCond .add { nuw := true } (toBV 64 int64Max) (toBV 64 int64One) = false := by
  rw [toBV_int64Max, toBV_int64One]
  show IBinOp.poisonCond .add { nuw := true } (BitVec.ofInt 64 9223372036854775807 : BitVec 64) 1
    = false
  decide
example : Integers.eq 64 (Integers.add_carry 64 int64Max int64One (Integers.zero 64))
    (Integers.one 64) = false := by
  rw [add_carry_bits, toBV_int64Max, toBV_int64One]
  show (BitVec.ofInt 64 9223372036854775807 : BitVec 64).uaddOverflow 1 = false; decide

end Equiv.Bridge.Int
