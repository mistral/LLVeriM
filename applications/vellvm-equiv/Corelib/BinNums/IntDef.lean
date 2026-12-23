/- SPDX-License-Identifier: LGPL-2.1-only
This file is a Lean 4 translation of part of Rocq's standard library (Rocq 9.1.1), copyright INRIA,
CNRS and contributors, distributed under the GNU Lesser General Public License version 2.1
(LICENSES/LGPL-2.1.txt). The translation, by Mistral AI (2026), is distributed under the same
licence. THIRD-PARTY.md lists the sources and the changes. -/
import Corelib.BinNums.NatDef

/-!
# Binary integers, operations (Rocq: `Corelib.BinNums.IntDef`)

Ported literally, in the source order, in the namespace `Z` of Rocq's `Module Z`. Rocq's local
numerals `0`, `1`, `2` are `Z0`, `Zpos xH`, `Zpos (xO xH)`. Rocq's infix notations (`+`, `-`,
`*`, `<`, `≤`) are the instances that follow each definition: `x + y` is `Z.add x y`.
Rocq's `Stdlib.ZArith.BinIntDef` and `BinInt` `Include` this module.
-/

namespace Z

/-! ## Doubling and variants -/

/-- `2*x` (Rocq: `Z.double`). -/
def double (x : Z) : Z :=
  match x with
  | Z0 => Z0
  | Zpos p => Zpos (xO p)
  | Zneg p => Zneg (xO p)

/-- `2*x+1` (Rocq: `Z.succ_double`). -/
def succ_double (x : Z) : Z :=
  match x with
  | Z0 => Zpos xH
  | Zpos p => Zpos (xI p)
  | Zneg p => Zneg (Pos.pred_double p)

/-- `2*x-1` (Rocq: `Z.pred_double`). -/
def pred_double (x : Z) : Z :=
  match x with
  | Z0 => Zneg xH
  | Zneg p => Zneg (xI p)
  | Zpos p => Zpos (Pos.pred_double p)

/-! ## Subtraction of positive into Z -/

/-- `x - y` for positive `x`, `y` (Rocq: `Z.pos_sub`). -/
def pos_sub (x y : positive) : Z :=
  match x, y with
  | xI p, xI q => double (pos_sub p q)
  | xI p, xO q => succ_double (pos_sub p q)
  | xI p, xH => Zpos (xO p)
  | xO p, xI q => pred_double (pos_sub p q)
  | xO p, xO q => double (pos_sub p q)
  | xO p, xH => Zpos (Pos.pred_double p)
  | xH, xI q => Zneg (xO q)
  | xH, xO q => Zneg (Pos.pred_double q)
  | xH, xH => Z0

/-! ## Addition -/

/-- Addition (Rocq: `Z.add`). -/
def add (x y : Z) : Z :=
  match x, y with
  | Z0, y => y
  | x, Z0 => x
  | Zpos x', Zpos y' => Zpos (Pos.add x' y')
  | Zpos x', Zneg y' => pos_sub x' y'
  | Zneg x', Zpos y' => pos_sub y' x'
  | Zneg x', Zneg y' => Zneg (Pos.add x' y')

/-- Rocq: `Infix "+" := add : Z_scope`. -/
instance : Add Z := ⟨add⟩

/-! ## Opposite -/

/-- Opposite (Rocq: `Z.opp`). -/
def opp (x : Z) : Z :=
  match x with
  | Z0 => Z0
  | Zpos x => Zneg x
  | Zneg x => Zpos x

/-- Rocq: `Notation "- x" := (opp x) : Z_scope`. -/
instance : Neg Z := ⟨opp⟩

/-! ## Subtraction -/

/-- Subtraction (Rocq: `Z.sub`, `m + -n`). -/
def sub (m n : Z) : Z := add m (opp n)

/-- Rocq: `Infix "-" := sub : Z_scope`. -/
instance : Sub Z := ⟨sub⟩

/-! ## Multiplication -/

/-- Multiplication (Rocq: `Z.mul`). -/
def mul (x y : Z) : Z :=
  match x, y with
  | Z0, _ => Z0
  | _, Z0 => Z0
  | Zpos x', Zpos y' => Zpos (Pos.mul x' y')
  | Zpos x', Zneg y' => Zneg (Pos.mul x' y')
  | Zneg x', Zpos y' => Zneg (Pos.mul x' y')
  | Zneg x', Zneg y' => Zpos (Pos.mul x' y')

/-- Rocq: `Infix "*" := mul : Z_scope`. -/
instance : Mul Z := ⟨mul⟩

/-! ## Power function -/

/-- `z ^ p` for a positive exponent (Rocq: `Z.pow_pos`). -/
def pow_pos (z : Z) : positive → Z := Pos.iter (mul z) (Zpos xH)

/-- `x ^ y`, `0` for a negative `y` (Rocq: `Z.pow`). -/
def pow (x y : Z) : Z :=
  match y with
  | Zpos p => pow_pos x p
  | Z0 => Zpos xH
  | Zneg _ => Z0

/-! ## Comparison -/

/-- Comparison (Rocq: `Z.compare`). -/
def compare (x y : Z) : comparison :=
  match x, y with
  | Z0, Z0 => .Eq
  | Z0, Zpos _ => .Lt
  | Z0, Zneg _ => .Gt
  | Zpos _, Z0 => .Gt
  | Zpos x', Zpos y' => Pos.compare x' y'
  | Zpos _, Zneg _ => .Gt
  | Zneg _, Z0 => .Lt
  | Zneg _, Zpos _ => .Lt
  | Zneg x', Zneg y' => CompOpp (Pos.compare x' y')

/-- `x < y` (Rocq: `Z.lt`). -/
def lt (x y : Z) : Prop := compare x y = .Lt
/-- `x > y` (Rocq: `Z.gt`). -/
def gt (x y : Z) : Prop := compare x y = .Gt
/-- `x ≤ y` (Rocq: `Z.le`). -/
def le (x y : Z) : Prop := compare x y ≠ .Gt
/-- `x ≥ y` (Rocq: `Z.ge`). -/
def ge (x y : Z) : Prop := compare x y ≠ .Lt

/-- Rocq: `Infix "<" := lt : Z_scope`. Lean's `x > y` is `y < x`, not `Z.gt x y`. -/
instance : LT Z := ⟨lt⟩
/-- Rocq: `Infix "<=" := le : Z_scope`. Lean's `x ≥ y` is `y ≤ x`, not `Z.ge x y`. -/
instance : LE Z := ⟨le⟩

/-! ## Boolean equality and comparisons -/

/-- `x ≤ y` (Rocq: `Z.leb`). -/
def leb (x y : Z) : Bool :=
  match compare x y with
  | .Gt => false
  | _ => true

/-- `x < y` (Rocq: `Z.ltb`). -/
def ltb (x y : Z) : Bool :=
  match compare x y with
  | .Lt => true
  | _ => false

/-- Boolean equality (Rocq: `Z.eqb`). -/
def eqb (x y : Z) : Bool :=
  match x, y with
  | Z0, Z0 => true
  | Zpos p, Zpos q => Pos.eqb p q
  | Zneg p, Zneg q => Pos.eqb p q
  | _, _ => false

/-! ## Minimum and maximum -/

/-- Maximum (Rocq: `Z.max`). -/
def max (n m : Z) : Z :=
  match compare n m with
  | .Eq | .Gt => n
  | .Lt => m

/-- Minimum (Rocq: `Z.min`). -/
def min (n m : Z) : Z :=
  match compare n m with
  | .Eq | .Lt => n
  | .Gt => m

/-! ## Conversions -/

/-- From `Z` to `nat`, rounding negative numbers to `0` (Rocq: `Z.to_nat`). -/
def to_nat (z : Z) : Nat :=
  match z with
  | Zpos p => Pos.to_nat p
  | _ => 0

/-- From `nat` to `Z` (Rocq: `Z.of_nat`). -/
def of_nat (n : Nat) : Z :=
  match n with
  | 0 => Z0
  | n + 1 => Zpos (Pos.of_succ_nat n)

/-- From `N` to `Z` (Rocq: `Z.of_N`). -/
def of_N (n : N) : Z :=
  match n with
  | N0 => Z0
  | Npos p => Zpos p

/-- From `Z` to `positive`, rounding nonpositive numbers to `1` (Rocq: `Z.to_pos`). -/
def to_pos (z : Z) : positive :=
  match z with
  | Zpos p => p
  | _ => xH

/-! ## Euclidean divisions for binary integers

`div_eucl` rounds toward bottom (floor); its projections are `div` and `modulo`. We take
`a/0 = 0` and `a mod 0 = a`. -/

/-- Euclidean division of a positive number by `b`; the answer is arbitrary unless `b` is a
`Zpos` (Rocq: `Z.pos_div_eucl`). -/
def pos_div_eucl (a : positive) (b : Z) : Z × Z :=
  match a with
  | xH => if leb (Zpos (xO xH)) b then (Z0, Zpos xH) else (Zpos xH, Z0)
  | xO a' =>
    let (q, r) := pos_div_eucl a' b
    let r' := mul (Zpos (xO xH)) r
    if ltb r' b then (mul (Zpos (xO xH)) q, r')
    else (add (mul (Zpos (xO xH)) q) (Zpos xH), sub r' b)
  | xI a' =>
    let (q, r) := pos_div_eucl a' b
    let r' := add (mul (Zpos (xO xH)) r) (Zpos xH)
    if ltb r' b then (mul (Zpos (xO xH)) q, r')
    else (add (mul (Zpos (xO xH)) q) (Zpos xH), sub r' b)

/-- Floor division with remainder (Rocq: `Z.div_eucl`). -/
def div_eucl (a b : Z) : Z × Z :=
  match a, b with
  | Z0, _ => (Z0, Z0)
  | _, Z0 => (Z0, a)
  | Zpos a', Zpos _ => pos_div_eucl a' b
  | Zneg a', Zpos _ =>
    let (q, r) := pos_div_eucl a' b
    match r with
    | Z0 => (opp q, Z0)
    | _ => (opp (add q (Zpos xH)), sub b r)
  | Zneg a', Zneg b' =>
    let (q, r) := pos_div_eucl a' (Zpos b')
    (q, opp r)
  | Zpos a', Zneg b' =>
    let (q, r) := pos_div_eucl a' (Zpos b')
    match r with
    | Z0 => (opp q, Z0)
    | _ => (opp (add q (Zpos xH)), add b r)

/-- Floor division (Rocq: `Z.div`). -/
def div (a b : Z) : Z := let (q, _) := div_eucl a b; q

/-- Remainder of the floor division, of the sign of `b` (Rocq: `Z.modulo`). -/
def modulo (a b : Z) : Z := let (_, r) := div_eucl a b; r

/-! ## Truncated division

`quotrem` rounds toward zero; its projections are `quot` and `rem`. We take `quot a 0 = 0` and
`rem a 0 = a`. -/

/-- Truncated division with remainder (Rocq: `Z.quotrem`). -/
def quotrem (a b : Z) : Z × Z :=
  match a, b with
  | Z0, _ => (Z0, Z0)
  | _, Z0 => (Z0, a)
  | Zpos a, Zpos b =>
    let (q, r) := N.pos_div_eucl a (Npos b)
    (of_N q, of_N r)
  | Zneg a, Zpos b =>
    let (q, r) := N.pos_div_eucl a (Npos b)
    (opp (of_N q), opp (of_N r))
  | Zpos a, Zneg b =>
    let (q, r) := N.pos_div_eucl a (Npos b)
    (opp (of_N q), of_N r)
  | Zneg a, Zneg b =>
    let (q, r) := N.pos_div_eucl a (Npos b)
    (of_N q, opp (of_N r))

/-- Truncated division (Rocq: `Z.quot`). -/
def quot (a b : Z) : Z := Prod.fst (quotrem a b)

/-- Remainder of the truncated division, of the sign of `a` (Rocq: `Z.rem`). -/
def rem (a b : Z) : Z := Prod.snd (quotrem a b)

/-! ## Parity functions -/

/-- Parity (Rocq: `Z.even`). -/
def even (z : Z) : Bool :=
  match z with
  | Z0 => true
  | Zpos (xO _) => true
  | Zneg (xO _) => true
  | _ => false

/-! ## Division by two -/

/-- Division by two, rounding toward bottom (Rocq: `Z.div2`). -/
def div2 (z : Z) : Z :=
  match z with
  | Z0 => Z0
  | Zpos xH => Z0
  | Zpos p => Zpos (Pos.div2 p)
  | Zneg p => Zneg (Pos.div2_up p)

/-! ## Square root -/

/-- Square root and remainder; `(0, 0)` for a negative number (Rocq: `Z.sqrtrem`). -/
def sqrtrem (n : Z) : Z × Z :=
  match n with
  | Z0 => (Z0, Z0)
  | Zpos p =>
    match Pos.sqrtrem p with
    | (s, Pos.IsPos r) => (Zpos s, Zpos r)
    | (s, _) => (Zpos s, Z0)
  | Zneg _ => (Z0, Z0)

/-! ## Shifts

A shift to the right by `-n` is a shift to the left by `n`, and vice versa. Shifting a negative
number to the right divides by two rounding toward bottom (`div2`), as in two's complement. -/

/-- Shift to the left (Rocq: `Z.shiftl`). -/
def shiftl (a n : Z) : Z :=
  match n with
  | Z0 => a
  | Zpos p => Pos.iter (mul (Zpos (xO xH))) a p
  | Zneg p => Pos.iter div2 a p

/-- Shift to the right (Rocq: `Z.shiftr`). -/
def shiftr (a n : Z) : Z := shiftl a (opp n)

/-! ## Bitwise operations, in two's complement -/

/-- Logical or (Rocq: `Z.lor`). -/
def lor (a b : Z) : Z :=
  match a, b with
  | Z0, _ => b
  | _, Z0 => a
  | Zpos a, Zpos b => Zpos (Pos.lor a b)
  | Zneg a, Zpos b => Zneg (N.succ_pos (N.ldiff (Pos.pred_N a) (Npos b)))
  | Zpos a, Zneg b => Zneg (N.succ_pos (N.ldiff (Pos.pred_N b) (Npos a)))
  | Zneg a, Zneg b => Zneg (N.succ_pos (N.land (Pos.pred_N a) (Pos.pred_N b)))

/-- Logical and (Rocq: `Z.land`). -/
def land (a b : Z) : Z :=
  match a, b with
  | Z0, _ => Z0
  | _, Z0 => Z0
  | Zpos a, Zpos b => of_N (Pos.land a b)
  | Zneg a, Zpos b => of_N (N.ldiff (Npos b) (Pos.pred_N a))
  | Zpos a, Zneg b => of_N (N.ldiff (Npos a) (Pos.pred_N b))
  | Zneg a, Zneg b => Zneg (N.succ_pos (N.lor (Pos.pred_N a) (Pos.pred_N b)))

/-- Exclusive or (Rocq: `Z.lxor`). -/
def lxor (a b : Z) : Z :=
  match a, b with
  | Z0, _ => b
  | _, Z0 => a
  | Zpos a, Zpos b => of_N (Pos.lxor a b)
  | Zneg a, Zpos b => Zneg (N.succ_pos (N.lxor (Pos.pred_N a) (Npos b)))
  | Zpos a, Zneg b => Zneg (N.succ_pos (N.lxor (Npos a) (Pos.pred_N b)))
  | Zneg a, Zneg b => of_N (N.lxor (Pos.pred_N a) (Pos.pred_N b))

/-! ## Lemmas relating the port to Lean's `Int` (not part of the port)

For proofs about ported definitions, e.g. the range proofs of CompCert's `Integers`: with them,
`Z.lt x y`, `Z.le x y` and the arithmetic become statements on `Int` that `omega` decides. The
names end in `toInt` to set them apart from Rocq's lemmas. -/

@[simp] theorem toInt_Z0 : Z0.toInt = 0 := rfl
@[simp] theorem toInt_Zpos (p : positive) : (Zpos p).toInt = p.toNat := rfl
@[simp] theorem toInt_Zneg (p : positive) : (Zneg p).toInt = -(p.toNat : Int) := rfl

theorem toInt_inj {x y : Z} (h : x.toInt = y.toInt) : x = y := by
  cases x with
  | Z0 =>
    cases y with
    | Z0 => rfl
    | Zpos q => simp at h; have := Pos.toNat_pos q; omega
    | Zneg q => simp at h; have := Pos.toNat_pos q; omega
  | Zpos p =>
    have := Pos.toNat_pos p
    cases y with
    | Z0 => simp at h; omega
    | Zpos q => simp at h; rw [Pos.toNat_inj (p := p) (q := q) (by omega)]
    | Zneg q => simp at h; have := Pos.toNat_pos q; omega
  | Zneg p =>
    have := Pos.toNat_pos p
    cases y with
    | Z0 => simp at h; omega
    | Zpos q => simp at h; have := Pos.toNat_pos q; omega
    | Zneg q => simp at h; rw [Pos.toNat_inj (p := p) (q := q) (by omega)]

theorem toInt_double (x : Z) : (double x).toInt = 2 * x.toInt := by
  cases x <;> simp [double] <;> omega

theorem toInt_succ_double (x : Z) : (succ_double x).toInt = 2 * x.toInt + 1 := by
  cases x with
  | Z0 => rfl
  | Zpos p => simp [succ_double]
  | Zneg p => simp [succ_double, Pos.toNat_pred_double]; have := Pos.toNat_pos p; omega

theorem toInt_pred_double (x : Z) : (pred_double x).toInt = 2 * x.toInt - 1 := by
  cases x with
  | Z0 => rfl
  | Zpos p => simp [pred_double, Pos.toNat_pred_double]; have := Pos.toNat_pos p; omega
  | Zneg p => simp [pred_double]; omega

theorem toInt_pos_sub (p q : positive) : (pos_sub p q).toInt = (p.toNat : Int) - q.toNat := by
  induction p generalizing q with
  | xI p ih =>
    cases q with
    | xI q => simp [pos_sub, toInt_double, ih] <;> omega
    | xO q => simp [pos_sub, toInt_succ_double, ih] <;> omega
    | xH => simp [pos_sub] <;> omega
  | xO p ih =>
    cases q with
    | xI q => simp [pos_sub, toInt_pred_double, ih] <;> omega
    | xO q => simp [pos_sub, toInt_double, ih] <;> omega
    | xH => simp [pos_sub, Pos.toNat_pred_double] <;> (have := Pos.toNat_pos p; omega)
  | xH =>
    cases q with
    | xI q => simp [pos_sub] <;> omega
    | xO q => simp [pos_sub, Pos.toNat_pred_double] <;> (have := Pos.toNat_pos q; omega)
    | xH => rfl

theorem toInt_add (x y : Z) : (add x y).toInt = x.toInt + y.toInt := by
  cases x <;> cases y <;> simp [add, Pos.toNat_add, toInt_pos_sub] <;> omega

theorem toInt_opp (x : Z) : (opp x).toInt = -x.toInt := by
  cases x <;> simp [opp]

theorem toInt_sub (x y : Z) : (sub x y).toInt = x.toInt - y.toInt := by
  simp [sub, toInt_add, toInt_opp]; omega

theorem toInt_mul (x y : Z) : (mul x y).toInt = x.toInt * y.toInt := by
  cases x <;> cases y <;> simp [mul, Pos.toNat_mul, Int.mul_neg, Int.neg_mul]

theorem compare_lt_iff_toInt (x y : Z) : compare x y = .Lt ↔ x.toInt < y.toInt := by
  cases x <;> cases y <;>
    simp [compare, Pos.compare_lt_iff_toNat, Pos.compare_gt_iff_toNat, CompOpp_eq_Lt] <;>
    first | omega | (have := Pos.toNat_pos ‹positive›; omega) | skip

theorem compare_gt_iff_toInt (x y : Z) : compare x y = .Gt ↔ y.toInt < x.toInt := by
  cases x <;> cases y <;>
    simp [compare, Pos.compare_lt_iff_toNat, Pos.compare_gt_iff_toNat, CompOpp_eq_Gt] <;>
    first | omega | (have := Pos.toNat_pos ‹positive›; omega) | skip

theorem compare_eq_iff_toInt (x y : Z) : compare x y = .Eq ↔ x.toInt = y.toInt := by
  cases x <;> cases y <;>
    simp [compare, Pos.compare_eq_iff_toNat, CompOpp_eq_Eq] <;>
    first | omega | (have := Pos.toNat_pos ‹positive›; omega) | skip

theorem lt_iff_toInt (x y : Z) : lt x y ↔ x.toInt < y.toInt := compare_lt_iff_toInt x y

theorem gt_iff_toInt (x y : Z) : gt x y ↔ y.toInt < x.toInt := compare_gt_iff_toInt x y

theorem le_iff_toInt (x y : Z) : le x y ↔ x.toInt ≤ y.toInt := by
  unfold le; rw [Ne, compare_gt_iff_toInt]; omega

theorem ge_iff_toInt (x y : Z) : ge x y ↔ y.toInt ≤ x.toInt := by
  unfold ge; rw [Ne, compare_lt_iff_toInt]; omega

theorem leb_iff_toInt (x y : Z) : leb x y = true ↔ x.toInt ≤ y.toInt := by
  unfold leb
  cases h : compare x y with
  | Gt => have := (compare_gt_iff_toInt x y).1 h; simp; omega
  | Lt => have := (compare_lt_iff_toInt x y).1 h; simp; omega
  | Eq => have := (compare_eq_iff_toInt x y).1 h; simp; omega

theorem ltb_iff_toInt (x y : Z) : ltb x y = true ↔ x.toInt < y.toInt := by
  unfold ltb
  cases h : compare x y with
  | Gt => have := (compare_gt_iff_toInt x y).1 h; simp; omega
  | Lt => have := (compare_lt_iff_toInt x y).1 h; simp [this]
  | Eq => have := (compare_eq_iff_toInt x y).1 h; simp; omega

theorem eqb_iff_toInt (x y : Z) : eqb x y = true ↔ x.toInt = y.toInt := by
  have eqb_pos (p q : positive) : Pos.eqb p q = true ↔ p = q := by
    induction p generalizing q with
    | xI p ih => cases q <;> simp [Pos.eqb, ih]
    | xO p ih => cases q <;> simp [Pos.eqb, ih]
    | xH => cases q <;> simp [Pos.eqb]
  constructor
  · intro e
    cases x <;> cases y <;> simp [eqb, eqb_pos] at e <;> simp [e]
  · intro e
    have := toInt_inj e
    subst this
    cases x <;> simp [eqb, eqb_pos]

theorem toInt_of_N (n : N) : (of_N n).toInt = n.toNat := by
  cases n <;> rfl

/-- A numeral's value (the numerals of `Z` go through the bridge `Z.ofInt`). -/
@[simp] theorem toInt_ofNat (n : Nat) : (no_index (OfNat.ofNat n : Z)).toInt = n :=
  Z.toInt_ofInt n

@[simp] theorem toInt_neg (x : Z) : (-x).toInt = -x.toInt := toInt_opp x
@[simp] theorem toInt_add' (x y : Z) : (x + y).toInt = x.toInt + y.toInt := toInt_add x y
@[simp] theorem toInt_sub' (x y : Z) : (x - y).toInt = x.toInt - y.toInt := toInt_sub x y
@[simp] theorem toInt_mul' (x y : Z) : (x * y).toInt = x.toInt * y.toInt := toInt_mul x y
theorem lt_iff_toInt' (x y : Z) : x < y ↔ x.toInt < y.toInt := lt_iff_toInt x y
theorem le_iff_toInt' (x y : Z) : x ≤ y ↔ x.toInt ≤ y.toInt := le_iff_toInt x y

end Z
