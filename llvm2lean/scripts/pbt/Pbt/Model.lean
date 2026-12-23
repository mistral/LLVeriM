import LLVM2Lean.IR.Ops

/-!
# An independent integer model of LangRef's integer operations

The reference the value-layer laws and the program properties compare against. It is written from
LangRef's wording on mathematical integers (`Int`, `Nat`), not from `LLVM2Lean`'s `BitVec`
formulation, so that a shared mistake is unlikely: overflow flags are "the exact result does not
fit", shift flags and `exact` are stated on the shifted-out bits, division rounds toward zero
(`Int.tdiv`/`Int.tmod`), `ashr` rounds toward negative infinity (`Int.fdiv`).

A value of width `w` is a residue in `[0, 2^w)`, `none` for poison.
-/

namespace Pbt.Model

open LLVM2Lean.IR (IBinOp IFlags ICmpPred CastOp CastFlags)

/-- The outcome of one operation. -/
inductive R where
  | ub
  | poison
  | val (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The residue of `i` modulo `2^w`. -/
def norm (w : Nat) (i : Int) : Nat := (i % (2 ^ w : Int)).toNat

/-- The two's-complement reading of a residue. -/
def sgn (w v : Nat) : Int := if 0 < w ∧ 2 ^ (w - 1) ≤ v then (v : Int) - 2 ^ w else v

/-- `i` is representable as a signed `w`-bit integer. -/
def fitsS (w : Nat) (i : Int) : Bool := -(2 ^ (w - 1) : Int) ≤ i && i < 2 ^ (w - 1)

/-- Bit `i` of `x`. -/
def bit (x i : Nat) : Bool := x / 2 ^ i % 2 == 1

/-- The most significant bit of a residue of width `w`. -/
def msb (w x : Nat) : Bool := 0 < w && bit x (w - 1)

def isDiv : IBinOp → Bool
  | .udiv | .sdiv | .urem | .srem => true
  | _ => false

def isSigned : IBinOp → Bool
  | .sdiv | .srem => true
  | _ => false

/-- LangRef's immediate UB of an integer binary operation, operand by operand: a divisor that is
zero or poison ("Division by zero is undefined behavior"; poison is UB in "the divisor operand of
a `udiv`, `sdiv`, `urem` or `srem`"), and for `sdiv`/`srem` the overflow `INT_MIN / -1`, where a
poison dividend counts because it may be `INT_MIN` (a poison operand is UB "if it has any values
that trigger undefined behavior"). -/
def binUB (w : Nat) (op : IBinOp) (a b : Option Nat) (poisonDividend : Bool := true) : Bool :=
  isDiv op && (b == none || b == some 0) ||
  isSigned op && b == some (2 ^ w - 1) && (a == none && poisonDividend || a == some (2 ^ (w - 1) % 2 ^ w))

/-- The value of an integer binary operation on defined operands. -/
def binDefined (w : Nat) (op : IBinOp) (fl : IFlags) (x y : Nat) : R :=
  let sx := sgn w x
  let sy := sgn w y
  let pois (c : Bool) (r : Int) : R := if c then .poison else .val (norm w r)
  match op with
  | .add => pois (fl.nuw && 2 ^ w ≤ x + y || fl.nsw && !fitsS w (sx + sy)) (x + y)
  | .sub => pois (fl.nuw && x < y || fl.nsw && !fitsS w (sx - sy)) ((x : Int) - y)
  | .mul => pois (fl.nuw && 2 ^ w ≤ x * y || fl.nsw && !fitsS w (sx * sy)) (x * y)
  | .udiv => pois (fl.exact && x % y != 0) (x / y)
  | .sdiv => pois (fl.exact && sx.tmod sy != 0) (sx.tdiv sy)
  | .urem => pois false (x % y)
  | .srem => pois false (sx.tmod sy)
  -- "If `op2` is (statically or dynamically) equal to or larger than the number of bits in
  -- `op1`, this instruction returns a poison value." `nuw`: a non-zero bit shifted out, i.e. the
  -- exact product does not fit unsigned; `nsw`: a shifted-out bit disagrees with the result's
  -- sign bit, i.e. the exact product does not fit signed.
  -- (Out-of-range amounts are tested first: `2 ^ y` must not be built for `y` near `2^64`.)
  | .shl => if w ≤ y then .poison else
      pois (fl.nuw && 2 ^ w ≤ x * 2 ^ y || fl.nsw && !fitsS w (sx * 2 ^ y)) (x * 2 ^ y)
  -- `exact`: "if any of the bits shifted out are non-zero".
  | .lshr => if w ≤ y then .poison else pois (fl.exact && x % 2 ^ y != 0) (x / 2 ^ y)
  | .ashr => if w ≤ y then .poison else pois (fl.exact && x % 2 ^ y != 0) (sx.fdiv (2 ^ y))
  | .and => pois false (x &&& y : Nat)
  | .or => pois (fl.disjoint && (x &&& y) != 0) (x ||| y : Nat)
  | .xor => pois false (x ^^^ y : Nat)

/-- An integer binary operation: UB first, then poison propagation, then the defined value.
`poisonDividend := false` drops the rule that a poison dividend of `sdiv`/`srem` by `-1` is UB
(a canary, `pbt --canary`). -/
def bin (w : Nat) (op : IBinOp) (fl : IFlags) (a b : Option Nat) (poisonDividend : Bool := true) :
    R :=
  if binUB w op a b poisonDividend then .ub else
  match a, b with
  | some x, some y => binDefined w op fl x y
  | _, _ => .poison

/-- `icmp [samesign] p`: poison if an operand is, or `samesign` and the signs differ. -/
def icmp (w : Nat) (ss : Bool) (p : ICmpPred) (a b : Option Nat) : Option Bool :=
  match a, b with
  | some x, some y =>
    if ss && msb w x != msb w y then none else
    let (sx, sy) := (sgn w x, sgn w y)
    some <| match p with
      | .eq => x == y | .ne => x != y
      | .ugt => x > y | .uge => x ≥ y | .ult => x < y | .ule => x ≤ y
      | .sgt => sx > sy | .sge => sx ≥ sy | .slt => sx < sy | .sle => sx ≤ sy
  | _, _ => none

/-- An integer conversion from width `w` to `v`: `trunc nuw` ("any of the truncated bits are
non-zero"), `trunc nsw` ("any of the truncated bits are not the same as the top bit of the
truncation result"), `zext nneg` ("the argument is negative"). -/
def cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Option Nat) : Option Nat :=
  match a with
  | none => none
  | some x =>
    match op with
    | .trunc =>
      if fl.nuw && 2 ^ v ≤ x || fl.nsw && !fitsS v (sgn w x) then none else some (x % 2 ^ v)
    | .zext => if fl.nneg && msb w x then none else some x
    | .sext => some (norm v (sgn w x))
    | _ => some x

end Pbt.Model
