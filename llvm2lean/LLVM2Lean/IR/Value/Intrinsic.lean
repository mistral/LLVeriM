import LLVM2Lean.IR.Value.Int

/-!
# Integer intrinsics

(docs: terminators and value operations, "Poison and UB of integer operations"; intrinsic functions,
"How an intrinsic is recognised")

The pure integer intrinsics of LangRef's "Standard C/C++ Library Intrinsics", "Bit Manipulation
Intrinsics" and "Arithmetic with Overflow / Saturation Intrinsics". None has immediate UB; poison
comes only from poison operands and from the `is_zero_poison` / `is_int_min_poison` immediates and
out-of-range saturating shifts. Each family is one `evalBits` on defined operands lifted by
`PVal.lift1`/`lift2`/`lift3`, so monotonicity is the lift's (`eval_mono`).

The immediate flags (`is_zero_poison`, `is_int_min_poison`) are constants in LangRef (`immarg`);
here they are `Bool` parameters, which the semantics fills from the call's `i1` literal (`immBool`).
-/

namespace LLVM2Lean.IR
open FVM

open PVal

variable {w : Nat}

/-! ## Unary -/

/-- Unary integer intrinsics. `ctlz`/`cttz` carry `is_zero_poison`, `abs` carries
`is_int_min_poison`. -/
inductive IUnIntr where
  | ctlz (isZeroPoison : Bool)
  | cttz (isZeroPoison : Bool)
  | ctpop
  | abs (isIntMinPoison : Bool)
  | bswap
  | bitreverse
  deriving DecidableEq, Repr, Inhabited

/-- Reverse the bytes of `x`: byte `i` of the result is byte `w/8 - 1 - i` of `x`. Defined on every
width; LangRef allows `bswap` on widths that are a multiple of 16 only
(`LangRef c46feed:18737-18738`), a checker condition. -/
def BitVec.bswap (x : BitVec w) : BitVec w :=
  (List.range (w / 8)).foldl
    (fun acc i => acc ||| ((x >>> (8 * i)).setWidth 8).setWidth w <<< (8 * (w / 8 - 1 - i))) 0

namespace IUnIntr

/-- The result bits on a defined operand.
* `ctlz`/`cttz`: leading / trailing zero count, `w` on zero (`LangRef c46feed:18835-18839`,
  `:18876-18880`);
* `ctpop`: number of ones (`LangRef c46feed:18797-18798`);
* `abs`: magnitude, `INT_MIN` on `INT_MIN` (`LangRef c46feed:16495-16498`);
* `bswap`: byte reversal (`LangRef c46feed:18755-18763`);
* `bitreverse`: bit `M` moves to bit `N-M-1` (`LangRef c46feed:18726-18729`). -/
def bits : IUnIntr → BitVec w → BitVec w
  | .ctlz _, x => x.clz
  | .cttz _, x => x.ctz
  | .ctpop, x => x.cpop
  | .abs _, x => x.abs
  | .bswap, x => BitVec.bswap x
  | .bitreverse, x => x.reverse

/-- Poison on a defined operand: `ctlz`/`cttz` of zero with `is_zero_poison`
(`LangRef c46feed:18826-18828`, `:18867-18869`), `abs` of `INT_MIN` with `is_int_min_poison`
(`LangRef c46feed:16488-16491`). -/
def poisonCond : IUnIntr → BitVec w → Bool
  | .ctlz zp, x | .cttz zp, x => zp && x == 0
  | .abs mp, x => mp && x == BitVec.intMin w
  | _, _ => false

def evalBits (f : IUnIntr) (x : BitVec w) : PVal w := poisonIf (f.poisonCond x) (f.bits x)

/-- A unary integer intrinsic, poison-propagating. -/
def eval (f : IUnIntr) : PVal w → PVal w := lift1 f.evalBits

@[simp] theorem eval_val (f : IUnIntr) (x : BitVec w) : f.eval (val x) = f.evalBits x := rfl
@[simp] theorem eval_poison (f : IUnIntr) : f.eval (poison : PVal w) = poison := rfl

theorem eval_mono (f : IUnIntr) {a a' : PVal w} (h : a ⊑ a') : f.eval a ⊑ f.eval a' :=
  lift1_mono _ h

end IUnIntr

/-! ## Binary -/

/-- Binary integer intrinsics with a result of the operands' type. -/
inductive IBinIntr where
  | umin | umax | smin | smax
  | uaddSat | usubSat | saddSat | ssubSat | ushlSat | sshlSat
  deriving DecidableEq, Repr, Inhabited

namespace IBinIntr

/-- Saturate an integer to the unsigned range of width `w`. -/
def satU (w : Nat) (n : Int) : BitVec w :=
  if n < 0 then 0 else if 2 ^ w ≤ n then BitVec.allOnes w else BitVec.ofInt w n

/-- Saturate an integer to the signed range of width `w`. -/
def satS (w : Nat) (n : Int) : BitVec w :=
  if n < -(2 ^ (w - 1) : Int) then BitVec.intMin w
  else if (2 ^ (w - 1) : Int) ≤ n then BitVec.intMax w
  else BitVec.ofInt w n

/-- The result bits on defined operands, as the exact result clamped to the type's range
(`LangRef c46feed:19428-19430`, `:19471-19473`, `:19601-19603`, `:19646-19647`). At width 0 every
value is `0`. -/
def bits : IBinIntr → BitVec w → BitVec w → BitVec w
  | .umin, x, y => if x.ule y then x else y
  | .umax, x, y => if x.ule y then y else x
  | .smin, x, y => if x.sle y then x else y
  | .smax, x, y => if x.sle y then y else x
  | .uaddSat, x, y => satU w (x.toNat + y.toNat)
  | .usubSat, x, y => satU w (x.toNat - y.toNat : Int)
  | .saddSat, x, y => satS w (x.toInt + y.toInt)
  | .ssubSat, x, y => satS w (x.toInt - y.toInt)
  | .ushlSat, x, y => satU w (x.toNat * 2 ^ y.toNat)
  | .sshlSat, x, y => satS w (x.toInt * 2 ^ y.toNat)

/-- Poison on defined operands: a saturating shift amount `≥ w` (`LangRef c46feed:19592-19594`,
`:19637-19640`). -/
def poisonCond : IBinIntr → BitVec w → BitVec w → Bool
  | .ushlSat, _, y | .sshlSat, _, y => IBinOp.shiftOOR y
  | _, _, _ => false

def evalBits (f : IBinIntr) (x y : BitVec w) : PVal w := poisonIf (f.poisonCond x y) (f.bits x y)

/-- A binary integer intrinsic, poison-propagating. -/
def eval (f : IBinIntr) : PVal w → PVal w → PVal w := lift2 f.evalBits

@[simp] theorem eval_val_val (f : IBinIntr) (x y : BitVec w) :
    f.eval (val x) (val y) = f.evalBits x y := rfl

theorem eval_mono (f : IBinIntr) {a a' b b' : PVal w} (ha : a ⊑ a') (hb : b ⊑ b') :
    f.eval a b ⊑ f.eval a' b' :=
  lift2_mono _ ha hb

end IBinIntr

/-! ## Funnel shifts -/

/-- `fshl`/`fshr`: concatenate `{x : y}` (`x` high), shift by `z mod w`, keep the high (`fshl`) or
low (`fshr`) half (`LangRef c46feed:18900-18907`, `:18943-18950`). No poison beyond the operands'. -/
inductive FunnelDir where
  | left | right
  deriving DecidableEq, Repr, Inhabited

namespace FunnelDir

def bits (d : FunnelDir) (x y z : BitVec w) : BitVec w :=
  let s := z.toNat % w
  match d with
  | .left => ((x ++ y) <<< s).extractLsb' w w
  | .right => ((x ++ y) >>> s).setWidth w

def eval (d : FunnelDir) : PVal w → PVal w → PVal w → PVal w :=
  lift3 fun x y z => val (d.bits x y z)

theorem eval_mono (d : FunnelDir) {a a' b b' c c' : PVal w} (ha : a ⊑ a') (hb : b ⊑ b')
    (hc : c ⊑ c') : d.eval a b c ⊑ d.eval a' b' c' :=
  lift3_mono _ ha hb hc

end FunnelDir

/-! ## Arithmetic with overflow -/

/-- `{s,u}{add,sub,mul}.with.overflow`: the wrapped result and an `i1` overflow bit
(`LangRef c46feed:19152-19156` and the following five sections). Both components are poison if an
operand is (llubi `visitOverflowIntBinOpWithResult`). -/
inductive OvfIntr where
  | sadd | uadd | ssub | usub | smul | umul
  deriving DecidableEq, Repr, Inhabited

namespace OvfIntr

def bits : OvfIntr → BitVec w → BitVec w → BitVec w × Bool
  | .sadd, x, y => (x + y, x.saddOverflow y)
  | .uadd, x, y => (x + y, x.uaddOverflow y)
  | .ssub, x, y => (x - y, x.ssubOverflow y)
  | .usub, x, y => (x - y, x.usubOverflow y)
  | .smul, x, y => (x * y, x.smulOverflow y)
  | .umul, x, y => (x * y, x.umulOverflow y)

/-- The two result fields, each poison-propagating. -/
def eval (f : OvfIntr) (a b : PVal w) : PVal w × PVal 1 :=
  (lift2 (fun x y => val (f.bits x y).1) a b,
   lift2 (fun x y => val (BitVec.ofBool (f.bits x y).2)) a b)

theorem eval_mono (f : OvfIntr) {a a' b b' : PVal w} (ha : a ⊑ a') (hb : b ⊑ b') :
    (f.eval a b).1 ⊑ (f.eval a' b').1 ∧ (f.eval a b).2 ⊑ (f.eval a' b').2 :=
  ⟨lift2_mono _ ha hb, lift2_mono _ ha hb⟩

end OvfIntr

/-! ## Three-way comparison -/

/-- `llvm.ucmp` (`signed = false`) and `llvm.scmp` (`signed = true`) on defined operands, into a
result of width `rw`: `-1` if `x` is less than `y`, `0` if they are equal, `1` if `x` is greater
(`LangRef c46feed:16608-16656`; the checker requires `2 ≤ rw`). -/
def cmp3Bits (signed : Bool) (rw : Nat) (x y : BitVec w) : BitVec rw :=
  if x == y then 0 else if (if signed then x.slt y else x.ult y) then -1 else 1

/-- `llvm.ucmp`/`llvm.scmp` on one lane, poison-propagating (the intrinsic creates no poison of
its own: `IntrNoCreateUndefOrPoison`, `Intrinsics.td:1848-1855` at `llvmorg-23.1.3`). -/
def cmp3 (signed : Bool) (rw : Nat) : PVal w → PVal w → PVal rw :=
  lift2 fun x y => val (cmp3Bits signed rw x y)

theorem cmp3_mono (signed : Bool) (rw : Nat) {a a' b b' : PVal w} (ha : a ⊑ a') (hb : b ⊑ b') :
    cmp3 signed rw a b ⊑ cmp3 signed rw a' b' :=
  lift2_mono _ ha hb

end LLVM2Lean.IR
