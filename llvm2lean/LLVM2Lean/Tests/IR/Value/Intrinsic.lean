import LLVM2Lean.IR.Value.Intrinsic

/-!
# Tests for `LLVM2Lean.IR.Value.Intrinsic`

LangRef's own examples, plus the poison flags. Every row here was also run through llubi (the
generated table `Llubi.lean` covers each family at several widths).
-/

namespace LLVM2Lean.Tests.IR.Value.Intrinsic
open FVM

open LLVM2Lean.IR PVal

/-! ## `ctlz`/`cttz`/`ctpop` (LangRef c46feed:18826-18880) -/

#guard IUnIntr.eval (.ctlz false) (val (2#32)) == val 30                  -- LangRef example
#guard IUnIntr.eval (.cttz false) (val (2#32)) == val 1                   -- LangRef example
#guard IUnIntr.eval (.ctlz false) (val (0#32)) == val 32                  -- zero: the width
#guard IUnIntr.eval (.cttz false) (val (0#64)) == val 64
-- `is_zero_poison` and zero is poison (llubi: `ctlz.i8(i8 0, i1 true) => poison`)
#guard IUnIntr.eval (.ctlz true) (val (0#8)) == poison
#guard IUnIntr.eval (.cttz true) (val (0#32)) == poison
#guard IUnIntr.eval (.ctlz true) (val (1#8)) == val 7
#guard IUnIntr.eval (.ctlz false) (val (0#1)) == val 1
#guard IUnIntr.eval .ctpop (val (0xFF#8)) == val 8
#guard IUnIntr.eval .ctpop (val (0xF0F0F0F0F0F0F0F0#64)) == val 32

/-! ## `abs` (LangRef c46feed:16488-16498) -/

#guard IUnIntr.eval (.abs false) (val (-5#32)) == val 5
-- `INT_MIN` without the flag is `INT_MIN` (llubi: `abs.i8(i8 -128, i1 false) => i8 -128`)
#guard IUnIntr.eval (.abs false) (val (BitVec.intMin 8)) == val (BitVec.intMin 8)
#guard IUnIntr.eval (.abs true) (val (BitVec.intMin 64)) == poison
#guard IUnIntr.eval (.abs true) (val (1#1)) == poison                      -- i1: 1 is INT_MIN

/-! ## `bswap`/`bitreverse` (LangRef c46feed:18726-18763) -/

#guard IUnIntr.eval .bswap (val (0x1234#16)) == val 0x3412
#guard IUnIntr.eval .bswap (val (0x12345678#32)) == val 0x78563412
#guard IUnIntr.eval .bswap (val (0x0102030405060708#64)) == val 0x0807060504030201
#guard IUnIntr.eval .bitreverse (val (0b10110110#8)) == val 0b01101101    -- LangRef example

/-! ## min/max and saturating arithmetic (LangRef c46feed:16503-16606, :19401-19655) -/

#guard IBinIntr.eval .smax (val (-1#8)) (val 1) == val 1
#guard IBinIntr.eval .umax (val (-1#8)) (val 1) == val (-1)
#guard IBinIntr.eval .smin (val (-1#32)) (val 1) == val (-1)
#guard IBinIntr.eval .umin (val (-1#32)) (val 1) == val 1
-- LangRef's i4 examples
#guard IBinIntr.eval .saddSat (val (1#4)) (val 2) == val 3
#guard IBinIntr.eval .saddSat (val (5#4)) (val 6) == val 7
#guard IBinIntr.eval .saddSat (val (-4#4)) (val 2) == val (-2)
#guard IBinIntr.eval .saddSat (val (-4#4)) (val (-5)) == val (-8)
#guard IBinIntr.eval .uaddSat (val (5#4)) (val 6) == val 11
#guard IBinIntr.eval .uaddSat (val (8#4)) (val 8) == val 15
#guard IBinIntr.eval .usubSat (val (2#4)) (val 6) == val 0
#guard IBinIntr.eval .ssubSat (val (-4#4)) (val 5) == val (-8)
#guard IBinIntr.eval .sshlSat (val (2#4)) (val 1) == val 4
#guard IBinIntr.eval .sshlSat (val (2#4)) (val 2) == val 7
#guard IBinIntr.eval .sshlSat (val (-5#4)) (val 1) == val (-8)
#guard IBinIntr.eval .sshlSat (val (-1#4)) (val 1) == val (-2)
#guard IBinIntr.eval .ushlSat (val (2#4)) (val 1) == val 4
#guard IBinIntr.eval .ushlSat (val (3#4)) (val 3) == val 15
-- a saturating shift by ≥ w is poison (LangRef c46feed:19592-19594)
#guard IBinIntr.eval .ushlSat (val (1#8)) (val 8) == poison
#guard IBinIntr.eval .sshlSat (val (1#64)) (val (-1)) == poison

/-! ## Funnel shifts (LangRef c46feed:18919-18965, the six examples) -/

#guard FunnelDir.eval .left (val (255#8)) (val 0) (val 15) == val 128
#guard FunnelDir.eval .left (val (15#8)) (val 15) (val 11) == val 120
#guard FunnelDir.eval .left (val (0#8)) (val 255) (val 8) == val 0
#guard FunnelDir.eval .right (val (255#8)) (val 0) (val 15) == val 254
#guard FunnelDir.eval .right (val (15#8)) (val 15) (val 11) == val 225
#guard FunnelDir.eval .right (val (0#8)) (val 255) (val 8) == val 255
#guard FunnelDir.eval .left (val (1#8)) (val 2) poison == poison

/-! ## Arithmetic with overflow -/

-- llubi: `sadd.with.overflow.i32(2147483647, 1) => { -2147483648, T }`
#guard OvfIntr.eval .sadd (val (0x7FFFFFFF#32)) (val 1) == (val 0x80000000, val 1)
#guard OvfIntr.eval .uadd (val (0x7FFFFFFF#32)) (val 1) == (val 0x80000000, val 0)
#guard OvfIntr.eval .usub (val (0#64)) (val 1) == (val (-1), val 1)
#guard OvfIntr.eval .smul (val (BitVec.intMin 8)) (val (-1)) == (val (BitVec.intMin 8), val 1)
#guard OvfIntr.eval .umul (poison : PVal 8) (val 3) == (poison, poison)

/-! ## Monotonicity on instances -/

example (a : PVal 32) (x : BitVec 32) (h : a ⊑ val x) :
    IUnIntr.eval (.ctlz true) a ⊑ IUnIntr.eval (.ctlz true) (val x) := IUnIntr.eval_mono _ h

example (w : Nat) (a b : PVal w) (x y : BitVec w) (ha : a ⊑ val x) (hb : b ⊑ val y) :
    IBinIntr.eval .sshlSat a b ⊑ IBinIntr.eval .sshlSat (val x) (val y) := IBinIntr.eval_mono _ ha hb

/-- `bitreverse` is an involution at width 4 and `bswap` is the identity at width 8, checked
exhaustively by the kernel. -/
example : ∀ x : BitVec 4, IUnIntr.bits .bitreverse (IUnIntr.bits .bitreverse x) = x := by decide
example : ∀ x : BitVec 8, BitVec.bswap x = x := by decide

end LLVM2Lean.Tests.IR.Value.Intrinsic
