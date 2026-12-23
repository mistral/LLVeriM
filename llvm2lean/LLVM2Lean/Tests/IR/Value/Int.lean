import LLVM2Lean.IR.Value.Int

/-!
# Tests for `LLVM2Lean.IR.Value.Int`

Hand-written cases of the integer operation table (docs: terminators and value operations, "Poison
and UB of integer operations") at widths 1, 8, 32 and 64, each against LLVM's behaviour; the cases
marked "llubi" were also run through llubi (LLVM 23.1.3) with the same verdict. The generated table
`Llubi.lean` checks 19024 more.
-/

namespace LLVM2Lean.Tests.IR.Value.Int
open FVM

open LLVM2Lean.IR PVal

abbrev E := Except Outcome

/-- The UB-checked step as a `Bool`/value pair, for compact guards. -/
def isUB {w : Nat} (op : IBinOp) (a b : PVal w) : Bool := op.ubDec a b

def nsw : IFlags := { nsw := true }
def nuw : IFlags := { nuw := true }
def exact : IFlags := { exact := true }
def disjoint : IFlags := { disjoint := true }

/-! ## `add`/`sub`/`mul` with `nsw`/`nuw` (`LangRef c46feed:11198-11201`) -/

-- llubi: `add nsw i32 2147483647, 1 => poison`
#guard IBinOp.eval .add nsw (val (0x7FFFFFFF#32)) (val 1) == poison
#guard IBinOp.eval .add {} (val (0x7FFFFFFF#32)) (val 1) == val (0x80000000#32)
#guard IBinOp.eval .add nuw (val (0x7FFFFFFF#32)) (val 1) == val (0x80000000#32)
#guard IBinOp.eval .add nuw (val (0xFFFFFFFF#32)) (val 1) == poison
#guard IBinOp.eval .add nsw (val (0x7FFFFFFFFFFFFFFF#64)) (val 1) == poison
#guard IBinOp.eval .add nsw (val (-1#8)) (val (-128)) == poison           -- llubi int_arith.ll
#guard IBinOp.eval .add nsw (val (1#1)) (val 1) == poison                -- i1: -1 + -1 = -2
#guard IBinOp.eval .add nuw (val (1#1)) (val 0) == val 1
#guard IBinOp.eval .sub nuw (val (0#32)) (val 1) == poison                -- LangRef c46feed:5572
#guard IBinOp.eval .sub nsw (val (0#64)) (val (BitVec.intMin 64)) == poison
#guard IBinOp.eval .mul nsw (val (-16#8)) (val 9) == poison               -- llubi int_arith.ll
#guard IBinOp.eval .mul nuw (val (16#8)) (val 16) == poison
#guard IBinOp.eval .mul nsw (val (0x7FFFFFFFFFFFFFFF#64)) (val 2) == poison
#guard IBinOp.eval .mul {nsw := true, nuw := true} (val (3#32)) (val 5) == val 15
-- poison propagates: `sub i32 poison, 1` (LangRef c46feed:5573)
#guard IBinOp.eval .sub {} (poison : PVal 32) (val 1) == poison
-- `and poison, 0` is poison (LangRef c46feed:5574)
#guard IBinOp.eval .and {} (poison : PVal 32) (val 0) == poison

/-! ## Division and remainder: UB and the poison-dividend rule

(docs: terminators and value operations, "Signed division of a poison dividend") -/

-- `udiv x, 0` and `udiv x, poison` are UB (LangRef c46feed:11435, :5557)
#guard isUB .udiv (val (5#32)) (val 0)
#guard isUB .udiv (val (5#32)) poison                                    -- llubi divrem_ub2.ll
#guard isUB .urem (poison : PVal 8) poison
#guard !isUB .udiv (poison : PVal 64) (val 3)                             -- poison dividend: poison
#guard IBinOp.eval .udiv {} (poison : PVal 64) (val 3) == poison
-- `sdiv INT_MIN, -1` is UB (LangRef c46feed:11480-11481)
#guard isUB .sdiv (val (BitVec.intMin 32)) (val (-1))
#guard isUB .srem (val (BitVec.intMin 64)) (val (-1))                      -- srem too (:11606)
#guard isUB .sdiv (val (0x80#8)) (val 0xFF)
-- `sdiv poison, -1` is UB (the dividend may be INT_MIN; docs: terminators and value operations,
-- "Signed division of a poison dividend"); llubi agrees
#guard isUB .sdiv (poison : PVal 32) (val (-1))
#guard isUB .srem (poison : PVal 8) (val (-1))
-- `sdiv poison, 2` is poison, not UB (llubi int_arith.ll)
#guard !isUB .sdiv (poison : PVal 32) (val 2)
#guard IBinOp.eval .sdiv {} (poison : PVal 32) (val 2) == poison
-- `sdiv x, -1` with x ≠ INT_MIN is defined
#guard !isUB .sdiv (val (5#32)) (val (-1))
#guard IBinOp.eval .sdiv {} (val (5#32)) (val (-1)) == val (-5)
-- i1: INT_MIN = -1 = 1, so `sdiv i1 1, 1` is UB and `sdiv i1 0, 1` is 0 (notes F6)
#guard isUB .sdiv (val (1#1)) (val 1)
#guard !isUB .sdiv (val (0#1)) (val 1)
#guard isUB .sdiv (poison : PVal 1) (val 1)
#guard isUB .srem (val (1#1)) (val 1)
-- `exact` (LangRef c46feed:11439-11441, :11483-11484)
#guard IBinOp.eval .udiv exact (val (3#32)) (val 2) == poison             -- llubi int_arith.ll
#guard IBinOp.eval .udiv exact (val (4#32)) (val 2) == val 2
#guard IBinOp.eval .sdiv exact (val (3#32)) (val 2) == poison
#guard IBinOp.eval .sdiv exact (val (-6#8)) (val 3) == val (-2)
-- rounding toward zero, remainder sign of the dividend (LangRef c46feed:11472-11473, :11590-11591)
#guard IBinOp.eval .sdiv {} (val (-7#8)) (val 2) == val (-3)
#guard IBinOp.eval .srem {} (val (-7#8)) (val 2) == val (-1)
#guard IBinOp.eval .srem {} (val (7#8)) (val (-2)) == val 1
-- the checked step
#guard (IBinOp.run (m := E) .sdiv {} (poison : PVal 32) (val (-1))).toBool == false
#guard (IBinOp.run (m := E) .sdiv {} (val (6#32)) (val (-2))).toOption == some (val (-3))

/-! ## Shifts (LangRef c46feed:11697-11707, :11746-11751, :11791-11796) -/

-- shift by ≥ w is poison; LangRef: `shl i32 1, 32 ; undefined`
#guard IBinOp.eval .shl {} (val (1#32)) (val 32) == poison
#guard IBinOp.eval .lshr {} (val (1#32)) (val 32) == poison
#guard IBinOp.eval .ashr {} (val (1#32)) (val 33) == poison
#guard IBinOp.eval .shl {} (val (1#64)) (val 0x7FFFFFFFFFFFFFFF) == poison  -- no huge shift computed
#guard IBinOp.eval .shl {} (val (1#1)) (val 1) == poison
#guard IBinOp.eval .shl {} (val (1#1)) (val 0) == val 1
#guard IBinOp.eval .shl {} (val (1#8)) (val 7) == val 0x80
-- shift amounts are unsigned: `-1` is 255 ≥ 8
#guard IBinOp.eval .shl {} (val (1#8)) (val (-1)) == poison
-- `shl nuw`: a non-zero bit shifted out
#guard IBinOp.eval .shl nuw (val (0x81#8)) (val 1) == poison
#guard IBinOp.eval .shl nuw (val (0x41#8)) (val 1) == val 0x82
-- `shl nsw`: a shifted-out bit differs from the result sign
#guard IBinOp.eval .shl nsw (val (0x40#8)) (val 1) == poison             -- 64 << 1 = 128 overflows
#guard IBinOp.eval .shl nsw (val (0xC0#8)) (val 1) == val 0x80           -- -64 << 1 = -128
#guard IBinOp.eval .shl nsw (val (-8#32)) (val 28) == val (0x80000000#32)
#guard IBinOp.eval .shl nsw (val (-8#32)) (val 29) == poison
-- `lshr/ashr exact`: a non-zero bit shifted out
#guard IBinOp.eval .lshr exact (val (5#8)) (val 1) == poison
#guard IBinOp.eval .lshr exact (val (4#8)) (val 2) == val 1
#guard IBinOp.eval .ashr exact (val (0x81#8)) (val 1) == poison
#guard IBinOp.eval .ashr exact (val (0x80#8)) (val 3) == val 0xF0
#guard IBinOp.eval .ashr {} (val (BitVec.intMin 64)) (val 63) == val (-1)

/-! ## Bitwise (LangRef c46feed:11882-11886) -/

-- `or disjoint` with overlapping ones is poison (llubi: `or disjoint i8 3, 1 => poison`)
#guard IBinOp.eval .or disjoint (val (3#8)) (val 1) == poison
#guard IBinOp.eval .or disjoint (val (2#8)) (val 1) == val 3
#guard IBinOp.eval .or {} (val (3#8)) (val 1) == val 3
#guard IBinOp.eval .or disjoint (val (1#1)) (val 1) == poison
#guard IBinOp.eval .xor {} (val (0xF0F0F0F0#32)) (val 0xFFFFFFFF) == val 0x0F0F0F0F
#guard IBinOp.eval .and {} (val (0xF0#8)) (val 0x3C) == val 0x30

/-! ## `icmp` (LangRef c46feed:13836-13867) -/

#guard ICmpPred.eval .slt false (val (-1#8)) (val 0) == val 1
#guard ICmpPred.eval .ult false (val (-1#8)) (val 0) == val 0
#guard ICmpPred.eval .ule false (val (-4#16)) (val 5) == val 0           -- LangRef example
#guard ICmpPred.eval .sge false (val (4#16)) (val 5) == val 0            -- LangRef example
#guard ICmpPred.eval .eq false (val (4#32)) (val 5) == val 0
#guard ICmpPred.eval .sgt false (val (1#1)) (val 0) == val 0             -- i1: true is -1
#guard ICmpPred.eval .ugt false (val (1#1)) (val 0) == val 1
#guard ICmpPred.eval .slt false (poison : PVal 64) (val 0) == poison      -- LangRef c46feed:5585
-- `samesign` with operands of different signs is poison
#guard ICmpPred.eval .ult true (val (-1#8)) (val 1) == poison
#guard ICmpPred.eval .ult true (val (1#8)) (val 3) == val 1
#guard ICmpPred.eval .slt true (val (-3#32)) (val (-1)) == val 1
#guard ICmpPred.eval .eq true (val (0#64)) (val (BitVec.intMin 64)) == poison

/-! ## Conversions (LangRef c46feed:13131-13221) -/

#guard CastOp.eval .trunc {} 8 (val (257#32)) == val 1                   -- LangRef example
#guard CastOp.eval .trunc {} 1 (val (123#32)) == val 1                   -- LangRef example
#guard CastOp.eval .trunc {} 1 (val (122#32)) == val 0                   -- LangRef example
-- `trunc nuw` dropping set bits is poison (llubi: `trunc nuw i32 511 to i8 => poison`)
#guard CastOp.eval .trunc { nuw := true } 8 (val (511#32)) == poison
#guard CastOp.eval .trunc { nuw := true } 8 (val (255#32)) == val 255
#guard CastOp.eval .trunc { nsw := true } 8 (val (-1#32)) == val (-1)
#guard CastOp.eval .trunc { nsw := true } 8 (val (255#32)) == poison
#guard CastOp.eval .trunc { nsw := true } 8 (val (511#32)) == poison
#guard CastOp.eval .trunc { nuw := true, nsw := true } 32 (val (0x80000000#64)) == poison
#guard CastOp.eval .trunc { nsw := true } 1 (val (-1#8)) == val 1
#guard CastOp.eval .zext {} 64 (val (257#32)) == val 257                 -- LangRef example
#guard CastOp.eval .zext {} 32 (val (1#1)) == val 1                      -- LangRef example
-- `zext nneg` of a negative operand is poison (LangRef examples)
#guard CastOp.eval .zext { nneg := true } 16 (val (127#8)) == val 127
#guard CastOp.eval .zext { nneg := true } 16 (val (-1#8)) == poison
#guard CastOp.eval .zext { nneg := true } 8 (val (1#1)) == poison        -- i1 true is negative
#guard CastOp.eval .sext {} 16 (val (-1#8)) == val 65535                 -- LangRef example
#guard CastOp.eval .sext {} 32 (val (1#1)) == val (-1)                   -- LangRef example
#guard CastOp.eval .sext {} 64 (poison : PVal 32) == poison
#guard CastOp.eval .bitcast {} 32 (val (0x3F800000#32)) == val 0x3F800000

/-! ## `select` and `freeze` (LangRef c46feed:14070-14072, :14110-14112) -/

#guard select (val 1) (val (17#8)) (val 42) == val 17                    -- LangRef example
#guard select (val 0) (val (17#8)) (val 42) == val 42
-- a poison condition gives poison
#guard select poison (val (17#8)) (val 42) == poison
-- only the chosen arm propagates (llubi: `select i1 true, i8 1, i8 poison => i8 1`)
#guard select (val 1) (val (1#8)) poison == val 1
#guard select (val 0) (val (1#64)) poison == poison
#guard freezeWith (7#8) (val 3) == 3
#guard freezeWith (7#8) poison == 7

/-! ## UB positions -/

#guard (getDefined (m := E) (w := 1) "br" poison).toBool == false
#guard (getDefined (m := E) "br" (val (1#1))).toOption == some 1

/-! ## Theorems on instances -/

/-- `sdiv` by a non-zero, non-`-1` divisor is UB-free whatever the dividend, poison included. -/
example (a : PVal 32) : ¬ IBinOp.UB .sdiv a (val 7) := by
  rw [← IBinOp.ubDec_iff]; cases a <;> simp [IBinOp.ubDec, IBinOp.isDiv]

/-- The poison-dividend rule, as a theorem at a symbolic width (docs: terminators and value
operations, "Signed division of a poison dividend"). -/
example (w : Nat) : IBinOp.UB .sdiv (poison : PVal w) (val (-1)) :=
  IBinOp.UB_poison_dividend_neg_one rfl

/-- A poison divisor is UB for every division, at every width. -/
example (w : Nat) (a : PVal w) : IBinOp.UB .urem a poison := IBinOp.UB_poison_divisor rfl a

/-- Undef → poison is sound for `add nsw`: whatever value replaces the poison operand, the result
refines the poison result. -/
example (x : BitVec 32) (b : PVal 32) :
    IBinOp.eval .add nsw poison b ⊑ IBinOp.eval .add nsw (val x) b :=
  IBinOp.eval_mono .add nsw (poison_refines _) (refines_refl b)

/-- Antitonicity: if `udiv x, 5` were UB then so is `udiv x, poison` (here vacuously, but the
statement is the one used for undef → poison). -/
example (a : PVal 8) (h : IBinOp.UB .udiv a (val 5)) : IBinOp.UB .udiv a poison :=
  IBinOp.UB_anti (refines_refl a) (poison_refines _) h

/-- `ubDec_iff` at width 64 on a concrete instance. -/
example : IBinOp.UB .srem (val (BitVec.intMin 64)) (val (-1)) :=
  (IBinOp.ubDec_iff _ _ _).mp (by decide)

/-- The step refines: a poison dividend with divisor `-1` is UB in the source, so any target
dividend is allowed. -/
example (x : BitVec 32) :
    IBinOp.ubDec .sdiv (poison : PVal 32) (val (-1)) = true ∨
      (IBinOp.ubDec .sdiv (val x) (val (-1)) = false ∧
        IBinOp.eval .sdiv {} poison (val (-1)) ⊑ IBinOp.eval .sdiv {} (val x) (val (-1))) :=
  IBinOp.ubDec_or_refines .sdiv {} (poison_refines _) (refines_refl _)

/-- `select` with a poison condition is refined by either arm. -/
example (c : PVal 1) (a b : PVal 8) : select poison a b ⊑ select c a b :=
  select_mono (poison_refines c) (refines_refl a) (refines_refl b)

/-- Every `freeze` choice is legal, and every legal result is some choice. -/
example (a : PVal 16) (r : BitVec 16) : a.FreezeRel r ↔ ∃ c, a.freezeWith c = r :=
  freezeRel_iff a r

/-- Refining the operand of `freeze` keeps every result reachable. -/
example (c : BitVec 8) : ∃ c', (poison : PVal 8).freezeWith c' = (val 3 : PVal 8).freezeWith c :=
  freezeWith_mono (poison_refines _) c

/-- `icmp samesign` and `trunc nsw` are monotone at every width. -/
example (w : Nat) (a b : PVal w) (x y : BitVec w) (ha : a ⊑ val x) (hb : b ⊑ val y) :
    ICmpPred.eval .ult true a b ⊑ ICmpPred.eval .ult true (val x) (val y) :=
  ICmpPred.eval_mono .ult true ha hb

example (w v : Nat) (a : PVal w) (x : BitVec w) (h : a ⊑ val x) :
    CastOp.eval .trunc { nsw := true } v a ⊑ CastOp.eval .trunc { nsw := true } v (val x) :=
  CastOp.eval_mono .trunc _ v h

/-- `decide` evaluates the whole table at a small width: `add nsw` is commutative on `i3`. -/
example : ∀ x y : BitVec 3, IBinOp.eval .add nsw (val x) (val y) = IBinOp.eval .add nsw (val y) (val x) := by
  decide

/-- At `i4`, `ubDec .sdiv` holds exactly on divisor 0 and on `(INT_MIN, -1)`, checked exhaustively. -/
example : ∀ x y : BitVec 4, IBinOp.ubDec .sdiv (val x) (val y) = (y == 0 || (x == 8 && y == 15)) := by
  decide

end LLVM2Lean.Tests.IR.Value.Int
