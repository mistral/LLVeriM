import LLVM2Lean.IR.Ops
import LLVM2Lean.IR.Outcome
import LLVM2Lean.IR.Value.PVal

/-!
# The integer operation table

(docs: terminators and value operations, "Poison and UB of integer operations"; terminators and
value operations, "Signed division of a poison dividend")

Every integer instruction of the supported fragment, on typed `PVal w` operands. Each operation
has two parts, kept apart (docs: terminators and value operations, "Poison and UB of integer
operations"):

* a **value semantics** `PVal w → … → PVal v`, total, with poison for flag violations and
  out-of-range shift amounts; it is a poison-propagating lift (`PVal.lift2`) of a function on
  defined bits, so its monotonicity is `PVal.lift2_mono`, whatever the op (one proof, not one per
  op);
* an **immediate-UB predicate**, only for the operations that have one (division and remainder).
  It is LangRef's criterion (`LangRef c46feed:5550-5552`): UB iff *some* concretisation of the
  operands is UB on defined bits (`IBinOp.UB`), a `Prop` that is antitone by construction; its
  executable check `IBinOp.ubDec` is proved equivalent at every width (`IBinOp.ubDec_iff`).

The instruction step checks UB first and then takes the value (`IBinOp.run`), so the value of
`eval` on UB inputs (`x / 0`, `INT_MIN / -1`) is never observed.

Flags that do not apply to an operation (`exact` on `add`, …) are ignored here: which flag is legal
on which opcode is the checker's business (`IFlags.legalFor`).
-/

namespace LLVM2Lean.IR
open FVM

open PVal

variable {w v : Nat}

/-! ## Binary operations -/

namespace IBinOp

/-- Whether a shift amount is out of range: `y ≥ w`, read as an unsigned number. LangRef: "If `op2`
is (statically or dynamically) equal to or larger than the number of bits in `op1`, this instruction
returns a poison value" (`LangRef c46feed:11697-11700`, `:11746-11747`, `:11791-11792`). -/
def shiftOOR (y : BitVec w) : Bool := decide (w ≤ y.toNat)

/-- The result bits on defined operands, ignoring flags. Shift amounts are read as unsigned
(`LangRef c46feed:11693`); for `x / 0` and `x % 0` this is `BitVec`'s total convention, never
observed because the operation is UB there. -/
def bits : IBinOp → BitVec w → BitVec w → BitVec w
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .udiv, x, y => x.udiv y
  | .sdiv, x, y => x.sdiv y
  | .urem, x, y => x.umod y
  | .srem, x, y => x.srem y
  | .shl, x, y => x <<< y.toNat
  | .lshr, x, y => x >>> y.toNat
  | .ashr, x, y => x.sshiftRight y.toNat
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y

/-- When the result is poison on defined operands (columns "flag → P" and "other P"; docs:
terminators and value operations, "Poison and UB of integer operations").

* `add`/`sub`/`mul`: `nsw` and signed overflow, `nuw` and unsigned overflow
  (`LangRef c46feed:11198-11201`, `:11279-11282`, `:11363-11366`).
* `udiv`/`sdiv` `exact`: the division is inexact, i.e. the remainder is non-zero
  (`LangRef c46feed:11439-11441`, `:11483-11484`).
* `shl`: amount out of range; `nuw` and a non-zero bit is shifted out, i.e. shifting back does not
  give `x`; `nsw` and a shifted-out bit differs from the result's sign bit, i.e. shifting back
  arithmetically does not give `x` (`LangRef c46feed:11704-11707`).
* `lshr`/`ashr`: amount out of range; `exact` and a non-zero bit is shifted out, i.e. shifting the
  result back left does not give `x` (`LangRef c46feed:11750-11751`, `:11795-11796`).
* `or disjoint`: both operands have a one in the same position (`LangRef c46feed:11882-11886`).
* `urem`, `srem`, `and`, `xor`: never (UB aside). -/
def poisonCond (op : IBinOp) (fl : IFlags) (x y : BitVec w) : Bool :=
  match op with
  | .add => fl.nsw && x.saddOverflow y || fl.nuw && x.uaddOverflow y
  | .sub => fl.nsw && x.ssubOverflow y || fl.nuw && x.usubOverflow y
  | .mul => fl.nsw && x.smulOverflow y || fl.nuw && x.umulOverflow y
  | .udiv => fl.exact && x.umod y != 0
  | .sdiv => fl.exact && x.srem y != 0
  | .shl => shiftOOR y || fl.nuw && (x <<< y.toNat) >>> y.toNat != x
      || fl.nsw && (x <<< y.toNat).sshiftRight y.toNat != x
  | .lshr => shiftOOR y || fl.exact && (x >>> y.toNat) <<< y.toNat != x
  | .ashr => shiftOOR y || fl.exact && (x.sshiftRight y.toNat) <<< y.toNat != x
  | .or => fl.disjoint && x &&& y != 0
  | .urem | .srem | .and | .xor => false

/-- The value of `op` on defined operands: its bits, or poison (`poisonCond`). -/
def evalBits (op : IBinOp) (fl : IFlags) (x y : BitVec w) : PVal w :=
  poisonIf (op.poisonCond fl x y) (op.bits x y)

/-- The value semantics of an integer binary operation: poison in either operand gives poison
(`LangRef c46feed:5542-5543`; `and poison, 0` is poison, `:5574`), otherwise `evalBits`. -/
def eval (op : IBinOp) (fl : IFlags) : PVal w → PVal w → PVal w :=
  lift2 (op.evalBits fl)

@[simp] theorem eval_val_val (op : IBinOp) (fl : IFlags) (x y : BitVec w) :
    op.eval fl (val x) (val y) = op.evalBits fl x y := rfl
@[simp] theorem eval_poison_left (op : IBinOp) (fl : IFlags) (b : PVal w) :
    op.eval fl poison b = poison := rfl
@[simp] theorem eval_poison_right (op : IBinOp) (fl : IFlags) (a : PVal w) :
    op.eval fl a poison = poison := lift2_poison_right a

/-- **Monotonicity of every integer binary operation** at every width and for every flag set
(docs: types and values, "Refinement of values"): refining the operands refines the result. -/
theorem eval_mono (op : IBinOp) (fl : IFlags) {a a' b b' : PVal w} (ha : a ⊑ a') (hb : b ⊑ b') :
    op.eval fl a b ⊑ op.eval fl a' b' :=
  lift2_mono _ ha hb

/-! ### Immediate UB -/

/-- The operations that are UB on a zero divisor: `udiv`, `sdiv`, `urem`, `srem`. -/
def isDiv : IBinOp → Bool
  | .udiv | .sdiv | .urem | .srem => true
  | _ => false

/-- The operations that are UB on signed overflow `INT_MIN / -1`: `sdiv`, `srem`. -/
def isSDiv : IBinOp → Bool
  | .sdiv | .srem => true
  | _ => false

/-- Immediate UB on defined operands. Division and remainder by zero ("Division by zero is undefined
behavior", `LangRef c46feed:11435`, `:11478`, `:11555`, `:11603`) and signed overflow of
`sdiv`/`srem` (`INT_MIN / -1`: "Overflow also leads to undefined behavior",
`LangRef c46feed:11480-11481`; for `srem` too, `LangRef c46feed:11606-11610`). At width 1,
`INT_MIN = -1 = 1`, so `sdiv i1 1, 1` is UB. -/
def ubBits (op : IBinOp) (x y : BitVec w) : Bool :=
  op.isDiv && y == 0 || op.isSDiv && (x == BitVec.intMin w && y == -1)

/-- **LangRef's UB criterion**: "immediate undefined behavior occurs if a poison value is used as an
instruction operand that has any values that trigger undefined behavior" (`LangRef c46feed:5550-5552`).
So the operation is UB iff some concretisation of its operands is UB on defined bits. A poison
divisor is UB (it may be `0`), and so is a poison dividend with divisor `-1` in `sdiv`/`srem` (it
may be `INT_MIN`, Alive2 `ir/instr.cpp:216-217`, llubi "refine LHS to INT_MIN"; docs: terminators
and value operations, "Signed division of a poison dividend"). -/
def UB (op : IBinOp) (a b : PVal w) : Prop :=
  ∃ x y, a.Concr x ∧ b.Concr y ∧ op.ubBits x y = true

/-- The executable UB check: the criterion with the existentials resolved per operand, since the two
UB conditions of `ubBits` each fix the operands they mention (`ubDec_iff`). This is what the
interpreter runs. -/
def ubDec (op : IBinOp) (a b : PVal w) : Bool :=
  op.isDiv && b.mayBe 0 || op.isSDiv && (a.mayBe (BitVec.intMin w) && b.mayBe (-1))

/-- The criterion, unfolded: a divisor that may be `0`, or (signed) a dividend that may be `INT_MIN`
with a divisor that may be `-1`. -/
theorem UB_iff (op : IBinOp) (a b : PVal w) : op.UB a b ↔
    op.isDiv ∧ b.Concr 0 ∨ op.isSDiv ∧ a.Concr (BitVec.intMin w) ∧ b.Concr (-1) := by
  simp only [UB, ubBits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x, y, ha, hb, ⟨h, rfl⟩ | ⟨h, rfl, rfl⟩⟩
    · exact .inl ⟨h, hb⟩
    · exact .inr ⟨h, ha, hb⟩
  · rintro (⟨h, hb⟩ | ⟨h, ha, hb⟩)
    · obtain ⟨x, hx⟩ := a.exists_concr; exact ⟨x, 0, hx, hb, .inl ⟨h, rfl⟩⟩
    · exact ⟨_, _, ha, hb, .inr ⟨h, rfl, rfl⟩⟩

/-- **Adequacy of the executable UB check**, at every width and for every operation. -/
theorem ubDec_iff (op : IBinOp) (a b : PVal w) : op.ubDec a b = true ↔ op.UB a b := by
  rw [UB_iff]; simp [ubDec]

instance (op : IBinOp) (a b : PVal w) : Decidable (op.UB a b) :=
  decidable_of_iff _ (op.ubDec_iff a b)

/-- **The UB predicate is antitone** (docs: types and values, "Refinement of values"): if the
refined operands `a' ⊒ a`, `b' ⊒ b` are UB, so are the original ones. Contrapositively, a program
shown UB-free on the original operands (e.g. with undef translated to poison) stays UB-free on any
refinement of them, which is what makes undef → poison and every resolution of `freeze` sound for
safety proofs. Immediate from the criterion: refining shrinks the set of concretisations
(`PVal.Concr.anti`). -/
theorem UB_anti {op : IBinOp} {a a' b b' : PVal w} (ha : a ⊑ a') (hb : b ⊑ b') :
    op.UB a' b' → op.UB a b := by
  rintro ⟨x, y, hx, hy, h⟩
  exact ⟨x, y, hx.anti ha, hy.anti hb, h⟩

/-- On defined operands the criterion is the bit-level condition. -/
@[simp] theorem UB_val_val (op : IBinOp) (x y : BitVec w) :
    op.UB (val x) (val y) ↔ op.ubBits x y = true := by
  simp only [UB, concr_val]
  exact ⟨fun ⟨_, _, hx, hy, h⟩ => hx ▸ hy ▸ h, fun h => ⟨x, y, rfl, rfl, h⟩⟩

/-- Operations other than division and remainder are never UB. -/
theorem not_UB_of_not_isDiv {op : IBinOp} (h : op.isDiv = false) (a b : PVal w) : ¬ op.UB a b := by
  rw [UB_iff]; cases op <;> simp_all [isDiv, isSDiv]

/-- A poison divisor is UB (LangRef lists "the divisor operand of a `udiv`, `sdiv`, `urem` or
`srem`", `LangRef c46feed:5557-5558`). -/
theorem UB_poison_divisor {op : IBinOp} (h : op.isDiv = true) (a : PVal w) : op.UB a poison :=
  (op.UB_iff a poison).mpr (.inl ⟨h, concr_poison 0⟩)

/-- A poison dividend with divisor `-1` is UB in `sdiv` and `srem`, since the dividend
may be `INT_MIN` (docs: terminators and value operations, "Signed division of a poison
dividend"). -/
theorem UB_poison_dividend_neg_one {op : IBinOp} (h : op.isSDiv = true) :
    op.UB (poison : PVal w) (val (-1)) :=
  (op.UB_iff _ _).mpr (.inr ⟨h, concr_poison _, by simp⟩)

/-- A short reason for the `Outcome.ub` of a UB operation. -/
def ubWhy : IBinOp → String
  | .udiv => "udiv: divisor may be zero"
  | .urem => "urem: divisor may be zero"
  | .sdiv => "sdiv: divisor may be zero, or INT_MIN / -1"
  | .srem => "srem: divisor may be zero, or INT_MIN % -1"
  | _ => "integer operation"

/-- The instruction step: immediate UB when the criterion holds (`ubDec`), otherwise the value.
UB is checked before the value is taken, so `eval`'s value on UB inputs is never observed. Generic
in the monad so that the instruction semantics uses it without a lift. -/
def run {m : Type → Type} [Monad m] [MonadExceptOf Outcome m] (op : IBinOp) (fl : IFlags)
    (a b : PVal w) : m (PVal w) :=
  if op.ubDec a b then throwThe Outcome (.ub op.ubWhy) else pure (op.eval fl a b)

/-- **The UB-checked step refines** (the shape of Alive2's refinement, PLDI'21 §5.1
Fig. 4; checks `tools/transform.cpp:689-692` for UB, `:727-734` for poison, `:749-750` for values;
docs: types and values, "Refinement of values"): for source operands `a, b` and refined target
operands `a', b'`, either the source step is UB, or the target step is not UB and its result refines
the source's. Combines `UB_anti` and `eval_mono`. -/
theorem ubDec_or_refines (op : IBinOp) (fl : IFlags) {a a' b b' : PVal w} (ha : a ⊑ a')
    (hb : b ⊑ b') :
    op.ubDec a b = true ∨ (op.ubDec a' b' = false ∧ op.eval fl a b ⊑ op.eval fl a' b') := by
  cases h : op.ubDec a' b'
  · exact .inr ⟨rfl, eval_mono op fl ha hb⟩
  · exact .inl ((op.ubDec_iff a b).mpr (UB_anti ha hb ((op.ubDec_iff a' b').mp h)))

end IBinOp

/-! ## Comparisons -/

namespace ICmpPred

/-- The comparison on defined operands (`LangRef c46feed:13836-13855`): `u*` read the operands as
unsigned, `s*` as two's complement. -/
def bits : ICmpPred → BitVec w → BitVec w → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .ugt, x, y => y.ult x
  | .uge, x, y => y.ule x
  | .ult, x, y => x.ult y
  | .ule, x, y => x.ule y
  | .sgt, x, y => y.slt x
  | .sge, x, y => y.sle x
  | .slt, x, y => x.slt y
  | .sle, x, y => x.sle y

/-- `icmp [samesign] p` on defined operands: poison when `samesign` is set and the operands' signs
(their most significant bits) differ (`LangRef c46feed:13866-13867`), otherwise the comparison as an
`i1`. -/
def evalBits (p : ICmpPred) (samesign : Bool) (x y : BitVec w) : PVal 1 :=
  poisonIf (samesign && x.msb != y.msb) (BitVec.ofBool (p.bits x y))

/-- `icmp` on integers, poison-propagating. Comparing pointers reads their addresses and belongs
to the memory layer (`LangRef c46feed:13857-13860`, docs: conversion and other operations,
"Comparing pointers with icmp"). -/
def eval (p : ICmpPred) (samesign : Bool) : PVal w → PVal w → PVal 1 :=
  lift2 (p.evalBits samesign)

@[simp] theorem eval_val_val (p : ICmpPred) (s : Bool) (x y : BitVec w) :
    p.eval s (val x) (val y) = p.evalBits s x y := rfl

/-- `icmp` is monotone. -/
theorem eval_mono (p : ICmpPred) (s : Bool) {a a' b b' : PVal w} (ha : a ⊑ a') (hb : b ⊑ b') :
    p.eval s a b ⊑ p.eval s a' b' :=
  lift2_mono _ ha hb

end ICmpPred

/-! ## Integer conversions -/

namespace CastOp

/-- The integer-to-integer conversions: `trunc`, `zext`, `sext`, and `bitcast` between types of the
same width (floating-point values are their bits, docs: floating point, "Values are their bits").
Pointer conversions read or create addresses and belong to the memory layer (docs: conversion and
other operations, "Pointers and integers"). -/
def isInt : CastOp → Bool
  | .trunc | .zext | .sext | .bitcast => true
  | .ptrtoint | .ptrtoaddr | .inttoptr | .addrspacecast => false

/-- The result bits of an integer conversion to width `v`: the low bits for `trunc`
(`LangRef c46feed:13131-13132`), zero extension for `zext` (`:13177-13178`), sign extension for `sext`
(`:13219-13221`), unchanged bits for `bitcast` (`:13661-13663`; the checker guarantees `v = w`). -/
def bits (op : CastOp) (v : Nat) (x : BitVec w) : BitVec v :=
  match op with
  | .sext => x.signExtend v
  | _ => x.setWidth v

/-- When an integer conversion gives poison:
* `trunc nuw` and a truncated bit is non-zero, i.e. zero-extending the result back does not give
  `x`; `trunc nsw` and a truncated bit differs from the result's top bit, i.e. sign-extending the
  result back does not give `x` (`LangRef c46feed:13136-13139`);
* `zext nneg` and the operand is negative (`LangRef c46feed:13182-13183`). -/
def poisonCond (op : CastOp) (fl : CastFlags) (v : Nat) (x : BitVec w) : Bool :=
  match op with
  | .trunc => fl.nuw && (x.setWidth v).setWidth w != x || fl.nsw && (x.setWidth v).signExtend w != x
  | .zext => fl.nneg && x.msb
  | _ => false

/-- An integer conversion on defined bits. -/
def evalBits (op : CastOp) (fl : CastFlags) (v : Nat) (x : BitVec w) : PVal v :=
  poisonIf (op.poisonCond fl v x) (op.bits v x)

/-- An integer conversion, poison-propagating. Meaningful for `isInt` operations only. -/
def eval (op : CastOp) (fl : CastFlags) (v : Nat) : PVal w → PVal v :=
  lift1 (op.evalBits fl v)

@[simp] theorem eval_val (op : CastOp) (fl : CastFlags) (v : Nat) (x : BitVec w) :
    op.eval fl v (val x) = op.evalBits fl v x := rfl

@[simp] theorem eval_poison (op : CastOp) (fl : CastFlags) (v : Nat) :
    op.eval fl v (poison : PVal w) = poison := rfl

/-- Integer conversions are monotone. -/
theorem eval_mono (op : CastOp) (fl : CastFlags) (v : Nat) {a a' : PVal w} (h : a ⊑ a') :
    op.eval fl v a ⊑ op.eval fl v a' :=
  lift1_mono _ h

end CastOp

/-! ## `select` -/

namespace PVal

/-- `select c, a, b` given the poison value of the arms' type: poison when the condition is poison,
otherwise the chosen arm; the other arm is ignored, even if it is poison (`LangRef c46feed:14070-14072`;
Alive2 `ir/instr.cpp:2265`, VeIR and Vellvm agree, docs: terminators and value operations, "Poison
and UB of integer operations"). Generic in the arm type so that the dynamic layer reuses it for
vectors and aggregates selected as a whole (`LangRef c46feed:14078-14079`). -/
def selectWith {α : Type} (pois : α) (c : PVal 1) (a b : α) : α :=
  match c with
  | .poison => pois
  | .val c => if c = 1 then a else b

/-- `select` on `iN` arms. -/
def select (c : PVal 1) (a b : PVal w) : PVal w := selectWith poison c a b

@[simp] theorem select_poison (a b : PVal w) : select poison a b = poison := rfl
@[simp] theorem select_true (a b : PVal w) : select (val 1) a b = a := rfl
@[simp] theorem select_false (a b : PVal w) : select (val 0) a b = b := rfl

/-- `select` is monotone in the condition and in both arms. -/
theorem select_mono {c c' : PVal 1} {a a' b b' : PVal w} (hc : c ⊑ c') (ha : a ⊑ a')
    (hb : b ⊑ b') : select c a b ⊑ select c' a' b' := by
  rcases hc with rfl | rfl
  · exact poison_refines _
  · cases c with
    | poison => exact poison_refines _
    | val c => simp only [select, selectWith]; split <;> assumption

/-! ## `freeze` -/

/-- `freeze` with the choice made explicit: the operand's bits if it is defined, otherwise the
chosen `c`. LangRef: "If the argument is `undef` or `poison`, `freeze` returns an arbitrary, but
fixed, value of type `ty`. Otherwise, this instruction is a no-op" (`LangRef c46feed:14110-14112`).
The choice is an internal one, read from the oracle (docs: types and values, "Freeze"). -/
def freezeWith (c : BitVec w) : PVal w → BitVec w
  | .val x => x
  | .poison => c

/-- The legal results of `freeze`, as a relation: exactly the concretisations of the operand. -/
def FreezeRel (a : PVal w) (r : BitVec w) : Prop := a.Concr r

@[simp] theorem freezeWith_val (c x : BitVec w) : freezeWith c (val x) = x := rfl
@[simp] theorem freezeWith_poison (c : BitVec w) : freezeWith c poison = c := rfl

/-- Every choice gives a legal result (soundness of `freezeWith`). -/
theorem freezeWith_rel (c : BitVec w) (a : PVal w) : a.FreezeRel (a.freezeWith c) := by
  cases a <;> simp [FreezeRel]

/-- Every legal result is given by some choice (completeness of `freezeWith`). -/
theorem freezeRel_iff (a : PVal w) (r : BitVec w) : a.FreezeRel r ↔ ∃ c, a.freezeWith c = r := by
  cases a with
  | val x => simp [FreezeRel, eq_comm]
  | poison => exact ⟨fun _ => ⟨r, rfl⟩, fun _ => concr_poison r⟩

/-- `freeze` is monotone as a relation: refining the operand only removes legal results. So every
result of the refined `freeze` is a result of the original, which is what a refinement needs from
an internal choice. -/
theorem FreezeRel.anti {a a' : PVal w} {r : BitVec w} (h : a ⊑ a') : a'.FreezeRel r → a.FreezeRel r :=
  Concr.anti h

/-- The same, with explicit choices: whatever the refined `freeze` chooses, the original can match. -/
theorem freezeWith_mono {a a' : PVal w} (h : a ⊑ a') (c : BitVec w) :
    ∃ c', a.freezeWith c' = a'.freezeWith c :=
  (freezeRel_iff a _).mp ((freezeWith_rel c a').anti h)

/-! ## UB positions -/

/-- The defined bits of a value in an operand position where poison is immediate UB, such as the
condition of `br` (`LangRef c46feed:10593-10594`) and the value of `switch` (`:10639-10640`);
`why` names the rule. A poison operand fails, refined or not: the check is antitone
(`eq_poison_of_refines`). -/
def getDefined {m : Type → Type} [Monad m] [MonadExceptOf Outcome m] (why : String) :
    PVal w → m (BitVec w)
  | .val x => pure x
  | .poison => throwThe Outcome (.ub why)

/-- Antitonicity of a UB position: if the refined operand is poison, so was the original. -/
theorem eq_poison_of_refines {a a' : PVal w} (h : a ⊑ a') (h' : a' = poison) : a = poison :=
  refines_poison.mp (h' ▸ h)

end PVal

end LLVM2Lean.IR
