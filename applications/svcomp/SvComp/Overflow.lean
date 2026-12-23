import LLVM2Lean.IR.Sem.Env
import LLVM2Lean.ProofKit.Values.Overflow

/-!
# Signed integer overflow as an observation of the adapter

SV-COMP's `no-overflow` property (`CHECK( init(main()), LTL(G ! overflow) )`) forbids executing
an operation whose result type is a signed integer type and whose mathematical result is not
representable in it. LLVM has no signed types: Clang's `-O0` code marks C signed arithmetic with
`nsw`, whose violation is **poison**, not UB, so the reference semantics (`IR.sem`) runs past an
overflow. The SV-COMP adapter (`SvComp.sem`) therefore observes overflow itself, under the
no-overflow configuration only: before a frame of a defined function executes its next
instruction, `ovFrame` classifies it, and an overflowing operation ends the run with the
distinguished outcome `unsupported overflowFailure` (`fnStepOv`). The imported semantics and the
other properties are unchanged.

**Which operations count** (`ovExact`), as Clang emits C's signed arithmetic at `-O0` for x86-64:

* `add nsw`, `sub nsw`, `mul nsw` at any width: C's `+`, `-`, `*`, `++`, `--`, compound
  assignment and unary minus (`sub nsw 0, x`) on `int`, `long` and `long long`. Narrower operands
  are promoted to `int` first, so `char`/`short` arithmetic is an `i32` operation.
* `sdiv` and `srem`, any flags: C's `/` and `%` on signed operands. Their overflow is
  `INT_MIN / -1`, whose quotient is not representable; C11 6.5.5p6 makes `INT_MIN % -1` undefined
  for the same reason, so `srem` overflows when its quotient does. Division by zero is not an
  overflow; it stays LLVM UB.

Plain `add`/`sub`/`mul` (C's unsigned arithmetic, which wraps), `udiv`/`urem`, `nuw`, conversions
(an out-of-range conversion to a signed type is implementation-defined, not an overflow) and
pointer arithmetic are not observed. `shl` carries no signedness in the IR, so admission rejects
it under this property rather than guessing (`ovReject`), as it does `llvm.abs`, whose
`INT_MIN` case is C's `abs(INT_MIN)`.

**The verdict** (`ovBin`) reads defined operands as two's complement integers (`BitVec.toInt`)
and overflows when the exact result (`ovExact`: `+`, `-`, `*`, and C's truncating quotient
`Int.tdiv` for `sdiv`/`srem`) is outside `[-2^(w-1), 2^(w-1))` (`InRange`). This is LLVM's own
`nsw` condition: the result is outside the range exactly when `BitVec.saddOverflow` (`ssub`,
`smul`) holds (`inRange_add_iff` and its siblings), so a non-overflowing operation never yields
`nsw` poison. A poison operand of a counted operation, or an operand that is neither a local nor an
integer literal (a constant expression, a vector), is `unsupported` with its own message: no claim
is made either way, so neither a safety proof nor a violation can rely on it.

`ovCheckM` is the same observation as a program, with one equation per opcode and `nsw` flag so
that a walk unfolds it on a literal instruction (`ovCheckM_eq`).
-/

namespace SvComp
open LLVM2Lean FVM LLVM2Lean.IR

/-- The run-ending outcome message of an overflowing signed operation. -/
def overflowFailure : String := "svcomp: signed integer overflow"

/-- The message of a signed operation with a poison operand under the no-overflow property. -/
def overflowPoison : String := "svcomp: poison operand of a signed arithmetic operation"

/-- The message of a signed operation whose operand is neither a local nor an integer literal. -/
def overflowOpaque : String := "svcomp: signed arithmetic operand outside the observed fragment"

/-- The signed range of width `w`: `-2^(w-1) ≤ v < 2^(w-1)`. -/
def InRange (w : Nat) (v : Int) : Prop := -(2 ^ (w - 1) : Int) ≤ v ∧ v < 2 ^ (w - 1)

instance (w : Nat) (v : Int) : Decidable (InRange w v) := inferInstanceAs (Decidable (_ ∧ _))

/-- The exact result of a counted operation (module docstring), `none` if the operation is not C
signed arithmetic. `srem` is judged by its quotient (C11 6.5.5p6). -/
def ovExact : IBinOp → IFlags → Option (Int → Int → Int)
  | .add, fl => if fl.nsw then some (· + ·) else none
  | .sub, fl => if fl.nsw then some (· - ·) else none
  | .mul, fl => if fl.nsw then some (· * ·) else none
  | .sdiv, _ | .srem, _ => some Int.tdiv
  | _, _ => none

/-- An operand of a counted `iw` operation: its bits, poison, or outside the observed fragment. -/
inductive OvOpd (w : Nat) where
  | val (x : BitVec w)
  | poison
  | opaque

/-- A value as an operand of an `iw` operation. -/
def ovVal (w : Nat) : Val → OvOpd w
  | .int w' x =>
    if h : w' = w then
      match x with
      | .val b => .val (h ▸ b)
      | .poison => .poison
    else .opaque
  | _ => .opaque

/-- A constant as an operand of an `iw` operation: integer literals, `poison` and `undef` only. -/
def ovConst (w : Nat) : Const → OvOpd w
  | .int w' k => ovVal w (.int w' (.val k))
  | .poison (.int w') | .undef (.int w') => ovVal w (.int w' .poison)
  | _ => .opaque

/-- The operand `o` of an `iw` operation in the environment `ρ`, without running anything. -/
def ovOpd (ρ : Env) (w : Nat) : Opd → OvOpd w
  | .loc l =>
    match ρ[l]? with
    | some v => ovVal w v
    | none => .opaque
  | .const c => ovConst w c

/-- What the observation says of an instruction about to execute. -/
inductive OvVerdict where
  /-- Not a counted operation, or one whose exact result is representable. -/
  | ok
  /-- A counted operation on defined operands whose exact result is not representable. -/
  | overflow
  | poison
  | opaque
  deriving DecidableEq, Repr

/-- The verdict of a counted operation with exact result `f` on two operands, read left to
right. -/
def ovBin2 {w : Nat} (f : Int → Int → Int) : OvOpd w → OvOpd w → OvVerdict
  | .val x, .val y => if InRange w (f x.toInt y.toInt) then .ok else .overflow
  | .val _, .poison => .poison
  | .val _, .opaque => .opaque
  | .poison, _ => .poison
  | .opaque, _ => .opaque

/-- The verdict of `bin op fl w a b` in `ρ`. -/
def ovBin (ρ : Env) (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Opd) : OvVerdict :=
  match ovExact op fl with
  | some f => ovBin2 f (ovOpd ρ w a) (ovOpd ρ w b)
  | none => .ok

/-- The verdict of an instruction in `ρ`: only scalar integer binary operations are observed
(admission rejects vector ones, `ovRejectInst`). -/
def ovInst (ρ : Env) : Inst → OvVerdict
  | .bin op fl w a b none => ovBin ρ op fl w a b
  | _ => .ok

/-- The verdict of the instruction a running frame executes next; `ok` at a terminator and on
frames that do not resolve (the frame step reports those itself). -/
def ovFrame (m : Module) (fr : FnFrame) : OvVerdict :=
  match m.funcs[fr.fn]? with
  | some fn =>
    match fn.blocks[fr.blk]? with
    | some b =>
      match b.insts[fr.pc]? with
      | some i => ovInst fr.env i
      | none => .ok
    | none => .ok
  | none => .ok

/-- A verdict as a step: `ok` continues, every other verdict ends the run as `unsupported`. -/
def ovGuard : OvVerdict → M Unit
  | .ok => pure ()
  | .overflow => unsupported overflowFailure
  | .poison => unsupported overflowPoison
  | .opaque => unsupported overflowOpaque

/-- **The frame step of a defined function under the no-overflow property**: the observation,
then the reference frame step. -/
def fnStepOv [Who] (cfg : SemCfg) (m : Module) (fr : FnFrame) : M StepRes := do
  ovGuard (ovFrame m fr)
  fnStep cfg m fr

/-- Constructs no-overflow admission rejects: `shl`, whose signedness the IR does not carry,
integer arithmetic on vectors, whose lanes the observation does not read (`ovInst`), and
`llvm.abs`, whose `INT_MIN` case is a C overflow the observation does not see. -/
def ovRejectInst : Inst → Option String
  | .bin .shl .. => some "no-overflow: shl does not record whether the C shift is signed"
  | .bin _ _ _ _ _ (some _) => some "no-overflow: vector integer arithmetic is not observed"
  | .call c =>
    match c.callee with
    | .intrinsic .abs => some "no-overflow: llvm.abs hides abs(INT_MIN)"
    | _ => none
  | _ => none

/-- The first construct of the module's code that no-overflow admission rejects. -/
def ovReject (m : Module) : Option String :=
  m.funcs.toList.findSome? fun fn =>
    fn.blocks.toList.findSome? fun b => b.insts.findSome? ovRejectInst

/-! ## The observation as a program -/

/-- An operand verdict as a step: the bits, or `unsupported`. -/
def ovOpdOf {w : Nat} : OvOpd w → M (BitVec w)
  | .val x => pure x
  | .poison => unsupported overflowPoison
  | .opaque => unsupported overflowOpaque

/-- A value as an operand of a counted `iw` operation. -/
def ovValM (w : Nat) (v : Val) : M (BitVec w) := ovOpdOf (ovVal w v)

/-- The operand `o` of a counted `iw` operation, as a step: a local by a lookup in `ρ`, as
`Opd.eval` reads it, a constant by `ovConst`. -/
def ovOpdM (ρ : Env) (w : Nat) : Opd → M (BitVec w)
  | .loc l =>
    match ρ[l]? with
    | some v => ovValM w v
    | none => unsupported overflowOpaque
  | .const c => ovOpdOf (ovConst w c)

/-- The check of a counted operation with exact result `f`, operands left to right: the exact
result must be in range. -/
def ovCheck2 (ρ : Env) (w : Nat) (a b : Opd) (f : Int → Int → Int) : M Unit := do
  let x ← ovOpdM ρ w a
  let y ← ovOpdM ρ w b
  if InRange w (f x.toInt y.toInt) then pure () else unsupported overflowFailure

/-- **The observation of `bin op fl w a b` in `ρ`, as a program**, one equation per opcode and
`nsw` flag. -/
def ovCheckM (ρ : Env) : IBinOp → IFlags → Nat → Opd → Opd → M Unit
  | .add, ⟨true, _, _, _⟩, w, a, b => ovCheck2 ρ w a b (· + ·)
  | .sub, ⟨true, _, _, _⟩, w, a, b => ovCheck2 ρ w a b (· - ·)
  | .mul, ⟨true, _, _, _⟩, w, a, b => ovCheck2 ρ w a b (· * ·)
  | .add, ⟨false, _, _, _⟩, _, _, _ | .sub, ⟨false, _, _, _⟩, _, _, _
  | .mul, ⟨false, _, _, _⟩, _, _, _ => pure ()
  | .sdiv, _, w, a, b | .srem, _, w, a, b => ovCheck2 ρ w a b Int.tdiv
  | .udiv, _, _, _, _ | .urem, _, _, _, _ | .shl, _, _, _, _ | .lshr, _, _, _, _
  | .ashr, _, _, _, _ | .and, _, _, _, _ | .or, _, _, _, _ | .xor, _, _, _, _ => pure ()

/-- The observation of an instruction in `ρ`, as a program; every constructor is listed so that
each equation is unconditional. -/
def ovInstM (ρ : Env) : Inst → M Unit
  | .bin op fl w a b none => ovCheckM ρ op fl w a b
  | .bin _ _ _ _ _ (some _) => pure ()
  | .icmp .. | .cast .. | .fbin .. | .fneg .. | .fcmp .. | .fcast .. | .select ..
  | .freeze .. | .extractValue .. | .insertValue .. | .extractElement .. | .insertElement ..
  | .shuffleVector .. | .bitextract .. | .bitinsert .. | .alloca .. | .load .. | .store ..
  | .cmpxchg .. | .atomicrmw ..
  | .fence .. | .gep .. | .call _ => pure ()

theorem ovOpdM_eq (ρ : Env) (w : Nat) (o : Opd) : ovOpdM ρ w o = ovOpdOf (ovOpd ρ w o) := by
  cases o with
  | loc l => simp only [ovOpdM, ovOpd]; cases ρ[l]? <;> rfl
  | const c => rfl

theorem ovCheck2_eq (ρ : Env) (w : Nat) (a b : Opd) (f : Int → Int → Int) :
    ovCheck2 ρ w a b f = ovGuard (ovBin2 f (ovOpd ρ w a) (ovOpd ρ w b)) := by
  unfold ovCheck2
  rw [ovOpdM_eq, ovOpdM_eq]
  cases ovOpd ρ w a <;> cases ovOpd ρ w b <;> try rfl
  rename_i x y
  simp only [ovOpdOf, ovBin2, pure_bind]
  by_cases h : InRange w (f x.toInt y.toInt) <;> simp [h, ovGuard]

/-- **The program is the verdict**: the observation a proof walks is the one the machine runs. -/
theorem ovCheckM_eq (ρ : Env) (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Opd) :
    ovCheckM ρ op fl w a b = ovGuard (ovBin ρ op fl w a b) := by
  obtain ⟨nsw, nuw, ex, dj⟩ := fl
  cases op <;> (try cases nsw) <;> simp [ovCheckM, ovBin, ovExact, ovCheck2_eq, ovGuard]

theorem ovInstM_eq (ρ : Env) (i : Inst) : ovInstM ρ i = ovGuard (ovInst ρ i) := by
  cases i with
  | bin _ _ _ _ _ lanes => cases lanes <;> simp [ovInstM, ovInst, ovCheckM_eq, ovGuard]
  | _ => simp [ovInstM, ovInst, ovGuard]

@[simp] theorem ovGuard_ok : ovGuard .ok = pure () := rfl

/-! ## The range and LLVM's `nsw` condition

A counted operation in range is exactly one whose `nsw` flag gives no poison, so after the
observation the value of `add nsw`/`sub nsw`/`mul nsw` is its bits (`IBinOp.poisonCond`). -/

theorem inRange_add_iff {w : Nat} (x y : BitVec w) :
    InRange w (x.toInt + y.toInt) ↔ x.saddOverflow y = false :=
  (ProofKit.Values.saddOverflow_eq_false_iff x y).symm

theorem inRange_sub_iff {w : Nat} (x y : BitVec w) :
    InRange w (x.toInt - y.toInt) ↔ x.ssubOverflow y = false :=
  (ProofKit.Values.ssubOverflow_eq_false_iff x y).symm

theorem inRange_mul_iff {w : Nat} (x y : BitVec w) :
    InRange w (x.toInt * y.toInt) ↔ x.smulOverflow y = false :=
  (ProofKit.Values.smulOverflow_eq_false_iff x y).symm

end SvComp
