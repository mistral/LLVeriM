import LLVM2Lean.IR.Sem.Inst
import LLVM2Lean.IR.Sem.RunSimp

/-!
# Normal forms of the value layer on defined operands

One `rfl` equation per opcode, per comparison predicate and per integer conversion, with the flags
as a literal structure: `IBinOp.eval .add ⟨n, u, e, d⟩ (.val x) (.val y)` is
`poisonIf (n && x.saddOverflow y || u && x.uaddOverflow y) (x + y)`. With `PVal.poisonIf_false`
and the `Bool` constant folding, a flag-free operation is `.val` of its `BitVec` term. Used by
the LLVM simplification set (on the hypotheses of each branch); `llvm_simp` (on the VCs) unfolds
the value layer's definitions instead.
-/

namespace LLVM2Lean.IR.Logic
open FVM

open LLVM2Lean.IR

theorem eval_add {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .add ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf (n && x.saddOverflow y || u && x.uaddOverflow y) (x + y) := rfl

theorem eval_sub {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .sub ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf (n && x.ssubOverflow y || u && x.usubOverflow y) (x - y) := rfl

theorem eval_mul {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .mul ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf (n && x.smulOverflow y || u && x.umulOverflow y) (x * y) := rfl

theorem eval_udiv {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .udiv ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf (e && x.umod y != 0) (x.udiv y) := rfl

theorem eval_sdiv {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .sdiv ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf (e && x.srem y != 0) (x.sdiv y) := rfl

theorem eval_urem {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .urem ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf false (x.umod y) := rfl

theorem eval_srem {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .srem ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf false (x.srem y) := rfl

theorem eval_shl {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .shl ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf (IBinOp.shiftOOR y || u && (x <<< y.toNat) >>> y.toNat != x || n && (x <<< y.toNat).sshiftRight y.toNat != x) (x <<< y.toNat) := rfl

theorem eval_lshr {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .lshr ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf (IBinOp.shiftOOR y || e && (x >>> y.toNat) <<< y.toNat != x) (x >>> y.toNat) := rfl

theorem eval_ashr {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .ashr ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf (IBinOp.shiftOOR y || e && (x.sshiftRight y.toNat) <<< y.toNat != x) (x.sshiftRight y.toNat) := rfl

theorem eval_and {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .and ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf false (x &&& y) := rfl

theorem eval_or {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .or ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf (d && x &&& y != 0) (x ||| y) := rfl

theorem eval_xor {w : Nat} (n u e d : Bool) (x y : BitVec w) :
    IBinOp.eval .xor ⟨n, u, e, d⟩ (.val x) (.val y) = PVal.poisonIf false (x ^^^ y) := rfl

theorem icmp_eq {w : Nat} (s : Bool) (x y : BitVec w) :
    ICmpPred.eval .eq s (.val x) (.val y) =
      PVal.poisonIf (s && x.msb != y.msb) (BitVec.ofBool (x == y)) := rfl

theorem icmp_ne {w : Nat} (s : Bool) (x y : BitVec w) :
    ICmpPred.eval .ne s (.val x) (.val y) =
      PVal.poisonIf (s && x.msb != y.msb) (BitVec.ofBool (x != y)) := rfl

theorem icmp_ugt {w : Nat} (s : Bool) (x y : BitVec w) :
    ICmpPred.eval .ugt s (.val x) (.val y) =
      PVal.poisonIf (s && x.msb != y.msb) (BitVec.ofBool (y.ult x)) := rfl

theorem icmp_uge {w : Nat} (s : Bool) (x y : BitVec w) :
    ICmpPred.eval .uge s (.val x) (.val y) =
      PVal.poisonIf (s && x.msb != y.msb) (BitVec.ofBool (y.ule x)) := rfl

theorem icmp_ult {w : Nat} (s : Bool) (x y : BitVec w) :
    ICmpPred.eval .ult s (.val x) (.val y) =
      PVal.poisonIf (s && x.msb != y.msb) (BitVec.ofBool (x.ult y)) := rfl

theorem icmp_ule {w : Nat} (s : Bool) (x y : BitVec w) :
    ICmpPred.eval .ule s (.val x) (.val y) =
      PVal.poisonIf (s && x.msb != y.msb) (BitVec.ofBool (x.ule y)) := rfl

theorem icmp_sgt {w : Nat} (s : Bool) (x y : BitVec w) :
    ICmpPred.eval .sgt s (.val x) (.val y) =
      PVal.poisonIf (s && x.msb != y.msb) (BitVec.ofBool (y.slt x)) := rfl

theorem icmp_sge {w : Nat} (s : Bool) (x y : BitVec w) :
    ICmpPred.eval .sge s (.val x) (.val y) =
      PVal.poisonIf (s && x.msb != y.msb) (BitVec.ofBool (y.sle x)) := rfl

theorem icmp_slt {w : Nat} (s : Bool) (x y : BitVec w) :
    ICmpPred.eval .slt s (.val x) (.val y) =
      PVal.poisonIf (s && x.msb != y.msb) (BitVec.ofBool (x.slt y)) := rfl

theorem icmp_sle {w : Nat} (s : Bool) (x y : BitVec w) :
    ICmpPred.eval .sle s (.val x) (.val y) =
      PVal.poisonIf (s && x.msb != y.msb) (BitVec.ofBool (x.sle y)) := rfl

theorem cast_trunc {w : Nat} (u n nn nl : Bool) (v : Nat) (x : BitVec w) :
    CastOp.eval .trunc ⟨u, n, nn, nl⟩ v (.val x) = PVal.poisonIf (u && (x.setWidth v).setWidth w != x || n && (x.setWidth v).signExtend w != x) (x.setWidth v) := rfl

theorem cast_zext {w : Nat} (u n nn nl : Bool) (v : Nat) (x : BitVec w) :
    CastOp.eval .zext ⟨u, n, nn, nl⟩ v (.val x) = PVal.poisonIf (nn && x.msb) (x.setWidth v) := rfl

theorem cast_sext {w : Nat} (u n nn nl : Bool) (v : Nat) (x : BitVec w) :
    CastOp.eval .sext ⟨u, n, nn, nl⟩ v (.val x) = PVal.poisonIf false (x.signExtend v) := rfl

theorem ofBool_beq_one (b : Bool) : (BitVec.ofBool b == 1#1) = b := by cases b <;> rfl
theorem ofBool_eq_one (b : Bool) : (BitVec.ofBool b = 1#1) = (b = true) := by cases b <;> simp
theorem val_inj {w : Nat} (x y : BitVec w) : (PVal.val x = PVal.val y) = (x = y) := by simp
theorem val_ne_poison {w : Nat} (x : BitVec w) : (PVal.val x = PVal.poison) = False := by simp
theorem poisonIf_eq_poison' {w : Nat} (c : Bool) (r : BitVec w) :
    (PVal.poisonIf c r = PVal.poison) = (c = true) := by cases c <;> simp
theorem poisonIf_eq_val' {w : Nat} (c : Bool) (r s : BitVec w) :
    (PVal.poisonIf c r = PVal.val s) = (c = false ∧ r = s) := by cases c <;> simp

theorem bits_eq {w : Nat} (x y : BitVec w) : ICmpPred.bits .eq x y = (x == y) := rfl
theorem bits_ne {w : Nat} (x y : BitVec w) : ICmpPred.bits .ne x y = (x != y) := rfl
theorem bits_ugt {w : Nat} (x y : BitVec w) : ICmpPred.bits .ugt x y = (y.ult x) := rfl
theorem bits_uge {w : Nat} (x y : BitVec w) : ICmpPred.bits .uge x y = (y.ule x) := rfl
theorem bits_ult {w : Nat} (x y : BitVec w) : ICmpPred.bits .ult x y = (x.ult y) := rfl
theorem bits_ule {w : Nat} (x y : BitVec w) : ICmpPred.bits .ule x y = (x.ule y) := rfl
theorem bits_sgt {w : Nat} (x y : BitVec w) : ICmpPred.bits .sgt x y = (y.slt x) := rfl
theorem bits_sge {w : Nat} (x y : BitVec w) : ICmpPred.bits .sge x y = (y.sle x) := rfl
theorem bits_slt {w : Nat} (x y : BitVec w) : ICmpPred.bits .slt x y = (x.slt y) := rfl
theorem bits_sle {w : Nat} (x y : BitVec w) : ICmpPred.bits .sle x y = (x.sle y) := rfl

theorem smax_val {w : Nat} (x y : BitVec w) :
    IBinIntr.smax.eval (.val x) (.val y) = .val (if x.sle y then y else x) := rfl
theorem smin_val {w : Nat} (x y : BitVec w) :
    IBinIntr.smin.eval (.val x) (.val y) = .val (if x.sle y then x else y) := rfl
theorem umax_val {w : Nat} (x y : BitVec w) :
    IBinIntr.umax.eval (.val x) (.val y) = .val (if x.ule y then y else x) := rfl
theorem umin_val {w : Nat} (x y : BitVec w) :
    IBinIntr.umin.eval (.val x) (.val y) = .val (if x.ule y then x else y) := rfl

/-- The out-of-range test of a shift on a literal amount `n#w`: a comparison of literals, which
`vcgen`'s ground evaluation decides (B1 gap 3: every `lshr`/`ashr`/`shl` by a constant). -/
theorem shiftOOR_ofNat (w n : Nat) :
    IBinOp.shiftOOR (BitVec.ofNat w n) = decide (w ≤ n % 2 ^ w) := by
  simp [IBinOp.shiftOOR]

/-- `decide` of a proposition that ground evaluation has reduced to `False` or `True`. -/
theorem decide_False_eq : decide False = false := rfl
theorem decide_True_eq : decide True = true := rfl

/-! Sizes and alignments of the types Clang indexes with (`getelementptr [4 x i8]`, `load i32 …,
align 4`), on literals: `vcgen`'s simplifier does not unfold the data layout. -/

theorem allocSize_i8 : (Ty.int 8).allocSize = 1 := rfl
theorem allocSize_i16 : (Ty.int 16).allocSize = 2 := rfl
theorem allocSize_i32 : (Ty.int 32).allocSize = 4 := rfl
theorem allocSize_i64 : (Ty.int 64).allocSize = 8 := rfl
theorem allocSize_ptr : Ty.ptr.allocSize = 8 := rfl
theorem allocSize_arr1_i8 : (Ty.arr 1 (.int 8)).allocSize = 1 := rfl
theorem allocSize_arr2_i8 : (Ty.arr 2 (.int 8)).allocSize = 2 := rfl
theorem allocSize_arr4_i8 : (Ty.arr 4 (.int 8)).allocSize = 4 := rfl
theorem allocSize_arr8_i8 : (Ty.arr 8 (.int 8)).allocSize = 8 := rfl
theorem allocSize_arr16_i8 : (Ty.arr 16 (.int 8)).allocSize = 16 := rfl
theorem alignOr_1 (t : Ty) : alignOr t 1 = 1 := rfl
theorem alignOr_2 (t : Ty) : alignOr t 2 = 2 := rfl
theorem alignOr_4 (t : Ty) : alignOr t 4 = 4 := rfl
theorem alignOr_8 (t : Ty) : alignOr t 8 = 8 := rfl
theorem alignOr_16 (t : Ty) : alignOr t 16 = 16 := rfl

theorem hasPoison_int_poison {w : Nat} : (Val.int w .poison).hasPoison = true := rfl

end LLVM2Lean.IR.Logic
