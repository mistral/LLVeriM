import LLVM2Lean.IR.Spec
import FVM.Core.Memory.VCGen
import FVM.Core.Choice.Partial
import FVM.Core.Effects.Rets

/-!
# Values: `bitcast` between integers and floats, and `double`/`float` literals

What a prover gets: the specifications of a floating-point literal and of a scalar `bitcast` between
an integer and a float of the same width. The front end spells a literal such as
`double -1.239000e+02` as the constant `bitcast` of its `i64` bits, so a walk meets
`Const.eval (.cast .bitcast …)`, then `castVal .bitcast`.

* `Spec.const_fpLit_double`, `Spec.const_fpLit_float`: a `double`/`float` literal is its bits,
  defined (`.int 64 (.val k)`: LLVM2Lean keeps a float as its bit pattern).
* `Spec.const_cast`: any constant conversion, its operand then the conversion.
* `Spec.castVal_bitcast_<int>_<fp>`, `Spec.castVal_bitcast_<fp>_<int>` for `half`, `bfloat`,
  `float`, `double`: a scalar `bitcast` is the identity on the bits, poison to poison
  (`bitcastLanesVal`, `LangRef c46feed:13661-13664`).

`llvm_lvcgen` takes them all as whole-state step specifications (`@[lspec_pres]`, the last
section), by the `wp` of a smaller program (route 1), which asks nothing of the state: the literal
and `bitcast` specifications keep it, and `Spec.const_cast` unfolds a constant conversion, whose
conversion may change it (a `ptrtoint` exposes the block).
-/

open Std.WP Lean.Order LLVM2Lean FVM LLVM2Lean.IR

namespace LLVMKit.Values

variable {who : Who}

/-! ## The value layer -/

/-- **A scalar `bitcast` from an integer to a float of the same width** is the identity on the
value, poison included. -/
theorem bitcast_int_fp_eq (fl : CastFlags) (f : FTy) (w : Nat) (hw : f.width = w) (hf : f ≠ .x86_fp80)
    (x : PVal w) :
    (castVal .bitcast fl (.int w) (.fp f) (.int w x) : M Val) = pure (.int w x) := by
  cases f <;> simp only [ne_eq, not_true_eq_false] at hf <;> simp only [FTy.width] at hw <;>
    subst hw <;> cases x <;>
    simp [castVal, bitcastVal, bitcastLanesVal, Ty.bitLanes, Val.bitLanes, FTy.width,
      BitVec.ofNat_toNat] <;> rfl

/-- **A scalar `bitcast` from a float to an integer of the same width**: the identity too. -/
theorem bitcast_fp_int_eq (fl : CastFlags) (f : FTy) (w : Nat) (hw : f.width = w) (hf : f ≠ .x86_fp80)
    (x : PVal w) :
    (castVal .bitcast fl (.fp f) (.int w) (.int w x) : M Val) = pure (.int w x) := by
  cases f <;> simp only [ne_eq, not_true_eq_false] at hf <;> simp only [FTy.width] at hw <;>
    subst hw <;> cases x <;>
    simp [castVal, bitcastVal, bitcastLanesVal, Ty.bitLanes, Val.bitLanes, FTy.width,
      BitVec.ofNat_toNat] <;> rfl

section Specs
variable {Q : Val → SemM.Assn St Event} {E : SemM.EPost Outcome St Event} (fl : CastFlags)

/-- `bitcast i64 … to double`. -/
theorem Spec.castVal_bitcast_i64_double (x : PVal 64) :
    Triple (castVal .bitcast fl (.int 64) (.fp .double) (.int 64 x) : M Val) (Q (.int 64 x)) Q E :=
  IR.triple_of_eq_wp (bitcast_int_fp_eq fl .double _ rfl (by decide) x)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- `bitcast double … to i64`. -/
theorem Spec.castVal_bitcast_double_i64 (x : PVal 64) :
    Triple (castVal .bitcast fl (.fp .double) (.int 64) (.int 64 x) : M Val) (Q (.int 64 x)) Q E :=
  IR.triple_of_eq_wp (bitcast_fp_int_eq fl .double _ rfl (by decide) x)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- `bitcast i32 … to float`. -/
theorem Spec.castVal_bitcast_i32_float (x : PVal 32) :
    Triple (castVal .bitcast fl (.int 32) (.fp .float) (.int 32 x) : M Val) (Q (.int 32 x)) Q E :=
  IR.triple_of_eq_wp (bitcast_int_fp_eq fl .float _ rfl (by decide) x)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- `bitcast float … to i32`. -/
theorem Spec.castVal_bitcast_float_i32 (x : PVal 32) :
    Triple (castVal .bitcast fl (.fp .float) (.int 32) (.int 32 x) : M Val) (Q (.int 32 x)) Q E :=
  IR.triple_of_eq_wp (bitcast_fp_int_eq fl .float _ rfl (by decide) x)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- `bitcast i16 … to half`. -/
theorem Spec.castVal_bitcast_i16_half (x : PVal 16) :
    Triple (castVal .bitcast fl (.int 16) (.fp .half) (.int 16 x) : M Val) (Q (.int 16 x)) Q E :=
  IR.triple_of_eq_wp (bitcast_int_fp_eq fl .half _ rfl (by decide) x)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- `bitcast half … to i16`. -/
theorem Spec.castVal_bitcast_half_i16 (x : PVal 16) :
    Triple (castVal .bitcast fl (.fp .half) (.int 16) (.int 16 x) : M Val) (Q (.int 16 x)) Q E :=
  IR.triple_of_eq_wp (bitcast_fp_int_eq fl .half _ rfl (by decide) x)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- `bitcast i16 … to bfloat`. -/
theorem Spec.castVal_bitcast_i16_bfloat (x : PVal 16) :
    Triple (castVal .bitcast fl (.int 16) (.fp .bfloat) (.int 16 x) : M Val) (Q (.int 16 x)) Q E :=
  IR.triple_of_eq_wp (bitcast_int_fp_eq fl .bfloat _ rfl (by decide) x)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- `bitcast bfloat … to i16`. -/
theorem Spec.castVal_bitcast_bfloat_i16 (x : PVal 16) :
    Triple (castVal .bitcast fl (.fp .bfloat) (.int 16) (.int 16 x) : M Val) (Q (.int 16 x)) Q E :=
  IR.triple_of_eq_wp (bitcast_fp_int_eq fl .bfloat _ rfl (by decide) x)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **A constant conversion** (`Const.cast`): its operand, then the conversion, then
its resolved contributor for an `inttoptr` (`provRes`; none for any other conversion). -/
theorem Spec.const_cast (op : CastOp) (src dst : Ty) (c : Const) :
    Triple (Const.eval (.cast op fl src dst c) : M Val)
      (wp (do provRes #[] (c.i2pSliceCast op) (← castVal op fl src dst (← c.eval)) : M Val)
        Q E) Q E :=
  IR.triple_of_eq rfl Q E

/-- **A `double` literal** (the front end's constant `bitcast` of its `i64` bits): its bits,
defined. -/
theorem Spec.const_fpLit_double (k : BitVec 64) :
    Triple (Const.eval (.cast .bitcast fl (.int 64) (.fp .double) (.int 64 k)) : M Val)
      (Q (.int 64 (.val k))) Q E :=
  IR.triple_of_eq_wp (y := (pure (.int 64 (.val k)) : M Val))
    (by show (do castVal .bitcast fl (.int 64) (.fp .double) (← Const.eval (.int 64 k)) : M Val) = _
        rw [Const.eval_int, pure_bind]; exact bitcast_int_fp_eq fl .double _ rfl (by decide) _)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- **A `float` literal** (the constant `bitcast` of its `i32` bits): its bits, defined. -/
theorem Spec.const_fpLit_float (k : BitVec 32) :
    Triple (Const.eval (.cast .bitcast fl (.int 32) (.fp .float) (.int 32 k)) : M Val)
      (Q (.int 32 (.val k))) Q E :=
  IR.triple_of_eq_wp (y := (pure (.int 32 (.val k)) : M Val))
    (by show (do castVal .bitcast fl (.int 32) (.fp .float) (← Const.eval (.int 32 k)) : M Val) = _
        rw [Const.eval_int, pure_bind]; exact bitcast_int_fp_eq fl .float _ rfl (by decide) _)
    fun _ _ _ hq => by rw [M.wp_pure]; exact hq

end Specs

/-! ## For the walk over owned memory

`llvm_lvcgen` takes the specifications above as whole-state step specifications
(`@[lspec_pres]`, route 1, the `wp` of a smaller program): a literal is its bits, a scalar
`bitcast` the identity, both keeping the state; a constant conversion is its operand then the
conversion (`Spec.const_cast`), which may change the state (`ptrtoint` exposes the block), so it
must not be lifted by `vc_pres`. The literals are listed before `Spec.const_cast`: the walk tries a
head's specifications in the order they were tagged, so a literal is its bits in one step.
`IR/Own/Float.lean`'s `triple_bitcast_i64_double` is the walk's `bitcast i64 → double` on a defined
operand without this kit; `Spec.castVal_bitcast_i64_double` here takes a poison operand too, and the
other formats. -/

attribute [lspec_pres] Spec.castVal_bitcast_i64_double Spec.castVal_bitcast_double_i64
  Spec.castVal_bitcast_i32_float Spec.castVal_bitcast_float_i32 Spec.castVal_bitcast_i16_half
  Spec.castVal_bitcast_half_i16 Spec.castVal_bitcast_i16_bfloat Spec.castVal_bitcast_bfloat_i16
  Spec.const_fpLit_double Spec.const_fpLit_float Spec.const_cast Spec.provRes_empty

end LLVMKit.Values
