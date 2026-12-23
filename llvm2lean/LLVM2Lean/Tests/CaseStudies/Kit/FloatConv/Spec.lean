import LLVM2Lean.IR.Spec.Inst

/-!
# A missing step spec

`vcgen` has no spec for `bitcast` between an integer and a floating-point type of the same width
(`Spec/Inst.lean` covers `trunc`, `zext`, `sext`, `ptrtoint`; `Spec/Float.lean` the FP casts), so
it stops at `castVal .bitcast {} (.int 64) (.fp .double)`; nor for a constant conversion
(`Const.cast`), which is how every `double` literal reaches it. A scalar `bitcast` is the identity on
the bits, poison to poison (`bitcastLanesVal`, `LangRef c46feed:13661-13664`).
-/

open Std.WP Lean.Order

namespace CaseStudies.Kit.FloatConv

open LLVM2Lean FVM LLVM2Lean.IR

section
variable {w : Who} (Q : Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event)

/-- `bitcast i64 … to double` is the identity on the value, poison included. -/
theorem bitcast_i64_double_eq (fl : CastFlags) (x : PVal 64) :
    (castVal .bitcast fl (.int 64) (.fp .double) (.int 64 x) : M Val) = pure (.int 64 x) := by
  cases x <;> simp [castVal, bitcastVal, bitcastLanesVal, Ty.bitLanes, Val.bitLanes,
    FTy.width, BitVec.ofNat_toNat] <;> rfl

@[spec] theorem Spec.castVal_bitcast_i64_double (fl : CastFlags) (x : PVal 64) :
    Triple (castVal .bitcast fl (.int 64) (.fp .double) (.int 64 x) : M Val) (Q (.int 64 x)) Q E :=
  IR.triple_of_eq_wp (bitcast_i64_double_eq fl x) fun _ _ _ hq => by rw [M.wp_pure]; exact hq

/-- A constant conversion (`Const.cast`; how the front end spells a `double` literal such as
`2.000000e+00`: `bitcast` of its `i64` bits): its operand, then the conversion, then
its resolved contributor for an `inttoptr` (`provRes`; none for any other conversion). -/
@[spec] theorem Spec.const_cast (op : CastOp) (fl : CastFlags) (src dst : Ty) (c : Const) :
    Triple (Const.eval (.cast op fl src dst c) : M Val)
      (wp (do provRes #[] (c.i2pSliceCast op) (← castVal op fl src dst (← c.eval)) : M Val)
        Q E) Q E :=
  IR.triple_of_eq rfl Q E

end

end CaseStudies.Kit.FloatConv
