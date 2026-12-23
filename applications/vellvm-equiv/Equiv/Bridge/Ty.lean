import Vellvm.Syntax.DynamicTypes
import LLVM2Lean.IR.Basic

/-!
# The type bridge `TyRel`

`TyRel dt t`: Vellvm's dynamic type `dt` (`Vellvm/Syntax/DynamicTypes.lean:24-44`) is LLVM2Lean's
type `t` (`../../llvm2lean/LLVM2Lean/IR/Basic.lean:45`).

| Vellvm `dtyp` | LLVM2Lean `Ty` |
|---|---|
| `DTYPE_I sz` | `int sz.toNat` |
| `DTYPE_B sz` | `byte sz.toNat` |
| `DTYPE_Pointer` | `ptr 0` (Vellvm forgets the address space; x86-64 has only space 0, `IR/Target.lean`) |
| `DTYPE_Void` | `void` |
| `DTYPE_FP FP_half`, `FP_bfloat`, `FP_float`, `FP_double`, `FP_x86_fp80`, `FP_fp128` | `fp` of the same format |
| `DTYPE_Struct packed fs` | `struct packed ts`, field by field |
| `DTYPE_Array false n t` | `arr n.toNat t'` |
| `DTYPE_Array true n t` (a vector) | `vec n.toNat t'` |
| `DTYPE_Iptr`, `DTYPE_Label`, `DTYPE_Token`, `DTYPE_Metadata`, `DTYPE_X86_mmx`, `DTYPE_Opaque`, `DTYPE_FP FP_ppc_fp128` | nothing |

The relation is an inductive predicate (`TyRel`, with `TyRelList` for the fields of a struct,
written out as Vellvm writes its `Forall2`s). `toTy?` computes the counterpart of a type
(`toTy?_eq_some_iff`), so `TyRel` is functional (`TyRel.unique`). The checker `tyRel?` compares with
it; `tyRel?_sound` and `tyRel?_complete` make it a decision procedure (`TyRel.decide`).

Non-vacuity and mutation tests are at the end of the file.
-/

namespace Equiv.Bridge

open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Syntax.LLVMAst (floating_point_variant)

/-- The LLVM2Lean format of a Vellvm floating-point variant; `ppc_fp128` has none (LLVM2Lean
fixes x86-64, `IR/Basic.lean:20-22`). -/
def fpTy? : floating_point_variant → Option LLVM2Lean.IR.FTy
  | .FP_half => some .half
  | .FP_bfloat => some .bfloat
  | .FP_float => some .float
  | .FP_double => some .double
  | .FP_x86_fp80 => some .x86_fp80
  | .FP_fp128 => some .fp128
  | .FP_ppc_fp128 => none

mutual
/-- **The type bridge.** `TyRel dt t`: the Vellvm type `dt` is the LLVM2Lean type `t`. -/
inductive TyRel : dtyp → LLVM2Lean.IR.Ty → Prop where
  | int (sz : positive) : TyRel (.DTYPE_Base (.DTYPE_I sz)) (.int sz.toNat)
  | byte (sz : positive) : TyRel (.DTYPE_Base (.DTYPE_B sz)) (.byte sz.toNat)
  | ptr : TyRel (.DTYPE_Base .DTYPE_Pointer) (.ptr 0)
  | void : TyRel (.DTYPE_Base .DTYPE_Void) .void
  | fp (v : floating_point_variant) (f : LLVM2Lean.IR.FTy) :
      fpTy? v = some f → TyRel (.DTYPE_Base (.DTYPE_FP v)) (.fp f)
  | struct (packed : Bool) (dts : List dtyp) (ts : List LLVM2Lean.IR.Ty) :
      TyRelList dts ts → TyRel (.DTYPE_Struct packed dts) (.struct packed ts)
  | arr (n : N) (dt : dtyp) (t : LLVM2Lean.IR.Ty) :
      TyRel dt t → TyRel (.DTYPE_Array false n dt) (.arr n.toNat t)
  | vec (n : N) (dt : dtyp) (t : LLVM2Lean.IR.Ty) :
      TyRel dt t → TyRel (.DTYPE_Array true n dt) (.vec n.toNat t)

/-- `TyRel`, position by position (Rocq's `Forall2 TyRel`, written out). -/
inductive TyRelList : List dtyp → List LLVM2Lean.IR.Ty → Prop where
  | nil : TyRelList [] []
  | cons {dt : dtyp} {t : LLVM2Lean.IR.Ty} {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty} :
      TyRel dt t → TyRelList dts ts → TyRelList (dt :: dts) (t :: ts)
end

mutual
/-- The LLVM2Lean counterpart of a Vellvm type, if it has one: `TyRel` as a function. -/
def toTy? : dtyp → Option LLVM2Lean.IR.Ty
  | .DTYPE_Base (.DTYPE_I sz) => some (.int sz.toNat)
  | .DTYPE_Base (.DTYPE_B sz) => some (.byte sz.toNat)
  | .DTYPE_Base .DTYPE_Pointer => some (.ptr 0)
  | .DTYPE_Base .DTYPE_Void => some .void
  | .DTYPE_Base (.DTYPE_FP v) => (fpTy? v).map .fp
  | .DTYPE_Base _ => none
  | .DTYPE_Struct p dts => (toTyList? dts).map (.struct p)
  | .DTYPE_Array false n dt => (toTy? dt).map (.arr n.toNat)
  | .DTYPE_Array true n dt => (toTy? dt).map (.vec n.toNat)

/-- `toTy?` on the fields of a struct: `none` when one field has no counterpart. -/
def toTyList? : List dtyp → Option (List LLVM2Lean.IR.Ty)
  | [] => some []
  | dt :: dts => do
    let t ← toTy? dt
    let ts ← toTyList? dts
    pure (t :: ts)
end

/-- **The checker** of `TyRel`. -/
def tyRel? (dt : dtyp) (t : LLVM2Lean.IR.Ty) : Bool := toTy? dt == some t

mutual
/-- `toTy?` is sound for `TyRel`. -/
theorem toTy?_sound : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, toTy? dt = some t → TyRel dt t
  | .DTYPE_Base b, t, h => by
    cases b <;> simp [toTy?] at h <;> (try subst h) <;> try constructor
    case DTYPE_FP v => obtain ⟨f, hf, rfl⟩ := h; exact .fp v f hf
  | .DTYPE_Struct p dts, t, h => by
    simp only [toTy?, Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, rfl⟩ := h
    exact .struct p dts ts (toTyList?_sound hts)
  | .DTYPE_Array false n dt, t, h => by
    simp only [toTy?, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact .arr n dt t (toTy?_sound ht)
  | .DTYPE_Array true n dt, t, h => by
    simp only [toTy?, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact .vec n dt t (toTy?_sound ht)
theorem toTyList?_sound : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, toTyList? dts = some ts → TyRelList dts ts
  | [], ts, h => by simp [toTyList?] at h; subst h; exact .nil
  | dt :: dts, ts, h => by
    simp only [toTyList?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨t, ht, ts, hts, rfl⟩ := h
    exact .cons (toTy?_sound ht) (toTyList?_sound hts)
end

mutual
theorem toTy?_complete : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t → toTy? dt = some t
  | _, _, .int _ | _, _, .byte _ | _, _, .ptr | _, _, .void => rfl
  | _, _, .fp _ _ h => by simp [toTy?, h]
  | _, _, .struct _ _ _ h => by simp [toTy?, toTyList?_complete h]
  | _, _, .arr _ _ _ h => by simp [toTy?, toTy?_complete h]
  | _, _, .vec _ _ _ h => by simp [toTy?, toTy?_complete h]
theorem toTyList?_complete : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts → toTyList? dts = some ts
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp [toTyList?, toTy?_complete h, toTyList?_complete hs]
end
/-- `toTy?` is `TyRel` as a function. -/
theorem toTy?_eq_some_iff {dt : dtyp} {t : LLVM2Lean.IR.Ty} : toTy? dt = some t ↔ TyRel dt t :=
  ⟨toTy?_sound, toTy?_complete⟩

/-- **Soundness** of the checker. -/
theorem tyRel?_sound {dt : dtyp} {t : LLVM2Lean.IR.Ty} (h : tyRel? dt t = true) : TyRel dt t :=
  toTy?_eq_some_iff.mp (by simpa [tyRel?] using h)

/-- Completeness of the checker: with soundness, `tyRel?` decides `TyRel`. -/
theorem tyRel?_complete {dt : dtyp} {t : LLVM2Lean.IR.Ty} (h : TyRel dt t) : tyRel? dt t = true := by
  simpa [tyRel?] using toTy?_eq_some_iff.mpr h

theorem tyRel?_iff {dt : dtyp} {t : LLVM2Lean.IR.Ty} : tyRel? dt t = true ↔ TyRel dt t :=
  ⟨tyRel?_sound, tyRel?_complete⟩

instance TyRel.decide (dt : dtyp) (t : LLVM2Lean.IR.Ty) : Decidable (TyRel dt t) :=
  decidable_of_iff _ tyRel?_iff

/-- `TyRel` is functional: a Vellvm type has at most one LLVM2Lean counterpart. -/
theorem TyRel.unique {dt : dtyp} {t t' : LLVM2Lean.IR.Ty} (h : TyRel dt t) (h' : TyRel dt t') :
    t = t' :=
  Option.some.inj ((toTy?_eq_some_iff.mpr h).symm.trans (toTy?_eq_some_iff.mpr h'))

/-- The types without a counterpart. -/
theorem TyRel.not_iptr (t : LLVM2Lean.IR.Ty) : ¬ TyRel (.DTYPE_Base .DTYPE_Iptr) t := nofun
theorem TyRel.not_x86_mmx (t : LLVM2Lean.IR.Ty) : ¬ TyRel (.DTYPE_Base .DTYPE_X86_mmx) t := nofun
theorem TyRel.not_label (t : LLVM2Lean.IR.Ty) : ¬ TyRel (.DTYPE_Base .DTYPE_Label) t := nofun
theorem TyRel.not_token (t : LLVM2Lean.IR.Ty) : ¬ TyRel (.DTYPE_Base .DTYPE_Token) t := nofun
theorem TyRel.not_metadata (t : LLVM2Lean.IR.Ty) : ¬ TyRel (.DTYPE_Base .DTYPE_Metadata) t := nofun
theorem TyRel.not_opaque (t : LLVM2Lean.IR.Ty) : ¬ TyRel (.DTYPE_Base .DTYPE_Opaque) t := nofun
theorem TyRel.not_ppc_fp128 (t : LLVM2Lean.IR.Ty) :
    ¬ TyRel (.DTYPE_Base (.DTYPE_FP .FP_ppc_fp128)) t := by
  intro h; cases h with | fp _ _ h => cases h

/-! ## Examples: types of corpus programs, and mutations -/

/-- `{ i32, i1 }`, the result type of `third_party/vellvm/tests/undef/alive2/sadd_overflow.srctgt.ll`. -/
example : TyRel (.DTYPE_Struct false [.DTYPE_Base (.DTYPE_I 32), .DTYPE_Base (.DTYPE_I 1)])
    (.struct false [.int 32, .int 1]) := by decide
/-- Mutation: the packed flag. -/
example : ¬ TyRel (.DTYPE_Struct true [.DTYPE_Base (.DTYPE_I 32), .DTYPE_Base (.DTYPE_I 1)])
    (.struct false [.int 32, .int 1]) := by decide
/-- Mutation: a width. -/
example : ¬ TyRel (.DTYPE_Struct false [.DTYPE_Base (.DTYPE_I 32), .DTYPE_Base (.DTYPE_I 1)])
    (.struct false [.int 32, .int 8]) := by decide
/-- `<4 x i32>` (`third_party/vellvm/tests/ub/load.ll`) is a vector, not an array. -/
example : TyRel (.DTYPE_Array true (N.ofNat 4) (.DTYPE_Base (.DTYPE_I 32))) (.vec 4 (.int 32)) := by
  decide
/-- Mutation: the vector flag. -/
example : ¬ TyRel (.DTYPE_Array true (N.ofNat 4) (.DTYPE_Base (.DTYPE_I 32))) (.arr 4 (.int 32)) := by
  decide
/-- Mutation: the length. -/
example : ¬ TyRel (.DTYPE_Array true (N.ofNat 4) (.DTYPE_Base (.DTYPE_I 32))) (.vec 2 (.int 32)) := by
  decide
/-- `double` (`third_party/vellvm/tests/llvm-arith/double/max2.ll`); mutation: `float`. -/
example : TyRel (.DTYPE_Base (.DTYPE_FP .FP_double)) (.fp .double) := by decide
example : ¬ TyRel (.DTYPE_Base (.DTYPE_FP .FP_double)) (.fp .float) := by decide
/-- `ptr` is address space 0; mutation: another address space. -/
example : TyRel (.DTYPE_Base .DTYPE_Pointer) (.ptr 0) := by decide
example : ¬ TyRel (.DTYPE_Base .DTYPE_Pointer) (.ptr 1) := by decide

end Equiv.Bridge
