import Equiv.Ops.FloatConv
import Equiv.Sim.InstrFloatEx

/-!
# Rule-6 instances and mutations for `Equiv/Ops/FloatConv.lean`

`FloatConv.lean` has its own
boundary examples (section `Examples`). This file instantiates each of its eight theorems on an
operand taken from a corpus program, with every hypothesis discharged, and adds a mutation per
theorem: a changed constant that the theorem's conclusion rejects.

The programs:
- `third_party/vellvm/tests/llvm-arith/double/fptoui.ll` (`fptoui double 123.1 to i8` = 123,
  `fptoui double 1.0E+300 to i8` = poison) and `double/fptosi.ll` (`fptosi double -123.1 to i8` = -123);
- `data/p3d-programs/F5/fptosi_poison.ll` (`fptosi double 1.0e10 to i32`, poison);
- `third_party/vellvm/tests/llvm-arith/float/fpext.ll` (`fpext float 3.125 to double`);
- `data/p3d-programs/F5/fpext_fptrunc.ll` (`%c = fptrunc double %b to float`, where `%b` is the
  intermediate `10.0` = `fmul double (fpext float 2.5), 4.0`);
- `data/p3d-programs/F5/itofp.ll` (`sitofp i32 -7 to float`, `uitofp i64 40 to double`);
- `third_party/vellvm/tests/llvm-arith/i1/cast-poison.ll:482` (`uitofp i1 poison to float`);
- `third_party/vellvm/tests/llvm-arith/i1/cast.ll` (`uitofp i1 0 to float`, here with `nsz`);
- `third_party/vellvm/tests/llvm-arith/double/fpext_fptrunc_nan.ll` (`fpext` of the `float` qNaN
  `0x7FC00001`, `fptrunc` of the `double` qNaN `0x7FF8000020000000`).

Vellvm's side is computed in the kernel (`rfl`/`decide`) on `convert_pure` itself (the `fptoi`
twins on both sides); LLVM2Lean's side then follows from the theorem, and the mutation is refuted by
reading LLVM2Lean's value back (`InstrFloatEx.ret_int`/`ret_float`/`ret_double`).
-/

namespace Equiv.Ops.FConvEx

open Equiv.Bridge
open Equiv.Bridge.Float (toBits64 toBits32 ofBits64 ofBits32)
open Equiv.Ops (runMG ResultRel)
open Equiv.Ops.FOps (dtD dtF)
open Equiv.Ops.FConv
open Equiv.Sim.InstrFloatEx (ret_int ret_float ret_double)
open Vellvm.Numeric
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Semantics.DynamicValues (dvalue dvalue_base)
open Vellvm.Semantics.Operations.Conversion (convert_pure)
open LLVM2Lean.IR (StG LHeap Val PVal FpCfg FFlags FTy fcastVal)

attribute [local instance] IPZ IPZTheory
local instance : Vellvm.Semantics.Interfaces.Params.Params :=
  @Vellvm.Semantics.Implementations.ParamsV.ParamsV IPZ IPZTheory

/-- A `double` / `float` / `iN` operand on each side. -/
abbrev vD (b : BitVec 64) : dvalue := .DVALUE_Base (.DVALUE_Double (ofBits64 b))
abbrev lD (b : BitVec 64) : Val := .int 64 (.val (toBits64 (ofBits64 b)))
abbrev vF (b : BitVec 32) : dvalue := .DVALUE_Base (.DVALUE_Float (ofBits32 b))
abbrev lF (b : BitVec 32) : Val := .int 32 (.val (toBits32 (ofBits32 b)))
abbrev vI (sz : positive) (z : Z) : dvalue := .DVALUE_Base (.DVALUE_I sz (Integers.repr sz z))

theorem relD (b : BitVec 64) : ValRel PtrMap.empty dtD (vD b) (lD b) := .double _
theorem relF (b : BitVec 32) : ValRel PtrMap.empty dtF (vF b) (lF b) := .float _

theorem notNaN64 (b : BitVec 64) (h : Binary.is_nan 53 1024 (ofBits64 b) = false) : ¬ NaN64 (vD b) := by
  rintro ⟨f, hf, hn⟩; cases hf; rw [h] at hn; cases hn
theorem notNaN32 (b : BitVec 32) (h : Binary.is_nan 24 128 (ofBits32 b) = false) : ¬ NaN32 (vF b) := by
  rintro ⟨f, hf, hn⟩; cases hf; rw [h] at hn; cases hn

section Ex
variable {H : Type} [LHeap H]

/-! ## `fptoi_agree` (E1): `double/fptoui.ll`, `double/fptosi.ll`, `F5/fptosi_poison.ll` -/

/-- Vellvm: `fptoui double 123.1 to i8` = 123 (`0x405EC66666666666` = 123.1). -/
theorem v_fptoui_123 : convert_pure (vFptoi false) dtD (vD 0x405EC66666666666#64) (dtI 8)
    = .raise_ret (vI 8 123) := by rfl

/-- LLVM2Lean, at every oracle and flags: 123, through `fptoi_agree`. -/
theorem l_fptoui_123 (fp : FpCfg) (fl : FFlags) (o : FVM.Orc) (s : StG H) :
    runMG o (fcastVal fp (lFptoi false) fl false (.fp (fty true)) (.int (8 : positive).toNat)
      (lD 0x405EC66666666666#64)) s = .ok (.int 8 (.val 123#8)) := by
  have h := fptoi_agree PtrMap.empty fp fl false true 8 _ _ (relD 0x405EC66666666666#64) o s
  simp only [dtFP, ↓reduceIte] at h
  rw [v_fptoui_123] at h
  exact (ret_int h).trans (by decide)

/-- Mutation: not 122 (the result for `122.9`), at any oracle. -/
example (fp : FpCfg) (fl : FFlags) (o : FVM.Orc) (s : StG H) :
    ¬ ResultRel.Strict PtrMap.empty (dtI 8) (.raise_ret (vI 8 122))
      (runMG o (fcastVal fp (lFptoi false) fl false (.fp (fty true)) (.int (8 : positive).toNat)
        (lD 0x405EC66666666666#64)) s) := by
  rw [l_fptoui_123]; decide

set_option maxRecDepth 100000 in
/-- Vellvm: `fptoui double 1.0E+300 to i8` is poison (`0x7E37E43C8800759C`). -/
theorem v_fptoui_big : convert_pure (vFptoi false) dtD (vD 0x7E37E43C8800759C#64) (dtI 8)
    = .raise_ret (.DVALUE_Base .DVALUE_Poison) := by rfl

/-- LLVM2Lean: poison too, at every oracle. Mutation: not 0. -/
example (fp : FpCfg) (fl : FFlags) (o : FVM.Orc) (s : StG H) :
    runMG o (fcastVal fp (lFptoi false) fl false (.fp (fty true)) (.int (8 : positive).toNat)
      (lD 0x7E37E43C8800759C#64)) s = .ok (.int 8 .poison) ∧
    ¬ ResultRel.Strict PtrMap.empty (dtI 8) (.raise_ret (vI 8 0))
      (runMG o (fcastVal fp (lFptoi false) fl false (.fp (fty true)) (.int (8 : positive).toNat)
        (lD 0x7E37E43C8800759C#64)) s) := by
  have h := fptoi_agree PtrMap.empty fp fl false true 8 _ _ (relD 0x7E37E43C8800759C#64) o s
  simp only [dtFP, ↓reduceIte] at h
  rw [v_fptoui_big, ResultRel.Strict.poison_iff (TyRel.int 8)] at h
  refine ⟨h, ?_⟩
  rw [h]; decide

/-- `fptosi double -123.1 to i8` = -123 on both sides (`0xC05EC66666666666`). Mutation: not 123. -/
theorem v_fptosi_m123 : convert_pure (vFptoi true) dtD (vD 0xC05EC66666666666#64) (dtI 8)
    = .raise_ret (vI 8 (-123)) := by rfl

example (fp : FpCfg) (fl : FFlags) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict PtrMap.empty (dtI 8) (.raise_ret (vI 8 (-123)))
      (runMG o (fcastVal fp (lFptoi true) fl false (.fp (fty true)) (.int (8 : positive).toNat)
        (lD 0xC05EC66666666666#64)) s) ∧
    ¬ ResultRel.Strict PtrMap.empty (dtI 8) (.raise_ret (vI 8 123))
      (runMG o (fcastVal fp (lFptoi true) fl false (.fp (fty true)) (.int (8 : positive).toNat)
        (lD 0xC05EC66666666666#64)) s) := by
  have h := fptoi_agree PtrMap.empty fp fl true true 8 _ _ (relD 0xC05EC66666666666#64) o s
  simp only [dtFP, ↓reduceIte] at h
  rw [v_fptosi_m123] at h
  refine ⟨h, ?_⟩
  rw [ret_int h]; decide

/-- `F5/fptosi_poison.ll`: `fptosi double 1.0e10 to i32` (`0x4202A05F20000000`) is poison on both
sides. Mutation: not `1410065408` (`1.0e10` wrapped to 32 bits). -/
example (fp : FpCfg) (fl : FFlags) (o : FVM.Orc) (s : StG H) :
    convert_pure (vFptoi true) dtD (vD 0x4202A05F20000000#64) (dtI 32)
      = .raise_ret (.DVALUE_Base .DVALUE_Poison) ∧
    runMG o (fcastVal fp (lFptoi true) fl false (.fp (fty true)) (.int (32 : positive).toNat)
      (lD 0x4202A05F20000000#64)) s = .ok (.int 32 .poison) ∧
    ¬ ResultRel.Strict PtrMap.empty (dtI 32) (.raise_ret (vI 32 1410065408))
      (runMG o (fcastVal fp (lFptoi true) fl false (.fp (fty true)) (.int (32 : positive).toNat)
        (lD 0x4202A05F20000000#64)) s) := by
  have hv : convert_pure (vFptoi true) dtD (vD 0x4202A05F20000000#64) (dtI 32)
      = .raise_ret (.DVALUE_Base .DVALUE_Poison) := by rfl
  have h := fptoi_agree PtrMap.empty fp fl true true 32 _ _ (relD 0x4202A05F20000000#64) o s
  simp only [dtFP, ↓reduceIte] at h
  rw [hv, ResultRel.Strict.poison_iff (TyRel.int 32)] at h
  exact ⟨hv, h, by rw [h]; decide⟩

/-! ## `fpext_agree` (E1): `float/fpext.ll`, `fpext float 3.125 to double` -/

/-- `3.125` (`0x40480000`) widens to `0x4009000000000000` on both sides, at every oracle, any flags
but `nsz`/`ninf` (here `nnan`). Mutation: not `3.0`. -/
example (fp : FpCfg) (o : FVM.Orc) (s : StG H) :
    runMG o (fcastVal fp .fpext { nnan := true } false (.fp .float) (.fp .double) (lF 0x40480000#32)) s
      = .ok (.int 64 (.val 0x4009000000000000#64)) ∧
    ¬ ResultRel.Strict PtrMap.empty dtD (.raise_ret (vD 0x4008000000000000#64))
      (runMG o (fcastVal fp .fpext { nnan := true } false (.fp .float) (.fp .double) (lF 0x40480000#32)) s) := by
  have hv : convert_pure (.Fpext []) dtF (vF 0x40480000#32) dtD = .raise_ret (vD 0x4009000000000000#64) := by
    rfl
  have h := fpext_agree PtrMap.empty fp [] { nnan := true } rfl rfl _ _ (relF 0x40480000#32)
    (notNaN32 _ (by decide)) o s
  rw [hv] at h
  have h' := ret_double h
  rw [Equiv.Bridge.Float.toBits64_ofBits64] at h'
  exact ⟨h', by rw [h']; decide⟩

/-! ## `fptrunc_agree` (E1): `F5/fpext_fptrunc.ll`, `%c = fptrunc double %b to float`

The file has no literal `10.0`: `%b = fmul double %a, 4.0` with `%a = fpext float 2.5`, so the
value reaching `fptrunc` is `10.0`. -/

/-- `10.0` (`0x4024000000000000`) narrows to `0x41200000` on both sides. Mutation: not `10.5`. -/
example (fp : FpCfg) (o : FVM.Orc) (s : StG H) :
    runMG o (fcastVal fp .fptrunc {} false (.fp .double) (.fp .float) (lD 0x4024000000000000#64)) s
      = .ok (.int 32 (.val 0x41200000#32)) ∧
    ¬ ResultRel.Strict PtrMap.empty dtF (.raise_ret (vF 0x41280000#32))
      (runMG o (fcastVal fp .fptrunc {} false (.fp .double) (.fp .float) (lD 0x4024000000000000#64)) s) := by
  have hv : convert_pure (.Fptrunc []) dtD (vD 0x4024000000000000#64) dtF = .raise_ret (vF 0x41200000#32) := by
    rfl
  have h := fptrunc_agree PtrMap.empty fp [] {} rfl rfl _ _ (relD 0x4024000000000000#64)
    (notNaN64 _ (by decide)) o s
  rw [hv] at h
  have h' := ret_float h
  rw [Equiv.Bridge.Float.toBits32_ofBits32] at h'
  exact ⟨h', by rw [h']; decide⟩

/-! ## `fpext_reach`, `fptrunc_reach` (E3): `double/fpext_fptrunc_nan.ll` -/

/-- `fpext` of the `float` qNaN `0x7FC00001` (`nsz` allowed): some oracle gives Vellvm's result, whose
bits are `0x7FF8000020000000` (the payload shifted by 29). Mutation: not the preferred NaN
`0x7FF8000000000000`, which `Orc.zero` gives (D-0011). -/
example (fp : FpCfg) (s : StG H) :
    ∃ o, ResultRel.Strict PtrMap.empty dtD
      (.raise_ret (.DVALUE_Base (.DVALUE_Double (Floats.Float.of_single (ofBits32 0x7FC00001#32)))))
      (runMG o (fcastVal fp .fpext { nsz := true } false (.fp .float) (.fp .double) (lF 0x7FC00001#32)) s) :=
  fpext_reach PtrMap.empty fp [] { nsz := true } rfl rfl _ _ (relF 0x7FC00001#32) s

example : toBits64 (Floats.Float.of_single (ofBits32 0x7FC00001#32)) = 0x7FF8000020000000#64 := by decide
example : toBits64 (Floats.Float.of_single (ofBits32 0x7FC00001#32)) ≠ 0x7FF8000000000000#64 := by decide

/-- `fptrunc` of the `double` qNaN `0x7FF8000020000000`: some oracle gives Vellvm's result, whose bits
are `0x7FC00001` (the round trip). Mutation: not the preferred NaN `0x7FC00000`. -/
example (fp : FpCfg) (s : StG H) :
    ∃ o, ResultRel.Strict PtrMap.empty dtF
      (.raise_ret (.DVALUE_Base (.DVALUE_Float (Floats.Float.to_single (ofBits64 0x7FF8000020000000#64)))))
      (runMG o (fcastVal fp .fptrunc {} false (.fp .double) (.fp .float) (lD 0x7FF8000020000000#64)) s) :=
  fptrunc_reach PtrMap.empty fp [] {} rfl rfl _ _ (relD 0x7FF8000020000000#64) s

example : toBits32 (Floats.Float.to_single (ofBits64 0x7FF8000020000000#64)) = 0x7FC00001#32 := by decide
example : toBits32 (Floats.Float.to_single (ofBits64 0x7FF8000020000000#64)) ≠ 0x7FC00000#32 := by decide

/-! ## `itofp_agree_iff` (E1 characterisation): `F5/itofp.ll` -/

/-- `sitofp i32 -7 to float` = `-7.0` (`0xC0E00000`) on both sides, at every oracle (in range: the
right disjunct by `decide`). Mutation: not `+7.0` (the unsigned reading would not be either). -/
example (fp : FpCfg) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict PtrMap.empty dtF (.raise_ret (vF 0xC0E00000#32))
      (runMG o (fcastVal fp (lItofp true) {} false (.int (32 : positive).toNat) (.fp (fty false))
        (.int (32 : positive).toNat (.val (Equiv.Bridge.Int.toBV 32 (Integers.repr 32 ((-7))))))) s) ∧
    ¬ ResultRel.Strict PtrMap.empty dtF (.raise_ret (vF 0x40E00000#32))
      (runMG o (fcastVal fp (lItofp true) {} false (.int (32 : positive).toNat) (.fp (fty false))
        (.int (32 : positive).toNat (.val (Equiv.Bridge.Int.toBV 32 (Integers.repr 32 ((-7))))))) s) := by
  have hv : convert_pure (vItofp true false) (dtI 32) (vI 32 (-7)) (dtFP false) = .raise_ret (vF 0xC0E00000#32) := by
    rfl
  have h := (itofp_agree_iff PtrMap.empty fp {} rfl true false false 32 (Integers.repr 32 (-7)) o s).2 (.inr (by decide))
  rw [hv] at h
  refine ⟨h, ?_⟩
  rw [ret_float h, Equiv.Bridge.Float.toBits32_ofBits32]; decide

/-- `uitofp i64 40 to double` = `40.0` (`0x4044000000000000`). -/
example (fp : FpCfg) (o : FVM.Orc) (s : StG H) :
    ResultRel.Strict PtrMap.empty dtD (.raise_ret (vD 0x4044000000000000#64))
      (runMG o (fcastVal fp (lItofp false) {} false (.int (64 : positive).toNat) (.fp (fty true))
        (.int (64 : positive).toNat (.val (Equiv.Bridge.Int.toBV 64 (Integers.repr 64 (40)))))) s) := by
  have hv : convert_pure (vItofp false false) (dtI 64) (vI 64 40) (dtFP true) = .raise_ret (vD 0x4044000000000000#64) := by
    rfl
  have h := (itofp_agree_iff PtrMap.empty fp {} rfl false false true 64 (Integers.repr 64 40) o s).2 (.inr (by decide))
  rwa [hv] at h

/-- The right-hand side is not always true: `uitofp i64 2^63 to float` is outside Vellvm's 32-bit
range (D-0033), and the left-hand side fails at every oracle. -/
example (fp : FpCfg) (o : FVM.Orc) (s : StG H) :
    ¬ ResultRel.Strict PtrMap.empty dtF
      (convert_pure (vItofp false false) (dtI 64) (vI 64 9223372036854775808) (dtFP false))
      (runMG o (fcastVal fp (lItofp false) {} false (.int (64 : positive).toNat) (.fp (fty false))
        (.int (64 : positive).toNat (.val (Equiv.Bridge.Int.toBV 64 (Integers.repr 64 (9223372036854775808)))))) s) := by
  intro h
  have h := (itofp_agree_iff PtrMap.empty fp {} rfl false false false 64 (Integers.repr 64 9223372036854775808) o s).1 h
  revert h; decide

/-! ## `itofp_poison` (E1): `i1/cast-poison.ll:482`, `uitofp i1 poison to float` -/

/-- Poison on both sides, at every oracle and flags (here `nsz ninf`). Mutation: not `0.0`. -/
example (fp : FpCfg) (o : FVM.Orc) (s : StG H) :
    ¬ ResultRel.Strict PtrMap.empty dtF (.raise_ret (vF 0x00000000#32))
      (runMG o (fcastVal fp (lItofp false) { nsz := true, ninf := true } false (.int (1 : positive).toNat)
        (.fp (fty false)) (Val.poisonOf (.int (1 : positive).toNat))) s) := by
  have h := itofp_poison PtrMap.empty fp { nsz := true, ninf := true } false false false 1 o s
  have hv : convert_pure (vItofp false false) (dtI 1) (.DVALUE_Base .DVALUE_Poison) (dtFP false)
      = .raise_ret (.DVALUE_Base .DVALUE_Poison) := by rfl
  rw [hv] at h
  have h' := (ResultRel.Strict.poison_iff (ι := PtrMap.empty) (dt := dtF) (TyRel.fp _ .float rfl) _).1 h
  rw [h']; decide

/-! ## `itofp_reach` (E3, `nsz` allowed): `i1/cast.ll`, `uitofp nsz i1 0 to float` -/

/-- With `nsz`, LLVM2Lean may give `-0.0` for `0`; some oracle gives Vellvm's `+0.0`. Mutation:
Vellvm's result is not `-0.0`. -/
example (fp : FpCfg) (s : StG H) :
    ∃ o, ResultRel.Strict PtrMap.empty dtF (.raise_ret (vF 0x00000000#32))
      (runMG o (fcastVal fp (lItofp false) { nsz := true } false (.int (1 : positive).toNat) (.fp (fty false))
        (.int (1 : positive).toNat (.val (Equiv.Bridge.Int.toBV 1 (Integers.repr 1 (0)))))) s) := by
  have hv : convert_pure (vItofp false false) (dtI 1) (vI 1 0) (dtFP false) = .raise_ret (vF 0x00000000#32) := by
    rfl
  have h := itofp_reach PtrMap.empty fp { nsz := true } false false false 1 (Integers.repr 1 0) (.inr (by decide)) s
  rwa [hv] at h

example : ¬ ResultRel.Strict PtrMap.empty dtF (convert_pure (vItofp false false) (dtI 1) (vI 1 0) (dtFP false))
    (.ok (.int 32 (.val 0x80000000#32))) := by
  decide

end Ex

end Equiv.Ops.FConvEx
