import Equiv.Whole.RelEntry
import Equiv.Whole.ScopeExamples

/-!
# An instance of `R_callee_entry`: `recurse.ll`'s `@f`

`recurse.ll`'s `@f` is `i32 f(i32 %n)`, called from `@main` with `i32 1000` and from itself with
`%m`. With the checker's witness, `R_callee_entry` gives `BlockAt` at `@f`'s label `0` for Vellvm's
frame `n ↦ 1000` (`callSt`) and LLVM2Lean's `#[i32 1000]` (`recurse_R_callee_entry`).

**Mutation.** With LLVM2Lean's argument `i32 999`, Vellvm's frame `n ↦ 1000` is related at no map
(`recurse_not_BlockAt_999`): `BlockAt` checks the argument's value.
-/

namespace Equiv.Whole.RelEntryExamples

open Equiv.Corr Equiv.Corr.Examples Equiv.Whole.Scope Equiv.Whole.RelInit Equiv.Whole.RelEntry
open Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Vellvm.Semantics.InterpretationStack

set_option autoImplicit false

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- The checker's witnesses for `recurse.ll`. -/
def recurseW : List FnWit :=
  match inferWits recurseV recurseM with
  | .ok ws => ws
  | .error _ => []

theorem corrWith_recurse : CorrWith recurseW recurseV recurseM :=
  corrWith?_sound (by
    have h : (corrWith? recurseW recurseV recurseM).toBool = true := by decide +kernel
    revert h; cases corrWith? recurseW recurseV recurseM <;> simp [Except.toBool])

theorem funcs_size : recurseM.funcs.size = 2 := by decide +kernel

/-- LLVM2Lean's `@f` (function `0`). -/
def fFn : LLVM2Lean.IR.Func := recurseM.funcs[0]'(by rw [funcs_size]; decide)

theorem fFn_get : recurseM.funcs[0]? = some fFn := Array.getElem?_eq_getElem _

theorem fFn_params : fFn.ty.params = [.int 32] := by decide +kernel

/-- Vellvm's `@f`. -/
theorem defs_length : recurseV.m_definitions.length = 2 := by decide +kernel

def fDef : VDef := recurseV.m_definitions[0]'(by rw [defs_length]; decide)

theorem fDef_get : recurseV.m_definitions[0]? = some fDef := List.getElem?_eq_getElem _

theorem fDef_args : fDef.df_args = [.Name (string.ofString "n")] := by decide +kernel

/-- The call's arguments: `i32 1000` on Vellvm's side. -/
def argsV : List (dtyp × dvalue) :=
  [(DTYPE_Base (DTYPE_I 32), DVALUE_Base (DVALUE_I 32 (Integers.repr 32 1000)))]

def argW (k : Nat) : LLVM2Lean.IR.Val := .int 32 (.val (BitVec.ofNat 32 k))

theorem argsRel_1000 (ι : Equiv.Bridge.PtrMap) : ArgsRel ι argsV fFn.ty.params [argW 1000] := by
  rw [fFn_params]
  refine ⟨rfl, rfl, fun j a t v ha ht hv => ?_⟩
  match j, ha, ht, hv with
  | 0, ha, ht, hv =>
    simp [argsV] at ha; simp at ht hv; subst ha ht hv
    have := Equiv.Bridge.ValRel.int (ι := ι) 32 (Integers.repr 32 1000)
    rw [Equiv.Bridge.Int.toBV_repr] at this
    exact ⟨Equiv.Bridge.TyRel.int 32, this⟩
  | _ + 1, ha, _, _ => simp [argsV] at ha

/-- **Instance.** `R_callee_entry` at `recurse.ll`'s `@f` called with `i32 1000`. -/
theorem recurse_R_callee_entry (ι : Equiv.Bridge.PtrMap) (s1 : FusedS) :
    ∃ w, FuncRel recurseM w fDef fFn ∧
      BlockAt ι w fDef fFn 0 fDef.df_instrs.init (locals (callSt s1 fDef argsV)) #[argW 1000] := by
  obtain ⟨d, w, hd, -, hR, hW⟩ := of_corrWith corrWith_recurse fFn_get
  rw [fDef_get] at hd; cases hd
  exact ⟨w, hR, R_callee_entry ι hR hW s1 (argsRel_1000 ι)⟩

/-- **Mutation.** LLVM2Lean's `i32 999` against Vellvm's `n ↦ 1000`: not related. -/
theorem recurse_not_BlockAt_999 (ι : Equiv.Bridge.PtrMap) (s1 : FusedS) (w : FnWit)
    (hR : FuncRel recurseM w fDef fFn) :
    ¬ BlockAt ι w fDef fFn 0 fDef.df_instrs.init (locals (callSt s1 fDef argsV)) #[argW 999] := by
  rintro ⟨b, vb, sc0, hb, hvb, -, hsc, hE⟩
  obtain ⟨vb', hvb', hsc'⟩ := scope_entry hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have h0 : sc0 = fDef.df_args.map some := List.append_cancel_right (Option.some.inj hsc')
  rw [h0, fDef_args] at hE
  obtain ⟨dv, v, t, hl, hρ, -, dt, -, hv⟩ := hE.2.2 0 _ rfl
  have hl' := lookup_argFrame s1 fDef argsV (by rw [fDef_args]; simp) (by rw [fDef_args]; rfl)
    (j := 0) (by rw [fDef_args]; rfl) (a := argsV[0]) rfl
  rw [hl'] at hl; cases hl
  simp at hρ; subst hρ
  cases hv

end Equiv.Whole.RelEntryExamples
