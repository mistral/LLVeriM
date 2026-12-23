import Equiv.Whole.FnF4VEnt
import Equiv.Whole.FnF4Examples

/-!
# Rule 6 for `vent_F4`

On `stage0/fidelity/recurse.ll`'s `@f` (`define i32 @f(i32 %n)`), called with `(i32 3)`:

* **Instance** (`vent_recurse_f3`): Vellvm's call reaches `@f`'s entry `callPos df b0 s0 argsV3`. That
  position is a `Reach4Call` position, it is `@f`'s first block, and its local frame binds `%n` to `i32 3`
  (`callPos_n`).
* **Mutation 1** (the arguments reach the frame): at the entry of the call with `(i32 4)`, `%n` is
  not `i32 3` (`callPos_n_4`), so the position depends on `a`.
* **Mutation 2** (the arity premise is needed): with no arguments, `@f` has no `VFnEntry` position at
  all (`not_vFnEntry_f_nil`): `combine_lists_varargs [%n] []` raises.
-/

namespace Equiv.Whole.FnF4VEntExamples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Numeric
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Handlers.Local
open Equiv.Sim.VInstr Equiv.Whole.FnF4 Equiv.Whole.FnF4VEnt Equiv.Whole.FnF4Examples
open Equiv.Whole.ExamplesRunF1
open Equiv.Whole.RunHypF3 (FTab VPos entryFrm)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `recurse.ll`'s `@f`, lowered. -/
abbrev dfF : definition dtyp (cfg dtyp) := recurseV.m_definitions[0]
/-- `@f`'s first block. -/
abbrev b0F : block dtyp := (dfF.df_instrs.blks)[0]

theorem dfF_mem : dfF ∈ (Equiv.Corr.lower recurseP).m_definitions := by
  rw [lower_recurse]; exact List.getElem_mem _
theorem dfF_name : dc_name (df_prototype dfF) = Name (string.ofString "f") := by decide +kernel
theorem dfF_b0 : RM.find (init (df_instrs dfF)) (ocfg_map (blks (df_instrs dfF))) = some b0F := rfl
theorem dfF_args : df_args dfF = [Name (string.ofString "n")] := by decide +kernel

/-- `%n`'s value in a position's local frame. -/
def nOf (x : VPos) : Option dvalue := Maps.lookup (Name (string.ofString "n")) x.st.2.1.1.1

/-- At `callPos`, `%n` is the call's argument. -/
theorem callPos_n (s0 : FusedS) (v : dvalue) :
    nOf (callPos dfF b0F s0 [(i32, v)]) = some v := by
  simp only [nOf, callPos, callSt, argFrame, dfF_args, List.zip_cons_cons, List.zip_nil_left,
    List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  exact Equiv.Ops.MainEntryF4.lookup_add_self _ _ _

/-- **Instance**: Vellvm's call `@f(i32 3)` reaches `@f`'s entry, a `Reach4Call` position at `@f`'s
first block, with `%n = i32 3`. -/
theorem vent_recurse_f3 : ∃ (F : FTab) (s0 : FusedS),
    Reach4Call recurseP i32 "f" argsV3 F (callPos dfF b0F s0 argsV3) ∧
    (callPos dfF b0F s0 argsV3).top = entryFrm dfF b0F (some (callVa s0)) ∧
    VPreCall (Equiv.Corr.lower recurseP) s0 ∧
    nOf (callPos dfF b0F s0 argsV3) = some vI32_3 := by
  obtain ⟨F, fv, s0, -, -, -, -, -, -, -, hP, -, hR⟩ :=
    vent_F4 recurseP recurseM inF4_recurse corrP_recurse i32 "f" argsV3 dfF b0F dfF_mem dfF_name dfF_b0
      (by rw [dfF_args]; rfl)
  exact ⟨F, s0, hR, rfl, hP.1, callPos_n s0 vI32_3⟩

/-- **Mutation 1**: the entry of `@f(i32 4)` does not bind `%n` to `i32 3`. -/
theorem callPos_n_4 (s0 : FusedS) : nOf (callPos dfF b0F s0 [(i32, vI32_4)]) ≠ some vI32_3 := by
  rw [callPos_n]
  intro h
  injection h with h
  injection h with h
  injection h with _ h
  have := congrArg (fun x => Integers.intval x) h
  revert this; decide +kernel

/-- **Mutation 2**: with no arguments, `@f` has no entry position (`combine_lists_varargs` raises). -/
theorem not_vFnEntry_f_nil (F : FTab) (fv : dvalue) (s0 : FusedS) (x : VPos) :
    ¬ VFnEntry (Equiv.Corr.lower recurseP) F "f" fv [] s0 x := by
  rintro ⟨df, b0, bs, vs, σ1, σ2, va, hdf, hn, -, -, hc, -⟩
  rw [lower_recurse] at hdf
  have hd : ∀ d ∈ recurseV.m_definitions, dc_name (df_prototype d) = Name (string.ofString "f") →
      df_args d = [Name (string.ofString "n")] := by decide +kernel
  rw [hd df hdf hn] at hc
  cases hc

end Equiv.Whole.FnF4VEntExamples
