import Equiv.Whole.ExamplesRunF1
import Equiv.FragmentXMono
import Equiv.Sim.VFreeze
import Equiv.Whole.GlueF3
import Equiv.Whole.RelF3fr
import Equiv.Whole.RunHypF3Pairs
import Equiv.Whole.RunHypF3Agg
import Equiv.Whole.RunHypF3Uninit
import Equiv.Whole.RunHypF3Loop
import Equiv.Whole.RunHypF3CallWire
import Equiv.Examples.P3dF3

/-!
# `Equiv.Whole.ExamplesRunF3`: the shared prefix

The aggregate reducer `vagg`, the local `typ_to_dtyp` simp lemmas, `F3Hyp`/`F3frHyp`, `agree_of_E2` and
`EOU_map_ret` of `Equiv.Whole.ExamplesRunF3` (`ExamplesRunF3.lean` has the overview), so that
`ExamplesRunF3A` and `ExamplesRunF3B` elaborate in parallel. The `@[local simp]`
lemmas are re-enabled in each half by `attribute [local simp]`.
-/

open Lean Meta in
/-- The aggregate and vector operations of F2 (`DynamicValues.lean`), and the canonicalisation
they end with. `canonicalize_agg`, `dtyp_is_empty` and `agg_is_poison` are well-founded, so
`vstep`'s `veval` (default transparency) leaves an `eval_iop` on vectors unreduced. -/
def Equiv.Whole.ExamplesRunF3.aggConsts : List Name :=
  [``Vellvm.Semantics.DynamicValues.eval_iop, ``Vellvm.Semantics.DynamicValues.extract_value,
   ``Vellvm.Semantics.DynamicValues.insert_value, ``Vellvm.Semantics.DynamicValues.extract_element,
   ``Vellvm.Semantics.DynamicValues.insert_element, ``Vellvm.Semantics.DynamicValues.shuffle_vector,
   ``Vellvm.Semantics.DynamicValues.canonicalize_agg, ``Vellvm.Semantics.DynamicValues.dtyp_is_empty,
   ``Vellvm.Semantics.DynamicValues.agg_is_poison,
   ``Vellvm.Semantics.DynamicValues.default_dvalue_of_dtyp,
   ``Vellvm.Semantics.Operations.Compare.eval_icmp, ``Vellvm.Semantics.Operations.Select.eval_select,
   ``Vellvm.Semantics.Operations.Conversion.convert_pure]

open Lean Meta in
/-- `vagg`: a closed application of one of `aggConsts` reduces, at `.all` transparency, to its
constructor value. As `vwf` (`Equiv/Sim/VEval.lean`), the step is definitional and the kernel
re-checks it; no native evaluation is used. -/
dsimproc_decl Equiv.Whole.ExamplesRunF3.vagg (_) := fun e => do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .continue
  let .const n _ := e.getAppFn | return .continue
  unless Equiv.Whole.ExamplesRunF3.aggConsts.contains n do return .continue
  tryCatchRuntimeEx (do
    let e' ← withTransparency .all <| reduce e (skipTypes := true) (skipProofs := true)
    if ← Equiv.Sim.isValue e' then return .done e' else return .continue)
    (fun _ => return .continue)

namespace Equiv.Whole.ExamplesRunF3

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
open Equiv.Whole.ExamplesRunF1 (agree_of_E1)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
theorem map_In_const {A B : Type} (l : List A) (f : A → B) :
    Vellvm.Utils.ListUtil.map_In l (fun t _ => f t) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Vellvm.Utils.ListUtil.map_In, ih]
@[local simp] theorem t2d_Array (env) (n t) :
    typ_to_dtyp env (TYPE_Array n t) = DTYPE_Array false n (typ_to_dtyp env t) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Struct (env) (fs) :
    typ_to_dtyp env (TYPE_Struct fs) = DTYPE_Struct false (fs.map (typ_to_dtyp env)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, map_In_const]
@[local simp] theorem t2d_Vector_I (env) (n sz) :
    typ_to_dtyp env (TYPE_Vector n (TYPE_I sz)) = DTYPE_Array true n (DTYPE_Base (DTYPE_I sz)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, vector_dtyp_base_dec]
set_option linter.unusedSimpArgs false

open Equiv.Bridge (PtrMap ValRel)

/-- `equiv_F3`'s statement (`Whole/F3.lean`), as a hypothesis. -/
abbrev F3Hyp : Prop := ∀ (ι : PtrMap) p m file, Equiv.Fragment.InF3 p → CorrP p m → FileOk file →
  Equiv.Whole.GlueF3.ArgcFileOk m file → Equiv.Corr.scalarParamsD p = true →
  Equiv.Whole.GlueF3.RunHypF3 p → E1 ι p m file

/-- `equiv_F3fr`'s statement (`Whole/RelF3fr.lean`), as a hypothesis: E2
(at `Orc.zero`) under InF3fr, `scalarParamsD`, CorrP, FileOk, `ArgcFileOk` and `RunHypF3fr`. -/
abbrev F3frHyp : Prop := ∀ (ι : PtrMap) p m file, Equiv.Fragment.InF3fr p →
  Equiv.Corr.scalarParamsD p = true → CorrP p m → FileOk file → Equiv.Whole.GlueF3.ArgcFileOk m file →
  Equiv.Whole.RunHypF3fr.RunHypF3fr p → E2 ι p m file

/-- E2 pins its existentials as `agree_of_E1` does (the same as
`ExamplesRunF1fr.agree_of_E2`). -/
theorem agree_of_E2 {ι : PtrMap} {p m file f args oV} (hE : E2 ι p m file)
    (hs : startL m file = some (f, args)) (hV : ObsV (runV p) oV) :
    Agree (RetRel ι) oV (ObsL (runL m f args FVM.Orc.zero)) := by
  obtain ⟨f', a', hs', oV', hV', hA⟩ := hE
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs')
  rw [ObsV.unique hV hV']; exact hA

/-- `<$>` on a returned `EOU` value (the memory reader maps `canonicalize_agg` over its fields). -/
theorem EOU_map_ret {X Y : Type} (f : X → Y) (x : X) :
    (f <$> Vellvm.Semantics.EOU.raise_ret x : Vellvm.Semantics.EOU.EOU Y) = Vellvm.Semantics.EOU.raise_ret (f x) := rfl

end Equiv.Whole.ExamplesRunF3
