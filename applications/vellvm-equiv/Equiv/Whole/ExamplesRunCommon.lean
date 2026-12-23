import Equiv.Whole.ExamplesRunF1

/-!
# Shared helpers of the `ExamplesRunFk` files

The `vstep` helpers shared by `ExamplesRunF2`, `ExamplesRunF3`, `F4` and `F5F6`: no statement,
only tactics support.

- `aggConsts` and the dsimproc `vagg`: a closed application of one of F2's well-founded aggregate
  and vector operations reduces at `.all` transparency, as `vwf` does (definitional; the kernel
  re-checks it; no native evaluation).
- `t2d_*`: `typ_to_dtyp` on each type constructor the examples use. They are plain theorems; a
  file adds them to its simp set with `attribute [local simp]`.
- `EOU_map_ret`, `pos_eq_dec_self`, `ObsV_Vis_stdout`: the memory reader's `<$>`, putchar's
  width check, and the stdout node (F4's library calls).

The signatures are word-for-word identical. No whole-program statement (`FkHyp`) is here: each
stays in its own file.
-/

open Lean Meta in
/-- The aggregate and vector operations of F2 (`DynamicValues.lean`), and the canonicalisation
they end with. `canonicalize_agg`, `dtyp_is_empty` and `agg_is_poison` are well-founded, so
`vstep`'s `veval` (default transparency) leaves an `eval_iop` on vectors unreduced. -/
def Equiv.Whole.ExamplesRunCommon.aggConsts : List Name :=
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
dsimproc_decl Equiv.Whole.ExamplesRunCommon.vagg (_) := fun e => do
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return .continue
  let .const n _ := e.getAppFn | return .continue
  unless Equiv.Whole.ExamplesRunCommon.aggConsts.contains n do return .continue
  tryCatchRuntimeEx (do
    let e' ← withTransparency .all <| reduce e (skipTypes := true) (skipProofs := true)
    if ← Equiv.Sim.isValue e' then return .done e' else return .continue)
    (fun _ => return .continue)

namespace Equiv.Whole.ExamplesRunCommon

open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
theorem t2d_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
theorem t2d_Void (env) : typ_to_dtyp env TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
theorem map_In_const {A B : Type} (l : List A) (f : A → B) :
    Vellvm.Utils.ListUtil.map_In l (fun t _ => f t) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [Vellvm.Utils.ListUtil.map_In, ih]
theorem t2d_Array (env) (n t) :
    typ_to_dtyp env (TYPE_Array n t) = DTYPE_Array false n (typ_to_dtyp env t) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
theorem t2d_Struct (env) (fs) :
    typ_to_dtyp env (TYPE_Struct fs) = DTYPE_Struct false (fs.map (typ_to_dtyp env)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, map_In_const]
theorem t2d_Vector_I (env) (n sz) :
    typ_to_dtyp env (TYPE_Vector n (TYPE_I sz)) = DTYPE_Array true n (DTYPE_Base (DTYPE_I sz)) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option, vector_dtyp_base_dec]
theorem t2d_FP (env) (fp) :
    typ_to_dtyp env (TYPE_FP fp) = DTYPE_Base (DTYPE_FP fp) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

/-- `Pos.eq_dec` on equal widths (`putchar_denotation` checks its argument is an `i32`). -/
theorem pos_eq_dec_self (x : positive) : Pos.eq_dec x x = isTrue rfl := Subsingleton.elim _ _

/-- A write to stdout (`puts`, `putchar`): the run's stdout starts with the bytes written, and the
rest is the continuation's. -/
theorem ObsV_Vis_stdout (b) (k : Unit → V.Tree) (xs : List UInt8) (e : End dvalue) :
    ObsV (ITree.Vis (.inl1 (Vellvm.Semantics.LLVMEvents.IO_stdout b)) k : V.Tree) (.fin { out := xs } e) ↔
      V.bytes b <+: xs ∧ ObsV (k ()) (.fin { out := xs.drop (V.bytes b).length } e) := by
  rw [ObsV_of_node_inl (t' := k ()) (w := { out := V.bytes b }) (by simp [V.node, ITree.observe_Vis])]
  constructor
  · rintro ⟨⟨o1, o2⟩, h, ho⟩
    have h1 := congrArg Out.out h
    have h2 := congrArg Out.err h
    simp only [Out.append_out, Out.append_err] at h1 h2
    simp only [List.nil_append] at h2
    subst h1; subst h2
    exact ⟨⟨o1, rfl⟩, by simpa using ho⟩
  · rintro ⟨hp, ho⟩
    refine ⟨_, ?_, ho⟩
    obtain ⟨t, rfl⟩ := hp
    show _ = Out.mk _ _
    simp

/-- `<$>` on a returned `EOU` value (the memory reader maps `canonicalize_agg` over its fields). -/
theorem EOU_map_ret {X Y : Type} (f : X → Y) (x : X) :
    (f <$> Vellvm.Semantics.EOU.raise_ret x : Vellvm.Semantics.EOU.EOU Y) = Vellvm.Semantics.EOU.raise_ret (f x) := rfl

end Equiv.Whole.ExamplesRunCommon
