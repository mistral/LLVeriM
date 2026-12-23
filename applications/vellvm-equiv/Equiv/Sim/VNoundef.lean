import Equiv.Sim.VCall
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Attributes Vellvm.Syntax.CFG
/-!
# `noundef` parameter attributes, Vellvm side

clang marks most call arguments and definition parameters `noundef`. The call and entry lemmas
(`VRun_call_args`, `Run_function_enter`, `callee_enter`, `obs_main0_div`) take empty attribute
lists (`apply_args_attrs_nil`). These lemmas extend that to lists that are empty or `[noundef]`
(`noundefOnly`): on a well-defined value (`dvalue_well_defined`, no poison or undef inside),
`apply_attrs [PARAMATTR_Noundef]` returns the value unchanged.

* `apply_attrs_noundef`, `apply_attrs_noundefOnly`: one argument.
* `apply_args_attrs_noundefOnly`: an argument list, with every attribute list `noundefOnly` and
  every argument well-defined.

Equations only; the axioms are propext, Classical.choice and Quot.sound.
-/
namespace Equiv.Sim.VInstr
variable [Pa : Params]

/-- Attribute lists that are empty, `[noundef]` or `[noundef, noundef]` (clang -O0 repeats it at
some call sites, e.g. spin_c_cond.O0's `call @putchar(i32 noundef noundef %add)`). -/
def noundefOnly (attrs : List param_attr) : Bool :=
  match attrs with
  | [] => true
  | [PARAMATTR_Noundef] => true
  | [PARAMATTR_Noundef, PARAMATTR_Noundef] => true
  | _ => false

theorem apply_attrs_noundef {E : Type → Type} [UBE -< E] [FailureE -< E] [MemoryE -< E] [OOME -< E]
    (msg : string) (t : dtyp) (v : dvalue) (hv : dvalue_well_defined v = true) :
    (apply_attrs [PARAMATTR_Noundef] msg t v : itree E dvalue) = Ret v := by
  have h1 : value_attr_nonnull [PARAMATTR_Noundef] v = v := by
    unfold value_attr_nonnull; split <;> simp [attr_is_nonnull]
  have h2 : ∀ w, value_attr_align [PARAMATTR_Noundef] w = w := fun w => by
    unfold value_attr_align; split <;> first | rfl | (rename_i heq; exact absurd heq (by simp [Vellvm.Utils.ListUtil.find_option, attr_align]))
  have h3 : ∀ w, value_attr_range [PARAMATTR_Noundef] w = w := fun w => by
    unfold value_attr_range; split <;> first | rfl | (rename_i heq; exact absurd heq (by simp [Vellvm.Utils.ListUtil.find_option, attr_range]))
  have h4 : ∀ w, value_attr_nofpclass [PARAMATTR_Noundef] t w = w := fun w => by
    unfold value_attr_nofpclass; split <;> first | rfl | (rename_i heq; exact absurd heq (by simp [Vellvm.Utils.ListUtil.find_option, attr_nofpclass]))
  have h5 : Vellvm.Utils.ListUtil.find_option attr_dereferenceable [PARAMATTR_Noundef] = none := by
    simp [Vellvm.Utils.ListUtil.find_option, attr_dereferenceable]
  simp only [apply_attrs, apply_value_attrs, value_attrs_poison, h1, h2, h3, h4, hv,
    assert_attrs_dereferenceable, h5, List.any_cons, List.any_nil, attr_is_noundef, Bool.not_true,
    Bool.and_false, Bool.false_eq_true, ite_false, EOU_to_itree, ITree.pure_eq, ITree.bind_eq]
  show ITree.bind (Ret v) (fun v => ITree.bind (Ret ()) fun _ => Ret v) = _
  simp only [bind_ret_l]

theorem apply_attrs_noundef2 {E : Type → Type} [UBE -< E] [FailureE -< E] [MemoryE -< E] [OOME -< E]
    (msg : string) (t : dtyp) (v : dvalue) (hv : dvalue_well_defined v = true) :
    (apply_attrs [PARAMATTR_Noundef, PARAMATTR_Noundef] msg t v : itree E dvalue) = Ret v := by
  have h1 : value_attr_nonnull [PARAMATTR_Noundef, PARAMATTR_Noundef] v = v := by
    unfold value_attr_nonnull; split <;> simp [attr_is_nonnull]
  have h2 : ∀ w, value_attr_align [PARAMATTR_Noundef, PARAMATTR_Noundef] w = w := fun w => by
    unfold value_attr_align; split <;> first | rfl | (rename_i heq; exact absurd heq (by simp [Vellvm.Utils.ListUtil.find_option, attr_align]))
  have h3 : ∀ w, value_attr_range [PARAMATTR_Noundef, PARAMATTR_Noundef] w = w := fun w => by
    unfold value_attr_range; split <;> first | rfl | (rename_i heq; exact absurd heq (by simp [Vellvm.Utils.ListUtil.find_option, attr_range]))
  have h4 : ∀ w, value_attr_nofpclass [PARAMATTR_Noundef, PARAMATTR_Noundef] t w = w := fun w => by
    unfold value_attr_nofpclass; split <;> first | rfl | (rename_i heq; exact absurd heq (by simp [Vellvm.Utils.ListUtil.find_option, attr_nofpclass]))
  have h5 : Vellvm.Utils.ListUtil.find_option attr_dereferenceable [PARAMATTR_Noundef, PARAMATTR_Noundef] = none := by
    simp [Vellvm.Utils.ListUtil.find_option, attr_dereferenceable]
  simp only [apply_attrs, apply_value_attrs, value_attrs_poison, h1, h2, h3, h4, hv,
    assert_attrs_dereferenceable, h5, List.any_cons, List.any_nil, attr_is_noundef, Bool.not_true,
    Bool.and_false, Bool.false_eq_true, ite_false, EOU_to_itree, ITree.pure_eq, ITree.bind_eq]
  show ITree.bind (Ret v) (fun v => ITree.bind (Ret ()) fun _ => Ret v) = _
  simp only [bind_ret_l]

theorem apply_attrs_noundefOnly {E : Type → Type} [UBE -< E] [FailureE -< E] [MemoryE -< E] [OOME -< E]
    (attrs : List param_attr) (ha : noundefOnly attrs = true)
    (msg : string) (t : dtyp) (v : dvalue) (hv : dvalue_well_defined v = true) :
    (apply_attrs attrs msg t v : itree E dvalue) = Ret v := by
  match attrs, ha with
  | [], _ => exact apply_attrs_nil msg t v
  | [PARAMATTR_Noundef], _ => exact apply_attrs_noundef msg t v hv
  | [PARAMATTR_Noundef, PARAMATTR_Noundef], _ => exact apply_attrs_noundef2 msg t v hv

theorem apply_args_attrs_noundefOnly {E : Type → Type} [UBE -< E] [FailureE -< E] [MemoryE -< E] [OOME -< E]
    (attrss : List (List param_attr)) (h : attrss.all noundefOnly = true) (msg : string)
    (args : List (dtyp × dvalue)) (hv : args.all (fun a => dvalue_well_defined a.2) = true) :
    (apply_args_attrs attrss msg args : itree E _) = Ret args := by
  induction args generalizing attrss with
  | nil => rfl
  | cons a args ih =>
    obtain ⟨t, v⟩ := a
    simp only [List.all_cons, Bool.and_eq_true] at hv
    cases attrss with
    | nil => simp only [apply_args_attrs, apply_attrs_nil, ITree.bind_eq, bind_ret_l, ih [] rfl hv.2, ITree.pure_eq]
    | cons a r =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [apply_args_attrs, apply_attrs_noundefOnly a h.1 _ _ _ hv.1, ITree.bind_eq, bind_ret_l,
        ih r h.2 hv.2, ITree.pure_eq]

end Equiv.Sim.VInstr
