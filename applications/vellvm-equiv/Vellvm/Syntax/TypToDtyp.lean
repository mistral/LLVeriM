/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Syntax.LLVMAst
import Vellvm.Syntax.AstLib
import Vellvm.Syntax.CFG
import Vellvm.Syntax.Traversal
import Vellvm.Syntax.DynamicTypes
import Vellvm.Utils.ListUtil

/-!
# From static to dynamic types (Rocq: `Vellvm.Syntax.TypToDtyp`)

`typ_to_dtyp env t` converts the type `t` to a dynamic type, inlining the named types of `env`
(a module's `m_type_defs`) and forgetting the pointee of pointers; `convert_types` converts every
type of a program (`tfmap (typ_to_dtyp env)`, `Traversal`). Ported literally: `remove_key`,
`typ_to_dtyp_base_option`, `typ_to_dtyp`, the class `ConvertTyp` and its instances,
`convert_types`, `convert_types_closed_exp`.

Notes on the port:
* Rocq's `Program Fixpoint`s are well-founded: `typ_to_dtyp_base_option` on `length env`,
  `typ_to_dtyp` on `(length env, t)` ordered by `lex_ord lt typ_order`. Here they are well-founded
  on `env.length` and on `(env.length, t)` (lexicographic, the type by `sizeOf`); Rocq's workers
  over the packed arguments (`typ_to_dtyp_base_option_func`, `typ_to_dtyp_func`) are Lean's own.
  The proof of decrease is Rocq's: the binding found by `find` is in `env`, and `remove_key`
  removes it (`remove_key_in`).
* `find (fun a => Ident.eq_dec id (fst a)) env` coerces the `sumbool` to a `bool`
  (`proj_sumbool`): it is `List.find? (fun a => decide (id = a.1))` with the instance
  `Ident.eq_dec`. `if vector_dtyp_base_dec dt then … else …` is a `match`.
* The instances `ConvertTyp_exp`, …, `ConvertTyp_list` are `tfmap (typ_to_dtyp env)` with the
  `TFunctor` instances of `Traversal`. Rocq finds the functor of each `tfmap` by unification with
  the instance's type; Lean does not, so each names it (`tfmap (T := exp)`, …). Lean then resolves
  the `TFunctor` and `Endo` instances as Rocq did (`ml/extracted/TypToDtyp.ml`): the structural
  ones, and `Endo_id` for every `Endo` but `Endo_tint_literal` (the instance trees are the same,
  checked in pre-order). `ConvertTyp_mcfg`'s instance is larger than Lean's default bound on the
  size of instances (`synthInstance.maxSize`).
* `convert_typ env x` resolves its `ConvertTyp` instance from the type of `x`; Lean's higher-order
  unification would not, so `convert_types` and `convert_types_closed_exp` name the class
  argument (`F := mcfg`, `F := exp`).
* The relation `typ_order` and the lemmas are not ported.
-/

universe u v

namespace Vellvm.Syntax.TypToDtyp

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.AstLib Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
  Vellvm.Syntax.DynamicTypes Vellvm.Utils.ListUtil

/-- Remove the first binding of `a` (Rocq: `remove_key`). -/
def remove_key {A : Type u} {B : Type v} (eq_dec : ∀ x y : A, Decidable (x = y)) (a : A)
    (l : List (A × B)) : List (A × B) :=
  match l with
  | [] => []
  | (h, b) :: t =>
    match eq_dec a h with
    | isTrue _ => t
    | isFalse _ => (h, b) :: remove_key eq_dec a t

/-- Rocq: `remove_key_in` (a lemma, for the termination of the conversions). -/
theorem remove_key_in {A : Type u} {B : Type v} (a : A) (b : B)
    (eq_dec : ∀ x y : A, Decidable (x = y)) (l : List (A × B)) (H : (a, b) ∈ l) :
    (remove_key eq_dec a l).length < l.length := by
  induction l with
  | nil => exact absurd H List.not_mem_nil
  | cons p t ih =>
    obtain ⟨h, b'⟩ := p
    unfold remove_key
    cases eq_dec a h with
    | isTrue _ => simp
    | isFalse ne =>
      simp only [List.length_cons]
      have : (a, b) ∈ t := by
        cases List.mem_cons.mp H with
        | inl e => exact absurd (congrArg Prod.fst e) ne
        | inr i => exact i
      have := ih this
      omega

/-- The obligation of Rocq's `Next Obligation`s: removing the binding that `find` found makes the
environment shorter (not part of the port). -/
private theorem find_remove_key_lt {B : Type} (id : ident) (env : List (ident × B)) (x : ident)
    (t : B) (h : List.find? (fun a => @decide (id = a.1) (Ident.eq_dec id a.1)) env = some (x, t)) :
    (remove_key Ident.eq_dec id env).length < env.length := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  have e : id = x := @of_decide_eq_true (id = x) (Ident.eq_dec id x) hp
  subst e
  exact remove_key_in id t Ident.eq_dec env hm

/-- The dynamic type of a type that is not an aggregate, if it is one; named types are looked up
in `env`, which loses the binding (Rocq: `typ_to_dtyp_base_option`). -/
def typ_to_dtyp_base_option (env : List (ident × typ)) (t : typ) : Option dtyp_base :=
  match t with
  | TYPE_Function _ _ _ => some DTYPE_Pointer
  | TYPE_Identified id =>
    let opt := List.find? (fun a => @decide (id = a.1) (Ident.eq_dec id a.1)) env
    match _h : opt with
    | none => none
    | some (_, t) => typ_to_dtyp_base_option (remove_key Ident.eq_dec id env) t
  | TYPE_I sz => some (DTYPE_I sz)
  | TYPE_B sz => some (DTYPE_B sz)
  | TYPE_Iptr => some DTYPE_Iptr
  | TYPE_Pointer _ => some DTYPE_Pointer
  | TYPE_Label => some DTYPE_Label
  | TYPE_Token => some DTYPE_Token
  | TYPE_Void => some DTYPE_Void
  | TYPE_FP fp => some (DTYPE_FP fp)
  | TYPE_Metadata => some DTYPE_Metadata
  | TYPE_X86_mmx => some DTYPE_X86_mmx
  | TYPE_Opaque => some DTYPE_Opaque
  | TYPE_Array _ _ => none
  | TYPE_Struct _ => none
  | TYPE_Vector _ _ => none
  | TYPE_Packed_struct _ => none
termination_by env.length
decreasing_by exact find_remove_key_lt _ _ _ _ _h

/-- The dynamic type of a type (Rocq: `typ_to_dtyp`). -/
def typ_to_dtyp (env : List (ident × typ)) (t : typ) : dtyp :=
  match typ_to_dtyp_base_option env t with
  | some dt => DTYPE_Base dt
  | none =>
    match t with
    | TYPE_Array sz t =>
      let nt := typ_to_dtyp env t
      DTYPE_Array false sz nt

    | TYPE_Struct fields =>
      let nfields := map_In fields (fun t _ => typ_to_dtyp env t)
      DTYPE_Struct false nfields

    | TYPE_Packed_struct fields =>
      let nfields := map_In fields (fun t _ => typ_to_dtyp env t)
      DTYPE_Struct true nfields

    | TYPE_Vector sz t =>
      match typ_to_dtyp_base_option env t with
      | some dt =>
        match vector_dtyp_base_dec dt with
        | isTrue _ => DTYPE_Array true sz (DTYPE_Base dt)
        | isFalse _ => DTYPE_Base DTYPE_Void
      | none => DTYPE_Base DTYPE_Void
    | TYPE_Identified id =>
      let opt := List.find? (fun a => @decide (id = a.1) (Ident.eq_dec id a.1)) env
      match _h : opt with
      | none => DTYPE_Base DTYPE_Void
      | some (_, t) => typ_to_dtyp (remove_key Ident.eq_dec id env) t
    -- These cases cannot happen
    | TYPE_Function _ _ _ => DTYPE_Base DTYPE_Void
    | TYPE_I _ => DTYPE_Base DTYPE_Void
    | TYPE_B _ => DTYPE_Base DTYPE_Void
    | TYPE_Iptr => DTYPE_Base DTYPE_Void
    | TYPE_Pointer _ => DTYPE_Base DTYPE_Void
    | TYPE_Label => DTYPE_Base DTYPE_Void
    | TYPE_Token => DTYPE_Base DTYPE_Void
    | TYPE_Void => DTYPE_Base DTYPE_Void
    | TYPE_FP _ => DTYPE_Base DTYPE_Void
    | TYPE_Metadata => DTYPE_Base DTYPE_Void
    | TYPE_X86_mmx => DTYPE_Base DTYPE_Void
    | TYPE_Opaque => DTYPE_Base DTYPE_Void
termination_by (env.length, t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; exact find_remove_key_lt _ _ _ _ _h)
    | (apply Prod.Lex.right; simp_wf; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
    | (apply Prod.Lex.right; simp_wf; omega)

/-! ## Conversion of syntactic components (Rocq: `Section ConvertTyp`) -/

/-- Conversion of the types of a syntactic component (Rocq: `ConvertTyp`, a definitional class:
`convert_typ : list (ident * typ) -> F typ -> F dtyp`). -/
class ConvertTyp (F : Type → Type) where
  convert_typ : List (ident × typ) → F typ → F dtyp

export ConvertTyp (convert_typ)

/-- Rocq: `ConvertTyp_exp`. -/
instance ConvertTyp_exp : ConvertTyp exp where
  convert_typ env := tfmap (T := exp) (typ_to_dtyp env)

/-- Rocq: `ConvertTyp_instr`. -/
instance ConvertTyp_instr : ConvertTyp instr where
  convert_typ env := tfmap (T := instr) (typ_to_dtyp env)

/-- Rocq: `ConvertTyp_term`. -/
instance ConvertTyp_term : ConvertTyp terminator where
  convert_typ env := tfmap (T := terminator) (typ_to_dtyp env)

/-- Rocq: `ConvertTyp_code`. -/
instance ConvertTyp_code : ConvertTyp code where
  convert_typ env := tfmap (T := code) (typ_to_dtyp env)

/-- Rocq: `ConvertTyp_phi`. -/
instance ConvertTyp_phi : ConvertTyp phi where
  convert_typ env := tfmap (T := phi) (typ_to_dtyp env)

/-- Rocq: `ConvertTyp_block`. -/
instance ConvertTyp_block : ConvertTyp block where
  convert_typ env := tfmap (T := block) (typ_to_dtyp env)

/-- Rocq: `ConvertTyp_declaration`. -/
instance ConvertTyp_declaration : ConvertTyp declaration where
  convert_typ env := tfmap (T := declaration) (typ_to_dtyp env)

/-- Rocq: `ConvertTyp_cfg`. -/
instance ConvertTyp_cfg : ConvertTyp cfg where
  convert_typ env := tfmap (T := cfg) (typ_to_dtyp env)

-- The `TFunctor` instance is a term larger than Lean's default bound on the size of instances.
set_option synthInstance.maxSize 1024 in
/-- Rocq: `ConvertTyp_mcfg`. -/
instance ConvertTyp_mcfg : ConvertTyp mcfg where
  convert_typ env := tfmap (T := mcfg) (typ_to_dtyp env)

/-- Rocq: `ConvertTyp_list`. -/
instance ConvertTyp_list {A : Type → Type} [TFunctor A] : ConvertTyp (fun T => List (A T)) where
  convert_typ env := tfmap (T := fun T => List (A T)) (typ_to_dtyp env)

/-! ## Conversion to dynamic types -/

/-- Convert the types of a program, in the environment of its named types (Rocq:
`convert_types`). -/
def convert_types (CFG : mcfg typ) : mcfg dtyp :=
  convert_typ (F := mcfg) (m_type_defs CFG) CFG

/-- Convert the types of an expression in the empty environment (Rocq:
`convert_types_closed_exp`, "useful for the testing infrastructure"). -/
def convert_types_closed_exp (e : exp typ) : exp dtyp :=
  convert_typ (F := exp) [] e

end Vellvm.Syntax.TypToDtyp
