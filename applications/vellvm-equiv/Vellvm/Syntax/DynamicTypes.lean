/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Syntax.LLVMAst
import Vellvm.Utils.ListUtil

/-!
# Dynamic types (Rocq: `Vellvm.Syntax.DynamicTypes`)

The types that the semantics computes with: pointer types forget their pointee and type variables
are resolved (the conversion from `typ` is `TypToDtyp`). Ported literally.

`dtyp` is a nested inductive type, so Lean cannot derive its `DecidableEq`; `dtyp_eq_dec` is
written by hand, as in Rocq. Rocq's structural recursions through lists of `dtyp`
(`dtyp_measure` through `map`, `NO_VOID` through `FORALL`) are well-founded on `sizeOf` here.
-/

namespace Vellvm.Syntax.DynamicTypes

open Vellvm.Syntax.LLVMAst Vellvm.Utils.ListUtil

inductive dtyp_base : Type where
  | DTYPE_I (sz : positive)
  | DTYPE_Iptr
  | DTYPE_Pointer
  | DTYPE_Void
  | DTYPE_FP (fp : floating_point_variant)
  | DTYPE_Label
  | DTYPE_Token
  | DTYPE_Metadata
  | DTYPE_X86_mmx
  | DTYPE_Opaque
  | DTYPE_B (sz : positive)
  deriving DecidableEq, Inhabited, Repr

export dtyp_base (DTYPE_I DTYPE_Iptr DTYPE_Pointer DTYPE_Void DTYPE_FP DTYPE_Label DTYPE_Token
  DTYPE_Metadata DTYPE_X86_mmx DTYPE_Opaque DTYPE_B)

inductive dtyp : Type where
  | DTYPE_Base (dt : dtyp_base)
  | DTYPE_Struct (packed : Bool) (fields : List dtyp)
  | DTYPE_Array (vector : Bool) (sz : N) (t : dtyp)
  deriving Inhabited, Repr

export dtyp (DTYPE_Base DTYPE_Struct DTYPE_Array)

/-- Rocq: `Coercion DTYPE_Base : dtyp_base >-> dtyp`. -/
instance : Coe dtyp_base dtyp := ⟨DTYPE_Base⟩

/-- Rocq proves it by `repeat decide equality`; the derived decision procedure. -/
def dtyp_base_eq_dec (t1 t2 : dtyp_base) : Decidable (t1 = t2) :=
  decEq t1 t2

mutual

def dtyp_eq_dec (t1 t2 : dtyp) : Decidable (t1 = t2) :=
  match t1, t2 with
  | DTYPE_Base t1, DTYPE_Base t2 =>
    match dtyp_base_eq_dec t1 t2 with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (dtyp.DTYPE_Base.inj e))
  | DTYPE_Struct p l, DTYPE_Struct p' l' =>
    match decEq p p' with
    | isTrue hp =>
      match dtyp_list_eq_dec l l' with
      | isTrue hl => isTrue (hp ▸ hl ▸ rfl)
      | isFalse hl => isFalse (fun e => hl (dtyp.DTYPE_Struct.inj e).2)
    | isFalse hp => isFalse (fun e => hp (dtyp.DTYPE_Struct.inj e).1)
  | DTYPE_Array v n t, DTYPE_Array v' n' t' =>
    match decEq v v' with
    | isTrue hv =>
      match decEq n n' with
      | isTrue hn =>
        match dtyp_eq_dec t t' with
        | isTrue ht => isTrue (hv ▸ hn ▸ ht ▸ rfl)
        | isFalse ht => isFalse (fun e => ht (dtyp.DTYPE_Array.inj e).2.2)
      | isFalse hn => isFalse (fun e => hn (dtyp.DTYPE_Array.inj e).2.1)
    | isFalse hv => isFalse (fun e => hv (dtyp.DTYPE_Array.inj e).1)
  | DTYPE_Base _, DTYPE_Struct _ _ => isFalse nofun
  | DTYPE_Base _, DTYPE_Array _ _ _ => isFalse nofun
  | DTYPE_Struct _ _, DTYPE_Base _ => isFalse nofun
  | DTYPE_Struct _ _, DTYPE_Array _ _ _ => isFalse nofun
  | DTYPE_Array _ _ _, DTYPE_Base _ => isFalse nofun
  | DTYPE_Array _ _ _, DTYPE_Struct _ _ => isFalse nofun

/-- Rocq's `list_eq_dec dtyp_eq_dec` (the `lsteq_dec` of `dtyp_eq_dec`), inlined: Lean's
structural recursion needs it in the same block. -/
def dtyp_list_eq_dec (l1 l2 : List dtyp) : Decidable (l1 = l2) :=
  match l1, l2 with
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | x :: l1, y :: l2 =>
    match dtyp_eq_dec x y with
    | isTrue hx =>
      match dtyp_list_eq_dec l1 l2 with
      | isTrue hl => isTrue (hx ▸ hl ▸ rfl)
      | isFalse hl => isFalse (fun e => hl (List.cons.inj e).2)
    | isFalse hx => isFalse (fun e => hx (List.cons.inj e).1)

end

instance : DecidableEq dtyp := dtyp_eq_dec

def dtyp_base_eqb (dt1 dt2 : dtyp_base) : Bool :=
  match dtyp_base_eq_dec dt1 dt2 with
  | isTrue _ => true
  | isFalse _ => false

def dtyp_eqb (dt1 dt2 : dtyp) : Bool :=
  match dtyp_eq_dec dt1 dt2 with
  | isTrue _ => true
  | isFalse _ => false

def vector_dtyp_base (dt : dtyp_base) : Prop :=
  match dt with
  | DTYPE_I _
  | DTYPE_Iptr
  | DTYPE_Pointer
  | DTYPE_FP _
  | DTYPE_B _ => True
  | _ => False

/-- Rocq proves it (`Qed`) by `destruct t; simpl; auto`; extraction keeps its computational
content, which this is. -/
def vector_dtyp_base_dec (t : dtyp_base) : Decidable (vector_dtyp_base t) :=
  match t with
  | DTYPE_I _ => isTrue trivial
  | DTYPE_Iptr => isTrue trivial
  | DTYPE_Pointer => isTrue trivial
  | DTYPE_Void => isFalse id
  | DTYPE_FP _ => isTrue trivial
  | DTYPE_Label => isFalse id
  | DTYPE_Token => isFalse id
  | DTYPE_Metadata => isFalse id
  | DTYPE_X86_mmx => isFalse id
  | DTYPE_Opaque => isFalse id
  | DTYPE_B _ => isTrue trivial

/-- Rocq: `dtyp_measure` (not in the closure). Rocq's `list_sum l` is `fold_right plus 0 l`,
written out. -/
def dtyp_measure (t : dtyp) : Nat :=
  match t with
  | DTYPE_Base _ => 1
  | DTYPE_Struct _ fields => Nat.succ (Nat.succ (List.foldr Nat.add 0 (List.map dtyp_measure fields)))
  | DTYPE_Array _ _ t => Nat.succ (Nat.succ (dtyp_measure t))
termination_by sizeOf t

def NO_VOID_base (dt : dtyp_base) : Prop :=
  match dt with
  | DTYPE_Void => False
  | _ => True

/-- No `void` in the type (Rocq: `NO_VOID`). Rocq's `FORALL NO_VOID dts` is written out as its
definition, `fold_right (fun x b => NO_VOID x /\ b) True dts`, for Lean to see the recursion
(`NO_VOID_Struct` states the equation). -/
def NO_VOID (dt : dtyp) : Prop :=
  match dt with
  | DTYPE_Base dt => NO_VOID_base dt
  | DTYPE_Struct _ dts => List.foldr (fun x b => NO_VOID x ∧ b) True dts
  | DTYPE_Array _ _ t => NO_VOID t
termination_by sizeOf dt

/-- Rocq's `NO_VOID (DTYPE_Struct p dts) = FORALL NO_VOID dts`, by definition (not part of the
port). -/
theorem NO_VOID_Struct (p : Bool) (dts : List dtyp) :
    NO_VOID (DTYPE_Struct p dts) = FORALL NO_VOID dts := by
  rw [NO_VOID]; rfl

/-- Rocq proves it (`Qed`) by `destruct dt; simpl; auto`; extraction keeps its computational
content, which this is. -/
def NO_VOID_base_dec (dt : dtyp_base) : Decidable (NO_VOID_base dt) :=
  match dt with
  | DTYPE_I _ => isTrue trivial
  | DTYPE_Iptr => isTrue trivial
  | DTYPE_Pointer => isTrue trivial
  | DTYPE_Void => isFalse id
  | DTYPE_FP _ => isTrue trivial
  | DTYPE_Label => isTrue trivial
  | DTYPE_Token => isTrue trivial
  | DTYPE_Metadata => isTrue trivial
  | DTYPE_X86_mmx => isTrue trivial
  | DTYPE_Opaque => isTrue trivial
  | DTYPE_B _ => isTrue trivial

mutual

/-- Rocq: `NO_VOID_dec`, proved with `Qed` by induction with `dtyp_rec`; its computational content,
which the extraction keeps: on a structure, `FORALL_dec` over the fields, where `dtyp_rec`'s
hypothesis for a field `u` locates `u` in the list again (`NO_VOID_dec_fields`). The casts are
those of the unfolding of `NO_VOID`. -/
def NO_VOID_dec (dt : dtyp) : Decidable (NO_VOID dt) :=
  match dt with
  | DTYPE_Base dt => by rw [NO_VOID]; exact NO_VOID_base_dec dt
  | DTYPE_Struct _ fields => by
      rw [NO_VOID_Struct]
      exact FORALL_dec NO_VOID fields (fun u Hin => NO_VOID_dec_fields fields u Hin)
  | DTYPE_Array _ _ t => by rw [NO_VOID]; exact NO_VOID_dec t
termination_by sizeOf dt
decreasing_by all_goals (simp_wf; try omega)

/-- The hypothesis that Rocq's `dtyp_rec` gives `NO_VOID_dec` for a field `u` of a structure (the
`fix IHfields` of `dtyp_rec`): walk the fields with `In_cons_dec dtyp_eq_dec` to the first one
equal to `u`, and decide it. -/
def NO_VOID_dec_fields : (fields : List dtyp) → (u : dtyp) → u ∈ fields → Decidable (NO_VOID u)
  | [], _, H => absurd H List.not_mem_nil
  | d :: l, u, Hin =>
    match In_cons_dec u d l dtyp_eq_dec Hin with
    | .inl e => e ▸ NO_VOID_dec d
    | .inr i => NO_VOID_dec_fields l u i
termination_by fields => sizeOf fields
decreasing_by all_goals (simp_wf; try omega)

end

end Vellvm.Syntax.DynamicTypes
