/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Syntax.LLVMAst
import Vellvm.Syntax.CFG

/-!
# Generic transformations of the AST (Rocq: `Vellvm.Syntax.Traversal`)

Two families of classes over the syntax: `Endo T`, an endofunction on `T`, and `TFunctor F`,
the `fmap` of a syntactic construct `F` over its type of types. Each instance is parameterized by
instances for the substructures, so that a local instance overrides the default at any level;
`Endo_id` (priority 100, below the structural instances' 50) makes every unspecified `Endo` the
identity. `TypToDtyp` converts the types of a program with `tfmap (typ_to_dtyp env)`.

The definitions of `Traversal.v` that the closure needs are ported literally, in the source
order. Not in the closure, so not ported: `Endo_typ`, `f_exp`, `endo_metadata`, the `Endo`
instances of the expressions, instructions and modules (`Endo_exp` … `Endo_mcfg`), `Endo_of_sum1`,
`Endo_itree`, `compose`, `TFunctor_tident`, `TFunctor_toplevel_entity`, `TFunctor_modul`, the
lemma `tfmap_list_app` and the examples (`swap_*`, `subst_cfg*`).

Notes on the port:
* `Endo` and `TFunctor` are definitional classes in Rocq (`Class Endo (T : Type) := endo : T -> T`);
  here they are one-field classes, with their methods exported.
* Priorities. Rocq tries the instance of lowest priority first, Lean the one of highest priority:
  Rocq's priority `p` is Lean's `1000 - p` (`50` is `950`, `49` is `951`, `100` is `900`). Among
  instances of the same priority both try the most recent first.
* Instance resolution. Rocq resolves the `TFunctor` of each `tfmap` by higher-order unification
  (`list (metadata U)` is `(fun T => list (metadata T)) U`); Lean does not, so every `tfmap` here
  names its functor `T`, the one Rocq resolved (`ml/extracted/Traversal.ml` shows each). Lean then
  resolves the instance arguments as Rocq did: the local instances (the instance's own arguments)
  first, then the structural instances, then `Endo_id`.
* `ft_exp` recurses through `tfmap` over lists of `(T, exp T)` pairs, by its local function
  `ftexp`, which Rocq's guard checker sees through. Here the recursion is well-founded on
  `sizeOf`; `ftexp` is a `where` function, in the same mutual recursion, and the lemma
  `tfmap_TFunctor_list` (`tfmap` at `TFunctor_list` is `List.map`, by definition) lets Lean's
  well-founded recursion see the list elements' membership.
-/

universe u

namespace Vellvm.Syntax.Traversal

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG

/-! ## Endofunctions (Rocq: `Section Endo`) -/

/-- An endofunction on `T` (Rocq: `Endo`, a definitional class). -/
class Endo (T : Type u) where
  endo : T → T

export Endo (endo)

/-- Rocq: `Endo_list` (priority 50). -/
instance (priority := 950) Endo_list {T : Type} [Endo T] : Endo (List T) where
  endo := List.map endo

/-- Rocq: `Endo_option` (priority 50). -/
instance (priority := 950) Endo_option {T : Type} [Endo T] : Endo (Option T) where
  endo ot := match ot with | none => none | some t => some (endo t)

/-- Rocq: `Endo_prod` (priority 50). -/
instance (priority := 950) Endo_prod {T1 T2 : Type} [Endo T1] [Endo T2] : Endo (T1 × T2) where
  endo | (a, b) => (endo a, endo b)

/-! ### Rocq: `Section Syntax` (none of the closure's instances uses its variable `T`) -/

/-- Rocq: `Endo_ident` (priority 50). -/
instance (priority := 950) Endo_ident [Endo raw_id] : Endo ident where
  endo id :=
    match id with
    | ID_Global rid => ID_Global (endo rid)
    | ID_Local lid => ID_Local (endo lid)

/-- Rocq: `Endo_instr_id` (priority 50). -/
instance (priority := 950) Endo_instr_id [Endo raw_id] : Endo instr_id where
  endo id :=
    match id with
    | IId rid => IId (endo rid)
    | IVoid n => IVoid n

/-- Rocq: `Endo_tint_literal` (priority 50). -/
instance (priority := 950) Endo_tint_literal : Endo tint_literal where
  endo := id

/-- The default endofunction, the identity (Rocq: `Endo_id`, priority 100: the structural
instances and the local ones come first). -/
instance (priority := 900) Endo_id {T : Type} : Endo T where
  endo x := x

/-! ## Functors over the type of types (Rocq: `Section TFunctor`) -/

/-- Rocq: `TFunctor`, a definitional class: `tfmap : forall {U V : Set} (f : U -> V), T U -> T V`
(a duplicate of ExtLib's `Functor`, in Vellvm's words). -/
class TFunctor (T : Type → Type) where
  tfmap : {U V : Type} → (U → V) → T U → T V

export TFunctor (tfmap)

/-! ### Rocq: `Section Generics` -/

/-- Rocq: `TFunctor_list` (priority 50). -/
instance (priority := 950) TFunctor_list : TFunctor List where
  tfmap := List.map

/-- `tfmap` at `TFunctor_list` is `List.map`, by definition: for Lean's well-founded recursion to
see the membership of the elements that `ft_exp` maps over (not part of the port). -/
@[wf_preprocess] theorem tfmap_TFunctor_list {U V : Type} (f : U → V) (l : List U) :
    @tfmap List TFunctor_list U V f l = List.map f l := rfl

/-- Rocq: `TFunctor_list'` (priority 49: before `TFunctor_list`). -/
instance (priority := 951) TFunctor_list' {F : Type → Type} [TFunctor F] :
    TFunctor (fun T => List (F T)) where
  tfmap f := List.map (tfmap (T := F) f)

/-- Rocq: `TFunctor_option` (priority 50). -/
instance (priority := 950) TFunctor_option {F : Type → Type} [TFunctor F] :
    TFunctor (fun T => Option (F T)) where
  tfmap f ot := match ot with | none => none | some t => some (tfmap (T := F) f t)

/-! ### Rocq: `Section Syntax` -/

/-- The size of the second component of a pair is below the pair's (not part of the port). -/
private theorem sizeOf_snd_lt {α β : Type} [SizeOf α] [SizeOf β] (p : α × β) :
    sizeOf p.2 < sizeOf p := by
  cases p; simp_wf; omega

mutual

/-- `tfmap` on expressions: `f` on the types, the `Endo` instances on the identifiers and the
operators (Rocq: `ft_exp`). -/
def ft_exp [Endo raw_id] [Endo ibinop] [Endo icmp] [Endo fbinop] [Endo fcmp] {U V : Type}
    (f : U → V) (e : exp U) : exp V :=
  match e with
  | EXP_Ident id                       => EXP_Ident (endo id)
  | EXP_Integer n                      => EXP_Integer n
  | EXP_Float   f                      => EXP_Float   f
  | EXP_Bool    b                      => EXP_Bool    b
  | EXP_Null                           => EXP_Null
  | EXP_Zero_initializer               => EXP_Zero_initializer
  | EXP_Cstring elts                   => EXP_Cstring (tfmap (T := List) ftexp elts)
  | EXP_Undef                          => EXP_Undef
  | EXP_Poison                         => EXP_Poison
  | EXP_Struct fields                  => EXP_Struct (tfmap (T := List) ftexp fields)
  | EXP_Packed_struct fields           => EXP_Packed_struct (tfmap (T := List) ftexp fields)
  | EXP_Array elts                     => EXP_Array (tfmap (T := List) ftexp elts)
  | EXP_Vector elts                    => EXP_Vector (tfmap (T := List) ftexp elts)
  | OP_IBinop iop t v1 v2              => OP_IBinop (endo iop) (f t) (ft_exp f v1) (ft_exp f v2)
  | OP_ICmp s cmp t v1 v2              => OP_ICmp s (endo cmp) (f t) (ft_exp f v1) (ft_exp f v2)
  | OP_FBinop fop fm t v1 v2           => OP_FBinop (endo fop) fm (f t) (ft_exp f v1) (ft_exp f v2)
  | OP_Fneg flags v                    => OP_Fneg flags (ftexp v)
  | OP_FCmp cmp fm t v1 v2             => OP_FCmp (endo cmp) fm (f t) (ft_exp f v1) (ft_exp f v2)
  | OP_Conversion conv t_from v t_to   => OP_Conversion conv (f t_from) (ft_exp f v) (f t_to)
  | OP_GetElementPtr fl t ptr idxs     =>
      OP_GetElementPtr fl (f t) (ftexp ptr) (tfmap (T := List) ftexp idxs)
  | OP_ExtractElement vec idx          => OP_ExtractElement (ftexp vec) (ftexp idx)
  | OP_InsertElement vec elt idx       => OP_InsertElement (ftexp vec) (ftexp elt) (ftexp idx)
  | OP_ShuffleVector vec1 vec2 idxmask =>
      OP_ShuffleVector (ftexp vec1) (ftexp vec2) (ftexp idxmask)
  | OP_ExtractValue vec idxs           => OP_ExtractValue (ftexp vec) idxs
  | OP_InsertValue vec elt idxs        => OP_InsertValue (ftexp vec) (ftexp elt) idxs
  | OP_Select fm cnd v1 v2             => OP_Select fm (ftexp cnd) (ftexp v1) (ftexp v2)
  | OP_Freeze v                        => OP_Freeze (ftexp v)
  | EXP_Asm sideffect alignstack inteldialect unwind template operand_constraints =>
      EXP_Asm sideffect alignstack inteldialect unwind template operand_constraints
  | EXP_Metadata m => EXP_Metadata (ft_metadata f m)
  | EXP_Splat elt                      => EXP_Splat (ftexp elt)
  | EXP_BlockAddress fn blk            => EXP_BlockAddress (endo fn) (endo blk)
termination_by sizeOf e
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)
where
  /-- Rocq's local function `ftexp` of `ft_exp`. -/
  ftexp (te : U × exp U) : V × exp V := (f te.1, ft_exp f te.2)
  termination_by sizeOf te
  decreasing_by have := sizeOf_snd_lt te; omega

/-- `tfmap` on metadata (Rocq: `ft_metadata`). -/
def ft_metadata [Endo raw_id] [Endo ibinop] [Endo icmp] [Endo fbinop] [Endo fcmp] {U V : Type}
    (f : U → V) (m : metadata U) : metadata V :=
  match m with
  | METADATA_Null => METADATA_Null
  | METADATA_Const tv => METADATA_Const (f tv.1, ft_exp f tv.2)
  | METADATA_Id id => METADATA_Id (endo id)
  | METADATA_Node mds => METADATA_Node (List.map (ft_metadata f) mds)
  | METADATA_Pair md1 md2 => METADATA_Pair (ft_metadata f md1) (ft_metadata f md2)
  | METADATA_Debug ds s => METADATA_Debug ds s
  | METADATA_File_info f => METADATA_File_info f
termination_by sizeOf m
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := sizeOf_snd_lt tv; omega)
      | (have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

end

/-- Rocq: `TFunctor_exp` (priority 50). -/
instance (priority := 950) TFunctor_exp [Endo raw_id] [Endo ibinop] [Endo icmp] [Endo fbinop]
    [Endo fcmp] : TFunctor exp where
  tfmap f := ft_exp f

/-- Rocq: `TFunctor_metadata` (priority 50). Its `TFunctor exp` and `Endo string` are unused, and
`ft_metadata`'s `Endo` of the operators are `Endo_id`. -/
instance (priority := 950) TFunctor_metadata [TFunctor exp] [Endo raw_id] [Endo string] :
    TFunctor metadata where
  tfmap f := ft_metadata f

/-- Rocq: `TFunctor_texp` (priority 50). -/
instance (priority := 950) TFunctor_texp [TFunctor exp] : TFunctor texp where
  tfmap f te := match te with | (t, e) => (f t, tfmap (T := exp) f e)

/-- Rocq: `TFunctor_cmpxchg` (priority 50). -/
instance (priority := 950) TFunctor_cmpxchg [Endo Bool] [Endo icmp] [Endo int_ast] [Endo string]
    [Endo ordering] [TFunctor texp] : TFunctor cmpxchg where
  tfmap f c :=
    mk_cmpxchg
      (endo (c_weak c))
      (endo (c_volatile c))
      (tfmap (T := texp) f (c_ptr c))
      (tfmap (T := texp) f (c_cmp c))
      (tfmap (T := texp) f (c_new c))
      (endo (c_syncscope c))
      (endo (c_success_ordering c))
      (endo (c_failure_ordering c))
      (endo (c_align c))

/-- Rocq: `TFunctor_atomicrmw` (priority 50). -/
instance (priority := 950) TFunctor_atomicrmw [Endo Bool] [Endo atomic_rmw_operation]
    [Endo string] [Endo ordering] [Endo int_ast] [TFunctor texp] : TFunctor atomicrmw where
  tfmap f a :=
    mk_atomicrmw
      (endo (a_volatile a))
      (endo (a_operation a))
      (tfmap (T := texp) f (a_ptr a))
      (tfmap (T := texp) f (a_val a))
      (endo (a_syncscope a))
      (endo (a_ordering a))
      (endo (a_align a))

/-- Rocq: `TFunctor_landingpad_clause` (priority 50). -/
instance (priority := 950) TFunctor_landingpad_clause [TFunctor exp] :
    TFunctor landingpad_clause where
  tfmap f c :=
    match c with
    | CATCH v => CATCH (tfmap (T := texp) f v)
    | FILTER v => FILTER (tfmap (T := texp) f v)

/-- Rocq: `TFunctor_operand` (priority 50). -/
instance (priority := 950) TFunctor_operand [TFunctor exp] : TFunctor operand where
  tfmap f op :=
    match op with
    | SSA_value t => SSA_value (tfmap (T := texp) f t)
    | Metadata_string m => Metadata_string (tfmap (T := metadata) f m)

/-- Rocq: `TFunctor_operand_bundle` (priority 50). -/
instance (priority := 950) TFunctor_operand_bundle [TFunctor exp] : TFunctor operand_bundle where
  tfmap f ob :=
    mk_operand_bundle (ob_tag ob) (tfmap (T := fun T => List (operand T)) f (ob_ops ob))

/-- Rocq: `TFunctor_instr` (priority 50). -/
instance (priority := 950) TFunctor_instr [TFunctor exp] [TFunctor annotation] :
    TFunctor instr where
  tfmap f ins :=
    match ins with
    | INSTR_Comment s => INSTR_Comment s
    | INSTR_Op op => INSTR_Op (tfmap (T := exp) f op)
    | INSTR_Call fn args atts obs =>
        INSTR_Call (tfmap (T := texp) f fn)
                   (List.map (fun (te, a) => (tfmap (T := texp) f te, a)) args)
                   (tfmap (T := fun T => List (annotation T)) f atts)
                   (tfmap (T := fun T => List (operand_bundle T)) f obs)
    | INSTR_Alloca t atts => INSTR_Alloca (f t) (tfmap (T := fun T => List (annotation T)) f atts)
    | INSTR_Load  t ptr atts =>
        INSTR_Load (f t) (tfmap (T := texp) f ptr)
          (tfmap (T := fun T => List (annotation T)) f atts)
    | INSTR_Store val ptr atts =>
        INSTR_Store (tfmap (T := texp) f val) (tfmap (T := texp) f ptr)
          (tfmap (T := fun T => List (annotation T)) f atts)
    | INSTR_Fence syncscope o => INSTR_Fence syncscope o
    | INSTR_AtomicCmpXchg c => INSTR_AtomicCmpXchg (tfmap (T := cmpxchg) f c)
    | INSTR_AtomicRMW a => INSTR_AtomicRMW (tfmap (T := atomicrmw) f a)
    | INSTR_VAArg va t => INSTR_VAArg (tfmap (T := texp) f va) (f t)
    | INSTR_LandingPad t b cs =>
        INSTR_LandingPad (f t) b (tfmap (T := fun T => List (landingpad_clause T)) f cs)

/-- Rocq: `TFunctor_terminator` (priority 50). -/
instance (priority := 950) TFunctor_terminator [Endo tint_literal] [Endo raw_id] [TFunctor exp]
    [TFunctor annotation] : TFunctor terminator where
  tfmap f trm :=
    match trm with
    | TERM_Ret  v => TERM_Ret (tfmap (T := texp) f v)
    | TERM_Ret_void => TERM_Ret_void
    | TERM_Br v br1 br2 => TERM_Br (tfmap (T := texp) f v) (endo br1) (endo br2)
    | TERM_Br_1 br => TERM_Br_1 (endo br)
    | TERM_Switch v default_dest brs =>
        TERM_Switch (tfmap (T := texp) f v) (endo default_dest) (endo brs)
    | TERM_IndirectBr v brs fn => TERM_IndirectBr (tfmap (T := texp) f v) (endo brs) (endo fn)
    | TERM_Resume v => TERM_Resume (tfmap (T := texp) f v)
    | TERM_Invoke fnptrval args to_label unwind_label atts obs =>
        TERM_Invoke
                    (tfmap (T := texp) f fnptrval)
                    (List.map (fun (te, a) => (tfmap (T := texp) f te, a)) args)
                    (endo to_label) (endo unwind_label)
                    (tfmap (T := fun T => List (annotation T)) f atts)
                    (tfmap (T := fun T => List (operand_bundle T)) f obs)
    | TERM_Unreachable => TERM_Unreachable

/-- Rocq: `TFunctor_phi` (priority 50). -/
instance (priority := 950) TFunctor_phi [Endo raw_id] [TFunctor exp] : TFunctor phi where
  tfmap f p :=
    match p with
    | Phi fm t args =>
      Phi fm (f t) (tfmap (T := List) (fun (id, e) => (endo id, tfmap (T := exp) f e)) args)

/-- Rocq: `TFunctor_code` (priority 50). -/
instance (priority := 950) TFunctor_code [Endo raw_id] [TFunctor instr] [TFunctor metadata] :
    TFunctor code where
  tfmap f :=
    tfmap (T := List) (fun ((id, i), l) =>
      ((endo id, tfmap (T := instr) f i), tfmap (T := fun T => List (metadata T)) f l))

/-- Rocq: `TFunctor_block` (priority 50). -/
instance (priority := 950) TFunctor_block [Endo raw_id] [TFunctor instr] [TFunctor terminator]
    [TFunctor phi] [TFunctor metadata] : TFunctor block where
  tfmap f b :=
    mk_block (endo (blk_id b))
             (tfmap (T := List) (fun ((id, phi), md) =>
                ((endo id, tfmap (T := LLVMAst.phi) f phi), tfmap (T := fun T => List (metadata T)) f md))
                (blk_phis b))
             (tfmap (T := code) f (blk_code b))
             ((fun ((id, t), md) =>
                ((endo id, tfmap (T := terminator) f t),
                 tfmap (T := fun T => List (metadata T)) f md)) (blk_term b))
             (blk_comments b)

/-- Rocq: `TFunctor_annotation` (priority 50). -/
instance (priority := 950) TFunctor_annotation [TFunctor exp] [Endo raw_id] [TFunctor metadata]
    [Endo param_attr] : TFunctor annotation where
  tfmap f a :=
    match a with
    | ANN_linkage l => ANN_linkage l
    | ANN_preemption_specifier p => ANN_preemption_specifier p
    | ANN_visibility v => ANN_visibility v
    | ANN_dll_storage d => ANN_dll_storage d
    | ANN_thread_local_storage t => ANN_thread_local_storage t
    | ANN_unnamed_addr u => ANN_unnamed_addr u
    | ANN_addrspace n => ANN_addrspace n
    | ANN_section s => ANN_section s
    | ANN_partition s => ANN_partition s
    | ANN_comdat l => ANN_comdat l
    | ANN_align n => ANN_align n
    | ANN_no_sanitize => ANN_no_sanitize
    | ANN_no_sanitize_address => ANN_no_sanitize_address
    | ANN_no_sanitize_hwaddress => ANN_no_sanitize_hwaddress
    | ANN_sanitize_address_dyninit => ANN_sanitize_address_dyninit
    | ANN_metadata l => ANN_metadata (tfmap (T := fun T => List (metadata T)) f l)
    | ANN_cconv c => ANN_cconv c
    | ANN_gc s => ANN_gc s
    | ANN_prefix t => ANN_prefix (tfmap (T := texp) f t)
    | ANN_prologue t => ANN_prologue (tfmap (T := texp) f t)
    | ANN_personality t => ANN_personality (tfmap (T := texp) f t)
    | ANN_inalloca => ANN_inalloca
    | ANN_num_elements t => ANN_num_elements (tfmap (T := texp) f t)
    | ANN_volatile => ANN_volatile
    | ANN_tail t => ANN_tail t
    | ANN_fast_math_flag f => ANN_fast_math_flag f
    | ANN_ret_attribute p => ANN_ret_attribute (endo p)
    | ANN_fun_attribute a => ANN_fun_attribute (endo a)
    | ANN_atomic => ANN_atomic
    | ANN_syncscope s => ANN_syncscope s
    | ANN_ordering o => ANN_ordering o

/-- Rocq: `TFunctor_global` (priority 50). Its `Endo int_ast` is unused. -/
instance (priority := 950) TFunctor_global [Endo raw_id] [Endo Bool] [Endo int_ast] [TFunctor exp]
    [TFunctor metadata] : TFunctor global where
  tfmap f g :=
    mk_global
      (endo (g_ident g))
      (f (g_typ g))
      (endo (g_constant g))
      (tfmap (T := fun T => Option (exp T)) f (g_exp g))
      (endo (g_externally_initialized g))
      (endo (g_alias g))
      (tfmap (T := fun T => List (annotation T)) f (g_annotations g))

/-- Rocq: `TFunctor_declaration` (priority 50). Its `Endo function_id` is the `Endo raw_id` of the
annotations; its `Endo string`, `Endo int_ast`, `Endo linkage`, `Endo visibility`,
`Endo dll_storage` and `Endo cconv` are unused. -/
instance (priority := 950) TFunctor_declaration [Endo function_id] [Endo string] [Endo int_ast]
    [Endo param_attr] [Endo linkage] [Endo visibility] [Endo dll_storage] [Endo cconv]
    [Endo fn_attr] [TFunctor exp] [TFunctor metadata] : TFunctor declaration where
  tfmap f d :=
    mk_declaration
      (endo (dc_name d))
      (f (dc_type d))
      (endo (dc_param_attrs d))
      (endo (dc_attrs d))
      (tfmap (T := fun T => List (annotation T)) f (dc_annotations d))

/-- Rocq: `TFunctor_definition` (priority 50). -/
instance (priority := 950) TFunctor_definition {FnBody : Type → Type} [TFunctor declaration]
    [Endo raw_id] [TFunctor FnBody] : TFunctor (fun T => definition T (FnBody T)) where
  tfmap f d :=
    mk_definition (tfmap (T := declaration) f (df_prototype d))
                  (endo (df_args d))
                  (tfmap (T := FnBody) f (df_instrs d))

/-- Rocq: `TFunctor_cfg` (priority 50). -/
instance (priority := 950) TFunctor_cfg [Endo raw_id] [TFunctor block] : TFunctor cfg where
  tfmap f p :=
    mkCFG (endo (init p))
          (tfmap (T := fun T => List (block T)) f (blks p))
          (endo (args p))

/-- Rocq: `TFunctor_mcfg` (priority 50). Its `TFunctor FnBody` is unused (the definitions are
mapped by the `TFunctor` of definitions). -/
instance (priority := 950) TFunctor_mcfg {FnBody : Type → Type} [TFunctor FnBody] [Endo string]
    [Endo raw_id] [TFunctor global] [TFunctor declaration]
    [TFunctor (fun T => definition T (FnBody T))] : TFunctor (fun T => modul T (FnBody T)) where
  tfmap f p :=
    mk_modul (endo (m_name p))
             (endo (m_target p))
             (endo (m_datalayout p))
             (tfmap (T := List) (fun (id, t) => (id, f t)) (m_type_defs p))
             (tfmap (T := fun T => List (global T)) f (m_globals p))
             (tfmap (T := fun T => List (declaration T)) f (m_declarations p))
             (tfmap (T := fun T => List (definition T (FnBody T))) f (m_definitions p))

end Vellvm.Syntax.Traversal
