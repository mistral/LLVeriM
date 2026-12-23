/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Syntax.LLVMAst
import Vellvm.Syntax.RawIdMaps
import Vellvm.Utils.IntMaps

/-!
# Module-level references (Rocq: `Vellvm.Syntax.ModuleRefs`)

A module names metadata nodes (`!1 = !{i64 8}`) and attribute groups (`attributes #0 = { … }`)
and refers to them by number; `resolve_module_refs` replaces the references by what they name
(one level, in the metadata of instructions, phis and terminators; in the function attributes of
declarations, definitions, calls and invokes), and appends the parameter and return attributes of
a direct callee's declaration to those of the call site. Ported literally, in the source order,
with Rocq's section variable `T : Set` an implicit `T : Type`.

`fold_left f l a` is `List.foldl f a l`; the pattern-matching `fun '(id, p, md) => …` matches
`((id, p), md)`.
-/

namespace Vellvm.Syntax.ModuleRefs

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.RawIdMaps Vellvm.Utils.IntMaps

section ModuleRefs

variable {T : Type}

/-- The numbered metadata nodes of a module (Rocq: `metadata_defs`). -/
def metadata_defs (tles : toplevel_entities T (block T × List (block T))) :
    IntMap (metadata T) :=
  List.foldl (fun m tle =>
                match tle with
                | TLE_Metadata (METADATA_Id (Anon n)) _ md => Vellvm.Utils.IntMaps.add n md m
                | _ => m) Vellvm.Utils.IntMaps.empty tles

/-- The attribute groups of a module (Rocq: `attribute_groups`). -/
def attribute_groups (tles : toplevel_entities T (block T × List (block T))) :
    IntMap (List fn_attr) :=
  List.foldl (fun m tle =>
                match tle with
                | TLE_Attribute_group n attrs => Vellvm.Utils.IntMaps.add n attrs m
                | _ => m) Vellvm.Utils.IntMaps.empty tles

/-! ## Metadata -/

/-- Instruction metadata is a list of `kind value` pairs: a value `!N` becomes the node `!N`
names (Rocq: `resolve_metadata`). -/
def resolve_metadata (defs : IntMap (metadata T)) (md : metadata T) : metadata T :=
  match md with
  | METADATA_Pair kind (METADATA_Id (Anon n)) =>
    match Vellvm.Utils.IntMaps.lookup n defs with
    | some node => METADATA_Pair kind node
    | none => md
  | _ => md

/-- Rocq: `resolve_metadata_list`. -/
def resolve_metadata_list (defs : IntMap (metadata T)) (mds : List (metadata T)) :
    List (metadata T) :=
  List.map (resolve_metadata defs) mds

/-! ## Attribute groups -/

/-- `#N` becomes the attributes of group `#N` (Rocq: `expand_fn_attrs`). -/
def expand_fn_attrs (groups : IntMap (List fn_attr)) (attrs : List fn_attr) : List fn_attr :=
  List.flatMap (fun a =>
                  match a with
                  | FNATTR_Attr_grp n =>
                    match Vellvm.Utils.IntMaps.lookup n groups with
                    | some attrs' => attrs'
                    | none => [a]
                  | _ => [a]) attrs

/-- The function attributes of a call or invoke are `ANN_fun_attribute`s (Rocq:
`expand_annotations`). -/
def expand_annotations (groups : IntMap (List fn_attr)) (anns : List (annotation T)) :
    List (annotation T) :=
  List.flatMap (fun ann =>
                  match ann with
                  | ANN_fun_attribute a => List.map ANN_fun_attribute (expand_fn_attrs groups [a])
                  | _ => [ann]) anns

/-- Rocq: `expand_declaration`. -/
def expand_declaration (groups : IntMap (List fn_attr)) (d : declaration T) : declaration T :=
  mk_declaration (dc_name d) (dc_type d) (dc_param_attrs d)
    (expand_fn_attrs groups (dc_attrs d)) (dc_annotations d)

/-! ## Callee attributes -/

/-- The return-value and parameter attributes of the module's functions (Rocq: `callee_attrs`). -/
def callee_attrs (tles : toplevel_entities T (block T × List (block T))) :
    rmap (List param_attr × List (List param_attr)) :=
  List.foldl (fun m tle =>
                match tle with
                | TLE_Declaration d => RM.add (dc_name d) (dc_param_attrs d) m
                | TLE_Definition d =>
                  RM.add (dc_name (df_prototype d)) (dc_param_attrs (df_prototype d)) m
                | _ => m) RM.empty tles

/-- Each argument gets its parameter's attributes; arguments past the declared parameters
(varargs) get none (Rocq: `merge_arg_attrs`). -/
def merge_arg_attrs (args : List (texp T × List param_attr)) (attrss : List (List param_attr)) :
    List (texp T × List param_attr) :=
  match args, attrss with
  | (a, attrs) :: args', attrs' :: attrss' => (a, attrs ++ attrs') :: merge_arg_attrs args' attrss'
  | _, _ => args

/-- A direct call's arguments and annotations, with its callee's attributes appended (Rocq:
`merge_callee_attrs`). -/
def merge_callee_attrs (callees : rmap (List param_attr × List (List param_attr)))
    (fn : texp T) (args : List (texp T × List param_attr)) (anns : List (annotation T)) :
    List (texp T × List param_attr) × List (annotation T) :=
  match Prod.snd fn with
  | EXP_Ident (ID_Global f) =>
    match rid_lookup f callees with
    | some (ret_attrs, attrss) =>
      (merge_arg_attrs args attrss, anns ++ List.map ANN_ret_attribute ret_attrs)
    | none => (args, anns)
  | _ => (args, anns)

/-! ## Function bodies -/

/-- Rocq: `resolve_instr`. -/
def resolve_instr (groups : IntMap (List fn_attr))
    (callees : rmap (List param_attr × List (List param_attr))) (i : instr T) : instr T :=
  match i with
  | INSTR_Call fn args anns obs =>
    match merge_callee_attrs callees fn args anns with
    | (args', anns') => INSTR_Call fn args' (expand_annotations groups anns') obs
  | _ => i

/-- Rocq: `resolve_terminator`. -/
def resolve_terminator (groups : IntMap (List fn_attr))
    (callees : rmap (List param_attr × List (List param_attr))) (t : terminator T) :
    terminator T :=
  match t with
  | TERM_Invoke fn args to_label unwind_label anns obs =>
    match merge_callee_attrs callees fn args anns with
    | (args', anns') =>
      TERM_Invoke fn args' to_label unwind_label (expand_annotations groups anns') obs
  | _ => t

/-- Rocq: `resolve_block`. -/
def resolve_block (defs : IntMap (metadata T)) (groups : IntMap (List fn_attr))
    (callees : rmap (List param_attr × List (List param_attr))) (b : block T) : block T :=
  mk_block (blk_id b)
    (List.map (fun ((id, p), md) => ((id, p), resolve_metadata_list defs md)) (blk_phis b))
    (List.map (fun ((id, i), md) => ((id, resolve_instr groups callees i),
                                      resolve_metadata_list defs md))
      (blk_code b))
    (match blk_term b with
     | ((id, t), md) => ((id, resolve_terminator groups callees t), resolve_metadata_list defs md))
    (blk_comments b)

/-- Rocq: `resolve_definition`. -/
def resolve_definition (defs : IntMap (metadata T)) (groups : IntMap (List fn_attr))
    (callees : rmap (List param_attr × List (List param_attr)))
    (d : definition T (block T × List (block T))) : definition T (block T × List (block T)) :=
  match df_instrs d with
  | (entry, blks) =>
    mk_definition (expand_declaration groups (df_prototype d)) (df_args d)
      (resolve_block defs groups callees entry, List.map (resolve_block defs groups callees) blks)

/-- Replace the module-level references of a module by what they name (Rocq:
`resolve_module_refs`). -/
def resolve_module_refs (tles : toplevel_entities T (block T × List (block T))) :
    toplevel_entities T (block T × List (block T)) :=
  let defs := metadata_defs tles
  let groups := attribute_groups tles
  let callees := callee_attrs tles
  List.map (fun tle =>
              match tle with
              | TLE_Declaration d => TLE_Declaration (expand_declaration groups d)
              | TLE_Definition d => TLE_Definition (resolve_definition defs groups callees d)
              | _ => tle) tles

end ModuleRefs

end Vellvm.Syntax.ModuleRefs
