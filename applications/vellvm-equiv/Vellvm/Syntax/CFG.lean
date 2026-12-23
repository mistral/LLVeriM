/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import Vellvm.Syntax.LLVMAst
import Vellvm.Syntax.AstLib
import Vellvm.Syntax.RawIdMaps
import Vellvm.Utils.ListUtil

/-!
# The internal AST of programs (Rocq: `Vellvm.Syntax.CFG`)

A program is an `mcfg`: a module whose function bodies are control-flow graphs. `mcfg_of_tle`
converts the parser's output to it; `TypToDtyp` then converts its types. The definitions of
`CFG.v` that the closure needs are ported literally, in the source order, with Rocq's section
variable `T : Set` a parameter `T : Type`, implicit in the functions (as Rocq's
`Arguments … {T}`). Not in the closure: the type `cmd`, `tle_of_*`,
`toplevel_entities_of_modul`, `find_block`, `modul_defns_of_mcfg_defns`, `modul_of_mcfg`, the
section `TLE_To_Modul` (`annotate_definition`, `opt_first`, `modul_app`) and the lemmas.

Notes on the port:
* Rocq's `A * B * C` is `(A × B) × C` (`blk_phis`, `blk_code`, `blk_term`), as in
  `LLVMAst.lean`; record projections and constructors are exported, as there.
* `exp_block_addresses` recurses through `flat_map` over the lists of an `exp`, which Lean does not
  see as structural: it is well-founded on `sizeOf`. Rocq's `++` is right associative: the
  parentheses of `e1 ++ e2 ++ e3` are written out.
-/

namespace Vellvm.Syntax.CFG

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.AstLib Vellvm.Syntax.RawIdMaps Vellvm.Utils.ListUtil

/-! ## Control-flow graphs (Rocq: `Section CFG`) -/

/-- A possibly open control-flow graph: a list of blocks (Rocq: `ocfg`). -/
abbrev ocfg (T : Type) : Type := List (block T)

/-- The control-flow graph of a function: its entry block, its blocks, and its arguments (Rocq:
`cfg`). -/
structure cfg (T : Type) : Type where
  mkCFG ::
  init : block_id
  blks : ocfg T
  args : List raw_id
  deriving Inhabited, Repr

export cfg (mkCFG init blks args)

/-- A module, with function bodies of type `FnBody` (Rocq: `modul`). -/
structure modul (T : Type) (FnBody : Type) : Type where
  mk_modul ::
  m_name : Option string
  m_target : Option string
  m_datalayout : Option string
  m_type_defs : List (ident × T)
  m_globals : List (global T)
  m_declarations : List (declaration T)
  m_definitions : List (definition T FnBody)
  deriving Inhabited, Repr

export modul (mk_modul m_name m_target m_datalayout m_type_defs m_globals m_declarations
  m_definitions)

/-- A module whose function bodies are control-flow graphs: the internal representation of a
program (Rocq: `mcfg`). -/
abbrev mcfg (T : Type) : Type := modul T (cfg T)

section CFG

variable {T : Type}

/-- Rocq: `target_of`. -/
def target_of {X : Type} (tle : toplevel_entity T X) : Option string :=
  match tle with
  | TLE_Target tgt => some tgt
  | _ => none

/-- Rocq: `datalayout_of`. -/
def datalayout_of {X : Type} (tle : toplevel_entity T X) : Option string :=
  match tle with
  | TLE_Datalayout l => some l
  | _ => none

/-- Rocq: `filename_of`. -/
def filename_of {X : Type} (tle : toplevel_entity T X) : Option string :=
  match tle with
  | TLE_Source_filename l => some l
  | _ => none

/-- Rocq: `globals_of`. -/
def globals_of {X : Type} (tle : toplevel_entity T X) : List (global T) :=
  match tle with
  | TLE_Global g => [g]
  | _ => []

/-- Rocq: `declarations_of`. -/
def declarations_of {X : Type} (tle : toplevel_entity T X) : List (declaration T) :=
  match tle with
  | TLE_Declaration d => [d]
  | _ => []

/-- Rocq: `definitions_of`. -/
def definitions_of {X : Type} (tle : toplevel_entity T X) : List (definition T X) :=
  match tle with
  | TLE_Definition d => [d]
  | _ => []

/-- Rocq: `type_defs_of`. -/
def type_defs_of {X : Type} (tle : toplevel_entity T X) : List (ident × T) :=
  match tle with
  | TLE_Type_decl id t => [(id, t)]
  | _ => []

/-- Dispatch the top-level entities into a module (Rocq: `modul_of_toplevel_entities`). -/
def modul_of_toplevel_entities {X : Type} (tles : toplevel_entities T X) : modul T X :=
  { m_name := find_option filename_of tles
    m_target := find_option target_of tles
    m_datalayout := find_option datalayout_of tles
    m_type_defs := List.flatMap type_defs_of tles
    m_globals := List.flatMap globals_of tles
    m_declarations := List.flatMap declarations_of tles
    m_definitions := List.flatMap definitions_of tles }

/-- Rocq: `init_of_definition`. -/
def init_of_definition (d : definition T (block T × List (block T))) : block_id :=
  blk_id (Prod.fst (df_instrs d))

/-- An `indirectbr` records the function it is in (Rocq: `annotate_indirectbr`). -/
def annotate_indirectbr (f : function_id) (b : block T) : block T :=
  match blk_term b with
  | ((id, TERM_IndirectBr v brs _), md) =>
    mk_block (blk_id b) (blk_phis b) (blk_code b)
      ((id, TERM_IndirectBr v brs (some f)), md) (blk_comments b)
  | _ => b

/-- Rocq: `cfg_of_definition`. -/
def cfg_of_definition (d : definition T (block T × List (block T))) : cfg T :=
  { init := init_of_definition d
    blks := List.map (annotate_indirectbr (dc_name (df_prototype d)))
              (Prod.fst (df_instrs d) :: Prod.snd (df_instrs d))
    args := df_args d }

/-- Build the control-flow graphs of a module's definitions (Rocq: `mcfg_of_modul`). -/
def mcfg_of_modul (m : modul T (block T × List (block T))) : mcfg T :=
  let defns := List.map (fun d =>
                  { df_prototype := df_prototype d
                    df_args := df_args d
                    df_instrs := cfg_of_definition d : definition T (cfg T) })
                (m_definitions m)
  { m_name := m_name m
    m_target := m_target m
    m_datalayout := m_datalayout m
    m_type_defs := m_type_defs m
    m_globals := m_globals m
    m_declarations := m_declarations m
    m_definitions := defns }

/-- The map from block ids to blocks; earlier blocks overwrite later duplicates (Rocq:
`ocfg_map`). -/
def ocfg_map (bs : List (block T)) : rmap (block T) :=
  List.foldr (fun b => RM.add (blk_id b) b) RM.empty bs

/-! ### Block addresses

The `(function, block)` pairs whose address a module needs: every `blockaddress(@f, %b)`, and
every label of an `indirectbr` in `f`. -/

private theorem sizeOf_snd_lt_of_mem {α : Type} {β : Type} [SizeOf α] [SizeOf β]
    {x : α × β} {l : List (α × β)} (h : x ∈ l) : sizeOf x.2 < sizeOf l := by
  have h1 := List.sizeOf_lt_of_mem h
  have h2 : sizeOf x.2 < sizeOf x := by cases x; simp_wf; omega
  omega

/-- Rocq: `exp_block_addresses`. -/
def exp_block_addresses (e : exp T) : List (function_id × block_id) :=
  match e with
  | EXP_BlockAddress f b => [(f, b)]

  | EXP_Ident _ | EXP_Integer _ | EXP_Float _ | EXP_Bool _ | EXP_Null
  | EXP_Zero_initializer | EXP_Undef | EXP_Poison
  | EXP_Asm _ _ _ _ _ _ | EXP_Metadata _
    => []

  | EXP_Cstring l | EXP_Struct l | EXP_Packed_struct l | EXP_Array l | EXP_Vector l
    => List.flatMap (fun x => exp_block_addresses x.2) l

  | OP_Conversion _ _ e _ | OP_ExtractValue (_, e) _ | OP_Freeze (_, e)
  | OP_Fneg _ (_, e) | EXP_Splat (_, e)
    => exp_block_addresses e

  | OP_IBinop _ _ e1 e2 | OP_ICmp _ _ _ e1 e2 | OP_FBinop _ _ _ e1 e2
  | OP_FCmp _ _ _ e1 e2 | OP_ExtractElement (_, e1) (_, e2) | OP_InsertValue (_, e1) (_, e2) _
    => exp_block_addresses e1 ++ exp_block_addresses e2

  | OP_InsertElement (_, e1) (_, e2) (_, e3) | OP_ShuffleVector (_, e1) (_, e2) (_, e3)
  | OP_Select _ (_, e1) (_, e2) (_, e3)
    => exp_block_addresses e1 ++ (exp_block_addresses e2 ++ exp_block_addresses e3)

  | OP_GetElementPtr _ _ (_, e) l
    => exp_block_addresses e ++ List.flatMap (fun x => exp_block_addresses x.2) l
termination_by sizeOf e
decreasing_by
  all_goals first
    | decreasing_tactic
    | (have := sizeOf_snd_lt_of_mem ‹_ ∈ _›; simp_wf; omega)

/-- Rocq: `texps_block_addresses`. -/
def texps_block_addresses (l : List (texp T)) : List (function_id × block_id) :=
  List.flatMap (fun x => exp_block_addresses x.2) l

/-- Rocq: `instr_block_addresses`. -/
def instr_block_addresses (i : instr T) : List (function_id × block_id) :=
  match i with
  | INSTR_Op e => exp_block_addresses e
  | INSTR_Call fn args _ _ => texps_block_addresses (fn :: List.map Prod.fst args)
  | INSTR_Load _ ptr _ => texps_block_addresses [ptr]
  | INSTR_Store v ptr _ => texps_block_addresses [v, ptr]
  | INSTR_AtomicCmpXchg c => texps_block_addresses [c_ptr c, c_cmp c, c_new c]
  | INSTR_AtomicRMW a => texps_block_addresses [a_ptr a, a_val a]
  | INSTR_VAArg v _ => texps_block_addresses [v]
  | INSTR_Comment _ | INSTR_Alloca _ _ | INSTR_Fence _ _ | INSTR_LandingPad _ _ _ => []

/-- Rocq: `term_block_addresses`. -/
def term_block_addresses (t : terminator T) : List (function_id × block_id) :=
  match t with
  | TERM_IndirectBr v brs fn =>
    texps_block_addresses [v] ++
    match fn with
    | some f => List.map (fun b => (f, b)) brs
    | none => []
  | TERM_Ret v | TERM_Br v _ _ | TERM_Switch v _ _ | TERM_Resume v => texps_block_addresses [v]
  | TERM_Invoke fn args _ _ _ _ => texps_block_addresses (fn :: List.map Prod.fst args)
  | TERM_Ret_void | TERM_Br_1 _ | TERM_Unreachable => []

/-- Rocq: `block_block_addresses`. -/
def block_block_addresses (b : block T) : List (function_id × block_id) :=
  List.flatMap (fun ((_, p), _) =>
      match p with
      | Phi _ _ args => List.flatMap (fun x => exp_block_addresses x.2) args)
    (blk_phis b)
  ++ (List.flatMap (fun ((_, i), _) => instr_block_addresses i) (blk_code b)
  ++ (match blk_term b with
      | ((_, t), _) => term_block_addresses t))

end CFG

/-- Rocq: `mcfg_block_addresses`. -/
def mcfg_block_addresses {T : Type} (m : mcfg T) : List (function_id × block_id) :=
  List.flatMap (fun g => match g_exp g with | some e => exp_block_addresses e | none => [])
    (m_globals m)
  ++ List.flatMap (fun d => List.flatMap block_block_addresses (blks (df_instrs d)))
    (m_definitions m)

/-- Convert the output of the parser to an `mcfg` (Rocq: `mcfg_of_tle`). -/
def mcfg_of_tle (p : toplevel_entities typ (block typ × List (block typ))) : mcfg typ :=
  mcfg_of_modul (modul_of_toplevel_entities p)

end Vellvm.Syntax.CFG
