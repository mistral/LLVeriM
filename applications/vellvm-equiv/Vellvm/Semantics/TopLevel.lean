/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core
import ITree.Hetero
import ExtLib.Structures.Maps
import Stdlib.Lists.List
import Stdlib.Strings.Ascii
import Stdlib.Strings.String
import Vellvm.Numeric.Integers
import Vellvm.Utils
import Vellvm.Utils.IntMaps
import Vellvm.Utils.ListUtil
import Vellvm.Utils.ITreeUtil
import Vellvm.Syntax.LLVMAst
import Vellvm.Syntax.DynamicTypes
import Vellvm.Syntax.AstLib
import Vellvm.Syntax.CFG
import Vellvm.Syntax.TypToDtyp
import Vellvm.Syntax.ModuleRefs
import Vellvm.Syntax.ShowAST
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.Interfaces.Pointer
import Vellvm.Semantics.Interfaces.Memory
import Vellvm.Semantics.DynamicValues
import Vellvm.Semantics.LLVMEvents
import Vellvm.Semantics.Denotation
import Vellvm.Semantics.Operations
import Vellvm.Semantics.IntrinsicsDefinitions
import Vellvm.Semantics.InterpretationStack
import Vellvm.Semantics.VellvmIntegers
import Vellvm.Semantics.Libraries
import Vellvm.Semantics.Handlers
import Vellvm.Semantics.Implementations.Memory
import Vellvm.Semantics.Implementations.ParamsV
import Vellvm.Semantics.Implementations.IPtrInfinite

/-!
# Top level (Rocq: `Vellvm.Semantics.TopLevel`)

Plugging the pieces together: the executable semantics of a Vellvm program. Linking (`link`,
`link_all`), the initialization of the memory (globals, declarations, block addresses, the
arguments of `main`), the denotation of a whole program (`denote_vellvm`) and its interpretation
(`interpreter_gen`, `interpreter_param`, `interpreter` at the interpreter's parameters,
`ParamsV IPZ IPZTheory`). Ported literally, in the source order.

Notes on the port:
* Rocq's `Section withParams` (`Context {Pa : Params}`) is a `section` with `variable [Pa :
  Params]`; Lean adds `Pa` to the declarations that use it, as Rocq does (the extraction shows
  which: not `ll_toplevel_entity`, …, `link_all`, `i8`, `block_address_eq_dec`). `initial_state`
  is `MemoryModelPrimitivesV`'s (the extraction: `(coq_MemoryModelPrimitivesV pa).mm_state
  .initial_state`), made an instance here by `attribute [local instance]`, as Rocq's `Existing
  Instance MemoryModelPrimitivesV` (in `InterpretationStack`) does.
* `ll_toplevel_entity` and `ll_toplevel_entities` are `abbrev`s. `List.concat []` is
  `List.flatten []`, `existsb f l` is `List.any l f`, `fold_left f l a` is `List.foldl f a l`,
  `Basics.flip` is `flip`, `negb` is `not`, `List.app` is `++`, `Datatypes.length` is
  `List.length`; `String.eqb`, `String.length`,
  `list_ascii_of_string` and `N_of_ascii` are the ported `string.eqb`, … (`Stdlib/Strings`).
  Rocq's record patterns `{| df_prototype := {| dc_name := Name n |} |}` are structure-instance
  patterns.
* Rocq's coercion `DVALUE_Base`/`DTYPE_Base` is written out (`DTYPE_I 8` is `DTYPE_Base
  (DTYPE_I 8)`, as the extraction shows); `%N`/`%positive` numerals are `N`/`positive` numerals.
  Rocq's `∘` associates to the left: its parentheses are written out.
* ExtLib's `ret`/`bind` at `itree` are `pure`/`bind`; `x <- m ;; k` and `m ;; k` are `do`
  blocks. The binds that cross from `Type` to `Type 1` (a `function_denotation` is in `Type 1`;
  Rocq's universes are cumulative) are `ITree.bindH` (`ITree/Hetero.lean`, equal to `ITree.bind`
  when the universes coincide): in `address_one_function`, `address_one_library_function` (a
  `dvalue` read, a `Z * function_denotation` returned) and `denote_vellvm` (the lists of
  denotations bound, a `dvalue` returned). `map_monad` maps to `function_denotation`s at the
  monad `itree MCFGEtop : Type 1 → Type 1` (`ListUtil.map_monad`'s universes are free).
* `raise` of `address_one_function` and `address_one_library_function` returns a
  `Z * function_denotation`: Rocq's `raise` takes its result type in a universe that
  cumulativity lets this use instantiate; `LLVMEvents.raise` takes it in `Type`. `raise1` below is
  `raise` with its result type in `Type 1` (the same definition: `trigger_cast'` of the `Throw`
  event, with `ITree.bindH` for `ITree.bind`), not part of the port.
* `block_address_eq_dec` (`decide equality; apply RawIDOrd.eq_dec. Defined.`) is a `Decidable`
  that decides the first components, then the second, with `RawIDOrd.eq_dec`, as the extraction
  does.
* Triggers embed their events where the extraction's `ReSum` dictionaries do, in `MCFGEtop`
  (`alloca`/`store`: the 5th summand, `gread`/`gwrite`: the 3rd, `raiseUB`: the 9th, `raise`: the
  11th, `raiseLLVM`: the 8th), as checked during the port.
* `interpreter`, `dvalue_eqb` and `dvalue_is_canonical` (outside the section) are at
  `@ParamsV IPZ IPZTheory`, as in Rocq; `dvalue_eqb` and `dvalue_is_canonical` name
  `DynamicValues`' definitions qualified.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.TopLevel

open ITree
open Vellvm.Numeric
open Vellvm.Utils.ITreeUtil (void_elim trigger_cast')
open Vellvm.Utils.ListUtil (map_monad loop_monad)
open Vellvm.Utils.IntMaps
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.AstLib Vellvm.Syntax.CFG
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.ModuleRefs Vellvm.Syntax.ShowAST
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Denotation
open Vellvm.Semantics.IntrinsicsDefinitions Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Libraries Vellvm.Semantics.Handlers
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Implementations.ParamsV
open Vellvm.Semantics.Implementations.IPtrInfinite

/-- `trigger_cast'` with a result type in `Type 1` (not part of the port; see the notes). -/
private def trigger_cast1 {E : Type → Type} {A : Type 1} (e : E Empty) : itree E A :=
  ITree.bindH (trigger e) void_elim

/-- `LLVMEvents.raise` with a result type in `Type 1` (not part of the port; see the notes). -/
private def raise1 {E : Type → Type} {A : Type 1} [FailureE -< E] (msg : string) : itree E A :=
  trigger_cast1 (subevent (Throw (print_msg msg)))

/-! ## Rocq: `Section withParams` -/

section withParams

variable [Pa : Params]

attribute [local instance] MemoryModelPrimitivesV

/-! ### Linking

We first need to link external definitions. Currently, these definitions are only functions we
hard-code into the environment for their usefulness. Linking occurs at the `toplevel_definition`
level. -/

abbrev ll_toplevel_entity := toplevel_entity typ (block typ × List (block typ))

abbrev ll_toplevel_entities := toplevel_entities typ (block typ × List (block typ))

def PREDEFINED_FUNCTIONS : ll_toplevel_entities := List.flatten []

/-- Checks if `userdecl_n` is a name of a definition in `predefs`. -/
def userdecl_defined_in (userdecl_n : string) (predefs : ll_toplevel_entities) : Bool :=
  List.any predefs (fun predef =>
    match predef with
    | TLE_Definition { df_prototype := { dc_name := Name predef_n, .. }, .. } =>
        string.eqb userdecl_n predef_n
    | _ => false)

def decl_defined_in (user_tle : ll_toplevel_entity) (predefs : ll_toplevel_entities) : Bool :=
  match user_tle with
  | TLE_Declaration { dc_name := Name n, .. } => userdecl_defined_in n predefs
  | _ => false

def defines_decl : ll_toplevel_entities → ll_toplevel_entity → Bool :=
  flip decl_defined_in

/-- Importantly, the linker _removes any declaration_ from the user's program that shares a name
with a definition in `predefs` before joining the two programs. This is so that we can enforce our
handcrafted declaration is the one referenced by their program. -/
def link (predefs : ll_toplevel_entities) (userprog : ll_toplevel_entities) :
    ll_toplevel_entities :=
  let predefined := defines_decl predefs
  let userprog' := List.filter (not ∘ predefined) userprog
  predefs ++ userprog'

/-- Numbered metadata (`!N`) and attribute group (`#N`) references are local to a module, so each
module's are resolved before linking (see `resolve_module_refs`). -/
def link_all (linked_files : List ll_toplevel_entities) (userprog : ll_toplevel_entities) :
    ll_toplevel_entities :=
  List.foldl (fun prog linked => link (resolve_module_refs linked) prog)
    (resolve_module_refs userprog) linked_files

/-! ### Initialization

The initialization phase allocates and initializes globals, and allocates function pointers.
This initialization phase is internalized in Vellvm, it is an `itree` as any other. -/

/-- Allocate space for a global -/
def allocate_global (g : global dtyp) : MCFGtop Unit :=
  if g_alias g then
    -- Aliases don't allocate new storage space.
    pure ()
  else do
    let v ← alloca (g_typ g) 1 none
    gwrite (g_ident g) v

def allocate_globals (gs : List (global dtyp)) : MCFGtop Unit :=
  loop_monad allocate_global gs

def i8 : dtyp := DTYPE_Base (DTYPE_I 8)

def i8_array_of_string (s : string) : dvalue :=
  let len := N.of_nat (string.length s) + 1
  DVALUE_Array false
    (List.map
      ((((DVALUE_Base ∘ DVALUE_I 8) ∘ Integers.repr 8) ∘ Z.of_N) ∘ ascii.N_of_ascii)
      (string.list_ascii_of_string s)
     ++ [DVALUE_Base (DVALUE_I 8 (Integers.zero 8))])

def allocate_arg (arg : string) : MCFGtop dvalue :=
  let len := N.of_nat (string.length arg) + 1
  -- tl;dr allocating the string in a C-like manner; + 1 for null terminator
  do
    let v ← alloca i8 len none
    store (DTYPE_Array false len i8) v (i8_array_of_string arg)
    pure v

def allocate_args (args : List string) : MCFGtop dvalue :=
  let len := N.of_nat (List.length args)
  do
    let v ← alloca (DTYPE_Base DTYPE_Pointer) len none
    let arg_addrs ← map_monad allocate_arg args
    store (DTYPE_Array false len (DTYPE_Base DTYPE_Pointer)) v (DVALUE_Array false arg_addrs)
    pure v

def build_main_args (args : List string) : MCFGtop (List (dtyp × dvalue)) := do
  let v ← allocate_args args
  let main_args :=
    [(DTYPE_Base (DTYPE_I 32),
       DVALUE_Base (DVALUE_I 32 ((Integers.repr 32 ∘ Z.of_nat) (List.length args)))),
     (DTYPE_Base DTYPE_Pointer, v)]
  pure main_args

/-- Allocate the address of a declared or defined function (not of an LLVM intrinsic). Rocq's
comment: for now we assume that there is only one mcfg, so we allocate addresses for all declared
and defined functions. -/
def allocate_declaration (d : declaration dtyp) : MCFGtop Unit :=
  if is_intrinsic (dc_name d) then
    Ret () -- Don't allocate pointers for LLVM intrinsics declarations
  else do
    let v ← alloca (DTYPE_Base DTYPE_Pointer) 1 none
    gwrite (dc_name d) v

def allocate_declarations (ds : List (declaration dtyp)) : MCFGtop Unit :=
  loop_monad allocate_declaration ds

/-- We have to initialize the global definitions after allocating them because they might be
mutually recursive. It is possible to declare cyclic data structures statically at the global
level in LLVM. -/
def initialize_global (g : global dtyp) : MCFGtop Unit :=
  if g_alias g then
    -- aliases simply populate the global ID map
    match g_exp g with
    | some (EXP_Ident (ID_Global g_source)) => do
        let p ← gread g_source
        gwrite (g_ident g) p
    | some _ =>
        raiseUB (string% "alias " ++ (show_raw_id (g_ident g) ++
          string% " has bad initializer expression"))
    | none => raiseUB (string% "alias " ++ (show_raw_id (g_ident g) ++ string% " not initialized"))
  else
    -- non-aliases are intialized by storing values
    let dt := g_typ g
    do
      let a ← gread (g_ident g)
      let uv ← match g_exp g with
        | none => pure (poison_of_dtyp dt)
        | some e => denote_exp (some dt) e
      store dt a uv

def initialize_globals (gs : List (global dtyp)) : MCFGtop Unit :=
  loop_monad initialize_global gs

/-- Each block address the module needs gets a 1-byte allocation of its own, under a reserved
global name (see `blockaddress_id`). -/
def allocate_block_address (fb : function_id × block_id) : MCFGtop Unit :=
  match fb with
  | (f, b) => do
    let v ← alloca (DTYPE_Base (DTYPE_I 8)) 1 none
    gwrite (blockaddress_id f b) v

def allocate_block_addresses (fbs : List (function_id × block_id)) : MCFGtop Unit :=
  loop_monad allocate_block_address fbs

def block_address_eq_dec : ∀ x y : function_id × block_id, Decidable (x = y) :=
  fun x y =>
    match x, y with
    | (a, b), (f, b0) =>
      match RawIDOrd.eq_dec a f with
      | isTrue h =>
        match RawIDOrd.eq_dec b b0 with
        | isTrue h' => isTrue (by subst h; subst h'; rfl)
        | isFalse h' => isFalse (fun e => h' (congrArg Prod.snd e))
      | isFalse h => isFalse (fun e => h (congrArg Prod.fst e))

def build_global_environment (CFGtop : mcfg dtyp) : MCFGtop Unit := do
  allocate_declarations (m_declarations CFGtop ++ List.map df_prototype (m_definitions CFGtop))
  -- before the globals, whose initializers may take block addresses
  allocate_block_addresses (List.nodup block_address_eq_dec (mcfg_block_addresses CFGtop))
  allocate_globals (m_globals CFGtop)
  initialize_globals (m_globals CFGtop)

/-- Denotes a function and returns its pointer. -/
def address_one_function (df : definition dtyp (cfg dtyp)) : MCFGtop (Z × function_denotation) :=
  let fid := dc_name (df_prototype df)
  ITree.bindH (gread fid) (fun fv =>
    match fv with
    | DVALUE_Base (DVALUE_Pointer p) =>
        pure (@ptr_to_int PROV PTR P2I p, denote_function df)
    | _ => raise1 (string% "address_one_function: invalid address, should not happen."))

/-- Denotes a library function -/
def address_one_library_function (libfun : function_id × function_denotation) :
    MCFGtop (Z × function_denotation) :=
  match libfun with
  | (fid, den) =>
    ITree.bindH (gread fid) (fun fv =>
      match fv with
      | DVALUE_Base (DVALUE_Pointer p) =>
          pure (@ptr_to_int PROV PTR P2I p, den)
      | _ => raise1 (string% "address_one_library_function: invalid address, should not happen."))

/-- Full denotation of a Vellvm program as an interaction tree: initialize the global
environment; pointwise denote each function (and libraries); retrieve the address of the entry
point function; tie the mutually recursive knot and run it starting from the entry point. This
code should be semantically equivalent to running the following LLVM snippet after initializing
the global configuration: `%ans = call ret_typ entry (args); ret ret_typ %ans`. -/
def denote_vellvm (ret_typ : dtyp) (entry : function_id) (args : List (dtyp × dvalue))
    (mcfg : mcfg dtyp) : MCFGtop dvalue :=
  ITree.bind (build_global_environment mcfg) (fun _ =>
  ITree.bindH (map_monad address_one_function (m_definitions mcfg)) (fun defns =>
  ITree.bindH (map_monad address_one_library_function (library_functions (m_declarations mcfg)))
    (fun libraries =>
  ITree.bind (gread entry) (fun addr =>
  ITree.bind (denote_mcfg (IP.of_list (defns ++ libraries)) ret_typ addr args) (fun rv =>
  match rv with
  | .inl exc => raiseLLVM exc
  | .inr rv => pure rv)))))

/-- Now that we know how to denote a whole llvm program, we can _interpret_ the resulting
`itree`. `arg_gen` is an itree so that main args can be allocated prior to interpretation (on the
correct interpretation level). -/
def interpreter_gen (ret_typ : dtyp) (entry : function_id)
    (arg_gen : MCFGtop (List (dtyp × dvalue))) (prog : ll_toplevel_entities) :
    MCFGbot (Res dvalue) :=
  let t : MCFGtop dvalue := do
    let args ← arg_gen
    denote_vellvm ret_typ entry args
      (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)))
  interp_mcfg t (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty))

/-- Finally, the reference interpreter assumes no user-defined intrinsics and starts from "main"
using bogus initial inputs. -/
def interpreter_param (args : List string) (prog : ll_toplevel_entities) :
    MCFGbot (Res dvalue) :=
  interpreter_gen (DTYPE_Base (DTYPE_I 32)) (Name (string% "main")) (build_main_args args) prog

end withParams

def interpreter := interpreter_param (Pa := @ParamsV IPZ IPZTheory)

def dvalue_eqb := @Vellvm.Semantics.DynamicValues.dvalue_eqb (@ParamsV IPZ IPZTheory)

/-- `dvalue_is_canonical t v`: `v` is a value of type `t` in canonical form; the test harness
checks it of every result it compares. -/
def dvalue_is_canonical :=
  @Vellvm.Semantics.DynamicValues.dvalue_is_canonical (@ParamsV IPZ IPZTheory)

end Vellvm.Semantics.TopLevel
