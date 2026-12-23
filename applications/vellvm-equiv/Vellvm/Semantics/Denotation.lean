/- SPDX-License-Identifier: MIT
This file is a Lean 4 translation of part of Vellvm (commit 7f0610c), copyright the Vellvm
developers, distributed under the MIT licence (LICENSES/Vellvm-MIT.md). The translation, by Mistral
AI (2026), is distributed under the same licence. THIRD-PARTY.md lists the sources and the changes. -/
import ITree.Core
import Stdlib.Strings.String
import Vellvm.Numeric.Rocqlib
import Vellvm.Utils
import Vellvm.Utils.Assoc
import Vellvm.Utils.IntMaps
import Vellvm.Syntax.LLVMAst
import Vellvm.Syntax.DynamicTypes
import Vellvm.Syntax.AstLib
import Vellvm.Syntax.RawIdMaps
import Vellvm.Syntax.CFG
import Vellvm.Syntax.ShowAST
import Vellvm.Semantics.EOU
import Vellvm.Semantics.VellvmIntegers
import Vellvm.Semantics.VellvmFloats
import Vellvm.Semantics.Interfaces.Params
import Vellvm.Semantics.DynamicValues
import Vellvm.Semantics.LLVMEvents
import Vellvm.Semantics.Operations
import Vellvm.Semantics.Attributes
import Vellvm.Semantics.IntrinsicsDefinitions

/-!
# Denotation of VIR (Rocq: `Vellvm.Semantics.Denotation`)

Layered `itree`-based denotation of VIR programs. Entry point of the semantics pipeline: VIR AST →
uninterpreted `itree` over `MCFGEtop`. The handlers then strip the events layer by layer.

This file implements the first phase of the itree-based denotation: to an `mcfg`, and to every
internal syntactic construct of VIR, it associates an uninterpreted interaction tree, whose events
are those of `LLVMEvents`. Two signatures are used: `MCFGEtop` (trees `MCFGtop`), every event but
`CallE`, for whole programs (internal calls are resolved by tying the knot with `mrec`, see
`denote_mcfg`) and for expressions; and `CFGEtop` (trees `CFGtop`), which adds `CallE`, for
instructions, blocks and functions (`withCall` injects an expression's tree into it, see
`denote_exp'`). Ported literally, in the source order.

Notes on the port:
* `Section Denotation` (`Context {Pa : Params}`) is a `section` with `variable [Pa : Params]`;
  Lean adds `Pa` to the declarations that use it, as Rocq does (the extraction shows which).
  Rocq's local notation `lift` is `EOU_to_itree`; ExtLib's `ret`/`bind` are `pure`/`bind` of the
  `itree` monad, Rocq's `Ret`/`Vis` are ITree's. Rocq's `x <- m ;; k` and `m ;; k` are
  `do let x ← m; k` and `do m; k`, or `do let _ ← m; k` when `m` does not return `unit`.
* Instances (checked against `ml/extracted/Denotation.ml`): every trigger (`gread`, `lwrite`,
  `load`, `call`, `raise`, …) embeds its event where the extraction's `ReSum` dictionary does, in
  `MCFGEtop` for `denote_exp` and in `CFGEtop` elsewhere (a script of
  the port compared the dictionaries of every call with the extraction's); `show` is ShowAST's
  `showFloatSyntax`, `dshowDTyp`, and `DShowShow dshowRawId` for a block id; `assoc` decides
  `raw_id`s with `eq_dec_raw_id`; `repr`, `one`, `zero`, `equ`, `cmp`, `max_unsigned` are
  VellvmIntegers' `VInt`'s at `VInt_Bounded sz` (the extraction: `(coq_VInt_Bounded sz).one`).
* Rocq's coercion `DVALUE_Base : dvalue_base >-> dvalue` is written out, in terms and in patterns
  (the pattern `DVALUE_I sz _` on a `dvalue` is `DVALUE_Base (DVALUE_I sz _)`, as the extraction
  shows); Rocq's numeral `1` in the pattern `DVALUE_I 1 c` is the constructor `xH`. Rocq's triples
  are `((a, b), c)`; `++` on strings is right associative: its parentheses are written out.
* `denote_exp` is well-founded on `sizeOf` (Rocq: structural, through `map_monad`, which Rocq's
  guard checker unfolds). Rocq's local closures `eval_texp`, `denote_exp_base` (and the unused
  `eval_texp_base`) contain recursive calls, which Lean's well-founded recursion does not see
  through a `let`: their bodies are written at their use sites (`eval_texp te` is
  `denote_exp (some te.1) te.2`, for Lean to see that `te.2` is in the list being mapped over).
* `select_switch` is a `Defined` term with a hole filled by `destruct (Pos.eq_dec sz1 sz2);
  subst`: `i1` is cast to the width `sz2` (the extraction compares at `VInt_Bounded sz2`), as
  `DynamicValues.eval_iop_integer_base` does.
* `run_exc` iterates over trees (`I := CFGtop A`, in `Type 1`) to a result in `Type`. Rocq's
  `ITree.iter` takes its `I` and `R` in independent universes; `ITree.iter` here takes them in one
  universe, so `run_exc` uses `iter_het`, a private copy of `ITree.iter`'s definition with `I` one
  universe above `R` (not part of the port).
* `fast_mode_object` is Rocq's no-op (the extraction replaces it with an OCaml object holding a
  mutable flag, `ml/extracted/Extract.v`; that replacement is not part of the port).
* `function_denotation` is an `abbrev`, so that a `function_denotation` applies as the function it
  is, as Rocq's definition unfolds.
* Rocq's `Arguments denote_exp _ _ : simpl nomatch` and the lemma `indirectbr_target_In` are not
  ported.
-/

set_option linter.unusedVariables false

namespace Vellvm.Semantics.Denotation

open ITree
open Vellvm.Numeric
open Vellvm.Numeric.Integers (bit_int)
open Vellvm.Numeric.Rocqlib (option_map)
open Vellvm.Utils.StringUtil (Show)
open Vellvm.Utils.ListUtil (map_monad loop_monad find_option)
open Vellvm.Utils.Assoc (assoc)
open Vellvm.Utils.IntMaps (IntMap lookup)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.AstLib
open Vellvm.Syntax.RawIdMaps Vellvm.Syntax.CFG Vellvm.Syntax.ShowAST
open Vellvm.Semantics.EOU Vellvm.Semantics.VellvmIntegers Vellvm.Semantics.VellvmFloats
open Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.IPtr
open Vellvm.Semantics.Interfaces.Pointer
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.Operations
open Vellvm.Semantics.Attributes Vellvm.Semantics.IntrinsicsDefinitions

/-- See src/ml/Extract.v for the special handling of these operation. -/
structure fast_mode : Type where
  mk_fast_mode ::
  fast_mode_set : Bool → Unit
  fast_mode_get : Unit → Bool

export fast_mode (mk_fast_mode fast_mode_set fast_mode_get)

def fast_mode_object : fast_mode :=
  mk_fast_mode (fun (_ : Bool) => ()) (fun (_ : Unit) => false)

/-! ## Uninterpreted denotation

To an `mcfg`, and to every internal syntactic construct of VIR, associate an uninterpreted
interaction tree. The events (`LLVMEvents`): internal calls (`CallE`), external calls
(`ExternalCallE`), calls to intrinsics (`IntrinsicE`), the global environment (`GlobalE`), the
local environment (`LocalE`), the stack of local environments (`StackE`), the memory (`MemoryE`),
the choice of a value for `freeze` (`DrawE`), running out of memory (`OOME`), LLVM exceptions
(`LLVMExcE`), undefined behaviour (`UBE`), debugging (`DebugE`) and failure (`FailureE`).

Checks that annotations impose on values (alignments, parameter and return-value attributes,
`noreturn`/`nounwind`) are pure functions in `Attributes`, lifted here where LangRef applies them.
-/

/-- The size of the second component of an element of a list is below the list's (a proof helper
for the termination of `denote_exp`, not part of the port). -/
private theorem sizeOf_snd_lt_of_mem {α β : Type} [SizeOf α] [SizeOf β] {x : α × β}
    {l : List (α × β)} (h : x ∈ l) : sizeOf x.2 < sizeOf l := by
  have h1 := List.sizeOf_lt_of_mem h
  have h2 : sizeOf x.2 < sizeOf x := by cases x; simp_wf; omega
  omega

/-- `ITree.iter` with the index type `I` one universe above the result type `R` (not part of the
port: Rocq's `ITree.iter` takes `I` and `R` in independent universes; `ITree.iter` here takes them
in one, and `run_exc` iterates over trees to a result in `Type`). The same corecursion as
`ITree.iter`: on `inl i'` take a silent step and loop from `i'`, on `inr r` return `r`. -/
private def iter_het {E : Type → Type} {I : Type 1} {R : Type}
    (body : I → itree E (I ⊕ R)) (i : I) : itree E R :=
  corec (σ := itree E (I ⊕ R))
    (fun t => match observe t with
      | .RetF (.inl i') => .TauF (body i')
      | .RetF (.inr r) => .RetF r
      | .TauF t' => .TauF t'
      | .VisF e k => .VisF e k)
    (body i)

section Denotation

variable [Pa : Params]

/-! ### Ident lookups

Look-ups depend on the nature of the `ident`, that may be local or global. In each case, we simply
trigger the corresponding read event. -/

def lookup_id (i : ident) : MCFGtop dvalue :=
  match i with
  | ID_Global x => gread x
  | ID_Local x => lread x

/-! ### Block addresses

The address of block `b` of function `f` is a pointer to a 1-byte allocation of its own, made when
the global environment is built (see `allocate_block_addresses` in TopLevel.v) and kept under the
reserved global name `blockaddress_id f b`. (A zero-size allocation would not do: consecutive ones
share an address.) The name cannot clash with a global of the program, whose names do not contain
"(". -/

def blockaddress_id (f : function_id) (b : block_id) : raw_id :=
  Name (string% "blockaddress(@" ++ (show_raw_id f ++ (string% ", %" ++
    (show_raw_id b ++ string% ")"))))

/-- The listed block whose address is `z`, given each listed block's address. -/
def indirectbr_target (z : Z) (targets : List (block_id × Option Z)) : Option block_id :=
  option_map Prod.fst (List.find? (fun ((_, a) : block_id × Option Z) =>
    match a with | some a => Z.eqb a z | none => false) targets)

/-! ### Denotation of expressions

`denote_exp top o` is the main entry point for evaluating itree expressions. `top`: the type at
which the expression should be evaluated (if any); `o`: the expression to be evaluated.
INVARIANT: `top` may be `None` only for `EXP_Ident` and the `OP_*` cases. Note that when `top` is
`Some t`, the resulting dvalue can never be a function pointer for a well-typed itree program.
Expressions are denoted as itrees that return a `dvalue`. -/

/-- TODO: move this guy? (`denote_int_syntax` is in `Attributes.v`.) -/
def denote_float_syntax_as_float (t : dtyp) (f : float_syntax) : EOU dvalue :=
  match t with
  | DTYPE_Base (DTYPE_FP .FP_float) =>
      match float32_of_float_syntax f with
      | none => raise_error (string% "bad float literal: " ++ Show.show f)
      | some f => pure (DVALUE_Base (DVALUE_Float f))
  | DTYPE_Base (DTYPE_FP .FP_double) =>
      match float_of_float_syntax f with
      | none => raise_error (string% "bad double literal: " ++ Show.show f)
      | some f => pure (DVALUE_Base (DVALUE_Double f))
  | DTYPE_Base (DTYPE_FP _) => raise_error (string% "unsupported float type")
  | _ => raise_error (string% "bad type for constant float")

def denote_int_syntax_as_int (t : dtyp) (x : int_syntax) : EOU dvalue :=
  match t with
  | DTYPE_Base (DTYPE_I bits) => do
      let v ← coerce_integer_to_int (some bits) (denote_int_syntax x)
      pure (DVALUE_Base v)
  | DTYPE_Base DTYPE_Iptr => do
      let v ← coerce_integer_to_int none (denote_int_syntax x)
      pure (DVALUE_Base v)
  -- LangRef: byte constants are "strictly equivalent to integer constants", so `bN k` carries the
  -- bits of `iN k`.
  | DTYPE_Base (DTYPE_B sz) =>
      pure (DVALUE_Base (DVALUE_B sz (BYTE_I (repr (denote_int_syntax x)))))
  | typ => raise_error (string% "bad type for constant int: " ++ Show.show typ)

/-- Pure type guard for `EXP_Packed_struct`: keeping the `dtyp` dispatch inside `EOU` (rather than
at the itree level) lets proofs treat it as an opaque pure computation. It mentions no value, so
it is the same computation in every instantiation of `Params`. -/
def assert_packed_struct_typ (top : Option dtyp) : EOU Unit :=
  match top with
  | none => raise_error (string% "denote_exp given untyped EXP_Struct")
  | some (DTYPE_Struct true _) => pure ()
  | _ => raise_error (string% "bad type for VALUE_Packed_struct")

/-- Pure accessor for `EXP_Splat`'s vector type annotation; same rationale as
`assert_packed_struct_typ`, except that the guard also extracts the length and element type. -/
def assert_vector_typ (top : Option dtyp) : EOU (N × dtyp) :=
  match top with
  | none => raise_error (string% "denote_exp given untyped EXP_Splat")
  | some (DTYPE_Array true sz t) => pure (sz, t)
  | some _ => raise_error (string% "denote_exp given EXP_Splat with non-vector type")

def NONE : dvalue := DVALUE_Base DVALUE_None

/-- The type of an array or vector literal, read off its (typed) elements. A literal with no
elements has an empty type whatever its element type is, so that one is arbitrary. -/
def array_typ_of_texps (vector : Bool) (es : List (texp dtyp)) : dtyp :=
  DTYPE_Array vector (N.of_nat (List.length es))
    (match es with
     | (t, _) :: _ => t
     | [] => DTYPE_Base DTYPE_Void)

def denote_exp (top : Option dtyp) (o : exp dtyp) : MCFGtop dvalue :=
  match o with
  | EXP_Ident i => lookup_id i

  | EXP_BlockAddress f b => gread (blockaddress_id f b)

  | EXP_Integer x =>
      match top with
      | none => raise (string% "denote_exp given untyped EXP_Integer")
      | some t => EOU_to_itree (denote_int_syntax_as_int t x)

  | EXP_Float x =>
      match top with
      | none => raise (string% "denote_exp given untyped EXP_Float")
      | some t => EOU_to_itree (denote_float_syntax_as_float t x)

  | EXP_Bool b =>
      match b with
      | true => pure (DVALUE_Base (DVALUE_I 1 VellvmIntegers.one))
      | false => pure (DVALUE_Base (DVALUE_I 1 VellvmIntegers.zero))

  | EXP_Null => pure (DVALUE_Base (DVALUE_Pointer null))

  | EXP_Zero_initializer =>
      match top with
      | none => raise (string% "denote_exp given untyped EXP_Zero_initializer")
      | some t => EOU_to_itree (default_dvalue_of_dtyp t)

  | EXP_Cstring es => do
      let vs ← map_monad (fun te => denote_exp (some te.1) te.2) es
      pure (DVALUE_Array false vs)

  -- `undef` is denoted as `poison` (see `EXP_Undef` in LLVMAst.v). Poison is taken at the
  -- literal's type (`poison_of_dtyp`): at an empty type such as `{}` it is the type's one value.
  -- An untyped `poison` does not arise as an operand; it is left as `DVALUE_Poison`.
  | EXP_Undef | EXP_Poison =>
      match top with
      | some t => pure (poison_of_dtyp t)
      | none => pure (DVALUE_Base DVALUE_Poison)

  -- Aggregate literals are built in canonical form (`canonicalize_agg`): a literal all of whose
  -- fields are poison is the value poison. The literal's type is read off its fields, each of
  -- which is typed.
  -- Question: should we do any typechecking for aggregate types here?
  -- Option 1: do no typechecking:
  | EXP_Struct es => do
      let vs ← map_monad (fun te => denote_exp (some te.1) te.2) es
      pure (canonicalize_agg (DTYPE_Struct false (List.map Prod.fst es)) vs)

  -- Option 2: do a little bit of typechecking
  | EXP_Packed_struct es => do
      EOU_to_itree (assert_packed_struct_typ top)
      let vs ← map_monad (fun te => denote_exp (some te.1) te.2) es
      pure (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst es)) vs)

  | EXP_Array es => do
      let vs ← map_monad (fun te => denote_exp (some te.1) te.2) es
      pure (canonicalize_agg (array_typ_of_texps false es) vs)

  | EXP_Vector es => do
      let vs ← map_monad (fun te => denote_exp (some te.1) te.2) es
      pure (canonicalize_agg (array_typ_of_texps true es) vs)

  | OP_IBinop iop dt op1 op2 => do
      let v1 ← denote_exp (some dt) op1
      let v2 ← denote_exp (some dt) op2
      EOU_to_itree (eval_iop iop dt v1 v2)

  | OP_ICmp samesign cmp dt op1 op2 => do
      let v1 ← denote_exp (some dt) op1
      let v2 ← denote_exp (some dt) op2
      EOU_to_itree (eval_icmp samesign cmp dt v1 v2)

  -- TODO: fast_math?
  | OP_FBinop fop _ dt op1 op2 => do
      let v1 ← denote_exp (some dt) op1
      let v2 ← denote_exp (some dt) op2
      EOU_to_itree (eval_fop fop dt v1 v2)

  -- TODO: fast_math?
  | OP_Fneg _ (dt, op) => do
      let v ← denote_exp (some dt) op
      EOU_to_itree (eval_fneg dt v)

  | OP_FCmp fcmp _ dt op1 op2 => do
      let v1 ← denote_exp (some dt) op1
      let v2 ← denote_exp (some dt) op2
      EOU_to_itree (eval_fcmp fcmp dt v1 v2)

  | OP_Conversion ct dt_from op dt_to => do
      let v ← denote_exp (some dt_from) op
      convert ct dt_from v dt_to

  | OP_GetElementPtr flags dt1 (dt2, ptrval) idxs => do
      let vptr ← denote_exp (some dt2) ptrval
      let vs ← map_monad (fun te => denote_exp (some te.1) te.2) idxs
      EOU_to_itree (eval_gep flags dt1 vptr vs)

  | OP_ExtractElement (dt_vec, vecop) (dt_idx, idx) => do
      let vec ← denote_exp (some dt_vec) vecop
      let idx ← denote_exp (some dt_idx) idx
      EOU_to_itree (extract_element vec idx)

  | OP_InsertElement (dt_vec, vecop) (dt_elt, eltop) (dt_idx, idx) => do
      let vec ← denote_exp (some dt_vec) vecop
      -- `denote_exp_base (Some dt_elt) eltop`
      let elt ← (do
        let x ← denote_exp (some dt_elt) eltop
        EOU_to_itree (dvalue_to_dvalue_base x))
      let idx ← denote_exp (some dt_idx) idx
      EOU_to_itree (insert_element dt_vec vec (DVALUE_Base elt) idx)

  | OP_ShuffleVector (dt_vec1, vecop1) (dt_vec2, vecop2) (dt_mask, idxmask) => do
      let vec1 ← denote_exp (some dt_vec1) vecop1
      let vec2 ← denote_exp (some dt_vec2) vecop2
      let idxmask ← denote_exp (some dt_mask) idxmask
      EOU_to_itree (shuffle_vector dt_vec1 vec1 vec2 idxmask)

  | OP_ExtractValue (dt_str, strop) idxs => do
      let str ← denote_exp (some dt_str) strop
      EOU_to_itree (extract_value dt_str str (List.map denote_int_syntax idxs))

  | OP_InsertValue (dt_str, strop) (dt_elt, eltop) idxs => do
      let str ← denote_exp (some dt_str) strop
      let elt ← denote_exp (some dt_elt) eltop
      EOU_to_itree (insert_value dt_str str elt (List.map denote_int_syntax idxs))

  | OP_Select _ (dt, cnd) (dt1, op1) (dt2, op2) => do
      let dcond ← denote_exp (some dt) cnd
      let v1 ← denote_exp (some dt1) op1
      let v2 ← denote_exp (some dt2) op2
      EOU_to_itree (eval_select dcond dt1 v1 v2)

  | EXP_Metadata md =>
      -- METADATA TODO - it isn't clear what the denotations should be
      match md with
      | METADATA_Null => pure (DVALUE_Base (DVALUE_Pointer null))
      | METADATA_Id _ => pure NONE
      | METADATA_Const (dt, ex) => denote_exp (some dt) ex
      | METADATA_Node _ => pure NONE
      | METADATA_Pair _ _ => pure NONE
      | METADATA_Debug _ _ => pure NONE
      | METADATA_File_info _ => pure NONE

  | EXP_Asm _ _ _ _ template _ =>
      raise (string% "denote_exp encountered inlined asm template " ++ template)

  | EXP_Splat (dt, ex) => do
      let szt ← EOU_to_itree (assert_vector_typ top)
      let (sz, t) := szt
      -- use the type from the splat elt
      let v ← denote_exp (some dt) ex
      -- this could be very expensive if the vector is big
      pure (canonicalize_agg (DTYPE_Array true sz t) (List.replicate (N.to_nat sz) v))

  | OP_Freeze (dt, e) => do
      let dv ← denote_exp (some dt) e
      freeze dt dv
termination_by sizeOf o
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := sizeOf_snd_lt_of_mem ‹_ ∈ _›; omega)

def denote_closed_exp (t : dtyp) (e : exp dtyp) : Option dvalue :=
  match observe (denote_exp (some t) e) with
  | .RetF v => some v
  | _ => none

def denote_exp' (t : Option dtyp) (e : exp dtyp) : CFGtop dvalue :=
  withCall (denote_exp t e)

def denote_cmpxchg (id : raw_id) (cpx : cmpxchg dtyp) : CFGtop Unit :=
  -- SAZ: This will have to be revisited when we have a truly concurrent semantics.
  let (ptr_ty, ptr_val) := cpx.c_ptr
  let (cmp_ty, cmp_val) := cpx.c_cmp
  let (new_ty, new_val) := cpx.c_new
  -- Check whether the comparison types agree. LLVM IR requires them to be integer or pointer
  -- types (otherwise the IR is not well formed). Vellvm checks that the types are the same, but
  -- doesn't check their specific type.
  if @decide _ (dtyp_eq_dec cmp_ty new_ty) then do
    -- evaluate the arguments to the instruction
    let ptr_v ← denote_exp' (some ptr_ty) ptr_val
    let cmp_v ← denote_exp' (some cmp_ty) cmp_val
    let new_v ← denote_exp' (some cmp_ty) new_val

    EOU_to_itree (assert_aligned_to ptr_v cpx.c_align
      (string% "cmpxchg with overestimated alignment."))

    -- Perform the load
    let loaded_v ← load cmp_ty ptr_v
    -- Perform the comparison
    -- SAZ: not clear whether this comparison implies "samesign" or not
    let dv ← EOU_to_itree (eval_icmp false .Eq cmp_ty loaded_v cmp_v)
    match dv with
    | DVALUE_Base (DVALUE_I xH comparison_bit) =>
        if equ comparison_bit one then do
          -- They compared as equal: perform the write to memory
          store cmp_ty ptr_v new_v
          -- return a struct with the loaded value and "true"
          let ret_v := DVALUE_Struct false [loaded_v, DVALUE_Base (DVALUE_I 1 one)]
          lwrite id ret_v
        else
          -- They compared as distinct: do not perform the write to memory
          -- return a struct with the loaded value and "false"
          let ret_v := DVALUE_Struct false [loaded_v, DVALUE_Base (DVALUE_I 1 zero)]
          lwrite id ret_v
    | DVALUE_Base DVALUE_Poison => raiseUB (string% "comparing poison in atomiccmpxchg.")
    | _ => raise (string% "Br got non-bool value")
  else
    raise (string% "Ill-typed atomiccmpxchg")

/-- Implement the atomic modify operations in terms of Vellvm dvalues. Note: Langref doesn't seem
to specifiy whether the arithmetic operations should be treated as having (or not) the
signed/wrapping flags activated. Here we (arbitrarily?) set them to false. Similarly, it does not
state whether the `disjoint` flag for `or` can be applied, so we set it to false. -/
def denote_atomic_rmw_operation (a_op : atomic_rmw_operation) (dt : dtyp) (pv : dvalue)
    (val : dvalue) : CFGtop dvalue :=
  match a_op with
  | Axchg =>
      -- xchg: *ptr = val
      pure val
  | Aadd =>
      -- add: *ptr = *ptr + val
      EOU_to_itree (eval_iop (.Add false false) dt pv val)
  | Asub =>
      -- sub: *ptr = *ptr - val
      EOU_to_itree (eval_iop (.Sub false false) dt pv val)
  | Aand =>
      -- and: *ptr = *ptr - val
      EOU_to_itree (eval_iop .And dt pv val)
  | Aor =>
      -- or: *ptr = *ptr | val
      EOU_to_itree (eval_iop (.Or false) dt pv val)
  | Axor =>
      -- xor: *ptr = *ptr ^ val
      EOU_to_itree (eval_iop Xor dt pv val)
  | Anand =>
      -- nand: *ptr = ~( *ptr & val )
      match val with
      | DVALUE_Base (DVALUE_I sz _) =>
          -- SAZ: Is this the best way to get a UValue with 0xFFFF..FFFF bit pattern?
          -- YZ: Same question, but over dvalues
          EOU_to_itree (do
            let and_v ← eval_iop .And dt pv val
            eval_iop (.Sub false false) dt
              (DVALUE_Base (DVALUE_I sz (repr (VInt.max_unsigned (bit_int sz)) : bit_int sz)))
              and_v)
      | _ => raise (string% "atomicrmw nand of non-integer value")
  | Afadd =>
      -- fadd: *ptr = *ptr + val (using floating point arithmetic)
      EOU_to_itree (eval_fop FAdd dt pv val)
  | Afsub =>
      -- fsub: *ptr = *ptr - val (using floating point arithmetic)
      EOU_to_itree (eval_fop FSub dt pv val)
  | Amax
  | Amin
  | Aumax
  | Aumin
  | Afmax
  | Afmin
  | Afmaximum
  | Afminimum
  | Auinc_wrap
  | Audec_wrap
  | Ausub_cond
  | Ausub_sat => raise (string% "Unsupported atomicrwm operation")

def denote_atomicrmw (id : raw_id) (armw : atomicrmw dtyp) : CFGtop Unit :=
  let (ptr_ty, ptr_val) := armw.a_ptr
  let (a_ty, a_val) := armw.a_val
  let a_op := armw.a_operation
  do
  -- evaluate the arguments to the instruction
  let ptr_v ← denote_exp' (some ptr_ty) ptr_val
  let a_v ← denote_exp' (some a_ty) a_val

  EOU_to_itree (assert_aligned_to ptr_v armw.a_align
    (string% "atomicrmw with overestimated alignment."))

  -- Perform the load - load addresses must be unique
  let loaded_v ← load a_ty ptr_v

  let stored_v ← denote_atomic_rmw_operation a_op a_ty loaded_v a_v

  -- Perform the store
  store a_ty ptr_v stored_v

  -- The result is the original value loaded from ptr before the modification
  lwrite id loaded_v
  pure ()

/-- Evaluate a call's arguments, passing each through its call-site attributes (`apply_attrs`);
`msg` reports a violated `noundef`. Each value is paired with the type the call site passes it
at. -/
def denote_call_args (args : List (texp dtyp × List param_attr)) (msg : string) :
    CFGtop (List (dtyp × dvalue)) :=
  map_monad (fun (((t, op), attrs) : texp dtyp × List param_attr) => do
               let v ← denote_exp' (some t) op
               let v' ← apply_attrs attrs msg t v
               pure (t, v')) args

/-! ### Operand bundles

Operand bundles belong to the call, not to the callee (LangRef: "An operand bundle at a call site
cannot change the implementation of the called function"). Every call and invoke evaluates its
bundles' operands at the call (`denote_operand_bundles`); what else a bundle means depends on its
tag and on what is called (`bundle_check`). So far only the bundles of `llvm.assume` mean more;
their checks are in Attributes.v (`assume_bundle_checks`). -/

/-- Evaluate the operand bundles of a call to `f`, and check the ones whose tag means something
for `f`. -/
def denote_operand_bundles (loc : string) (f : exp dtyp) (obs : List (operand_bundle dtyp)) :
    CFGtop Unit := do
  let _ ← map_monad (fun (ob : operand_bundle dtyp) => do
                       let vs ← map_monad (fun (o : operand dtyp) =>
                                             match o with
                                             | SSA_value (t, e) => denote_exp' (some t) e
                                             | Metadata_string _ => pure NONE) (ob_ops ob)
                       match bundle_check (E := CFGEtop) f (ob_tag ob) with
                       | some check => check loc vs
                       | none => pure ()) obs
  pure ()

/-- An instruction has only side-effects, it therefore returns `unit` -/
def denote_instr (i : (instr_id × instr dtyp) × List (metadata dtyp)) (varargs : Option ptr) :
    CFGtop Unit :=
  let (i, md) := i
  -- Record the current source location for the printer/debugger. `set_loc` takes the raw
  -- `file_info` — one pointer write per instruction; the location *string* is only built if an
  -- error branch forces the `err_loc` thunk (extraction is strict, so building it eagerly here
  -- taxed every executed instruction). `bogus` is used under the thunk to keep the effectful
  -- `set_loc` alive through extraction.
  let bogus := set_loc (get_file_info md)
  let err_loc := fun (_ : Unit) => bogus ++ location_error_string md
  match i with

  -- Pure operations
  | (IId id, INSTR_Op op) => do
      let uv ← denote_exp' none op
      lwrite id uv
      pure ()

  -- Allocation
  | (IId id, INSTR_Alloca dt annotations) =>
      let align := explicit_alignment annotations
      do
      (match find_option ann_num_elements annotations with
       | none => do
           let v ← alloca dt 1 align
           lwrite id v
       | some (t, num_exp) => do
           let n ← denote_exp' (some t) num_exp
           -- LangRef (alloca): "If the element count is undef or poison, this instruction has
           -- undefined behavior."
           if dvalue_is_poison n
           then raiseUB (err_loc () ++ string% ": Alloca with poison element count.")
           else do
           let n' ← EOU_to_itree (dvalue_to_dvalue_base n)
           let v ← alloca dt (Z.to_N (dvalue_base_int_unsigned n')) align
           lwrite id v)
      pure ()

  -- Load
  | (IId id, INSTR_Load dt (du, ptr) anns) => do
      let a ← denote_exp' (some du) ptr
      EOU_to_itree (assert_alignment a anns
        (err_loc () ++ string% ": Load with overestimated alignment."))
      let v ← load dt a
      -- the load's !range, then its !nonnull / !align / !noundef metadata, which act like the
      -- corresponding attributes on the loaded value (so a value out of range is UB with
      -- !noundef), then !dereferenceable
      let v ← EOU_to_itree (apply_value_attrs (load_metadata_attrs md)
                   (err_loc () ++ string% ": Loaded value violates !noundef.")
                   dt (value_metadata_range (metadata_range md) dt v))
      assert_load_dereferenceable md v
        (err_loc () ++ string% ": Loaded value violates !dereferenceable.")
      lwrite id v

  -- Store
  | (IVoid _, INSTR_Store (dt, val) (du, ptr) anns) => do
      let v ← denote_exp' (some dt) val
      let a ← denote_exp' (some du) ptr
      EOU_to_itree (assert_alignment a anns
        (err_loc () ++ string% ": Store with overestimated alignment."))
      (match a with
       | DVALUE_Base DVALUE_Poison => raiseUB (err_loc () ++ string% ": Store to poisoned address.")
       | _ => store dt a v)
      pure ()

  | (_, INSTR_Store _ _ _) =>
      raise (err_loc () ++ string% ": ILL-FORMED itree ERROR: Store to non-void ID")

  -- Call
  | (pt, INSTR_Call (dt, f) args anns obs) => do
      let vs ← denote_call_args args (err_loc () ++ string% ": Call argument violates noundef.")
      denote_operand_bundles (err_loc ()) f obs
      let res ←
        match intrinsic_exp f with
        | some s => intrinsic dt s vs varargs
        | none => do
            let fv ← denote_exp' none f
            call dt (anns_cconv anns) fv vs
      -- the call site's function attributes, then its !range metadata and return-value
      -- attributes
      let res ← check_call_return (ann_fun_attributes anns) (ann_ret_attributes anns)
                 (metadata_range md) (err_loc () ++ string% ": Call") dt (List.map Prod.snd vs) res
      let returned_value ←
        match res with
        | .inl exc => raiseLLVM exc
        | .inr dv => pure dv
      match pt with
      | IVoid _ => pure ()
      | IId id => lwrite id returned_value

  | (IVoid _, INSTR_Comment _) => pure ()

  | (pt, INSTR_VAArg (t, ptr_to_args_exp) argty) => do
      let ptr_to_args ← denote_exp' (some (DTYPE_Base DTYPE_Pointer)) ptr_to_args_exp
      let args ← load (DTYPE_Base DTYPE_Pointer) ptr_to_args
      let retv ← load argty args
      let ix ← EOU_to_itree (from_Z 1)
      let args' ← EOU_to_itree (eval_gep gep_no_flags argty args [DVALUE_Base (DVALUE_Iptr ix)])
      store (DTYPE_Base DTYPE_Pointer) ptr_to_args args'
      match pt with
      | IVoid _ => pure ()
      | IId id => lwrite id retv

  | (IId id, INSTR_AtomicCmpXchg cpx) =>
      denote_cmpxchg id cpx

  | (IId id, INSTR_AtomicRMW armw) =>
      denote_atomicrmw id armw
  -- TODO: revisit with a proper concurrency model

  | (_, INSTR_Fence _ _) => pure ()

  -- Landingpad: bind the in-flight exception payload (parked in this frame by the `invoke` that
  -- diverted here) to the result, consuming it — a landingpad reached without a fresh raise is an
  -- error, not a stale read. For the Rust panic subset the clauses are irrelevant: `cleanup` and
  -- a catch-all `catch ptr null` behave identically, both just delivering the payload.
  | (IId id, INSTR_LandingPad _ _ _) => do
      let oe ← stack_get_exc
      match oe with
      | some e => lwrite id e
      | none => raise (err_loc () ++ string% ": landingpad reached with no in-flight exception")
  | (IVoid _, INSTR_LandingPad _ _ _) =>
      raise (err_loc () ++ string% ": landingpad must define a value")

  -- Error states
  | (_, _) => raise (err_loc () ++ string% ": ID / Instr mismatch void / non-void")

/-- Computes the label to be returned by a switch terminator, after evaluation of values assuming
already neither poison nor undef for the selector -/
def select_switch (value : dvalue) (default_dest : block_id)
    (switches : List (dvalue × block_id)) : EOU block_id :=
  match switches with
  | [] => pure default_dest
  | (v, id) :: switches =>
      match value, v with
      | DVALUE_Base (DVALUE_I sz1 i1), DVALUE_Base (DVALUE_I sz2 i2) =>
          match Pos.eq_dec sz1 sz2 with
          | isTrue e =>
              if cmp Integers.Ceq (e ▸ i1 : bit_int sz2) i2
              then pure id
              else select_switch value default_dest switches
          | isFalse _ => raise_error (string% "Ill-typed switch.")
      | _, _ => raise_error (string% "Ill-typed switch.")

/-- A `terminator` either returns from a function call, producing a `dvalue`, or jumps to a new
`block_id`. -/
def denote_terminator (trm : (instr_id × terminator dtyp) × List (metadata dtyp)) :
    CFGtop (block_id ⊕ dvalue) :=
  let ((iid, t), md) := trm
  -- Same lazy-location scheme as `denote_instr`.
  let bogus := set_loc (get_file_info md)
  let err_loc := fun (_ : Unit) => bogus ++ location_error_string md
  match t with

  | TERM_Ret (dt, op) => do
      let dv ← denote_exp' (some dt) op
      pure (.inr dv)

  | TERM_Ret_void =>
      pure (.inr NONE)

  | TERM_Br (dt, op) br1 br2 => do
      let v ← denote_exp' (some dt) op
      match v with
      | DVALUE_Base (DVALUE_I xH comparison_bit) =>
          if equ comparison_bit one then
            pure (.inl br1)
          else
            pure (.inl br2)
      | DVALUE_Base DVALUE_Poison => raiseUB (err_loc () ++ string% ": Branching on poison.")
      | _ => raise (err_loc () ++ string% ": Br got non-bool value")

  | TERM_Br_1 br => pure (.inl br)

  | TERM_Switch (dt, e) default_br dests => do
      let selector ← denote_exp' (some dt) e
      if dvalue_is_poison selector
      then raiseUB (err_loc () ++ string% ": Switching on poison.")
      else do
        -- We evaluate all the selectors. Note that they are enforced to be constants, we could
        -- reflect this in the syntax and avoid this step. The whole elaboration runs in EOU under
        -- a single `lift`: with the `map_monad` in the itree monad, every case paid itree-bind
        -- machinery on every execution (see perf/switch-cases.ll)
        let bid ← EOU_to_itree (do
          let switches ← map_monad
                           (fun ((TInt_Literal sz x, id) : tint_literal × block_id) => do
                              let s ← coerce_integer_to_int (some sz) (denote_int_syntax x)
                              pure (DVALUE_Base s, id))
                           dests
          select_switch selector default_br switches)
        pure (.inl bid)

  | TERM_Unreachable =>
      raiseUB (err_loc () ++ string% ": IMPOSSIBLE: unreachable in reachable position")

  | TERM_Invoke (dt, fnptrval) args to_label unwind_label anns obs => do
      let uvs ← denote_call_args args (err_loc () ++ string% ": Invoke argument violates noundef.")
      denote_operand_bundles (err_loc ()) fnptrval obs
      let fv ← denote_exp' none fnptrval
      let rv ← call dt (anns_cconv anns) fv uvs
      -- the invoke's function attributes, then its !range metadata and return-value attributes
      let rv ← check_call_return (ann_fun_attributes anns) (ann_ret_attributes anns)
                (metadata_range md) (err_loc () ++ string% ": Invoke") dt (List.map Prod.snd uvs) rv
      -- branch to to_label
      match rv with
      | .inl exn => do
          -- Exception case: stash the payload in this frame so the landingpad at `unwind_label`
          -- can retrieve it, then divert there.
          stack_raise exn
          pure (.inl unwind_label)
      | .inr returned_value => do
          (match iid with
           | IVoid _ => pure ()
           | IId id => lwrite id returned_value)
          pure (.inl to_label)

  | TERM_Resume (t, expr) => do
      let exn ← denote_exp' (some t) expr
      raiseLLVM exn

  | TERM_IndirectBr (t, addr) brs fn => do
      -- LangRef (indirectbr): "All possible destination blocks must be listed in the label list,
      -- otherwise this instruction has undefined behavior. This implies that jumps to labels
      -- defined in other functions have undefined behavior as well. If 'address' is poison or
      -- undef, this instruction has undefined behavior." The target is compared by address only,
      -- so a block address that went through `ptrtoint`/`inttoptr` still works.
      let a ← denote_exp' (some t) addr
      if dvalue_is_poison a
      then raiseUB (err_loc () ++ string% ": indirectbr on a poison address.")
      else
        match fn with
        | none => raise (err_loc () ++ string% ": indirectbr outside of a function")
        | some f => do
            let addrs ← map_monad (fun b => do
                                     let ba ← gread (blockaddress_id f b)
                                     pure (dvalue_ptr_address ba)) brs
            match dvalue_ptr_address a with
            | none => raise (err_loc () ++ string% ": indirectbr on a non-pointer")
            | some z =>
                match indirectbr_target z (List.zip brs addrs) with
                | some b => pure (.inl b)
                | none => raiseUB (err_loc () ++
                    string% ": indirectbr to an address that is not one of its listed blocks.")

/-- Denoting a list of instruction simply binds the trees together -/
def denote_code (c : code dtyp) (varargs : Option ptr) : CFGtop Unit :=
  loop_monad (fun i => denote_instr i varargs) c

def denote_phi (bid_from : block_id) (id_p : (local_id × phi dtyp) × List (metadata dtyp)) :
    CFGtop (local_id × dvalue) :=
  let ((id, Phi _ dt args), md) := id_p
  -- Same lazy-location scheme as `denote_instr`.
  let bogus := set_loc (get_file_info md)
  let err_loc := fun (_ : Unit) => bogus ++ location_error_string md
  match assoc bid_from args with
  | some op => do
      let uv ← denote_exp' (some dt) op
      pure (id, uv)
  | none => raise (err_loc () ++ string% ": jump: phi node doesn't include block ")

def denote_phis (bid_from : block_id)
    (phis : List ((local_id × phi dtyp) × List (metadata dtyp))) : CFGtop Unit := do
  let dvs ← map_monad
              (denote_phi bid_from)
              phis
  let _ ← map_monad (fun ((id, dv) : local_id × dvalue) => lwrite id dv) dvs
  pure ()

/-- A block ends with a terminator, it either jumps to another block, or returns a dynamic
value -/
def denote_block (b : block dtyp) (bid_from : block_id) (varargs : Option ptr) :
    CFGtop (block_id ⊕ dvalue) := do
  denote_phis bid_from (blk_phis b)
  denote_code (blk_code b) varargs
  denote_terminator (blk_term b)

/-! Our denotation currently contains two kinds of indirections: jumps to labels, internal to a
cfg, and calls to functions, that jump from a cfg to another. In order to denote a single `cfg`,
we tie the first knot by linking together all the blocks contain in the `cfg`. Note that contrary
to calls, no events have been explicitely introduced for internal jumps. This is due to the _tail
recursive_ nature of these jumps: they only occur as the last instruction of blocks. We hence can
use a `loop` operator to do the linking, as opposed to the more general `mrec` operator that will
be used to link internal calls.

The idea here is simply to enter the body through the `init` `block_id` of the `cfg`. As long as
the computation returns a new label to jump to, we feed it back to the loop. If it ever returns a
dynamic value, we exit the loop by returning the `dvalue`.

Jumps look the target block up in a prebuilt AVL map (cf. `ocfg_map`) rather than scanning the
block list with `find_block`. The map is passed in so `denote_function` can build it once per
function definition rather than once per call. -/

def denote_ocfg_map (bmap : rmap (block dtyp)) (varargs : Option ptr) :
    (block_id × block_id) → CFGtop ((block_id × block_id) ⊕ dvalue) :=
  ITree.iter
    (fun ((bid_from, bid_src) : block_id × block_id) =>
       match RM.find bid_src bmap with
       | none => pure (.inr (.inl (bid_from, bid_src)))
       | some block_src => do
           let bd ← denote_block block_src bid_from varargs
           match bd with
           | .inr dv => pure (.inr (.inr dv))
           | .inl bid_target => pure (.inl (bid_src, bid_target)))

def denote_ocfg (bks : ocfg dtyp) :
    Option ptr → (block_id × block_id) → CFGtop ((block_id × block_id) ⊕ dvalue) :=
  denote_ocfg_map (ocfg_map bks)

def denote_cfg_map (bmap : rmap (block dtyp)) (f : cfg dtyp) (varargs : Option ptr) :
    CFGtop dvalue := do
  let r ← denote_ocfg_map bmap varargs (init f, init f)
  match r with
  | .inl bid => raise (string% "Can't find block in denote_cfg " ++ Show.show bid.2)
  | .inr uv => pure uv

def denote_cfg (f : cfg dtyp) (varargs : Option ptr) : CFGtop dvalue :=
  denote_cfg_map (ocfg_map (blks f)) f varargs

/-! ### Catching a frame-local unwind

`run_exc t` runs `t`; if it raises an `LLVMExc` (the abortive `LLVMExcE` event, produced by
`resume` or by `denote_instr` re-raising an unwinding callee) it reifies the payload as `inl e`; a
normal return becomes `inr a`. Every other event, including the abortive `OOME`/`UBE`/`FailureE`,
is passed through unchanged. Cf. `ITree.Events.Exception.throw_prefix`.

This is applied once per function, at the `denote_function` boundary, to convert that frame's
unwind into the `exc + dvalue` *value* returned by its `Call`. The value (not an abortive event) is
what crosses the `mrec` knot, so a caller's `invoke`/`call` can observe a callee's unwind.

`exc_of_event` selects the `LLVMExcE` summand at its current position in `CFGEtop` (9th summand);
keep the `inr1 .. inl1` depth in sync. -/

def exc_of_event : {X : Type} → CFGEtop X → Option exc
  | _, .inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inr1 (.inl1 (LLVMExc x))))))))) => some x
  | _, _ => none

def run_exc {A : Type} (t : CFGtop A) : CFGtop (exc ⊕ A) :=
  iter_het
    (fun (u : CFGtop A) =>
       (match observe u with
        | .RetF a => Ret (.inr (.inr a))
        | .TauF u' => Ret (.inl u')
        | .VisF e k =>
            match exc_of_event e with
            | some x => Ret (.inr (.inl x))
            | none => Vis e (fun y => Ret (.inl (k y))) : CFGtop (CFGtop A ⊕ (exc ⊕ A))))
    t

/-- The denotation of an itree function is a rocq function that takes a list of dvalues and
returns the appropriate semantics: a function either returns normally with a `dvalue` or unwinds
with an exception `exc`. A function's denotation takes the calling convention of the call site,
the return type the call site expects, and the arguments, each with the type the call site passes
it at (see `Call`). -/
abbrev function_denotation : Type 1 :=
  cconv → dtyp → List (dtyp × dvalue) → CFGtop (exc ⊕ dvalue)

def combine_lists_varargs {A B : Type} (l1 : List A) (l2 : List B) :
    EOU (List (A × B) × List B) :=
  match l1, l2 with
  | [], [] => pure ([], [])
  | x :: xs, y :: ys => do
      let (l, vargs) ← combine_lists_varargs xs ys
      pure ((x, y) :: l, vargs)
  | _, [] =>
      raise_error (string% "combine_lists_varargs: too few arguments")
  | [], vargs =>
      pure ([], vargs)

def pop_call_frame {E : Type → Type} [MemoryE -< E] [StackE -< E] : itree E Unit := do
  stack_pop
  mem_pop

/-- Push call frame, return varargs address. The variadic arguments are stored as a packed
struct, laid out by the types the call site passed them at: a value alone does not determine its
type (poison, empty aggregates). -/
def push_call_frame (df : definition dtyp (cfg dtyp)) (args : List (dtyp × dvalue)) :
    CFGtop ptr := do
  -- We match the arguments variables to the inputs
  let (bs, vs) ← EOU_to_itree (combine_lists_varargs (df_args df) args)
  let dt := DTYPE_Struct true (List.map Prod.fst vs)
  -- generate the corresponding writes to the local stack frame
  mem_push
  stack_push (List.map (fun ((x, (_, v)) : local_id × (dtyp × dvalue)) => (x, v)) bs)
  let varargs ← alloca dt 1 none
  store dt varargs (canonicalize_agg dt (List.map Prod.snd vs))
  match varargs with
  | DVALUE_Base (DVALUE_Pointer varg) =>
      pure varg
  | _ => raise (string% "Non-address returned from alloca of varargs")

def denote_function (df : definition dtyp (cfg dtyp)) : function_denotation :=
  -- Built outside the closure: one block map per definition (see `TopLevel` building `fundefs`),
  -- shared by every call to it.
  let bmap := ocfg_map (blks (df_instrs df))
  -- The attributes declared on the function's parameters and return value (e.g. `noundef`,
  -- `nonnull`) apply on entry and on a normal return.
  let (ret_attrs, args_attrs) := dc_param_attrs (df_prototype df)
  let fname := show_raw_id (dc_name (df_prototype df))
  let fcc := anns_cconv (dc_annotations (df_prototype df))
  fun (cc : cconv) (ret_t : dtyp) (args : List (dtyp × dvalue)) => do
    -- the calling convention, checked on entry so that a mismatch is reported at the call (see
    -- `check_cconv`)
    EOU_to_itree (check_cconv fcc cc fname)
    let args ← apply_args_attrs args_attrs
                 (string% "Argument of " ++ (fname ++ string% " violates noundef.")) args
    let varg ← push_call_frame df args
    -- Catch a frame-local unwind so the result surfaces as `exc + dvalue`. `pop_call_frame` runs
    -- on both the normal and the unwinding path, so the frame is always torn down before the
    -- (value-carried) unwind continues.
    let rv ← run_exc (denote_cfg_map bmap (df_instrs df) (some varg))
    pop_call_frame
    check_call_return (dc_attrs (df_prototype df)) ret_attrs none fname ret_t
      (List.map Prod.snd args) rv

/-! We now turn to the second knot to be tied: a top-level itree program is a set of mutually
recursively defined functions, i.e. `cfg`s. We hence need to resolve this mutually recursive
definition by interpreting away the call events. As mentionned above, calls are not tail
recursive: we need a more general fixpoint operator than `loop`, which `mrec` provides.

A slight complication comes from the fact that not all call events will be interpreted away as
such. Some of them correspond to external calls -- or to intrinsics -- that will be kept
uninterpreted for now. Since the type of `mrec` forces us to get rid of the `CallE` family of
events that we interpret, we therefore cast external calls into an isomorphic family of events that
life in the "right" injection of the `_CFGtop_INTERNAL` effect -/

def lookup_defn (dv : dvalue) (m : IntMap function_denotation) : Option function_denotation :=
  match dv with
  | DVALUE_Base (DVALUE_Pointer addr) =>
      lookup (ptr_to_int addr) m
  | _ => none

def denote_mcfg (fundefs : IntMap function_denotation) (dt : dtyp) (f_value : dvalue)
    (args : List (dtyp × dvalue)) : MCFGtop (dvalue ⊕ dvalue) :=
  mrec (D := CallE) (E := ExternalCallE +' _)
    (fun call =>
       match call with
       | Call dt cc fv args => do
           -- UB through poison or null (see `check_callee`)
           EOU_to_itree (check_callee fv)
           match lookup_defn fv fundefs with
           | some f_den => -- If the call is internal
               -- `f_den` already produces `exc + dvalue` (see `denote_function`), so the
               -- callee's unwind crosses the `mrec` knot as this value.
               f_den cc dt args
           | none => Sum.inr <$> external_call dt fv args)
    (Call dt CC_Ccc f_value args)

end Denotation

end Vellvm.Semantics.Denotation
