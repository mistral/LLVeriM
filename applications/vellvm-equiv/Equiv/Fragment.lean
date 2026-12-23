import Vellvm
import VellvmDriver

/-!
# Fragments F0 and F1

Decidable predicates on Vellvm's AST: the programs that the flagship theorems `equiv_F0` and
`equiv_F1` are about. A program `p` is what Vellvm's parser
produces and its interpreter runs (`VellvmDriver.Program`, before `TopLevel.link_all`).

Each predicate is a `Bool` checker (`f0?`, `f1?`) and the `Prop` it decides (`InF0`, `InF1`). The
checkers are what the harness runs on every corpus program; the theorems take `InF0 p` as a
hypothesis. They are **syntactic and conservative**: everything not listed is outside, so that a
program in F0 or F1 has no construct whose meaning the two sides might read differently for a
reason that is not the operation itself.

## F0: one function, no memory, no calls

* The module: exactly one definition, `@main`; no declarations, no globals, no type definitions,
  no module-level metadata. Comments, `target`, `datalayout`, `source_filename` and attribute
  groups (`#N`) whose attributes are inert (below) may appear.
* `@main`: returns `i32` (`TopLevel.interpreter` calls it at `i32`), with no parameters or with
  `(i32, ptr)` (`argc`, `argv`); no parameter or return attributes; inert function attributes;
  the annotations are linkage, preemption, visibility, `unnamed_addr` and the C calling
  convention only.
* `argc`: for `(i32, ptr)` the two sides agree only when they pass the same `argc`. LLVM2Lean's
  `mainArgs` (`Interp.lean`) passes `argc = 1`; Vellvm passes the length of the interpreter's
  argument list. So the Vellvm observation runs with a singleton argument list
  (`Vellvm in Lean` defaults to `["todo"]`), and `E1` names it.
* Types: integers `iN` only (`TYPE_I`), in every position.
* Operands are **atoms**: a local identifier, an integer or boolean literal, `undef` or `poison`
  (A1: both read `undef` as `poison`). No constant expressions (`OP_*` nested in an operand), no
  globals.
* Instructions: comments, and `INSTR_Op` of
  - `OP_IBinop` (every `ibinop` with its flags: `nuw`, `nsw`, `exact`, `disjoint`);
  - `OP_ICmp` (with `samesign`);
  - `OP_Conversion` of `trunc` (`nuw`, `nsw`), `zext` (`nneg`) and `sext`;
  - `OP_Select` with an `i1` condition and no fast-math flags.

  `OP_Freeze` is **not** in F0: Vellvm's `DrawE` handler answers `freeze poison` with
  `default_dvalue_of_dtyp` (0) while LLVM2Lean's `freezeVal` asks the oracle, so under E1 (every
  oracle) they disagree. `InF0fr`/`InF1fr` (the same with `freeze` allowed) are the fragments of
  the E2 statements at a fixed oracle: F0 drops `freeze` from E1.
* φ-nodes: integer type, no fast-math flags, atom arguments.
* Terminators: `ret` of an integer, `br` (on an `i1`), `br label`, `switch` on an integer,
  `unreachable`.
* Metadata attached to φ-nodes, instructions and terminators: only Vellvm's source positions
  (`METADATA_File_info`, which the parser adds everywhere). In particular no `!llvm.loop`
  (LLVM2Lean reads `llvm.loop.mustprogress`) and no `!range`.

Inert function attributes: `noinline`, `optnone`, `nounwind` (nothing unwinds in F0 and F1),
`uwtable`, `ssp`, `sspstrong`, `sspreq`, `nofree`, `nosync`, string and key-value attributes.
`mustprogress` and `willreturn` are **not** inert: LLVM2Lean makes a silent infinite loop UB under
them, where Vellvm diverges (a difference, not an agreement).

## F1: several functions, direct calls, recursion

F0, and:

* any number of definitions, all with distinct names; `@main` as in F0; the others return an
  integer or `void`, take integer parameters only, and have no parameter or return attributes;
* `ret void` in a `void` function;
* `INSTR_Call` of a function **defined** in the module, named directly (`@f`), **at the callee's
  own signature**: the call's result type is the callee's return type and the arguments match its
  parameters in number and type (Vellvm raises an error on too few arguments and treats extra
  ones as varargs in memory; LLVM2Lean's elaborator turns a mismatching direct call into an
  unsupported indirect one). Integer atom arguments without attributes, no operand bundles, the
  annotations `tail` or `notail` only; the result is an integer, or `void` (then the instruction
  is `IVoid`).

## Well-formedness comes from `Corr`

`InF0` and `InF1` are **syntactic**: they check neither types (an `i64` local used as an `i32`
operand), nor scoping (a use of an undefined local), nor that φ-nodes match the predecessors.
Well-typedness and SSA well-formedness come from the hypothesis `Corr p m` of `equiv_F0`/
`equiv_F1`. `Corr` does not claim that LLVM2Lean's elaborator accepts `p`'s text; it requires
LLVM2Lean's checker on `m` (`m.check = true`: types, scoping, dominance, call signatures), SSA on
the Vellvm side, and `PhisWf` (one φ entry per incoming edge, agreeing entries for one edge;
`Equiv/Corr/Defs.lean`, "Well-formedness"). So for an ill-formed program no `m` exists and the
theorems say nothing about it. Known case: `stage1/upstream/verify.ll` (and its reductions
`verify.r0.ll`, `verify.r1.ll`) is in F0 syntactically, but has a φ with two entries for one
predecessor; Vellvm returns `i32 0` and LLVM2Lean rejects the module (`frontend`). No `m` has
`Corr` with it: `Equiv.Corr.Corr.phisWf` gives `PhisWf` from `Corr`, and
`Equiv.Corr.Examples.not_corr_verify` (`_r0`, `_r1`) refutes it. These are not F0 agreements.

Tested (`VellvmDriver.readAST` and the checkers over the 1978
Vellvm dumps `data/vellvm-ocaml/**/*.v.ast`; one dump does not read): **58** programs in F0,
**60** in F1, 61 in F0fr, 63 in F1fr. The 3 programs in F0fr but not in F0 are the ones with
`freeze` (`stage0/coverage/flags_poison.ll`, `stage0/fidelity/freeze.ll`,
`stage0/fidelity/freezepoison.ll`). Of the 63 in F1fr: 58 agree, 2 diverge on both
sides, 3 are the `verify*.ll` case above.

## On LLVM2Lean's side

The section asks that each fragment be "checked again on the `Corr` image". That predicate on
`IR.Module` belongs with `Corr` (`Equiv/Corr/`); it is stated there, with the lemma that
`Corr p m → InF0 p → InF0L m`.
-/

namespace Equiv.Fragment

open Vellvm.Syntax.LLVMAst

/-- The programs of Vellvm's parser and interpreter (`VellvmDriver.Program`). -/
abbrev Prog := toplevel_entities typ (block typ × List (block typ))

/-! ## Pieces -/

/-- An integer type `iN`. -/
def intTy : typ → Bool
  | TYPE_I _ => true
  | _ => false

/-- The type `i1`. -/
def i1Ty : typ → Bool
  | TYPE_I sz => sz == 1
  | _ => false

/-- An atom: a local identifier, an integer or boolean literal, `undef`, `poison`. -/
def atom : exp typ → Bool
  | EXP_Ident (ID_Local _) => true
  | EXP_Integer _ => true
  | EXP_Bool _ => true
  | EXP_Undef => true
  | EXP_Poison => true
  | _ => false

/-- A typed atom of integer type. -/
def intAtom : typ × exp typ → Bool
  | (t, e) => intTy t && atom e

/-- Only Vellvm's source positions. -/
def mdOk (mds : List (metadata typ)) : Bool :=
  mds.all fun
    | METADATA_File_info _ => true
    | _ => false

/-- A function attribute without meaning in F0 and F1 (see the module docstring). -/
def inertFnAttr : fn_attr → Bool
  | FNATTR_Noinline | FNATTR_Optnone | FNATTR_Nounwind | FNATTR_Uwtable _ | FNATTR_Ssp
  | FNATTR_Sspstrong | FNATTR_Sspreq | FNATTR_Nofree | FNATTR_Nosync | FNATTR_String _
  | FNATTR_Key_value _ => true
  | _ => false

/-- Attribute group `#n` of `p` exists, and **every** group numbered `n` has inert attributes only
(a duplicate number cannot smuggle `mustprogress` in). -/
def inertGroup (p : Prog) (n : int_ast) : Bool :=
  p.any (fun
    | TLE_Attribute_group m _ => m == n
    | _ => false)
  && p.all (fun
    | TLE_Attribute_group m attrs => m != n || attrs.all inertFnAttr
    | _ => true)

/-- A function attribute of a definition: inert, or a group of inert attributes. -/
def fnAttrOk (p : Prog) : fn_attr → Bool
  | FNATTR_Attr_grp n => inertGroup p n
  | a => inertFnAttr a

/-- The annotations a definition may carry. -/
def defAnnOk : annotation typ → Bool
  | ANN_linkage _ | ANN_preemption_specifier _ | ANN_visibility _ | ANN_unnamed_addr _ => true
  | ANN_cconv c => cconv_eqb c CC_Ccc
  | _ => false

/-- The pure operations of F0, at the top of an instruction; operands are atoms. `fr`: `freeze`
is allowed (the `…fr` fragments, for E2 only). -/
def opOk (fr : Bool) : exp typ → Bool
  | OP_IBinop _ t a b => intTy t && atom a && atom b
  | OP_ICmp _ _ t a b => intTy t && atom a && atom b
  | OP_Conversion (CONV_Pure (Trunc _ _)) t a t' => intTy t && atom a && intTy t'
  | OP_Conversion (CONV_Pure (Zext _)) t a t' => intTy t && atom a && intTy t'
  | OP_Conversion (CONV_Pure Sext) t a t' => intTy t && atom a && intTy t'
  | OP_Select fm (tc, c) x y => fm.isEmpty && i1Ty tc && atom c && intAtom x && intAtom y
  | OP_Freeze x => fr && intAtom x
  | _ => false

/-! ## Calls (F1) -/

/-- The same integer type, or both `void`. -/
def sameTy : typ → typ → Bool
  | TYPE_I a, TYPE_I b => a == b
  | TYPE_Void, TYPE_Void => true
  | _, _ => false

/-- The call `t @f(args)` matches the prototype `ft` of `f`: same return type, same number and
types of arguments, no varargs. -/
def sigOk (ft t : typ) (args : List typ) : Bool :=
  match ft with
  | TYPE_Function r ps false =>
      sameTy r t && ps.length == args.length && (ps.zip args).all (fun (p, a) => sameTy p a)
  | _ => false

/-- A direct call to a function in `defs` (names with prototypes), as F1 allows it: at the
callee's signature, integer atom arguments without attributes, no bundles, `tail`/`notail` only;
the result is an integer or `void`. -/
def callOk (defs : List (function_id × typ)) (id : instr_id) : instr typ → Bool
  | INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs =>
      (match defs.find? (fun d => d.1 == f) with
       | some (_, ft) => sigOk ft t (args.map fun ((ty, _), _) => ty)
       | none => false)
      && obs.isEmpty
      && args.all (fun (a, attrs) => intAtom a && attrs.isEmpty)
      && anns.all (fun
          | ANN_tail Tail | ANN_tail Notail => true
          | _ => false)
      && (match t, id with
          | TYPE_I _, IId _ => true
          | TYPE_Void, IVoid _ => true
          | _, _ => false)
  | _ => false

/-! ## Blocks and functions -/

/-- An instruction of the fragment: `calls` is `none` in F0, `some defs` in F1 (the definitions
with their prototypes); `fr` allows `freeze`. -/
def instrOk (fr : Bool) (calls : Option (List (function_id × typ))) :
    instr_id × instr typ → Bool
  | (_, INSTR_Comment _) => true
  | (IId _, INSTR_Op op) => opOk fr op
  | (id, i@(INSTR_Call ..)) => match calls with
      | some defs => callOk defs id i
      | none => false
  | _ => false

/-- A terminator of a function that returns `rt` (`none` for `void`). -/
def termOk (rt : Option Unit) : terminator typ → Bool
  | TERM_Ret v => rt.isSome && intAtom v
  | TERM_Ret_void => rt.isNone
  | TERM_Br (t, c) _ _ => i1Ty t && atom c
  | TERM_Br_1 _ => true
  | TERM_Switch v _ _ => intAtom v
  | TERM_Unreachable => true
  | _ => false

def phiOk : phi typ → Bool
  | Phi fm t args => fm.isEmpty && intTy t && args.all (fun (_, e) => atom e)

def blockOk (fr : Bool) (calls : Option (List (function_id × typ))) (rt : Option Unit)
    (b : block typ) : Bool :=
  b.blk_phis.all (fun ((_, ph), md) => phiOk ph && mdOk md)
  && b.blk_code.all (fun (i, md) => instrOk fr calls i && mdOk md)
  && (let ((_, t), md) := b.blk_term; termOk rt t && mdOk md)

/-- The return type of a definition of the fragment: `some ()` for an integer, `none` for `void`
(only in F1, `allowVoid`); the parameters are integers. `none` overall if the prototype is
outside. -/
def protoRet (allowVoid : Bool) : typ → Option (Option Unit)
  | TYPE_Function r ps false =>
      if ps.all intTy then
        match r with
        | TYPE_I _ => some (some ())
        | TYPE_Void => if allowVoid then some none else none
        | _ => none
      else none
  | _ => none

/-- `@main`'s prototype: `i32 ()` or `i32 (i32, ptr)`. -/
def mainProtoOk : typ → Bool
  | TYPE_Function (TYPE_I sz) [] false => sz == 32
  | TYPE_Function (TYPE_I sz) [TYPE_I sz', TYPE_Pointer _] false => sz == 32 && sz' == 32
  | _ => false

def isMain (f : function_id) : Bool := f == Name (string% "main")

/-- A definition of the fragment. -/
def defOk (p : Prog) (fr : Bool) (calls : Option (List (function_id × typ)))
    (d : definition typ (block typ × List (block typ))) : Bool :=
  let dc := d.df_prototype
  let rt? : Option (Option Unit) :=
    if isMain dc.dc_name then (if mainProtoOk dc.dc_type then some (some ()) else none)
    else protoRet calls.isSome dc.dc_type
  match rt? with
  | none => false
  | some rt =>
      dc.dc_param_attrs.1.isEmpty && dc.dc_param_attrs.2.all List.isEmpty
      && dc.dc_attrs.all (fnAttrOk p) && dc.dc_annotations.all defAnnOk
      && blockOk fr calls rt d.df_instrs.1 && d.df_instrs.2.all (blockOk fr calls rt)

/-- The module-level entities a program of the fragment may contain, besides its definitions. -/
def tleOk : toplevel_entity typ (block typ × List (block typ)) → Bool
  | TLE_Comment _ | TLE_Target _ | TLE_Datalayout _ | TLE_Source_filename _
  | TLE_Attribute_group _ _ | TLE_Definition _ => true
  | _ => false

/-- The names of the definitions of `p`, in order. -/
def defNames (p : Prog) : List function_id :=
  p.filterMap fun
    | TLE_Definition d => some d.df_prototype.dc_name
    | _ => none

def defs (p : Prog) : List (definition typ (block typ × List (block typ))) :=
  p.filterMap fun
    | TLE_Definition d => some d
    | _ => none

/-- The definitions of `p` with their prototypes (the callees of F1). -/
def defSigs (p : Prog) : List (function_id × typ) :=
  (defs p).map fun d => (d.df_prototype.dc_name, d.df_prototype.dc_type)

/-! ## The fragments -/

/-- F0 with `freeze` allowed or not (`fr`). -/
def f0fr? (fr : Bool) (p : Prog) : Bool :=
  p.all tleOk && (defNames p).length == 1 && (defNames p).all isMain
  && (defs p).all (defOk p fr none)
  && (defNames p).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n)

/-- F1 with `freeze` allowed or not (`fr`). -/
def f1fr? (fr : Bool) (p : Prog) : Bool :=
  let names := defNames p
  p.all tleOk && names.contains (Name (string% "main")) && names.Nodup
  && (defs p).all (defOk p fr (some (defSigs p)))
  && names.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n)

/-- **F0**, the checker: one function `@main`, no memory, no calls, no `freeze`. -/
def f0? (p : Prog) : Bool := f0fr? false p

/-- **F1**, the checker: F0 with several functions and direct calls between them. -/
def f1? (p : Prog) : Bool := f1fr? false p

/-- **`InF0 p`**: the program `p` is in fragment F0. -/
def InF0 (p : Prog) : Prop := f0? p = true

/-- **`InF1 p`**: the program `p` is in fragment F1. -/
def InF1 (p : Prog) : Prop := f1? p = true

/-- **`InF0fr p`**: F0 with `freeze`; the fragment of the E2 statement at a fixed oracle only. -/
def InF0fr (p : Prog) : Prop := f0fr? true p = true

/-- **`InF1fr p`**: F1 with `freeze`; the fragment of the E2 statement at a fixed oracle only. -/
def InF1fr (p : Prog) : Prop := f1fr? true p = true

instance (p : Prog) : Decidable (InF0 p) := inferInstanceAs (Decidable (f0? p = true))
instance (p : Prog) : Decidable (InF1 p) := inferInstanceAs (Decidable (f1? p = true))
instance (p : Prog) : Decidable (InF0fr p) := inferInstanceAs (Decidable (f0fr? true p = true))
instance (p : Prog) : Decidable (InF1fr p) := inferInstanceAs (Decidable (f1fr? true p = true))

/-! ## F0 ⊆ F1 -/

theorem opOk_instrOk_mono {fr : Bool} {defs : List (function_id × typ)}
    {i : instr_id × instr typ}
    (h : instrOk fr none i = true) : instrOk fr (some defs) i = true := by
  rcases i with ⟨id, i⟩
  cases i <;> cases id <;> simp_all [instrOk]

theorem blockOk_mono {fr : Bool} {defs : List (function_id × typ)} {rt : Option Unit}
    {b : block typ}
    (h : blockOk fr none rt b = true) : blockOk fr (some defs) rt b = true := by
  simp only [blockOk, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨h.1.1, fun x hx => ⟨opOk_instrOk_mono (h.1.2 x hx).1, (h.1.2 x hx).2⟩⟩, h.2⟩

theorem protoRet_mono {t : typ} {r : Option Unit} (h : protoRet false t = some r) :
    protoRet true t = some r := by
  unfold protoRet at h ⊢
  split at h <;> try cases h
  split at h
  · split at h <;> simp_all
  · cases h

theorem defOk_mono {p : Prog} {fr : Bool} {defs : List (function_id × typ)}
    {d : definition typ (block typ × List (block typ))}
    (h : defOk p fr none d = true) : defOk p fr (some defs) d = true := by
  unfold defOk at h ⊢
  simp only [Option.isSome_none, Option.isSome_some] at h ⊢
  split at h
  · cases h
  · next rt hrt =>
    have hrt' : (if isMain d.df_prototype.dc_name then
        (if mainProtoOk d.df_prototype.dc_type then some (some ()) else none)
        else protoRet true d.df_prototype.dc_type) = some rt := by
      split at hrt
      · simp_all
      · simp only [*]; exact protoRet_mono hrt
    rw [hrt']
    simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
    exact ⟨⟨h.1.1, blockOk_mono h.1.2⟩, fun b hb => blockOk_mono (h.2 b hb)⟩

theorem opOk_fr {e : exp typ} (h : opOk false e = true) : opOk true e = true := by
  cases e <;> simp_all [opOk]
  all_goals (split at h <;> simp_all)

theorem instrOk_fr {calls : Option (List (function_id × typ))} {i : instr_id × instr typ}
    (h : instrOk false calls i = true) : instrOk true calls i = true := by
  rcases i with ⟨id, i⟩
  cases i <;> cases id <;> simp_all [instrOk, opOk_fr]

theorem blockOk_fr {calls : Option (List (function_id × typ))} {rt : Option Unit}
    {b : block typ} (h : blockOk false calls rt b = true) : blockOk true calls rt b = true := by
  simp only [blockOk, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨h.1.1, fun x hx => ⟨instrOk_fr (h.1.2 x hx).1, (h.1.2 x hx).2⟩⟩, h.2⟩

theorem defOk_fr {p : Prog} {calls : Option (List (function_id × typ))}
    {d : definition typ (block typ × List (block typ))}
    (h : defOk p false calls d = true) : defOk p true calls d = true := by
  unfold defOk at h ⊢
  simp only at h ⊢
  generalize (if isMain d.df_prototype.dc_name = true then
      (if mainProtoOk d.df_prototype.dc_type = true then some (some ()) else none)
      else protoRet calls.isSome d.df_prototype.dc_type) = rt? at h ⊢
  cases rt? with
  | none => cases h
  | some rt =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
    exact ⟨⟨h.1.1, blockOk_fr h.1.2⟩, fun b hb => blockOk_fr (h.2 b hb)⟩

/-- F0 is part of F1, with or without `freeze`. -/
theorem f0fr?_f1fr? {fr : Bool} {p : Prog} (h : f0fr? fr p = true) : f1fr? fr p = true := by
  unfold f0fr? f1fr? at *
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨htle, hlen⟩, hmain⟩, hdefs⟩, hni⟩ := h
  refine ⟨⟨⟨⟨htle, ?_⟩, ?_⟩, fun d hd => defOk_mono (hdefs d hd)⟩, hni⟩
  · match hn : defNames p, hlen with
    | [f], _ =>
      have := hmain f (by simp [hn])
      simp [isMain] at this; simp [this]
  · match hn : defNames p, hlen with
    | [f], _ => simp

/-- **F0 is part of F1.** -/
theorem InF0.inF1 {p : Prog} (h : InF0 p) : InF1 p := f0fr?_f1fr? h

/-- `freeze`-free F0 is part of F0 with `freeze`. -/
theorem InF0.inF0fr {p : Prog} (h : InF0 p) : InF0fr p := by
  unfold InF0 InF0fr f0? f0fr? at *
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨⟨h.1.1, fun d hd => defOk_fr (h.1.2 d hd)⟩, h.2⟩

/-! ## Non-vacuity: corpus programs, and mutations

The ASTs below are Vellvm's parser's output for corpus programs (`data/vellvm-ocaml/…`,
the `.v.ast` files), with the source positions (`METADATA_File_info`) left out. -/

section Examples

open Vellvm.Syntax.LLVMAst

private def lit5 : exp typ := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D5 Decimal.Nil)))
private def lit9 : exp typ := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D9 Decimal.Nil)))
private def lit0 : exp typ := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D0 Decimal.Nil)))
private def lit1 : exp typ := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D1 Decimal.Nil)))
private def lit10 : exp typ :=
  EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D1 (Decimal.D0 Decimal.Nil))))
private def loc (s : string) : exp typ := EXP_Ident (ID_Local (Name s))
private def anon (n : Nat) : exp typ := EXP_Ident (ID_Local (Anon (Z.ofInt n)))

private def mainDecl (rt : typ) : declaration typ :=
  mk_declaration (Name (string% "main"))
    (TYPE_Function rt [TYPE_I 32, TYPE_Pointer (some (TYPE_Pointer (some (TYPE_I 8))))] false)
    ([], [[], []]) [] []

private def mainDef (rt : typ) (blks : block typ × List (block typ)) : Prog :=
  [TLE_Definition (mk_definition (mainDecl rt) [Name (string% "argc"), Name (string% "arcv")] blks)]

/-- `tests/llvm-arith/i32/mul.ll` with an operation `op`. -/
private def mulWith (op : exp typ) : Prog :=
  mainDef (TYPE_I 32)
    (mk_block (Anon 0) []
      [((IId (Anon 1), INSTR_Op op), [])]
      ((IVoid 0, TERM_Ret (TYPE_I 32, anon 1)), []) none, [])

/-- `tests/llvm-arith/i32/mul.ll`: `%1 = mul i32 5, 9; ret i32 %1`. -/
def mulLL : Prog := mulWith (OP_IBinop (ibinop.Mul false false) (TYPE_I 32) lit5 lit9)

example : InF0 mulLL := by decide
example : InF1 mulLL := by decide

/-- Mutation: the same with `mul nsw` is still in F0 (flags are part of F0)… -/
example : InF0 (mulWith (OP_IBinop (ibinop.Mul false true) (TYPE_I 32) lit5 lit9)) := by decide
/-- … but not with a constant expression as an operand… -/
example : ¬ InF0 (mulWith (OP_IBinop (ibinop.Mul false false) (TYPE_I 32)
    (OP_IBinop (ibinop.Add false false) (TYPE_I 32) lit5 lit9) lit9)) := by decide
/-- … nor on floats… -/
example : ¬ InF0 (mulWith (OP_FBinop FMul [] (TYPE_FP FP_double) lit5 lit9)) := by decide
/-- … nor with `main` returning `i64` (Vellvm's interpreter calls `main` at `i32`). -/
example : ¬ InF0 (mainDef (TYPE_I 64)
    (mk_block (Anon 0) [] [((IId (Anon 1), INSTR_Op (OP_IBinop (ibinop.Add false false)
      (TYPE_I 64) lit5 lit9)), [])] ((IVoid 0, TERM_Ret (TYPE_I 64, anon 1)), []) none, [])) := by
  decide
/-- Mutation: an `alloca` (memory, F3) is outside. -/
example : ¬ InF0 (mainDef (TYPE_I 32)
    (mk_block (Anon 0) [] [((IId (Anon 1), INSTR_Alloca (TYPE_I 32) []), [])]
      ((IVoid 0, TERM_Ret (TYPE_I 32, lit0)), []) none, [])) := by decide

/-- `tests/ll/phi1.ll` at `i32` (the corpus file returns `i64`): `icmp`, `br`, φ. -/
def phi1 : Prog :=
  mainDef (TYPE_I 32)
    (mk_block (Anon 0) []
      [((IId (Name (string% "b")), INSTR_Op (OP_ICmp false Sgt (TYPE_I 32) lit5 lit10)), [])]
      ((IVoid 0, TERM_Br (TYPE_I 1, loc (string% "b")) (Name (string% "then"))
        (Name (string% "else"))), []) none,
     [mk_block (Name (string% "then")) [] [] ((IVoid 1, TERM_Br_1 (Name (string% "merge"))), [])
        none,
      mk_block (Name (string% "else")) [] [] ((IVoid 2, TERM_Br_1 (Name (string% "merge"))), [])
        none,
      mk_block (Name (string% "merge"))
        [((Name (string% "x"), Phi [] (TYPE_I 32)
          [(Name (string% "then"), lit0), (Name (string% "else"), lit1)]), [])] []
        ((IVoid 3, TERM_Ret (TYPE_I 32, loc (string% "x"))), []) none])

example : InF0 phi1 := by decide

/-- `tests/ll/factrect.ll` with `@main` at `i32`: recursion. -/
def factrect : Prog :=
  let fact := Name (string% "factorial")
  let n := loc (string% "n")
  [TLE_Definition (mk_definition
    (mk_declaration fact (TYPE_Function (TYPE_I 64) [TYPE_I 64] false) ([], [[]]) [] [])
    [Name (string% "n")]
    (mk_block (Anon 0) []
      [((IId (Name (string% "cmp")), INSTR_Op (OP_ICmp false icmp.Eq (TYPE_I 64) n lit0)), [])]
      ((IVoid 0, TERM_Br (TYPE_I 1, loc (string% "cmp")) (Name (string% "ret1"))
        (Name (string% "recurse"))), []) none,
     [mk_block (Name (string% "ret1")) [] [] ((IVoid 1, TERM_Ret (TYPE_I 64, lit1)), []) none,
      mk_block (Name (string% "recurse")) []
        [((IId (Anon 1), INSTR_Op (OP_IBinop (ibinop.Sub false false) (TYPE_I 64) n lit1)), []),
         ((IId (Anon 2), INSTR_Call (TYPE_I 64, EXP_Ident (ID_Global fact))
            [((TYPE_I 64, anon 1), [])] [] []), []),
         ((IId (Anon 3), INSTR_Op (OP_IBinop (ibinop.Mul false false) (TYPE_I 64) n (anon 2))),
           [])]
        ((IVoid 2, TERM_Ret (TYPE_I 64, anon 3)), []) none])),
   TLE_Definition (mk_definition (mainDecl (TYPE_I 32))
    [Name (string% "argc"), Name (string% "arcv")]
    (mk_block (Anon 0) []
      [((IId (Anon 1), INSTR_Call (TYPE_I 64, EXP_Ident (ID_Global fact))
          [((TYPE_I 64, lit5), [])] [] []), [])]
      ((IVoid 0, TERM_Ret (TYPE_I 32, lit0)), []) none, []))]

example : InF1 factrect := by decide
/-- Two functions: not F0. -/
example : ¬ InF0 factrect := by decide
/-- Mutation: a call to an undefined (declared) function is outside F1. -/
example : ¬ InF1 (factrect.map fun
    | TLE_Definition d =>
      if d.df_prototype.dc_name == Name (string% "factorial") then
        TLE_Definition { d with df_prototype :=
          { d.df_prototype with dc_name := Name (string% "fact") } }
      else TLE_Definition d
    | t => t) := by decide
/-- Mutation: `mustprogress` on `@main` takes the program out (LLVM2Lean: a silent infinite loop
is UB under it). -/
example : ¬ InF0 (mulLL.map fun
    | TLE_Definition d => TLE_Definition { d with df_prototype :=
        { d.df_prototype with dc_attrs := [FNATTR_Mustprogress] } }
    | t => t) := by decide
/-- … and so does a group that contains it; a group of inert attributes does not. -/
example : ¬ InF0 (TLE_Attribute_group 0 [FNATTR_Noinline, FNATTR_Mustprogress] :: mulLL.map fun
    | TLE_Definition d => TLE_Definition { d with df_prototype :=
        { d.df_prototype with dc_attrs := [FNATTR_Attr_grp 0] } }
    | t => t) := by decide
example : InF0 (TLE_Attribute_group 0 [FNATTR_Noinline, FNATTR_Nounwind] :: mulLL.map fun
    | TLE_Definition d => TLE_Definition { d with df_prototype :=
        { d.df_prototype with dc_attrs := [FNATTR_Attr_grp 0] } }
    | t => t) := by decide

/-- `@f` of `factrect` declared `i32 (i32)`, to test calls against the signature. -/
private def withFact (ft : typ) (callTy : typ) (args : List (typ × exp typ)) : Prog :=
  factrect.map fun
    | TLE_Definition d =>
      if d.df_prototype.dc_name == Name (string% "factorial") then
        TLE_Definition { d with df_prototype := { d.df_prototype with dc_type := ft } }
      else
        TLE_Definition { d with df_instrs :=
          (mk_block (Anon 0) []
            [((IId (Anon 1), INSTR_Call (callTy, EXP_Ident (ID_Global (Name (string% "factorial"))))
                (args.map fun a => (a, [])) [] []), [])]
            ((IVoid 0, TERM_Ret (TYPE_I 32, lit0)), []) none, []) }
    | t => t

/-- The call at the callee's signature is in F1… -/
example : InF1 (withFact (TYPE_Function (TYPE_I 64) [TYPE_I 64] false) (TYPE_I 64)
    [(TYPE_I 64, lit5)]) := by decide
/-- … a call `i64 @f(i64 5)` to `define i32 @f(i32)` is not… -/
example : ¬ InF1 (withFact (TYPE_Function (TYPE_I 32) [TYPE_I 32] false) (TYPE_I 64)
    [(TYPE_I 64, lit5)]) := by decide
/-- … (F1b) nor a call with too few arguments… -/
example : ¬ InF1 (withFact (TYPE_Function (TYPE_I 64) [TYPE_I 64, TYPE_I 64] false) (TYPE_I 64)
    [(TYPE_I 64, lit5)]) := by decide
/-- … nor with too many (Vellvm: varargs, in memory). -/
example : ¬ InF1 (withFact (TYPE_Function (TYPE_I 64) [TYPE_I 64] false) (TYPE_I 64)
    [(TYPE_I 64, lit5), (TYPE_I 64, lit9)]) := by decide

/-- `%1 = freeze i32 poison; ret i32 %1`. -/
def freezePoison : Prog := mulWith (OP_Freeze (TYPE_I 32, EXP_Poison))

/-- `freeze` is outside F0 and F1 (E1: Vellvm answers 0, LLVM2Lean asks the
oracle)… -/
example : ¬ InF0 freezePoison := by decide
example : ¬ InF1 freezePoison := by decide
/-- … and inside the `fr` fragments of the fixed-oracle statement. -/
example : InF0fr freezePoison := by decide
example : InF1fr freezePoison := by decide
example : InF0fr mulLL := InF0.inF0fr (by decide)

/-- (F4) Two groups numbered `0`, one with `mustprogress`: outside. -/
example : ¬ InF0 (TLE_Attribute_group 0 [FNATTR_Noinline] ::
    TLE_Attribute_group 0 [FNATTR_Mustprogress] :: mulLL.map fun
    | TLE_Definition d => TLE_Definition { d with df_prototype :=
        { d.df_prototype with dc_attrs := [FNATTR_Attr_grp 0] } }
    | t => t) := by decide
/-- A reference to a missing group: outside. -/
example : ¬ InF0 (mulLL.map fun
    | TLE_Definition d => TLE_Definition { d with df_prototype :=
        { d.df_prototype with dc_attrs := [FNATTR_Attr_grp 3] } }
    | t => t) := by decide

end Examples

end Equiv.Fragment
