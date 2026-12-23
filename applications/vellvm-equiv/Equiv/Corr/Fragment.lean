import Equiv.Corr.Sound
import Equiv.Corr.DefAttrs
import Equiv.Fragment

/-!
# Fragments F0 and F1 across `Corr`

`Equiv.Fragment` defines F0 and F1 on the program `p` Vellvm's parser produces. The flagship
theorems also need them on the two programs the semantics run:

* **Vellvm's side**, `lower p : mcfg dtyp`, the linked, type-converted program
  `convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [p] [])))` that
  `TopLevel.interpreter` runs. `InF0D`/`InF1D` (and `…frD`) are F0/F1 on it. They mirror
  `Equiv.Fragment` clause by clause, except for what `lower` erases or rewrites:
  - `convert_types` turns every prototype `TYPE_Function …` into `DTYPE_Pointer`
    (`Vellvm/Syntax/TypToDtyp.lean:96`), so `InF0D` says nothing of prototypes (`mainProtoOk`,
    `protoRet`, `sigOk` have no counterpart);
  - `resolve_module_refs` replaces each attribute group `#n` of a definition by its attributes
    (`expand_fn_attrs`), so `InF0D` asks the attributes themselves to be inert.
  One deliberate difference that `lower` does not cause: `lower` keeps `m_type_defs`, and `InF0D`
  does not require them to be empty, whereas F0 does (`tleOk`). Named types are expanded in the
  bodies by `convert_types`, so they do not matter for `InF0D`'s clauses.
  The lemma `InF0 p → InF0D (lower p)` is `Equiv.Corr.lower_F0`; see also `lower_F1`,
  `lower_F0fr`, and `lower_F1fr` in `Equiv/Corr/Lower.lean`.
* **LLVM2Lean's side**, the module `m`. `InF0L m = bodyF0L m ∧ sigF0L m`: the instructions,
  terminators and operands of F0 (`bodyF0L`), and the functions' signatures (`sigF0L`).

`Corr` relates `lower p` to `m`, so it cannot see prototypes. **`CorrP p m`**, the relation of the
flagship theorems, is `Corr (lower p) m` together with `ProtoRel p m`: each definition's prototype in
`p` is its function's type in `m` (`TyRel`, after `typ_to_dtyp`). Then

* `Corr q m → InF0D q → bodyF0L m` (`bodyF0L_of_corr`), and the F1 and `fr` analogues;
* `InF0 p → ProtoRel p m → sigF0L m` (`sigF0L_of_protoRel`), and the F1 analogue;

so `InF0 p → CorrP p m → InF0L m`, with `lower_F0`. `corrP? p m` decides `CorrP`
(`corrP?_sound`); the kernel runs it on literals (`Equiv.Corr.Literal`), except `lower`, whose
`typ_to_dtyp` is well-founded recursion: the examples rewrite `lower p` with `simp`
(`lower_poisonBr`).

Well-formedness (types, scoping, SSA, a call at its callee's type, `Module.wf`'s other checks) is not
repeated here: `Corr` contains `m.check = true`, and `PhisWf` (φ-nodes match the predecessors, which
`Module.wf` cannot see because the elaborator has already turned φ-nodes into jump arguments).
-/

namespace Equiv.Corr

open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)

/-! ## The lowering -/

/-- **The program Vellvm's interpreter runs** for the parsed program `p`
(`Vellvm/Semantics/TopLevel.lean:162,323-331`, `VellvmDriver/Main.lean`). -/
def lower (p : Equiv.Fragment.Prog) : VProg :=
  Vellvm.Syntax.TypToDtyp.convert_types (Vellvm.Syntax.CFG.mcfg_of_tle
    (Vellvm.Semantics.TopLevel.link Vellvm.Semantics.TopLevel.PREDEFINED_FUNCTIONS
      (Vellvm.Semantics.TopLevel.link_all [p] [])))

/-! ## F0 and F1 on `mcfg dtyp` -/

section D

open Vellvm.Syntax.LLVMAst

/-- An integer type `iN`. -/
def intTyD : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I _) => true
  | _ => false

/-- The type `i1`. -/
def i1TyD : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I .xH) => true
  | _ => false

/-- An atom (`Equiv.Fragment.atom`). -/
def atomD : exp dtyp → Bool
  | EXP_Ident (ID_Local _) => true
  | EXP_Integer _ => true
  | EXP_Bool _ => true
  | EXP_Undef => true
  | EXP_Poison => true
  | _ => false

def intAtomD : dtyp × exp dtyp → Bool
  | (t, e) => intTyD t && atomD e

/-- `Equiv.Fragment.defAnnOk`. -/
def defAnnOkD : annotation dtyp → Bool
  | ANN_linkage _ | ANN_preemption_specifier _ | ANN_visibility _ | ANN_unnamed_addr _ => true
  | ANN_cconv c => cconv_eqb c CC_Ccc
  | _ => false

/-- `Equiv.Fragment.opOk`. -/
def opOkD (fr : Bool) : exp dtyp → Bool
  | OP_IBinop _ t a b => intTyD t && atomD a && atomD b
  | OP_ICmp _ _ t a b => intTyD t && atomD a && atomD b
  | OP_Conversion (CONV_Pure (Trunc _ _)) t a t' => intTyD t && atomD a && intTyD t'
  | OP_Conversion (CONV_Pure (Zext _)) t a t' => intTyD t && atomD a && intTyD t'
  | OP_Conversion (CONV_Pure Sext) t a t' => intTyD t && atomD a && intTyD t'
  | OP_Select fm (tc, c) x y => fm.isEmpty && i1TyD tc && atomD c && intAtomD x && intAtomD y
  | OP_Freeze x => fr && intAtomD x
  | _ => false

/-- `Equiv.Fragment.callOk` without the callee's prototype (which `lower` erases): a direct call
of a function named in `defs`, integer atom arguments without attributes, no bundles,
`tail`/`notail` only, an integer or `void` result. -/
def callOkD (defs : List function_id) (id : instr_id) : instr dtyp → Bool
  | INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs =>
      defs.contains f
      && obs.isEmpty
      && args.all (fun (a, attrs) => intAtomD a && attrs.isEmpty)
      && anns.all (fun
          | ANN_tail Tail | ANN_tail Notail => true
          | _ => false)
      && (match t, id with
          | .DTYPE_Base (.DTYPE_I _), IId _ => true
          | .DTYPE_Base .DTYPE_Void, IVoid _ => true
          | _, _ => false)
  | _ => false

/-- `Equiv.Fragment.instrOk`. -/
def instrOkD (fr : Bool) (calls : Option (List function_id)) : instr_id × instr dtyp → Bool
  | (_, INSTR_Comment _) => true
  | (IId _, INSTR_Op op) => opOkD fr op
  | (id, i@(INSTR_Call ..)) => match calls with
      | some defs => callOkD defs id i
      | none => false
  | _ => false

/-- `Equiv.Fragment.termOk`, without the return type of the prototype: `ret void` in F1 only. -/
def termOkD (calls : Bool) : terminator dtyp → Bool
  | TERM_Ret v => intAtomD v
  | TERM_Ret_void => calls
  | TERM_Br (t, c) _ _ => i1TyD t && atomD c
  | TERM_Br_1 _ => true
  | TERM_Switch v _ _ => intAtomD v
  | TERM_Unreachable => true
  | _ => false

def phiOkD : phi dtyp → Bool
  | Phi fm t args => fm.isEmpty && intTyD t && args.all (fun (_, e) => atomD e)

/-- `Equiv.Fragment.blockOk`. -/
def blockOkD (fr : Bool) (calls : Option (List function_id)) (b : block dtyp) : Bool :=
  b.blk_phis.all (fun ((_, ph), md) => phiOkD ph && mdPosOnly md)
  && b.blk_code.all (fun (i, md) => instrOkD fr calls i && mdPosOnly md)
  && (let ((_, t), md) := b.blk_term; termOkD calls.isSome t && mdPosOnly md)

/-- `Equiv.Fragment.defOk` without the prototype; the function attributes are inert themselves
(`resolve_module_refs` expanded the groups). -/
def defOkD (fr : Bool) (calls : Option (List function_id)) (d : VDef) : Bool :=
  let dc := d.df_prototype
  dc.dc_param_attrs.1.isEmpty && dc.dc_param_attrs.2.all List.isEmpty
  && dc.dc_attrs.all Equiv.Fragment.inertFnAttr && dc.dc_annotations.all defAnnOkD
  && d.df_instrs.blks.all (blockOkD fr calls)

/-- The names of the definitions. -/
def defNamesD (q : VProg) : List function_id := q.m_definitions.map (·.df_prototype.dc_name)

/-- F0 on `mcfg dtyp`, with `freeze` or not (`fr`): no globals, no declarations, one definition,
`@main`. -/
def f0frD? (fr : Bool) (q : VProg) : Bool :=
  q.m_globals.isEmpty && q.m_declarations.isEmpty
  && defNamesD q == [Name (string% "main")]
  && q.m_definitions.all (defOkD fr none)
  && (defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n)

/-- F1 on `mcfg dtyp`, with `freeze` or not (`fr`): distinct names, `@main` among them, direct
calls of the definitions. -/
def f1frD? (fr : Bool) (q : VProg) : Bool :=
  q.m_globals.isEmpty && q.m_declarations.isEmpty
  && (defNamesD q).contains (Name (string% "main")) && (defNamesD q).Nodup
  && q.m_definitions.all (defOkD fr (some (defNamesD q)))
  && (defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n)

/-- **`InF0D q`**: the lowered program `q` is in F0. -/
def InF0D (q : VProg) : Prop := f0frD? false q = true
/-- **`InF1D q`**: the lowered program `q` is in F1. -/
def InF1D (q : VProg) : Prop := f1frD? false q = true
def InF0frD (q : VProg) : Prop := f0frD? true q = true
def InF1frD (q : VProg) : Prop := f1frD? true q = true

instance (q : VProg) : Decidable (InF0D q) := inferInstanceAs (Decidable (_ = true))
instance (q : VProg) : Decidable (InF1D q) := inferInstanceAs (Decidable (_ = true))
instance (q : VProg) : Decidable (InF0frD q) := inferInstanceAs (Decidable (_ = true))
instance (q : VProg) : Decidable (InF1frD q) := inferInstanceAs (Decidable (_ = true))

/-- In F1/F1fr every definition has inert function attributes only (`defOkD`). -/
theorem f1frD?_inert {fr : Bool} {q : VProg} (h : f1frD? fr q = true) :
    ∀ d ∈ q.m_definitions, d.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true := by
  intro d hd
  unfold f1frD? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have := h.1.2 d hd
  simp only [defOkD, Bool.and_eq_true] at this
  exact this.1.1.2

end D

/-! ## F0 and F1 on `IR.Module` -/

section L

open LLVM2Lean.IR

/-- An integer type. -/
def intTyL : Ty → Bool
  | .int _ => true
  | _ => false

/-- An operand of the fragment: a local, an integer literal, `undef` or `poison` of an integer
type (the images of the atoms under `OpdRel`). -/
def opdL : Opd → Bool
  | .loc _ => true
  | .const (.int _ _) => true
  | .const (.undef (.int _)) => true
  | .const (.poison (.int _)) => true
  | _ => false

/-- A direct call of F1: a defined callee, integer arguments without attributes, no attribute,
`!range` or calling convention, `tail`/`notail` or no marker, an integer or `void` result. -/
def callL (c : Call) : Bool :=
  (match c.callee with
   | .defined _ => true
   | _ => false)
  && c.args.all (fun a => intTyL a.ty && opdL a.val && decide (a.attrs = {}))
  && decide (c.attrs = {}) && decide (c.retAttrs = {}) && decide (c.md = {}) && c.cc.isNone
  && decide (c.tail = .none ∨ c.tail = .tail ∨ c.tail = .notail)
  && !c.fty.varargs && c.fty.params.all intTyL
  && (intTyL c.fty.ret || decide (c.fty.ret = .void))

/-- An instruction of the fragment (`fr`: `freeze` allowed; `calls`: F1's direct calls). -/
def instL (fr calls : Bool) : Inst → Bool
  | .bin _ _ _ a b none => opdL a && opdL b
  | .icmp _ _ t a b => intTyL t && opdL a && opdL b
  | .cast op _ s d a =>
      decide (op = .trunc ∨ op = .zext ∨ op = .sext) && intTyL s && intTyL d && opdL a
  | .select ct t c a b => decide (ct = .int 1) && intTyL t && opdL c && opdL a && opdL b
  | .freeze t a => fr && intTyL t && opdL a
  | .call c => calls && callL c
  | _ => false

def jumpL (j : Jump) : Bool := j.args.all opdL

/-- A terminator of the fragment: `ret void` in F1 only. -/
def termL (calls : Bool) : Term → Bool
  | .ret (some o) => opdL o
  | .ret none => calls
  | .br j => jumpL j
  | .condBr c j1 j2 => opdL c && jumpL j1 && jumpL j2
  | .switch _ c jd cs => opdL c && jumpL jd && cs.all (fun (_, j) => jumpL j)
  | .unreachable => true
  | _ => false

/-- A block of the fragment; the parameters of a block other than the entry (the φ-nodes) are
integers (the entry's are the function's, `sigL`). -/
def blockL (fr calls : Bool) (l : Nat) (b : Block) : Bool :=
  (l == 0 || b.params.all intTyL) && b.landing.isNone
  && b.insts.all (instL fr calls) && termL calls b.term

/-- A function body of the fragment, only inert function attributes (`inertAttrsL`), and no calling
convention, personality or dropped address-taken label. -/
def funcL (fr calls : Bool) (fn : Func) : Bool :=
  inertAttrsL fn.attrs && fn.cc.isNone && fn.personality.isNone && fn.deadLabels == 0
  && decide (fn.retAttrs = {}) && fn.paramAttrs.all (decide <| · = {})
  && (fn.blocks.toList.zipIdx).all (fun (b, l) => blockL fr calls l b)

/-- **The bodies of F0/F1 on LLVM2Lean's side**: no globals, declarations or kernel functions; no
`!llvm.loop` side tables; one function in F0 (`calls = false`); every function body in the
fragment. `unnamed_addr` definitions are allowed, as F0's `defAnnOk` allows the annotation:
`m.unnamedFns` only makes their addresses unobservable, and F0/F1 take no function's address.
An `unnamed_addr` *function* is observable only through its address (comparing or merging it),
which F0-F5 cannot form, so F6 has to revisit it. (`unnamed_addr` globals, allowed from F4, are
excluded here anyway: `m.globals.size = 0`; F4's `GlobalRel` relates the annotation as written. Their
addresses too are observable only through pointer `icmp`/`ptrtoint`, which are F6-only, so F6 has
to revisit both.) -/
def bodyL? (fr calls : Bool) (m : Module) : Bool :=
  m.globals.size == 0 && m.decls.size == 0 && m.kernels.isEmpty
  && m.mpLatches.isEmpty && m.mpOpen.isEmpty
  && (calls || m.funcs.size == 1)
  && m.funcs.all (funcL fr calls)

/-- `@main`'s type: `i32 ()` or `i32 (i32, ptr)`. -/
def mainSigL (t : FnTy) : Bool :=
  decide (t = { params := [], ret := .int 32, varargs := false }
    ∨ t = { params := [.int 32, .ptr 0], ret := .int 32, varargs := false })

/-- **The signatures of F0/F1 on LLVM2Lean's side**: a function `@main` of type `mainSigL`; in F0
it is the only one; in F1 the others take integers and return an integer or `void`. -/
def sigL? (calls : Bool) (m : Module) : Bool :=
  m.funcs.any (·.name == "main")
  && m.funcs.all (fun fn =>
      if fn.name == "main" then mainSigL fn.ty
      else calls && !fn.ty.varargs && fn.ty.params.all intTyL
        && (intTyL fn.ty.ret || decide (fn.ty.ret = .void)))

/-! Named projections of `bodyL?`, for consumers (so that a change of its conjuncts does not
break positional projections downstream). -/

theorem bodyL?_globals {fr calls m} (h : bodyL? fr calls m = true) : m.globals.size = 0 := by
  simp only [bodyL?, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1

theorem bodyL?_decls {fr calls m} (h : bodyL? fr calls m = true) : m.decls.size = 0 := by
  simp only [bodyL?, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.2

theorem bodyL?_kernels {fr calls m} (h : bodyL? fr calls m = true) : m.kernels.isEmpty = true := by
  simp only [bodyL?, Bool.and_eq_true] at h; exact h.1.1.1.1.2

theorem bodyL?_funcs {fr calls m} (h : bodyL? fr calls m = true) :
    m.funcs.all (funcL fr calls) = true := by
  simp only [bodyL?, Bool.and_eq_true] at h; exact h.2

def bodyF0L (m : Module) : Prop := bodyL? false false m = true
def bodyF1L (m : Module) : Prop := bodyL? false true m = true
def bodyF0frL (m : Module) : Prop := bodyL? true false m = true
def bodyF1frL (m : Module) : Prop := bodyL? true true m = true
def sigF0L (m : Module) : Prop := sigL? false m = true
def sigF1L (m : Module) : Prop := sigL? true m = true

/-- **`InF0L m`**: the module `m` is in F0. -/
def InF0L (m : Module) : Prop := bodyF0L m ∧ sigF0L m
/-- **`InF1L m`**: the module `m` is in F1. -/
def InF1L (m : Module) : Prop := bodyF1L m ∧ sigF1L m
def InF0frL (m : Module) : Prop := bodyF0frL m ∧ sigF0L m
def InF1frL (m : Module) : Prop := bodyF1frL m ∧ sigF1L m

instance (m : Module) : Decidable (InF0L m) :=
  inferInstanceAs (Decidable (bodyL? false false m = true ∧ sigL? false m = true))
instance (m : Module) : Decidable (InF1L m) :=
  inferInstanceAs (Decidable (bodyL? false true m = true ∧ sigL? true m = true))
instance (m : Module) : Decidable (InF0frL m) :=
  inferInstanceAs (Decidable (bodyL? true false m = true ∧ sigL? false m = true))
instance (m : Module) : Decidable (InF1frL m) :=
  inferInstanceAs (Decidable (bodyL? true true m = true ∧ sigL? true m = true))

end L

/-! ## Prototypes: `ProtoRel` and `CorrP` -/

section P

open Vellvm.Syntax.LLVMAst
open Equiv.Bridge (TyRel TyRelList)

/-- The named types of `p`, the environment of `convert_types` (`m_type_defs`;
`resolve_module_refs` and `link` keep them). -/
def typeDefs (p : Equiv.Fragment.Prog) : List (ident × typ) :=
  p.flatMap Vellvm.Syntax.CFG.type_defs_of

/-- The prototype of the definition `d` is the type of `fn`: same name, the return type and the
parameter types related by `TyRel` after `typ_to_dtyp env`, the same `varargs`. -/
def ProtoRel1 (env : List (ident × typ)) (d : definition typ (block typ × List (block typ)))
    (fn : LLVM2Lean.IR.Func) : Prop :=
  d.df_prototype.dc_name = Name (string.ofString fn.name) ∧
  ∃ r ps va, d.df_prototype.dc_type = TYPE_Function r ps va ∧ va = fn.ty.varargs ∧
    TyRel (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env r) fn.ty.ret ∧
    TyRelList (ps.map (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env)) fn.ty.params

/-- **`ProtoRel p m`**: the definitions of `p` and the functions of `m`, in order (as `Corr`
relates them), have related prototypes. -/
def ProtoRel (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) : Prop :=
  (Equiv.Fragment.defs p).length = m.funcs.size ∧
  ∀ x ∈ (Equiv.Fragment.defs p).zip m.funcs.toList, ProtoRel1 (typeDefs p) x.1 x.2

/-- **`CorrP p m`**: the relation of the flagship theorems. The program `p` that Vellvm parses and
the module `m` correspond: `Corr` on the lowered program, and the prototypes `lower` erases. -/
def CorrP (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) : Prop :=
  Corr (lower p) m ∧ ProtoRel p m

/-! ### The checker -/

/-- The LLVM2Lean type of a vector lane type: integers, pointers and the floating-point types
`fpTy?` relates (Vellvm's `vector_dtyp_base` minus `iptr` and `b<N>`). -/
def laneToTy? : typ → Option LLVM2Lean.IR.Ty
  | TYPE_I sz => some (.int sz.toNat)
  | TYPE_Pointer _ => some (.ptr 0)
  | TYPE_FP v => (Equiv.Bridge.fpTy? v).map .fp
  | _ => none

mutual
/-- The LLVM2Lean type of a Vellvm type without named types, if the checker knows it: integers,
pointers, `void`, the floating-point types, and arrays, structs (packed or not) and
vectors of them, i.e. the by-value aggregate and vector types `TyRel` relates (incomplete, sound:
`typToTy?_sound`). Structural, so the kernel evaluates it, unlike `typ_to_dtyp`. -/
def typToTy? : typ → Option LLVM2Lean.IR.Ty
  | TYPE_I sz => some (.int sz.toNat)
  | TYPE_Pointer _ => some (.ptr 0)
  | TYPE_Void => some .void
  | TYPE_FP v => (Equiv.Bridge.fpTy? v).map .fp
  | TYPE_Array n t => (typToTy? t).map (.arr n.toNat)
  | TYPE_Struct fs => (typsToTys? fs).map (.struct false)
  | TYPE_Packed_struct fs => (typsToTys? fs).map (.struct true)
  | TYPE_Vector n t => (laneToTy? t).map (.vec n.toNat)
  | _ => none

def typsToTys? : List typ → Option (List LLVM2Lean.IR.Ty)
  | [] => some []
  | t :: ts => do
    let t' ← typToTy? t
    let ts' ← typsToTys? ts
    pure (t' :: ts')
end

/-- The checker of `ProtoRel1`. -/
def protoRel1? (d : definition typ (block typ × List (block typ))) (fn : LLVM2Lean.IR.Func) :
    Bool :=
  decide (d.df_prototype.dc_name = Name (string.ofString fn.name)) &&
  match d.df_prototype.dc_type with
  | TYPE_Function r ps va =>
    va == fn.ty.varargs && typToTy? r == some fn.ty.ret && typsToTys? ps == some fn.ty.params
  | _ => false

/-- The checker of `ProtoRel`. -/
def protoRel? (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) : Bool :=
  (Equiv.Fragment.defs p).length == m.funcs.size &&
  ((Equiv.Fragment.defs p).zip m.funcs.toList).all (fun x => protoRel1? x.1 x.2)

/-- **The checker of `CorrP`.** -/
def corrP? (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) : Except String Unit := do
  corr? (lower p) m
  check (protoRel? p m) "the prototypes differ"

end P

/-! ## Proofs -/

section Proofs

open Vellvm.Syntax.LLVMAst
open Equiv.Bridge (TyRel TyRelList)
open Equiv.Fragment (defs defNames isMain mainProtoOk protoRet defOk)

/-! ### `string.ofString` is injective (function names) -/

theorem ba_loop (bs : ByteArray) : ∀ k i r, i + k = bs.size →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro k; induction k with
  | zero =>
    intro i r h; unfold ByteArray.toList.loop
    have h1 : ¬ i < bs.size := by omega
    have h2 : bs.data.toList.length ≤ i := by
      rw [Array.length_toList]; exact Nat.le_of_eq (by rw [← ByteArray.size_data] at h; omega)
    simp only [h1, ↓reduceIte, List.drop_eq_nil_of_le h2, List.append_nil]
  | succ k ih =>
    intro i r h; unfold ByteArray.toList.loop
    have hi : i < bs.size := by omega
    simp only [hi, ↓reduceIte]
    rw [ih (i+1) _ (by omega)]
    have hl : i < bs.data.toList.length := by rw [Array.length_toList, ByteArray.size_data]; exact hi
    rw [List.drop_eq_getElem_cons hl]
    have : bs.get! i = bs.data.toList[i] := by simp [ByteArray.get!, hi]
    simp [this]
theorem ba_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList; rw [ba_loop bs bs.size 0 [] (by omega)]; simp
set_option maxRecDepth 20000 in
theorem ascii_rt_fin : ∀ n : Fin 256, (ascii.ofNat n.val).toNat = n.val := by decide
theorem ascii_rt (b : UInt8) : (ascii.ofNat b.toNat).toNat.toUInt8 = b := by
  have := ascii_rt_fin ⟨b.toNat, b.toNat_lt⟩
  simp only at this; rw [this]; simp
theorem toBytes_ofString (s : String) : (string.ofString s).toBytes = s.toUTF8.toList := by
  unfold string.ofString string.toBytes
  generalize s.toUTF8.toList = l
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.foldr_cons, string.list_ascii_of_string, List.map_cons, ascii_rt]
    rw [ih]
theorem ofString_inj {a b : String} (h : string.ofString a = string.ofString b) : a = b := by
  have := congrArg string.toBytes h
  rw [toBytes_ofString, toBytes_ofString, ba_toList, ba_toList] at this
  apply String.toByteArray_inj.1
  rw [← String.toUTF8_eq_toByteArray, ← String.toUTF8_eq_toByteArray]
  cases ha : a.toUTF8; cases hb : b.toUTF8
  rw [ha, hb] at this; simp only at this; rw [Array.toList_inj] at this; rw [this]

theorem mem_zip_left {α β} : ∀ {l1 : List α} {l2 : List β}, l1.length = l2.length →
    ∀ {a}, a ∈ l1 → ∃ b, (a, b) ∈ l1.zip l2
  | [], _, _, _, ha => by cases ha
  | x :: l1, [], h, _, _ => by cases h
  | x :: l1, y :: l2, h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := mem_zip_left (l1 := l1) (l2 := l2) (by simpa using h) ha
      exact ⟨b, List.mem_cons_of_mem _ hb⟩

theorem mem_zip_right {α β} : ∀ {l1 : List α} {l2 : List β}, l1.length = l2.length →
    ∀ {b}, b ∈ l2 → ∃ a, (a, b) ∈ l1.zip l2
  | _, [], _, _, hb => by cases hb
  | [], _ :: _, h, _, _ => by cases h
  | x :: l1, y :: l2, h, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨x, by simp⟩
    · obtain ⟨a, ha⟩ := mem_zip_right (l1 := l1) (l2 := l2) (by simpa using h) hb
      exact ⟨a, List.mem_cons_of_mem _ ha⟩

theorem defNames_eq (p : Equiv.Fragment.Prog) :
    defNames p = (defs p).map (·.df_prototype.dc_name) := by
  unfold defNames defs
  induction p with
  | nil => rfl
  | cons t p ih => cases t <;> simp [ih]

theorem string_main : (string% "main") = string.ofString "main" := by decide +kernel

theorem name_main_iff {s : String} :
    isMain (Name (string.ofString s)) = true ↔ s = "main" := by
  unfold isMain
  rw [string_main]
  constructor
  · intro h
    have h := eq_of_beq h
    injection h with h
    exact ofString_inj h
  · rintro rfl; exact beq_self_eq_true _

theorem typ_to_dtyp_I (env : List (ident × typ)) (sz) :
    Vellvm.Syntax.TypToDtyp.typ_to_dtyp env (TYPE_I sz) = .DTYPE_Base (.DTYPE_I sz) := by
  rw [Vellvm.Syntax.TypToDtyp.typ_to_dtyp]; simp [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option]
theorem typ_to_dtyp_Pointer (env : List (ident × typ)) (t) :
    Vellvm.Syntax.TypToDtyp.typ_to_dtyp env (TYPE_Pointer t) = .DTYPE_Base .DTYPE_Pointer := by
  rw [Vellvm.Syntax.TypToDtyp.typ_to_dtyp]; simp [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option]
theorem typ_to_dtyp_Void (env : List (ident × typ)) :
    Vellvm.Syntax.TypToDtyp.typ_to_dtyp env TYPE_Void = .DTYPE_Base .DTYPE_Void := by
  rw [Vellvm.Syntax.TypToDtyp.typ_to_dtyp]; simp [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option]

/-- The prototype a definition of the fragment has. -/
theorem defOk_proto {p fr calls d} (h : defOk p fr calls d = true) :
    (isMain d.df_prototype.dc_name = true → mainProtoOk d.df_prototype.dc_type = true) ∧
    (isMain d.df_prototype.dc_name = false → protoRet calls.isSome d.df_prototype.dc_type ≠ none) := by
  unfold defOk at h
  simp only at h
  constructor
  · intro hm
    simp only [hm, ↓reduceIte] at h
    cases hc : mainProtoOk d.df_prototype.dc_type
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    · rfl
  · intro hm hn
    simp only [hm, Bool.false_eq_true, ↓reduceIte, hn] at h

theorem mainSig_of {env : List (ident × typ)} {t : typ} {ty : LLVM2Lean.IR.FnTy}
    (hm : mainProtoOk t = true)
    (hr : ∃ r ps va, t = TYPE_Function r ps va ∧ va = ty.varargs ∧
      TyRel (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env r) ty.ret ∧
      TyRelList (ps.map (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env)) ty.params) :
    mainSigL ty = true := by
  obtain ⟨r, ps, va, rfl, hva, hr, hps⟩ := hr
  rcases ty with ⟨params, ret, varargs⟩
  dsimp only at hva hr hps
  subst hva
  unfold mainProtoOk at hm
  split at hm
  · rename_i heq
    injection heq with h1 h2 h3; subst h1 h2 h3
    rw [typ_to_dtyp_I] at hr
    have := hr.unique (.int _); subst this
    cases hps
    simp only [beq_iff_eq] at hm; subst hm
    unfold mainSigL; decide
  · rename_i heq
    injection heq with h1 h2 h3; subst h1 h2 h3
    rw [typ_to_dtyp_I] at hr
    have := hr.unique (.int _); subst this
    simp only [List.map_cons, List.map_nil, typ_to_dtyp_I, typ_to_dtyp_Pointer] at hps
    rcases hps with _ | ⟨h1, _ | ⟨h2, h3⟩⟩
    cases h3
    have := h1.unique (.int _); subst this
    have := h2.unique .ptr; subst this
    simp only [beq_iff_eq, Bool.and_eq_true] at hm; obtain ⟨rfl, rfl⟩ := hm
    unfold mainSigL; decide
  · cases hm

theorem otherSig_of {env : List (ident × typ)} {t : typ} {ty : LLVM2Lean.IR.FnTy}
    (hm : protoRet true t ≠ none)
    (hr : ∃ r ps va, t = TYPE_Function r ps va ∧ va = ty.varargs ∧
      TyRel (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env r) ty.ret ∧
      TyRelList (ps.map (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env)) ty.params) :
    (!ty.varargs && ty.params.all intTyL && (intTyL ty.ret || decide (ty.ret = .void))) = true := by
  obtain ⟨r, ps, va, rfl, hva, hr, hps⟩ := hr
  rcases ty with ⟨params, ret, varargs⟩
  dsimp only at hva hr hps ⊢
  subst hva
  unfold protoRet at hm
  split at hm
  · rename_i heq
    injection heq with h1 h2 h3; subst h1 h2 h3
    split at hm
    · rename_i hps'
      have hp : params.all intTyL = true := by
        clear hm hr
        induction ps generalizing params with
        | nil => cases hps; rfl
        | cons a ps ih =>
          rcases hps with _ | ⟨h1, h2⟩
          simp only [List.all_cons, Bool.and_eq_true] at hps' ⊢
          refine ⟨?_, ih _ h2 hps'.2⟩
          cases a <;> simp [Equiv.Fragment.intTy] at hps'
          rw [typ_to_dtyp_I] at h1
          rw [h1.unique (.int _)]; rfl
      rw [hp]
      split at hm
      · rw [typ_to_dtyp_I] at hr; rw [hr.unique (.int _)]; rfl
      · rw [typ_to_dtyp_Void] at hr; rw [hr.unique .void]; simp [intTyL]
      · exact absurd rfl hm
    · exact absurd rfl hm
  · exact absurd rfl hm

theorem sig_of {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {fr : Bool} {calls : Bool}
    {cs : Option (List (function_id × typ))} (hcs : cs.isSome = calls)
    (hdefs : ∀ d ∈ defs p, defOk p fr cs d = true)
    (hall : calls = false → ∀ d ∈ defs p, isMain d.df_prototype.dc_name = true)
    (hex : ∃ d ∈ defs p, isMain d.df_prototype.dc_name = true)
    (h : ProtoRel p m) : sigL? calls m = true := by
  obtain ⟨hlen, hz⟩ := h
  have hlen' : (defs p).length = m.funcs.toList.length := by simpa using hlen
  unfold sigL?
  have hname : ∀ {d fn}, (d, fn) ∈ (defs p).zip m.funcs.toList →
      (isMain d.df_prototype.dc_name = true ↔ fn.name = "main") := by
    intro d fn hm
    rw [(hz _ hm).1]; exact name_main_iff
  rw [Bool.and_eq_true]
  constructor
  · obtain ⟨d, hd, hm⟩ := hex
    obtain ⟨fn, hfn⟩ := mem_zip_left hlen' hd
    rw [Array.any_eq_true']
    exact ⟨fn, Array.mem_toList_iff.1 (List.of_mem_zip hfn).2, by simpa using (hname hfn).1 hm⟩
  · rw [Array.all_eq_true']
    intro fn hfn
    obtain ⟨d, hdz⟩ := mem_zip_right hlen' (Array.mem_toList_iff.2 hfn)
    have hd := (List.of_mem_zip hdz).1
    have hp := hz _ hdz
    obtain ⟨hmain, hother⟩ := defOk_proto (hdefs d hd)
    by_cases hn : fn.name = "main"
    · simp only [hn, beq_self_eq_true, ↓reduceIte]
      exact mainSig_of (hmain ((hname hdz).2 hn)) hp.2
    · have hn' : (fn.name == "main") = false := by simpa using hn
      have hm' : isMain d.df_prototype.dc_name = false := by
        cases h : isMain d.df_prototype.dc_name
        · rfl
        · exact absurd ((hname hdz).1 h) hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      cases calls
      · exact absurd (hall rfl d hd) (by simp [hm'])
      · have := hother hm'
        rw [hcs] at this
        simpa using otherSig_of this hp.2

theorem defs_main_of_f0 {fr p} (h : Equiv.Fragment.f0fr? fr p = true) :
    (∀ d ∈ defs p, defOk p fr none d = true) ∧
    (∀ d ∈ defs p, isMain d.df_prototype.dc_name = true) ∧
    (∃ d ∈ defs p, isMain d.df_prototype.dc_name = true) := by
  unfold Equiv.Fragment.f0fr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨_, hlen⟩, hmain⟩, hdefs⟩, -⟩ := h
  rw [defNames_eq] at hlen hmain
  have hm : ∀ d ∈ defs p, isMain d.df_prototype.dc_name = true :=
    fun d hd => hmain _ (List.mem_map_of_mem hd)
  refine ⟨hdefs, hm, ?_⟩
  have hlen : (defs p).length = 1 := by simpa using hlen
  obtain ⟨d, hd⟩ := List.length_pos_iff_exists_mem.1 (by omega : 0 < (defs p).length)
  exact ⟨d, hd, hm d hd⟩

theorem defs_main_of_f1 {fr p} (h : Equiv.Fragment.f1fr? fr p = true) :
    (∀ d ∈ defs p, defOk p fr (some (Equiv.Fragment.defSigs p)) d = true) ∧
    (∃ d ∈ defs p, isMain d.df_prototype.dc_name = true) := by
  unfold Equiv.Fragment.f1fr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨_, hc⟩, _⟩, hdefs⟩, -⟩ := h
  refine ⟨hdefs, ?_⟩
  rw [defNames_eq, List.contains_iff_mem, List.mem_map] at hc
  obtain ⟨d, hd, he⟩ := hc
  exact ⟨d, hd, by simp [isMain, he]⟩

/-! ### The checker of `ProtoRel` -/

theorem map_In_eq_map {A B : Type} (f : A → B) :
    ∀ (l : List A), Vellvm.Utils.ListUtil.map_In l (fun x _ => f x) = l.map f
  | [] => rfl
  | a :: l => by simp [Vellvm.Utils.ListUtil.map_In, map_In_eq_map f l]

theorem laneToTy?_sound (env : List (ident × typ)) {t : typ} {t'} (h : laneToTy? t = some t') :
    ∃ b, Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option env t = some b ∧
      Vellvm.Syntax.DynamicTypes.vector_dtyp_base b ∧ TyRel (.DTYPE_Base b) t' := by
  cases t <;> simp [laneToTy?] at h
  all_goals simp only [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option, Option.some.injEq,
    exists_eq_left']
  · subst h; exact ⟨trivial, .int _⟩
  · subst h; exact ⟨trivial, .ptr⟩
  · obtain ⟨f, hf, rfl⟩ := h; exact ⟨trivial, .fp _ _ hf⟩

mutual
theorem typToTy?_sound (env : List (ident × typ)) :
    ∀ {t : typ} {t'}, typToTy? t = some t' → TyRel (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env t) t'
  | TYPE_I _, _, h => by
    simp [typToTy?] at h; subst h; rw [typ_to_dtyp_I]; exact .int _
  | TYPE_Pointer _, _, h => by
    simp [typToTy?] at h; subst h; rw [typ_to_dtyp_Pointer]; exact .ptr
  | TYPE_Void, _, h => by
    simp [typToTy?] at h; subst h; rw [typ_to_dtyp_Void]; exact .void
  | TYPE_FP v, _, h => by
    simp only [typToTy?, Option.map_eq_some_iff] at h
    obtain ⟨f, hf, rfl⟩ := h
    rw [Vellvm.Syntax.TypToDtyp.typ_to_dtyp]
    simp only [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option]
    exact .fp v f hf
  | TYPE_Array n t, _, h => by
    simp only [typToTy?, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    rw [Vellvm.Syntax.TypToDtyp.typ_to_dtyp]
    simp only [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option]
    exact .arr n _ u (typToTy?_sound env hu)
  | TYPE_Struct fs, _, h => by
    simp only [typToTy?, Option.map_eq_some_iff] at h
    obtain ⟨us, hus, rfl⟩ := h
    rw [Vellvm.Syntax.TypToDtyp.typ_to_dtyp]
    simp only [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option]
    rw [map_In_eq_map (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env)]
    exact .struct false _ us (typsToTys?_sound env hus)
  | TYPE_Packed_struct fs, _, h => by
    simp only [typToTy?, Option.map_eq_some_iff] at h
    obtain ⟨us, hus, rfl⟩ := h
    rw [Vellvm.Syntax.TypToDtyp.typ_to_dtyp]
    simp only [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option]
    rw [map_In_eq_map (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env)]
    exact .struct true _ us (typsToTys?_sound env hus)
  | TYPE_Vector n t, _, h => by
    simp only [typToTy?, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨b, hb, hv, hr⟩ := laneToTy?_sound env hu
    rw [Vellvm.Syntax.TypToDtyp.typ_to_dtyp]
    simp only [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option, hb]
    split
    · exact .vec n _ u hr
    · contradiction
  | TYPE_B _, _, h | TYPE_Iptr, _, h | TYPE_Label, _, h | TYPE_Token, _, h | TYPE_Metadata, _, h
  | TYPE_X86_mmx, _, h | TYPE_Function _ _ _, _, h | TYPE_Opaque, _, h
  | TYPE_Identified _, _, h => by simp [typToTy?] at h

theorem typsToTys?_sound (env : List (ident × typ)) :
    ∀ {ts : List typ} {ts'}, typsToTys? ts = some ts' →
      TyRelList (ts.map (Vellvm.Syntax.TypToDtyp.typ_to_dtyp env)) ts'
  | [], ts', h => by simp [typsToTys?] at h; subst h; exact .nil
  | t :: ts, ts', h => by
    simp only [typsToTys?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact .cons (typToTy?_sound env ha) (typsToTys?_sound env hb)
end

theorem protoRel1?_sound {env d fn} (h : protoRel1? d fn = true) : ProtoRel1 env d fn := by
  unfold protoRel1? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, h⟩ := h
  refine ⟨hn, ?_⟩
  revert h
  cases hd : d.df_prototype.dc_type <;> simp only [Bool.false_eq_true, false_implies]
  intro h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨_, _, _, rfl, h1, typToTy?_sound env h2, typsToTys?_sound env h3⟩

end Proofs

/-! ### (b): the bodies -/

section BodyProofs

open Equiv.Bridge (TyRel TyRelList)

theorem tyRel_intL {dt t} (h : TyRel dt t) (hi : intTyD dt = true) : intTyL t = true := by
  cases h <;> simp_all [intTyD, intTyL]

theorem opdL_of_rel {m sc dt e o} (h : OpdRel m sc dt e o) (ha : atomD e = true)
    (ht : intTyD dt = true) : opdL o = true := by
  cases h with
  | loc => simp_all [atomD, opdL]
  | const h =>
    cases h with
    | undef h => cases h <;> simp_all [intTyD, opdL]
    | poison h => cases h <;> simp_all [intTyD, opdL]
    | _ => simp_all [atomD, opdL]

theorem tyRel_i1 {dt t} (h : TyRel dt t) (hi : i1TyD dt = true) : t = .int 1 := by
  cases h with
  | int sz => cases sz <;> simp_all [i1TyD] <;> rfl
  | _ => simp_all [i1TyD]

theorem i1_int {dt} (h : i1TyD dt = true) : intTyD dt = true := by
  unfold i1TyD at h; split at h <;> simp_all [intTyD]

theorem expInst_ok {fr calls m sc e i} (h : ExpInstRel m sc e i) (hok : opOkD fr e = true) :
    instL fr calls i = true := by
  cases h with
  | bin h1 h2 =>
    simp only [opOkD, Bool.and_eq_true] at hok
    simp [instL, opdL_of_rel h1 hok.1.2 hok.1.1, opdL_of_rel h2 hok.2 hok.1.1]
  | icmp ht h1 h2 =>
    simp only [opOkD, Bool.and_eq_true] at hok
    simp [instL, tyRel_intL ht hok.1.1, opdL_of_rel h1 hok.1.2 hok.1.1,
      opdL_of_rel h2 hok.2 hok.1.1]
  | cast hc hs hd ha =>
    rename_i conv _ _ _ _ _ _ _ _
    simp only [instL, Bool.and_eq_true, decide_eq_true_eq]
    rcases conv with _ | c | c <;> try simp [opOkD] at hok
    rcases c <;> simp only [Bool.and_eq_true, Bool.false_eq_true] at hok <;>
      simp only [convTr, Option.some.injEq, Prod.mk.injEq] at hc <;>
      obtain ⟨rfl, rfl⟩ := hc <;>
      exact ⟨⟨⟨by simp, tyRel_intL hs hok.1.1⟩, tyRel_intL hd hok.2⟩, opdL_of_rel ha hok.1.2 hok.1.1⟩
  | select hc ht h0 h1 h2 =>
    simp only [opOkD, intAtomD, List.isEmpty_nil, Bool.and_eq_true, Bool.true_and] at hok
    simp only [instL, Bool.and_eq_true, decide_eq_true_eq]
    have hci := i1_int hok.1.1.1
    exact ⟨⟨⟨⟨tyRel_i1 hc hok.1.1.1, tyRel_intL ht hok.1.2.1⟩, opdL_of_rel h0 hok.1.1.2 hci⟩,
      opdL_of_rel h1 hok.1.2.2 hok.1.2.1⟩, opdL_of_rel h2 hok.2.2 hok.2.1⟩
  | freeze ht ha =>
    simp only [opOkD, intAtomD, Bool.and_eq_true] at hok
    simp [instL, hok.1, tyRel_intL ht hok.2.1, opdL_of_rel ha hok.2.2 hok.2.1]
  | vbin => simp [opOkD, intTyD] at hok
  | extractValue | insertValue | extractElement | insertElement | shuffleVector | gep =>
    simp [opOkD] at hok
  | fbin | fneg | fcmp | fpext | fptrunc | bitcastF => simp [opOkD] at hok
  | fptoi ho =>
    cases ‹Vellvm.Syntax.LLVMAst.pure_conversion› <;> simp_all [opOkD, fptoiTr]
  | itofp ho =>
    cases ‹Vellvm.Syntax.LLVMAst.pure_conversion› <;> simp_all [opOkD, itofpTr]

theorem args_ok {m sc cps args cs} (h : ArgsRel m sc cps args cs)
    (hok : args.all (fun (a, attrs) => intAtomD a && attrs.isEmpty) = true) :
    cs.all (fun a => intTyL a.ty && opdL a.val && decide (a.attrs = {})) = true ∧
    (cs.map (·.ty)).all intTyL = true := by
  induction h with
  | nil => simp
  | cons hp ha ht ho _ ih =>
    simp only [List.all_cons, intAtomD, Bool.and_eq_true, List.isEmpty_iff] at hok
    simp only [List.all_cons, List.map_cons, Bool.and_eq_true, decide_eq_true_eq]
    have := ih hok.2
    rw [hok.1.2] at hp
    exact ⟨⟨⟨⟨tyRel_intL ht hok.1.1.1, opdL_of_rel ho hok.1.1.2 hok.1.1.1⟩, hp.nil_eq.1⟩, this.1⟩,
      tyRel_intL ht hok.1.1.1, this.2⟩

theorem tail_ok {anns : List (Vellvm.Syntax.LLVMAst.annotation dtyp)}
    (h : anns.all (fun
          | .ANN_tail .Tail | .ANN_tail .Notail => true
          | _ => false) = true) :
    let k := tailTr (Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_tail anns)
    k = .none ∨ k = .tail ∨ k = .notail := by
  induction anns with
  | nil => simp [Vellvm.Utils.ListUtil.find_option, tailTr]
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := ih h.2
    have h1 := h.1
    simp only [Vellvm.Utils.ListUtil.find_option]
    rcases a <;> simp only [Vellvm.Syntax.LLVMAst.ann_tail] <;> try exact ih
    rename_i t
    rcases t <;> simp_all [tailTr]

/-- P2.4f4-mem: a memory intrinsic takes a pointer first (`Intrinsic.sigOk`). -/
theorem memIntr_sig_ptr {s i fty} (hi : memIntr? s = some i)
    (hs : LLVM2Lean.IR.Intrinsic.sigOk i fty = true) : ∃ rest, fty.params = .ptr 0 :: rest := by
  unfold memIntr? at hi
  split at hi <;> cases hi <;>
    simp only [LLVM2Lean.IR.Intrinsic.sigOk, Bool.and_eq_true] at hs <;>
    obtain ⟨-, -, hp⟩ := hs <;> split at hp <;> first | exact ⟨_, ‹_›⟩ | cases hp

/-- P2.4f4-mem: the callee of a call of F0/F1 (`callOkD`: integer arguments) at a well-formed call
(`Inst.shapeOk`, which checks an intrinsic's signature) is not a memory intrinsic. -/
theorem callee_not_memIntr {m sc md dt f args anns obs c defs id}
    (h : CallRel m sc md dt f args anns obs c)
    (hok : callOkD defs id (.INSTR_Call (dt, f) args anns obs) = true)
    (hw : LLVM2Lean.IR.Inst.shapeOk m (.call c) = .ok ()) :
    ∀ i, c.callee ≠ .intrinsic i := by
  intro i hci
  obtain ⟨s, rfl, _, hcallee, hty', hargs, -⟩ := h
  rw [hci] at hcallee
  cases hcallee with
  | intrinsic hi =>
  have hsig : LLVM2Lean.IR.Intrinsic.sigOk i c.fty = true := by
    cases hn : LLVM2Lean.IR.Intrinsic.sigOk i c.fty
    · simp [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hci, hn, bind, Except.bind,
        FVM.FrontendKit.req] at hw
    · rfl
  obtain ⟨rest, hp⟩ := memIntr_sig_ptr hi hsig
  have hva : c.fty.varargs = false := by
    simp only [LLVM2Lean.IR.Intrinsic.sigOk, Bool.and_eq_true, Bool.not_eq_true'] at hsig
    exact hsig.1
  simp only [CallTyRel, hva, Bool.false_eq_true, ↓reduceIte] at hty'
  simp only [callOkD, Bool.and_eq_true] at hok
  have ha := (args_ok hargs hok.1.1.2).2
  rw [← hty'.2, hp] at ha
  simp [intTyL] at ha

theorem call_ok {m sc md dt f args anns obs c defs id} (hnd : m.decls.size = 0)
    (hni : defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (h : CallRel m sc md dt f args anns obs c)
    (hok : callOkD defs id (.INSTR_Call (dt, f) args anns obs) = true) : callL c = true := by
  obtain ⟨s, rfl, _, hcallee, hty', hargs, _, _, hcc, hfa,
    hra, _, hmd, htail⟩ := h
  simp only [callOkD, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hdc, _⟩, hargs'⟩, hanns⟩, hty⟩ := hok
  have hdef : ∃ fid, c.callee = .defined fid := by
    generalize c.callee = cl at hcallee
    cases hcallee with
    | defined => exact ⟨_, rfl⟩
    | external hd _ => exact absurd hd (by simp [hnd])
    | intrinsic hi =>
      -- a memory intrinsic is not a definition of F0/F1 (`f0frD?`/`f1frD?`: no definition is named
      -- like an intrinsic)
      exfalso
      have hin := List.all_eq_true.1 hni _ (List.elem_iff.1 hdc)
      unfold memIntr? at hi
      simp only [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic] at hin
      split at hi <;> simp_all
  obtain ⟨fid, hcallee⟩ := hdef
  have hva : c.fty.varargs = false := by
    cases hv : c.fty.varargs
    · rfl
    · have := hty'; simp only [CallTyRel, hv, ite_true] at this
      obtain ⟨⟨d, hd⟩, _⟩ := this
      rw [hcallee] at hd; cases hd
  have hty'' := hty'
  simp only [CallTyRel, hva] at hty''
  obtain ⟨hret, hparams⟩ := hty''
  have ha := args_ok hargs hargs'
  have ht := tail_ok hanns
  have hra : c.retAttrs = {} := by
    have hnil : Vellvm.Syntax.LLVMAst.ann_ret_attributes anns = [] := by
      simp only [Vellvm.Syntax.LLVMAst.ann_ret_attributes, List.flatMap_eq_nil_iff]
      intro a ha
      have := List.all_eq_true.1 hanns a ha
      rcases a <;> simp_all [Vellvm.Syntax.LLVMAst.ann_ret_attribute]
    rw [hnil] at hra
    exact hra.nil_eq.1
  have hattrs : c.attrs = {} := by
    have hnil : Vellvm.Syntax.LLVMAst.ann_fun_attributes anns = [] := by
      simp only [Vellvm.Syntax.LLVMAst.ann_fun_attributes, List.flatMap_eq_nil_iff]
      intro a ha
      have := List.all_eq_true.1 hanns a ha
      rcases a <;> simp_all [Vellvm.Syntax.LLVMAst.ann_fun_attribute]
    rw [hnil] at hfa
    exact hfa.nil_call_eq
  rw [htail] at ht
  have hr : (intTyL c.fty.ret || decide (c.fty.ret = .void)) = true := by
    split at hty
    · rw [(hret.unique (.int _))]; rfl
    · rw [(hret.unique .void)]; simp [intTyL]
    · cases hty
  simp only [callL, hcallee, hcc, hattrs, hra, hmd, hva, hparams, ha.1, ha.2, hr,
    Option.isNone_none, Bool.not_false, Bool.and_true, Bool.true_and]
  simpa using ht

theorem inst_ok {fr calls m sc id ins md i} (hnd : m.decls.size = 0)
    (hni : ∀ defs, calls = some defs → defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (h : InstRel m sc id ins md i)
    (hok : instrOkD fr calls (id, ins) = true) : instL fr calls.isSome i = true := by
  cases h with
  | op he => exact expInst_ok he (by simpa [instrOkD] using hok)
  | call hc =>
    cases calls with
    | none => simp [instrOkD] at hok
    | some defs =>
      simp only [instrOkD] at hok
      simp only [instL, Option.isSome_some, Bool.true_and]
      exact call_ok hnd (hni _ rfl) hc hok
  | alloca | load | store => simp [instrOkD] at hok

theorem code_ok {fr calls m sc code is} (hnd : m.decls.size = 0)
    (hni : ∀ defs, calls = some defs → defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true) (h : CodeRel m sc code is)
    (hok : code.all (fun (i, md) => instrOkD fr calls i && mdPosOnly md) = true) :
    is.all (instL fr calls.isSome) = true := by
  induction h with
  | nil => rfl
  | cons hi _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok ⊢
    exact ⟨inst_ok hnd hni hi hok.1.1, ih hok.2⟩

/-- The φ-nodes of a block of the fragment. -/
def PhisOk (bs : List VBlock) : Prop :=
  ∀ tgt b, findBlock tgt bs = some b → b.blk_phis.all (fun ((_, ph), _) => phiOkD ph) = true

theorem assoc_mem {src : BlockId} : ∀ {ins : List (BlockId × VExp)} {e},
    Vellvm.Utils.Assoc.assoc src ins = some e → e ∈ ins.map Prod.snd
  | [], _, h => by simp [Vellvm.Utils.Assoc.assoc] at h
  | (a, b) :: ins, e, h => by
    simp only [Vellvm.Utils.Assoc.assoc] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (assoc_mem h)

theorem phiArgs_ok {m sc src phis os} (h : PhiArgsRel m sc src phis os)
    (hok : phis.all (fun ((_, ph), _) => phiOkD ph) = true) : os.all opdL = true := by
  induction h with
  | nil => rfl
  | cons ha ho _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, phiOkD] at hok ⊢
    refine ⟨opdL_of_rel ho ?_ hok.1.1.2, ih hok.2⟩
    obtain ⟨⟨x, e'⟩, hx, rfl⟩ := List.mem_map.1 (assoc_mem ha)
    exact (List.all_eq_true.1 hok.1.2) _ hx

theorem jump_ok {m bs w sc src tgt j} (hp : PhisOk bs) (h : JumpRel m bs w sc src tgt j) :
    jumpL j = true := by
  obtain ⟨_, _, b, hb, ha⟩ := h
  exact phiArgs_ok ha (hp _ _ hb)

theorem cases_ok {m bs w sc src sz brs cs} (hp : PhisOk bs) (h : CasesRel m bs w sc src sz brs cs) :
    cs.all (fun (_, j) => jumpL j) = true := by
  induction h with
  | nil => rfl
  | cons hj _ ih => simp only [List.all_cons, Bool.and_eq_true]; exact ⟨jump_ok hp hj, ih⟩

theorem term_ok {calls m bs w sc src ret t t'} (hp : PhisOk bs) (h : TermRel m bs w sc src ret t t')
    (hok : termOkD calls t = true) : termL calls t' = true := by
  cases h with
  | ret ht ho =>
    simp only [termOkD, intAtomD, Bool.and_eq_true] at hok
    exact opdL_of_rel ho hok.2 hok.1
  | retVoid _ => simpa [termOkD, termL] using hok
  | condBr hc h1 h2 =>
    simp only [termOkD, Bool.and_eq_true] at hok
    simp only [termL, Bool.and_eq_true]
    exact ⟨⟨opdL_of_rel hc hok.2 rfl, jump_ok hp h1⟩, jump_ok hp h2⟩
  | br hj => exact jump_ok hp hj
  | switch hc hd hcs =>
    simp only [termOkD, intAtomD, Bool.and_eq_true] at hok
    simp only [termL, Bool.and_eq_true]
    exact ⟨⟨opdL_of_rel hc hok.2 hok.1, jump_ok hp hd⟩, cases_ok hp hcs⟩
  | unreachable => rfl

theorem phiParams_ok {phis ts} (h : PhiParamsRel phis ts)
    (hok : phis.all (fun ((_, ph), _) => phiOkD ph) = true) : ts.all intTyL = true := by
  induction h with
  | nil => rfl
  | cons ht _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, phiOkD] at hok ⊢
    exact ⟨tyRel_intL ht hok.1.1.2, ih hok.2⟩

theorem phis_of_blockOk {fr calls} {b : VBlock} (h : blockOkD fr calls b = true) :
    b.blk_phis.all (fun ((_, ph), _) => phiOkD ph) = true := by
  simp only [blockOkD, Bool.and_eq_true, List.all_eq_true] at h ⊢
  intro x hx; exact (h.1.1 x hx).1

theorem block_ok {fr calls m bs w args ret l vb b} (hnd : m.decls.size = 0)
    (hni : ∀ defs, calls = some defs → defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true) (hp : PhisOk bs)
    (h : BlockRel m bs w args ret l vb b) (hok : blockOkD fr calls vb = true) :
    blockL fr calls.isSome l b = true := by
  obtain ⟨sc0, hhead, hland, _, hcode, _, hterm⟩ := h
  have hph := phis_of_blockOk hok
  simp only [blockOkD, Bool.and_eq_true] at hok
  obtain ⟨⟨_, hc⟩, ht⟩ := hok
  simp only [blockL, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hland, Option.isNone_none,
    and_true]
  refine ⟨⟨?_, code_ok hnd hni hcode hc⟩, term_ok hp hterm (by simpa using ht.1)⟩
  by_cases hl : l = 0
  · exact .inl hl
  · simp only [hl, ↓reduceIte] at hhead
    obtain ⟨_, _, _, _, _, hpp, _⟩ := hhead
    exact .inr (phiParams_ok hpp hph)

theorem func_ok {fr calls m w d fn} (hnd : m.decls.size = 0)
    (hni : ∀ defs, calls = some defs → defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true) (h : FuncRel m w d fn)
    (hok : defOkD fr calls d = true) :
    funcL fr calls.isSome fn = true := by
  obtain ⟨_, _, _, hra, hpa, hat, _, hcc, hpers, hdead, _, _, _, _, _, _, hblk⟩ := h
  simp only [defOkD, Bool.and_eq_true] at hok
  have hat : inertAttrsL fn.attrs = true := hat.inert hok.1.1.2
  have hpa := hpa.all_empty hok.1.1.1.2
  have hra : fn.retAttrs = {} := by
    rw [List.isEmpty_iff.1 hok.1.1.1.1] at hra; exact hra.nil_eq
  simp only [List.all_eq_true] at hok
  have hbs := hok.2
  have hp : PhisOk d.df_instrs.blks := fun tgt b hb =>
    phis_of_blockOk (hbs b (List.mem_of_find?_eq_some hb))
  simp only [funcL, Bool.and_eq_true, decide_eq_true_eq, hat, hcc, hpers, hdead, hra,
    Option.isNone_none, beq_self_eq_true, List.all_eq_true, true_and]
  refine ⟨?_, ?_⟩
  · simpa [List.all_eq_true] using hpa
  · rintro ⟨b, l⟩ hx
    rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] at hx
    obtain ⟨bid, vb, _, hf, hbr⟩ := hblk l b hx
    exact block_ok hnd hni hp hbr (hbs vb (List.mem_of_find?_eq_some hf))

theorem forall3_mem {α β γ} {R : α → β → γ → Prop} {as bs cs} (h : Forall3 R as bs cs) :
    as.length = bs.length ∧ ∀ b ∈ bs, ∃ a c, a ∈ as ∧ R a b c := by
  induction h with
  | nil => simp
  | cons hr _ ih =>
    refine ⟨by simp [ih.1], ?_⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, _, List.mem_cons_self .., hr⟩
    · obtain ⟨a, c, ha, hr⟩ := ih.2 b hb
      exact ⟨a, c, List.mem_cons_of_mem _ ha, hr⟩

theorem body_of_corr {fr : Bool} {calls : Option (List LocalId)} {q m}
    (hc : Corr q m) (hdefs : ∀ d ∈ q.m_definitions, defOkD fr calls d = true)
    (hone : calls = none → q.m_definitions.length = 1)
    (hni : ∀ defs, calls = some defs → defs.all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true) (hqg : q.m_globals = [])
    (hqd : q.m_declarations = []) : bodyL? fr calls.isSome m = true := by
  obtain ⟨ws, _, _, hg, _, _, hd, _, _, hk, hf, hloop⟩ := hc
  rw [hqg] at hg; rw [hqd] at hd
  have hg : m.globals.size = 0 := by
    cases hg' : m.globals.toList with
    | nil => simpa using hg'
    | cons => rw [hg'] at hg; cases hg
  have hd : m.decls.size = 0 := by
    cases hd' : m.decls.toList with
    | nil => simpa using hd'
    | cons => rw [hd'] at hd; cases hd
  obtain ⟨hlen, hmem⟩ := forall3_mem hf
  have hlat : m.mpLatches = [] := by
    match hl : m.mpLatches with
    | [] => rfl
    | (k, l) :: _ =>
      exfalso
      obtain ⟨d, w, bid, vb, hd, _, _, hfb, hpos⟩ := hloop.1 k l (by simp [hl])
      have hok := hdefs d (List.mem_of_getElem? hd)
      simp only [defOkD, Bool.and_eq_true, List.all_eq_true] at hok
      have hb := hok.2 vb (List.mem_of_find?_eq_some hfb)
      simp only [blockOkD, Bool.and_eq_true] at hb
      rw [hb.2.2] at hpos; cases hpos
  have hopen : m.mpOpen = [] := by
    match ho : m.mpOpen with
    | [] => rfl
    | (k, h) :: _ =>
      exfalso
      obtain ⟨l, hl⟩ := hloop.2 k h (by simp [ho])
      rw [hlat] at hl; cases hl
  simp only [bodyL?, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, hg, hd, hk, hlat, hopen,
    List.isEmpty_nil, Array.all_eq_true', and_true, true_and]
  refine ⟨?_, ?_⟩
  · cases calls with
    | some _ => exact .inl rfl
    | none => exact .inr (by rw [← Array.length_toList, ← hlen, hone rfl])
  · intro fn hfn
    obtain ⟨d, w, hdm, hr⟩ := hmem fn (Array.mem_toList_iff.2 hfn)
    exact func_ok hd hni hr (hdefs d hdm)

theorem body_of_f0 {fr q m} (hc : Corr q m) (hq : f0frD? fr q = true) : bodyL? fr false m = true := by
  simp only [f0frD?, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hq
  have h1 : q.m_definitions.length = 1 := by
    have := congrArg List.length hq.1.1.2; simpa [defNamesD] using this
  exact body_of_corr (calls := none) hc hq.1.2 (fun _ => h1) (fun _ h => nomatch h)
    (by simpa using hq.1.1.1.1)
    (by simpa using hq.1.1.1.2)

theorem body_of_f1 {fr q m} (hc : Corr q m) (hq : f1frD? fr q = true) : bodyL? fr true m = true := by
  simp only [f1frD?, Bool.and_eq_true, List.all_eq_true] at hq
  exact body_of_corr (calls := some _) hc hq.1.2 (fun h => nomatch h)
    (fun _ h => by cases h; exact List.all_eq_true.2 hq.2) (by simpa using hq.1.1.1.1.1)
    (by simpa using hq.1.1.1.1.2)

end BodyProofs

/-! ## Theorems -/

theorem protoRel?_sound {p m} (h : protoRel? p m = true) : ProtoRel p m := by
  unfold protoRel? at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun x hx => protoRel1?_sound (h.2 x hx)⟩

theorem corrP?_sound {p m} (h : corrP? p m = .ok ()) : CorrP p m := by
  unfold corrP? at h
  cases hc : corr? (lower p) m with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u =>
    simp [hc, bind, Except.bind] at h
    exact ⟨corr?_sound hc, protoRel?_sound (by simpa [check] using h)⟩

/-- **(b)**, F0: on the `Corr` image of a program of F0, the module's bodies are in F0. -/
theorem bodyF0L_of_corr {q m} (hc : Corr q m) (hq : InF0D q) : bodyF0L m := body_of_f0 hc hq

theorem bodyF1L_of_corr {q m} (hc : Corr q m) (hq : InF1D q) : bodyF1L m := body_of_f1 hc hq

theorem bodyF0frL_of_corr {q m} (hc : Corr q m) (hq : InF0frD q) : bodyF0frL m := body_of_f0 hc hq

theorem bodyF1frL_of_corr {q m} (hc : Corr q m) (hq : InF1frD q) : bodyF1frL m := body_of_f1 hc hq

/-- **(b')**, F0: the prototypes of a program of F0 make the module's signatures F0's. -/
theorem sigF0L_of_protoRel {p m} (hp : Equiv.Fragment.InF0 p) (h : ProtoRel p m) : sigF0L m := by
  obtain ⟨hd, ha, he⟩ := defs_main_of_f0 hp
  exact sig_of (cs := none) rfl hd (fun _ => ha) he h

theorem sigF1L_of_protoRel {p m} (hp : Equiv.Fragment.InF1 p) (h : ProtoRel p m) : sigF1L m := by
  obtain ⟨hd, he⟩ := defs_main_of_f1 hp
  exact sig_of (cs := some _) rfl hd (fun h => nomatch h) he h

theorem sigF0L_of_protoRel_fr {p m} (hp : Equiv.Fragment.InF0fr p) (h : ProtoRel p m) :
    sigF0L m := by
  obtain ⟨hd, ha, he⟩ := defs_main_of_f0 hp
  exact sig_of (cs := none) rfl hd (fun _ => ha) he h

theorem sigF1L_of_protoRel_fr {p m} (hp : Equiv.Fragment.InF1fr p) (h : ProtoRel p m) :
    sigF1L m := by
  obtain ⟨hd, he⟩ := defs_main_of_f1 hp
  exact sig_of (cs := some _) rfl hd (fun h => nomatch h) he h

/-- With `InF0 p → InF0D (lower p)` (`lower_F0`), the module of a `CorrP` pair in F0 is in
F0. -/
theorem inF0L_of_corrP {p m} (hd : InF0D (lower p)) (hp : Equiv.Fragment.InF0 p) (h : CorrP p m) :
    InF0L m :=
  ⟨bodyF0L_of_corr h.1 hd, sigF0L_of_protoRel hp h.2⟩

theorem inF1L_of_corrP {p m} (hd : InF1D (lower p)) (hp : Equiv.Fragment.InF1 p) (h : CorrP p m) :
    InF1L m :=
  ⟨bodyF1L_of_corr h.1 hd, sigF1L_of_protoRel hp h.2⟩

end Equiv.Corr
