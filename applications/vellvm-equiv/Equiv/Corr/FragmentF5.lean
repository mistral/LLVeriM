import Equiv.Corr.FragmentF4
import Equiv.Corr.ScalarParamsF5

/-!
# F5 on both sides: `InF5D`, `InF5L`

F5 (`Equiv.FragmentX.fxfr? 5`; `CLAIMS.md`, "The fragments") is F4 with `float` and `double`:
the register types (`tyOk 5`) and memory types (`memTyOk 5`) admit
`float`/`double`, also inside arrays and structs (no floating-point vector); the atoms
(`atomX 5`) admit decimal and `0x` floating-point literals; and `opF5` adds `fadd`/`fsub`/`fmul`/
`fdiv` (no `frem`), `fneg`, `fcmp`, all without fast-math flags (D-0034, D-0040), `fpext`/`fptrunc`
without flags, `fptoui`/`fptosi`, `uitofp`/`sitofp` from at most 32 bits to `float` and 64 bits to
`double` (D-0033), and the scalar `bitcast`s `i32 ↔ float`, `i64 ↔ double`. F5 adds no library
declaration and no call form. As for F2 to F4, the fragment is restated on the two sides the proofs
run on:

* `InF5D q` on Vellvm's `mcfg dtyp` (the image of `lower`): `f4frD?` with F5's types, atoms and
  operations. `opOkD5` restates *all* of `opOkD4`'s arms at F5's atoms and register types
  (`atomD5`, `tatomD5`), not only the new floating-point arms, so that `select`, `extractvalue`,
  `insertvalue`, φ-nodes, calls, returns, loads and stores of `float`/`double` (all in `opX 5`)
  are in `InF5D` and `lower_F5` holds.
* `InF5L m` on LLVM2Lean's `IR.Module` (the `Corr` image): `bodyL4?` with `.fp .float`/`.fp
  .double` in the register and memory types (`tyL5`, `memTyL5`), the elaborator's form of a
  floating-point literal (`ConstRel.fp`: `.cast .bitcast {} (.int w) (.fp f) (.int w k)`), and
  `instL5`: `instL4`'s arms at F5's types plus `fbin` (not `frem`, no flags, no contraction),
  `fneg`, `fcmp` (no flags), `fcast` at the shapes `ExpInstRel`'s F5 constructors give
  (`fpext` `float → double`, `fptrunc` `double → float`, `fptoui`/`fptosi` from `float`/`double`,
  `uitofp [nneg]`/`sitofp` with `opF5`'s width bounds) and the scalar floating-point `bitcast`.
  `sigL5?` is `sigL3?` with `float`/`double` parameters and results (`scalarTyL5`, `retTyL5`).
* `scalarParamsD5 p` (imported from `Corr.ScalarParamsF5`): `scalarParamsD` with `FragX.fpTy`
  admitted (F5 functions pass `float`/`double` by value; LLVM2Lean's `argOK` passes them, as
  `Val.int` bits).

**Status:** proved, `sorry`-free, the three standard axioms. `lower_F5(_fr)` is
`LowerF5.lower_f5fr` (with `GcostF5`, F4's layout proof with `float`/`double` leaves),
`bodyF5L_of_corr(_fr)` is `body_of_f5` (section `BodyProofsF5`, mirroring `BodyProofsF4`),
`sigF5L_of_protoRel(_fr)` is `sig5_of`; `inF5L_of_corrP(_fr)` is assembled from them, as
`inF4L_of_corrP`.
-/

namespace Equiv.Corr

open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)

section D5

open Vellvm.Syntax.LLVMAst

/-- `float` or `double` on `dtyp` (`FragmentX.fpTy` after `typ_to_dtyp`). -/
def fpTyD : dtyp → Bool
  | .DTYPE_Base (.DTYPE_FP .FP_float) | .DTYPE_Base (.DTYPE_FP .FP_double) => true
  | _ => false

mutual
/-- The register types of F5 on `dtyp` (`FragmentX.tyOk 5` after `typ_to_dtyp`): F3's
(`tyD3`), and `float`/`double`, also inside arrays and structs (no floating-point vector). -/
def tyD5 : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I _) => true
  | .DTYPE_Base .DTYPE_Pointer => true
  | .DTYPE_Base (.DTYPE_FP .FP_float) | .DTYPE_Base (.DTYPE_FP .FP_double) => true
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I _)) => true
  | .DTYPE_Array false _ t => tyD5 t
  | .DTYPE_Struct false ts => tyD5L ts
  | _ => false
def tyD5L : List dtyp → Bool
  | [] => true
  | t :: ts => tyD5 t && tyD5L ts
end

mutual
/-- The memory types of F5 (`FragmentX.memTyOk 5`): F3's (`memTyD`) and `float`/`double`, also
inside arrays and structs; no `ptr` (F6); no zero-size part (D-0044). -/
def memTyD5 : dtyp → Bool
  | .DTYPE_Base (.DTYPE_I sz) => Equiv.FragX.byteWidth sz
  | .DTYPE_Base (.DTYPE_FP .FP_float) | .DTYPE_Base (.DTYPE_FP .FP_double) => true
  | .DTYPE_Array true n (.DTYPE_Base (.DTYPE_I sz)) => n.toNat != 0 && Equiv.FragX.byteWidth sz
  | .DTYPE_Array false n t => n.toNat != 0 && memTyD5 t
  | .DTYPE_Struct false ts => !ts.isEmpty && memTyD5L ts
  | _ => false
def memTyD5L : List dtyp → Bool
  | [] => true
  | t :: ts => memTyD5 t && memTyD5L ts
end

mutual
/-- The atoms of F5 (`FragmentX.atomX 5`): F4's (`atomD4`), and decimal and `0x` floating-point
literals (`FS_hex FH_X`; the other hexadecimal forms are other formats' literals). -/
def atomD5 (gl : List global_id) : exp dtyp → Bool
  | EXP_Struct fs | EXP_Array fs | EXP_Vector fs | EXP_Cstring fs => atomD5L gl fs
  | EXP_Zero_initializer => true
  | EXP_Null => true
  | EXP_Ident (ID_Global g) => gl.contains g
  | EXP_Float (FS_decimal _) | EXP_Float (FS_hex FH_X _) => true
  | e => atomD e
def atomD5L (gl : List global_id) : List (dtyp × exp dtyp) → Bool
  | [] => true
  | (t, e) :: r => tyD5 t && atomD5 gl e && atomD5L gl r
end

/-- A typed atom of F5. -/
def tatomD5 (gl : List global_id) : dtyp × exp dtyp → Bool
  | (t, e) => tyD5 t && atomD5 gl e

/-- The operations of F5 (`FragmentX.opX 5` = `opOk`, `opF2`, `opF3` or `opF5`): `opOkD4`'s arms
at F5's atoms and register types, and `opF5`'s floating-point arms. `freeze` (only at `fr`) takes
a pointer-free type (`FragmentX.frzNoPtr`, here `ptrFreeD`), now with `float`/`double` leaves. -/
def opOkD5 (fr : Bool) (gl : List global_id) (e : exp dtyp) : Bool :=
  opOkD fr e ||
  match e with
  | OP_IBinop _ t a b => vecIntD t && atomD5 gl a && atomD5 gl b
  | OP_ICmp _ _ t a b => vecIntD t && atomD5 gl a && atomD5 gl b
  | OP_Conversion (CONV_Pure (Trunc _ _)) t a t'
  | OP_Conversion (CONV_Pure (Zext _)) t a t'
  | OP_Conversion (CONV_Pure Sext) t a t' => vecIntD t && vecIntD t' && atomD5 gl a
  | OP_Select fm (tc, c) x y =>
      fm.isEmpty && (i1TyD tc || vecI1D tc) && atomD5 gl c && tatomD5 gl x && tatomD5 gl y
  | OP_ExtractValue v _ => tatomD5 gl v
  | OP_InsertValue v x _ => tatomD5 gl v && tatomD5 gl x
  | OP_ExtractElement v i => vecIntD v.1 && tatomD5 gl v && intTyD i.1 && atomD5 gl i.2
  | OP_InsertElement v x i =>
      vecIntD v.1 && tatomD5 gl v && tatomD5 gl x && intTyD i.1 && atomD5 gl i.2
  | OP_ShuffleVector v w m =>
      vecIntD v.1 && tatomD5 gl v && tatomD5 gl w && vecIntD m.1 && atomD5 gl m.2
  | OP_Freeze x => fr && tyD5 x.1 && ptrFreeD x.1 && atomD5 gl x.2
  | OP_GetElementPtr _ t (pt, p) idxs =>
      memTyD5 t && ptrD pt && atomD5 gl p && !idxs.isEmpty
      && idxs.all (fun (ti, i) => intTyD ti && atomD5 gl i) && gepSizeD t
  -- `opF5`
  | OP_FBinop fop fm t a b => fop != FRem && fm.isEmpty && fpTyD t && atomD5 gl a && atomD5 gl b
  | OP_Fneg fm (t, a) => fm.isEmpty && fpTyD t && atomD5 gl a
  | OP_FCmp _ fm t a b => fm.isEmpty && fpTyD t && atomD5 gl a && atomD5 gl b
  | OP_Conversion (CONV_Pure (Fptrunc fm)) t a t'
  | OP_Conversion (CONV_Pure (Fpext fm)) t a t' => fm.isEmpty && fpTyD t && fpTyD t' && atomD5 gl a
  | OP_Conversion (CONV_Pure Fptoui) t a t'
  | OP_Conversion (CONV_Pure Fptosi) t a t' => fpTyD t && intTyD t' && atomD5 gl a
  | OP_Conversion CONV_Bitcast t a t' => fpBitcast t t' && atomD5 gl a
  | OP_Conversion (CONV_Pure (Uitofp _)) (.DTYPE_Base (.DTYPE_I sz)) a t'
  | OP_Conversion (CONV_Pure Sitofp) (.DTYPE_Base (.DTYPE_I sz)) a t' =>
      atomD5 gl a && (match t' with
        | .DTYPE_Base (.DTYPE_FP .FP_float) => decide (sz.toNat ≤ 32)
        | .DTYPE_Base (.DTYPE_FP .FP_double) => decide (sz.toNat ≤ 64)
        | _ => false)
  | _ => false

/-- A direct call of F5: `callOkD4` at F5's typed atoms and register types. -/
def callOkD5 (names libs : List function_id) (gl : List global_id) (ha : Bool) (id : instr_id) :
    instr dtyp → Bool
  | INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs =>
      names.contains f
      && libArgsOkD libs gl f (args.map fun ((_, e), _) => e)
      && obs.isEmpty
      && args.all (fun (a, attrs) => tatomD5 gl a && attrs.all immargD)
      && anns.all (fun
          | ANN_tail Tail => !ha
          | ANN_tail Notail => true
          | _ => false)
      && (match t, id with
          | .DTYPE_Base .DTYPE_Void, IVoid _ => true
          | .DTYPE_Base .DTYPE_Void, IId _ => false
          | t, IId _ => tyD5 t
          | _, _ => false)
      && ((!(libs.contains f && Equiv.FragX.memIntrinsic f) || memIntrShapeD t id args)
          && heapShapeD libs f t id args)
      && Equiv.FragX.memIntrNoTail libs f anns
      && Equiv.FragX.heapNoTail libs f anns
  | _ => false

/-- An instruction of F5 (`ha`: the function has an `alloca`): `instrOkD4` at F5's operations,
calls and memory types. -/
def instrOkD5 (fr : Bool) (names libs : List function_id) (gl : List global_id) (ha : Bool) :
    instr_id × instr dtyp → Bool
  | (_, INSTR_Comment _) => true
  | (IId _, INSTR_Op op) => opOkD5 fr gl op
  | (id, i@(INSTR_Call ..)) => callOkD5 names libs gl ha id i
  | (IId _, INSTR_Alloca t anns) => memTyD5 t && anns.all allocaAnnD
  | (IId _, INSTR_Load t (pt, p) anns) =>
      memTyD5 t && ptrD pt && atomD5 gl p && accessAnnOkD anns
  | (IVoid _, INSTR_Store (t, v) (pt, p) anns) =>
      memTyD5 t && atomD5 gl v && ptrD pt && atomD5 gl p && accessAnnOkD anns
  | _ => false

/-- A terminator of F5: F1's, or a `ret` of a typed atom of F5. -/
def termOkD5 (gl : List global_id) : terminator dtyp → Bool
  | TERM_Ret v => tatomD5 gl v
  | t => termOkD true t

/-- A φ-node of F5. -/
def phiOkD5 (gl : List global_id) : phi dtyp → Bool
  | Phi fm t args => fm.isEmpty && tyD5 t && args.all (fun (_, e) => atomD5 gl e)

def blockOkD5 (fr : Bool) (names libs : List function_id) (gl : List global_id) (ha : Bool)
    (b : block dtyp) : Bool :=
  b.blk_phis.all (fun ((_, ph), md) => phiOkD5 gl ph && mdPosOnly md)
  && b.blk_code.all (fun (i, md) => instrOkD5 fr names libs gl ha i && mdPosOnly md)
  && (let ((_, t), md) := b.blk_term; termOkD5 gl t && mdPosOnly md)

/-- `defOkD4` with F5's blocks. -/
def defOkD5 (fr : Bool) (names libs : List function_id) (gl : List global_id) (d : VDef) : Bool :=
  let dc := d.df_prototype
  dc.dc_param_attrs.1.isEmpty && dc.dc_param_attrs.2.all List.isEmpty
  && dc.dc_attrs.all Equiv.Fragment.inertFnAttr && dc.dc_annotations.all defAnnOkD
  && d.df_instrs.blks.all (blockOkD5 fr names libs gl (hasAllocaD d))
  && outputUnusedD libs d && freeOkD libs d

/-- A global of F5 (`FragmentX.globalOk 5`): `globalOkD` at F5's memory types and atoms. -/
def globalOkD5 (gl : List global_id) (g : global dtyp) : Bool :=
  !g.g_alias && !g.g_externally_initialized && memTyD5 g.g_typ
  && (match g.g_exp with
      | some e => atomD5 gl e
      | none => false)
  && g.g_annotations.all globalAnnOkD
  && allocEqD g.g_typ

/-- F5 on `mcfg dtyp`, with `freeze` or not (`fr`): `f4frD?`'s clauses, in the same order, at
F5's globals and definitions. -/
def f5frD? (fr : Bool) (q : VProg) : Bool :=
  globalsSmallD q && q.m_globals.all (globalOkD5 (globNamesD q)) && q.m_declarations.all declOkD
  && (defNamesD q).contains (Name (string% "main"))
  && (declNamesD q ++ defNamesD q ++ globNamesD q).Nodup
  && q.m_definitions.all
      (defOkD5 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q))
  && ((defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n)
    && (q.m_definitions.all argvUnusedD && q.m_definitions.all ptrConstOkD))

/-- **`InF5D q`**: the lowered program `q` is in F5. -/
def InF5D (q : VProg) : Prop := f5frD? false q = true
def InF5frD (q : VProg) : Prop := f5frD? true q = true

instance (q : VProg) : Decidable (InF5D q) := inferInstanceAs (Decidable (_ = true))
instance (q : VProg) : Decidable (InF5frD q) := inferInstanceAs (Decidable (_ = true))

end D5

section L5

open LLVM2Lean.IR

/-- `float` or `double`: the formats `fpArith?` relates. -/
def fpFTyL : FTy → Bool
  | .float | .double => true
  | _ => false

mutual
/-- The register types of F5 on LLVM2Lean's side (the `TyRel` images of `tyD5`): F3's (`tyL3`) and
`.fp .float`/`.fp .double`, also inside arrays and structs. -/
def tyL5 : Ty → Bool
  | .int _ => true
  | .ptr 0 => true
  | .fp .float | .fp .double => true
  | .vec _ (.int _) => true
  | .arr _ t => tyL5 t
  | .struct false ts => tyL5L ts
  | _ => false
def tyL5L : List Ty → Bool
  | [] => true
  | t :: ts => tyL5 t && tyL5L ts
end

mutual
/-- The memory types of F5 on LLVM2Lean's side (the `TyRel` images of `memTyD5`). -/
def memTyL5 : Ty → Bool
  | .int w => byteWidthL w
  | .fp .float | .fp .double => true
  | .vec n (.int w) => n != 0 && byteWidthL w
  | .arr n t => n != 0 && memTyL5 t
  | .struct false ts => !ts.isEmpty && memTyL5L ts
  | _ => false
def memTyL5L : List Ty → Bool
  | [] => true
  | t :: ts => memTyL5 t && memTyL5L ts
end

mutual
/-- A constant of F5: F4's at F5's register types, and a `float`/`double` literal in the
elaborator's form (`ConstRel.fp`: its bits, reinterpreted by a constant `bitcast`). -/
def constL5 : Const → Bool
  | .int _ _ => true
  | .null 0 => true
  | .global _ 0 => true
  | .cast .bitcast fl (.int w) (.fp f) (.int w' _) => decide (fl = {}) && fpFTyL f && w == w'
  | .undef t | .poison t | .zero t => tyL5 t
  | .vec t cs | .arr t cs => tyL5 t && constL5L cs
  | .struct false cs => constL5L cs
  | _ => false
def constL5L : List Const → Bool
  | [] => true
  | c :: cs => constL5 c && constL5L cs
end

/-- An operand of F5: a local or a constant of F5. -/
def opdL5 : Opd → Bool
  | .loc _ => true
  | .const c => constL5 c

/-- A direct call of F5: `callL4` at F5's operands and register types. -/
def callL5 (ha : Bool) (c : Call) : Bool :=
  (match c.callee with
   | .defined _ | .external _ => true
   | .intrinsic .memcpy | .intrinsic .memmove | .intrinsic .memset => true
   | _ => false)
  && c.args.all (fun a => tyL5 a.ty && opdL5 a.val && decide (a.attrs = {}))
  && decide (c.attrs = {}) && decide (c.retAttrs = {}) && decide (c.md = {}) && c.cc.isNone
  && decide (c.tail = .none ∨ (c.tail = .tail ∧ ha = false) ∨ c.tail = .notail)
  && !c.fty.varargs && c.fty.params.all tyL5
  && (tyL5 c.fty.ret || decide (c.fty.ret = .void))
  && (match c.callee with
      | .intrinsic _ => decide (c.tail ≠ .tail)
      | _ => true)

/-- The floating-point conversions of F5 (`fcast op {} nneg src dst`), at the shapes of
`ExpInstRel`'s `fpext`, `fptrunc`, `fptoi` and `itofp` under `opF5`: `fpext` from `float` to
`double`, `fptrunc` from `double` to `float`, `fptoui`/`fptosi` from `float`/`double` to `iN`,
`uitofp [nneg]`/`sitofp` from `iN` with `N ≤ 32` to `float` and `N ≤ 64` to `double` (D-0033). -/
def fcastL5 : FCastOp → Bool → Ty → Ty → Bool
  | .fpext, false, .fp .float, .fp .double => true
  | .fptrunc, false, .fp .double, .fp .float => true
  | .fptoui, false, .fp f, .int _ | .fptosi, false, .fp f, .int _ => fpFTyL f
  | .uitofp, _, .int w, .fp .float | .sitofp, false, .int w, .fp .float => decide (w ≤ 32)
  | .uitofp, _, .int w, .fp .double | .sitofp, false, .int w, .fp .double => decide (w ≤ 64)
  | _, _, _, _ => false

/-- The scalar floating-point `bitcast`s of F5 (`fpBitcast`'s `TyRel` image): `i32 ↔ float`,
`i64 ↔ double`. -/
def fpBitcastL : Ty → Ty → Bool
  | .int 32, .fp .float | .fp .float, .int 32 | .int 64, .fp .double | .fp .double, .int 64 => true
  | _, _ => false

/-- An instruction of F5: `instL4`'s arms at F5's operands, calls and types, and the
floating-point instructions without flags (`opF5`): `fadd`/`fsub`/`fmul`/`fdiv` (not `frem`) with
no contraction, `fneg`, `fcmp`, the conversions of `fcastL5`, and the scalar floating-point
`bitcast`. -/
def instL5 (fr ha : Bool) : Inst → Bool
  | .bin _ _ _ a b _ => opdL5 a && opdL5 b
  | .icmp _ _ t a b => intOrVecL t && opdL5 a && opdL5 b
  | .cast op fl s d a =>
      ((decide (op = .trunc ∨ op = .zext ∨ op = .sext) && intOrVecL s && intOrVecL d)
        || (decide (op = .bitcast) && decide (fl = {}) && fpBitcastL s d))
      && opdL5 a
  | .fbin op fl f a b cs =>
      decide (op ≠ .frem) && decide (fl = {}) && fpFTyL f && cs.isEmpty && opdL5 a && opdL5 b
  | .fneg fl f a => decide (fl = {}) && fpFTyL f && opdL5 a
  | .fcmp _ fl f a b => decide (fl = {}) && fpFTyL f && opdL5 a && opdL5 b
  | .fcast op fl nneg s d a => decide (fl = {}) && fcastL5 op nneg s d && opdL5 a
  | .select ct t c a b => condTyL2 ct && tyL5 t && opdL5 c && opdL5 a && opdL5 b
  | .freeze t a => fr && tyL5 t && opdL5 a
  | .extractValue t a _ => tyL5 t && opdL5 a
  | .insertValue t a et v _ => tyL5 t && opdL5 a && tyL5 et && opdL5 v
  | .extractElement t v _ i => vecIntL t && opdL5 v && opdL5 i
  | .insertElement t v x _ i => vecIntL t && opdL5 v && opdL5 x && opdL5 i
  | .shuffleVector t a b _ => vecIntL t && opdL5 a && opdL5 b
  | .call c => callL5 ha c
  | .alloca t _ count _ sd => memTyL5 t && opdL5 count && !sd
  | .load t p _ vol md atm sp =>
      memTyL5 t && opdL5 p && !vol && decide (md = {}) && atm.isNone && decide (sp = {})
  | .store t v p _ vol atm sp =>
      memTyL5 t && opdL5 v && opdL5 p && !vol && atm.isNone && decide (sp = {})
  | .gep _ t b is as => memTyL5 t && opdL5 b && is.all (fun (_, i) => opdL5 i) && as == 0
  | _ => false

def jumpL5 (j : Jump) : Bool := j.args.all opdL5

/-- A terminator of F5. -/
def termL5 : Term → Bool
  | .ret (some o) => opdL5 o
  | .ret none => true
  | .br j => jumpL5 j
  | .condBr c j1 j2 => opdL c && jumpL5 j1 && jumpL5 j2
  | .switch _ c jd cs => opdL c && jumpL5 jd && cs.all (fun (_, j) => jumpL5 j)
  | .unreachable => true
  | _ => false

def blockL5 (fr ha : Bool) (l : Nat) (b : Block) : Bool :=
  (l == 0 || b.params.all tyL5) && b.landing.isNone
  && b.insts.all (instL5 fr ha) && termL5 b.term

/-- An F5 function: `funcL4` with F5's blocks. -/
def funcL5 (fr : Bool) (fn : Func) : Bool :=
  inertAttrsL fn.attrs && fn.cc.isNone && fn.personality.isNone && fn.deadLabels == 0
  && decide (fn.retAttrs = {}) && fn.paramAttrs.all (decide <| · = {})
  && (fn.blocks.toList.zipIdx).all (fun (b, l) => blockL5 fr (hasAllocaL fn) l b)
  && argvUnusedL fn

/-- A global of F5 on LLVM2Lean's side: `globalL4` at F5's memory types and constants. -/
def globalL5 (g : Global) : Bool :=
  memTyL5 g.ty
  && (match g.init with
      | some c => constL5 c
      | none => false)
  && g.space == 0 && decide (g.kind = .plain)

/-- A declaration of F5 is one of F4 (F5 adds no library function). -/
abbrev declL5 : Decl → Bool := declL4

/-- **The bodies of F5 on LLVM2Lean's side** (`bodyL4?` with F5's globals and functions). -/
def bodyL5? (fr : Bool) (m : Module) : Bool :=
  m.globals.all globalL5 && m.decls.all declL5 && m.kernels.isEmpty
  && m.mpLatches.isEmpty && m.mpOpen.isEmpty
  && m.funcs.all (funcL5 fr)

/-- A parameter type of a non-`main` function of F5: an integer, a pointer (space 0), `float`
or `double` (`scalarParamsD5`'s image). -/
def scalarTyL5 : Ty → Bool
  | .int _ => true
  | .ptr 0 => true
  | .fp .float | .fp .double => true
  | _ => false

mutual
/-- A result type of a non-`main` function of F5 (`protoX 5`: a register type of F5 without
`ptr`): F2's (`tyL2`) and `float`/`double`, also inside arrays and structs. -/
def retTyL5 : Ty → Bool
  | .int _ => true
  | .fp .float | .fp .double => true
  | .vec _ (.int _) => true
  | .arr _ t => retTyL5 t
  | .struct false ts => retTyL5L ts
  | _ => false
def retTyL5L : List Ty → Bool
  | [] => true
  | t :: ts => retTyL5 t && retTyL5L ts
end

/-- **The signatures of F5 on LLVM2Lean's side**: `sigL3?` with `float`/`double` parameters
(`scalarTyL5`) and results (`retTyL5`). -/
def sigL5? (m : Module) : Bool :=
  m.funcs.any (·.name == "main")
  && m.funcs.all (fun fn =>
      if fn.name == "main" then mainSigL fn.ty
      else !fn.ty.varargs && fn.ty.params.all scalarTyL5
        && (retTyL5 fn.ty.ret || decide (fn.ty.ret = .void)))

def bodyF5L (m : Module) : Prop := bodyL5? false m = true
def bodyF5frL (m : Module) : Prop := bodyL5? true m = true
def sigF5L (m : Module) : Prop := sigL5? m = true

/-- **`InF5L m`**: the module `m` is in F5. -/
def InF5L (m : Module) : Prop := bodyL5? false m = true ∧ sigL5? m = true
def InF5frL (m : Module) : Prop := bodyL5? true m = true ∧ sigL5? m = true

instance (m : Module) : Decidable (InF5L m) :=
  inferInstanceAs (Decidable (bodyL5? false m = true ∧ sigL5? m = true))
instance (m : Module) : Decidable (InF5frL m) :=
  inferInstanceAs (Decidable (bodyL5? true m = true ∧ sigL5? m = true))

end L5

/-! `scalarParamsD5` is in `Equiv.Corr.ScalarParamsF5`, shared with `Whole.GlueF5`. -/

/-! ## (b') for F5: the signatures

`sig4_of` (F4) with `protoX 5`: results may be `float`/`double` (`retTyL5`), parameters too
(`scalarParamsD5` → `scalarTyL5`). -/

section Sig5
open Vellvm.Syntax.LLVMAst Equiv.Bridge
open Vellvm.Syntax.TypToDtyp (typ_to_dtyp)
open Equiv.Fragment (defs defNames isMain mainProtoOk)

theorem tyOk5_cases {t : typ} (h : Equiv.FragX.tyOk 5 t = true) :
    (∃ sz, t = TYPE_I sz) ∨ (∃ n sz, t = TYPE_Vector n (TYPE_I sz)) ∨
    (∃ n u, t = TYPE_Array n u ∧ Equiv.FragX.tyOk 5 u = true) ∨
    (∃ ts, t = TYPE_Struct ts ∧ Equiv.FragX.tyOkL 5 ts = true) ∨
    (∃ u, t = TYPE_Pointer u) ∨ t = TYPE_FP FP_float ∨ t = TYPE_FP FP_double := by
  unfold Equiv.FragX.tyOk at h
  split at h <;> simp_all
  exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

mutual
/-- A result type of F5 (`protoX 5`: no `ptr`) has a `retTyL5` counterpart. -/
theorem retTyL5_of_tyOk (env : List (ident × typ)) (t : typ) {t'}
    (ho : Equiv.FragX.tyOk 5 t = true) (hp : Equiv.FragX.hasPtr t = false)
    (h : TyRel (typ_to_dtyp env t) t') : retTyL5 t' = true := by
  rcases tyOk5_cases ho with ⟨sz, rfl⟩ | ⟨n, sz, rfl⟩ | ⟨n, u, he, hu⟩ | ⟨ts, he, hts⟩ |
    ⟨u, rfl⟩ | rfl | rfl
  · rw [typ_to_dtyp_I] at h; rw [h.unique (.int _)]; rfl
  · rw [typ_to_dtyp_VecI] at h; rw [h.unique (.vec _ _ _ (.int _))]; rfl
  · rw [he, typ_to_dtyp_Array] at h
    rw [he] at hp; simp only [Equiv.FragX.hasPtr] at hp
    cases h with
    | arr _ _ u' hu' => simp only [retTyL5]; exact retTyL5_of_tyOk env u hu hp hu'
  · rw [he, typ_to_dtyp_Struct] at h
    rw [he] at hp; simp only [Equiv.FragX.hasPtr] at hp
    cases h with
    | struct _ _ us hus => simp only [retTyL5]; exact retTyL5L_of_tyOkL env ts hts hp hus
  · simp [Equiv.FragX.hasPtr] at hp
  · rw [LowerF3.typ_to_dtyp_FP] at h; rw [h.unique (.fp _ _ rfl)]; rfl
  · rw [LowerF3.typ_to_dtyp_FP] at h; rw [h.unique (.fp _ _ rfl)]; rfl
termination_by sizeOf t
decreasing_by all_goals (subst he; simp; try omega)
theorem retTyL5L_of_tyOkL (env : List (ident × typ)) (ts : List typ) {us}
    (ho : Equiv.FragX.tyOkL 5 ts = true) (hp : Equiv.FragX.hasPtrL ts = false)
    (h : TyRelList (ts.map (typ_to_dtyp env)) us) : retTyL5L us = true := by
  match ts, ho, hp, h with
  | [], _, _, h => cases h; rfl
  | t :: ts, ho, hp, h =>
    simp only [Equiv.FragX.tyOkL, Bool.and_eq_true] at ho
    simp only [Equiv.FragX.hasPtrL, Bool.or_eq_false_iff] at hp
    cases h with
    | cons h1 h2 =>
      simp only [retTyL5L, Bool.and_eq_true]
      exact ⟨retTyL5_of_tyOk env t ho.1 hp.1 h1, retTyL5L_of_tyOkL env ts ho.2 hp.2 h2⟩
termination_by sizeOf ts
decreasing_by all_goals simp_wf; omega
end

/-- Integer, pointer, `float` or `double` parameters give `scalarTyL5` parameters. -/
theorem scalarParams5_of : {env : List (ident × typ)} → {ps : List typ} →
    {us : List LLVM2Lean.IR.Ty} →
    ps.all (fun t => Equiv.Fragment.intTy t || Equiv.FragX.ptrTy t || Equiv.FragX.fpTy t) = true →
    TyRelList (ps.map (typ_to_dtyp env)) us → us.all scalarTyL5 = true
  | _, [], _, _, h => by cases h; rfl
  | env, t :: ps, _, hi, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hi
    cases h with
    | cons h1 h2 =>
      obtain ⟨ht, hps⟩ := hi
      have ih := scalarParams5_of hps h2
      cases t <;> simp [Equiv.Fragment.intTy, Equiv.FragX.ptrTy, Equiv.FragX.fpTy] at ht
      · rw [typ_to_dtyp_I] at h1
        rw [h1.unique (.int _)]
        simp only [List.all_cons, scalarTyL5, Bool.true_and]; exact ih
      · rw [typ_to_dtyp_Pointer] at h1
        rw [h1.unique .ptr]
        simp only [List.all_cons, scalarTyL5, Bool.true_and]; exact ih
      · rename_i fp
        rw [LowerF3.typ_to_dtyp_FP] at h1
        cases fp <;> simp at ht
        · rw [h1.unique (.fp _ _ rfl)]
          simp only [List.all_cons, scalarTyL5, Bool.true_and]; exact ih
        · rw [h1.unique (.fp _ _ rfl)]
          simp only [List.all_cons, scalarTyL5, Bool.true_and]; exact ih

theorem otherSig5_of {env : List (ident × typ)} {t : typ} {ty : LLVM2Lean.IR.FnTy}
    (hm : Equiv.FragX.protoX 5 t ≠ none)
    (hi : ∀ r ps va, t = TYPE_Function r ps va →
      ps.all (fun t => Equiv.Fragment.intTy t || Equiv.FragX.ptrTy t || Equiv.FragX.fpTy t) = true)
    (hr : ∃ r ps va, t = TYPE_Function r ps va ∧ va = ty.varargs ∧
      TyRel (typ_to_dtyp env r) ty.ret ∧
      TyRelList (ps.map (typ_to_dtyp env)) ty.params) :
    (!ty.varargs && ty.params.all scalarTyL5 && (retTyL5 ty.ret || decide (ty.ret = .void))) = true := by
  obtain ⟨r, ps, va, rfl, hva, hr, hps⟩ := hr
  have hsc := scalarParams5_of (hi r ps va rfl) hps
  rcases ty with ⟨params, ret, varargs⟩
  dsimp only at hva hr hps hsc ⊢
  subst hva
  rw [hsc]
  unfold Equiv.FragX.protoX at hm
  split at hm
  · rename_i heq
    injection heq with h1 h2 h3; subst h1 h2 h3
    split at hm
    · split at hm
      · rw [typ_to_dtyp_Void] at hr; rw [hr.unique .void]; simp
      · split at hm
        · rename_i hok
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
          have hnp : Equiv.FragX.hasPtr r = false := by
            rcases hok.2 with h6 | h6
            · exact absurd h6 (by decide)
            · exact h6
          simp [retTyL5_of_tyOk env r hok.1 hnp hr]
        · exact absurd rfl hm
    · exact absurd rfl hm
  · exact absurd rfl hm

theorem defX5_proto {p fr env} {d : definition typ (block typ × List (block typ))}
    (h : Equiv.FragX.defX 5 p fr env d = true) :
    (isMain d.df_prototype.dc_name = true → mainProtoOk d.df_prototype.dc_type = true) ∧
    (isMain d.df_prototype.dc_name = false → Equiv.FragX.protoX 5 d.df_prototype.dc_type ≠ none) := by
  unfold Equiv.FragX.defX at h
  simp only at h
  split at h
  · cases h
  · next rt hrt =>
    constructor
    · intro hm
      simp only [hm, ↓reduceIte] at hrt
      cases hc : mainProtoOk d.df_prototype.dc_type
      · simp [hc] at hrt
      · rfl
    · intro hm
      simp only [hm, Bool.false_eq_true, ↓reduceIte] at hrt
      rw [hrt]; simp

theorem sig5_of {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {fr : Bool}
    (hp : Equiv.FragX.fxfr? 5 fr p = true) (hs : scalarParamsD5 p = true) (h : ProtoRel p m) :
    sigL5? m = true := by
  unfold sigL5?
  unfold Equiv.FragX.fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, -⟩, hdefs⟩, -⟩, -⟩ := hp
  rw [defNames_eq, List.contains_iff_mem, List.mem_map] at hmain
  obtain ⟨dm, hdm, hdmn⟩ := hmain
  obtain ⟨hlen, hz⟩ := h
  have hlen' : (defs p).length = m.funcs.toList.length := by simpa using hlen
  have hname : ∀ {d fn}, (d, fn) ∈ (defs p).zip m.funcs.toList →
      (isMain d.df_prototype.dc_name = true ↔ fn.name = "main") := by
    intro d fn hm
    rw [(hz _ hm).1]; exact name_main_iff
  rw [Bool.and_eq_true]
  constructor
  · obtain ⟨fn, hfn⟩ := mem_zip_left hlen' hdm
    have hm : isMain dm.df_prototype.dc_name = true := by
      rw [hdmn]; unfold isMain; simp
    rw [Array.any_eq_true']
    exact ⟨fn, Array.mem_toList_iff.1 (List.of_mem_zip hfn).2, by simpa using (hname hfn).1 hm⟩
  · rw [Array.all_eq_true']
    intro fn hfn
    obtain ⟨d, hdz⟩ := mem_zip_right hlen' (Array.mem_toList_iff.2 hfn)
    have hd := (List.of_mem_zip hdz).1
    have hp := hz _ hdz
    obtain ⟨hmain, hother⟩ := defX5_proto (hdefs d hd)
    by_cases hn : fn.name = "main"
    · simp only [hn, beq_self_eq_true, ↓reduceIte]
      exact mainSig_of (hmain ((hname hdz).2 hn)) hp.2
    · have hn' : (fn.name == "main") = false := by simpa using hn
      have hm' : isMain d.df_prototype.dc_name = false := by
        cases h : isMain d.df_prototype.dc_name
        · rfl
        · exact absurd ((hname hdz).1 h) hn
      simp only [hn', Bool.false_eq_true, ↓reduceIte]
      refine otherSig5_of (hother hm') ?_ hp.2
      intro r ps va hty
      have := List.all_eq_true.1 hs d hd
      rw [hm', hty] at this
      simpa using this

end Sig5

section LowerF5Proof

namespace LowerF5
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
open Equiv.Corr.Lower (MD GR CA)
open Equiv.Corr.LowerF2 (SigsIn anns_of_callX bare_of_defX)

theorem memTyOk5_cases {t : typ} (h : memTyOk 5 t = true) :
    (∃ sz, t = TYPE_I sz ∧ byteWidth sz = true) ∨
    (∃ n sz, t = TYPE_Vector n (TYPE_I sz) ∧ n.toNat ≠ 0 ∧ byteWidth sz = true) ∨
    (∃ n u, t = TYPE_Array n u ∧ n.toNat ≠ 0 ∧ memTyOk 5 u = true) ∨
    (∃ ts, t = TYPE_Struct ts ∧ ts ≠ [] ∧ memTyOkL 5 ts = true) ∨
    t = TYPE_FP FP_float ∨ t = TYPE_FP FP_double := by
  unfold memTyOk at h
  split at h <;> simp_all
  · exact ⟨_, _, ⟨rfl, rfl⟩, h⟩
  · exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

end LowerF5


/-! ## `gcostX` on F5's global types (`GcostF4` with `float`/`double` leaves) -/

namespace GcostF5

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp
open Vellvm.Semantics.Interfaces.Sizeof (pad_to pad_to_align preferred_alignment)
open Vellvm.Semantics.Implementations.Sizeof (Store_size_dtyp Dtyp_alignment)
open Equiv.FragX
open GcostF4 (LayPF int_ft vec_ft pad_to_dvd)

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

mutual
/-- **`layoutPF` is Vellvm's layout** on F4's memory types: size and alignment are Vellvm's store
size and preferred alignment of the lowered type, the alignment is positive and divides the size. -/
theorem lay_ft : (t : typ) → memTyOk 5 t = true → ∀ sz al, layoutPF t = some (sz, al) →
    LayPF (τ t) sz al ∧ 0 < al ∧ al ∣ sz
  | t, h, sz, al, hl => by
    rcases LowerF5.memTyOk5_cases h with ⟨w, rfl, hw⟩ | ⟨n, w, rfl, -, hw⟩ | ⟨n, u, he, -, hu⟩ |
      ⟨ts, he, -, hts⟩ | rfl | rfl
    · rw [Equiv.Corr.typ_to_dtyp_I]
      simp only [layoutPF, hw, ite_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have hc := Equiv.Ops.LayoutMemTy.bw_cases hw
      exact ⟨int_ft w hw, by omega, Nat.dvd_refl _⟩
    · rw [Equiv.Corr.typ_to_dtyp_VecI]
      simp only [layoutPF] at hl
      split at hl
      · rename_i hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        have hpos : 0 < n.toNat * (w.toNat / 8) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb.1.2
        exact ⟨vec_ft n w hw hb, hpos, Nat.dvd_refl _⟩
      · cases hl
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Array]
      simp only [layoutPF, Option.map_eq_some_iff] at hl
      obtain ⟨⟨sz', al'⟩, hl', he⟩ := hl
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨⟨hs, ha⟩, hpos, hdvd⟩ := lay_ft u hu sz' al' hl'
      refine ⟨⟨?_, ?_⟩, hpos, Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _)⟩
      · rw [Store_size_dtyp.eq_def]
        show (n * pad_to (preferred_alignment (Dtyp_alignment (τ u))) (Store_size_dtyp (τ u))).toNat = _
        rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_mul', pad_to_dvd (by rw [ha, hs]; exact hdvd), hs]
      · rw [Dtyp_alignment.eq_def]; exact ha
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Struct]
      simp only [layoutPF] at hl
      split at hl
      · rename_i s a hf
        split at hl
        · rename_i hmod
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          obtain ⟨hs, ha, h1⟩ := lay_fields ts hts 0 1 0 1 rfl rfl s a hf
          have hpos : 0 < a := by omega
          have hdvd : a ∣ s := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
          have hpa := Vellvm.Semantics.Implementations.Sizeof.preferred_Dtyp_alignment_Struct
            (ts.map τ)
          have ha' : (Vellvm.Semantics.Implementations.Sizeof.max_preferred_dtyp_alignment
              (ts.map τ)).toNat = a := ha
          refine ⟨⟨?_, by rw [hpa]; exact ha'⟩, hpos, hdvd⟩
          have := Equiv.Ops.store_size_struct false (ts.map τ)
          simp only [Bool.false_eq_true, ite_false] at this
          show (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (.DTYPE_Struct false (ts.map τ))).toNat = _
          rw [this, pad_to_dvd]
          · exact hs
          · show (Vellvm.Semantics.Implementations.Sizeof.max_preferred_dtyp_alignment
              (ts.map τ)).toNat ∣ _
            rw [ha', hs]; exact hdvd
        · cases hl
      · cases hl
    · rw [LowerF3.typ_to_dtyp_FP env]
      simp only [layoutPF, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨⟨?_, ?_⟩, by decide, Nat.dvd_refl _⟩
      · rw [Store_size_dtyp.eq_def]; decide
      · rw [Dtyp_alignment.eq_def]; decide
    · rw [LowerF3.typ_to_dtyp_FP env]
      simp only [layoutPF, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨⟨?_, ?_⟩, by decide, Nat.dvd_refl _⟩
      · rw [Store_size_dtyp.eq_def]; decide
      · rw [Dtyp_alignment.eq_def]; decide
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)

/-- The struct fold: from offset `o` (`off`) and running maximum `m` (`mx`), `layoutFields`' end
offset and alignment are Vellvm's `vEnd` and maximum of preferred alignments. -/
theorem lay_fields : (ts : List typ) → memTyOkL 5 ts = true → ∀ (off mx : Nat) (o m : N),
    o.toNat = off → m.toNat = mx → ∀ s a, layoutFields ts off mx = some (s, a) →
    (Equiv.Ops.vEnd false (ts.map τ) o).toNat = s ∧
    (List.foldl (fun acc d => N.max acc (preferred_alignment (Dtyp_alignment d))) m
      (ts.map τ)).toNat = a ∧ mx ≤ a
  | [], _, off, mx, o, m, ho, hm, s, a, hl => by
    simp only [layoutFields, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨ho, hm, Nat.le_refl _⟩
  | t :: ts, h, off, mx, o, m, ho, hm, s, a, hl => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    rw [layoutFields] at hl
    split at hl
    · rename_i sz al hlt
      split at hl
      · cases hl
      · rename_i hc
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
        obtain ⟨⟨hs, ha⟩, hpos, hdvd⟩ := lay_ft t h.1 sz al hlt
        have hoal : (pad_to (preferred_alignment (Dtyp_alignment (τ t))) o).toNat = off := by
          rw [pad_to_dvd (by rw [ha, ho]; exact Nat.dvd_of_mod_eq_zero hc.2), ho]
        have hsz : (pad_to (preferred_alignment (Dtyp_alignment (τ t))) (Store_size_dtyp (τ t))).toNat
            = sz := by
          rw [pad_to_dvd (by rw [ha, hs]; exact hdvd), hs]
        obtain ⟨h1, h2, h3⟩ := lay_fields ts h.2 (off + sz) (max mx al)
          (pad_to (preferred_alignment (Dtyp_alignment (τ t))) o +
            pad_to (preferred_alignment (Dtyp_alignment (τ t))) (Store_size_dtyp (τ t)))
          (N.max m (preferred_alignment (Dtyp_alignment (τ t))))
          (by rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_add', hoal, hsz])
          (by rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_max, hm, ha]) s a hl
        refine ⟨h1, h2, by omega⟩
    · cases hl
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

/-- **`gcostX` is the summand of `lowBoundD`** on a global type of F4 (`memTyOk 5`, `padFree`). -/
theorem gcostX_eq (t : typ) (h : memTyOk 5 t = true) (hp : padFree t = true) :
    gcostX t = (preferred_alignment (Dtyp_alignment (τ t))).toNat + (Store_size_dtyp (τ t)).toNat := by
  unfold padFree at hp
  obtain ⟨⟨sz, al⟩, hl⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨⟨hs, ha⟩, -⟩ := lay_ft env t h sz al hl
  unfold gcostX; rw [hl, hs, ha]

end Env

end GcostF5


namespace LowerF5
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX
open Equiv.Corr.Lower (MD GR CA)
open Equiv.Corr.LowerF2 (SigsIn anns_of_callX bare_of_defX)

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

mutual
theorem tyD5_ft : (t : typ) → tyOk 5 t = true → tyD5 (τ t) = true
  | t, h => by
    rcases tyOk5_cases h with ⟨sz, rfl⟩ | ⟨n, sz, rfl⟩ | ⟨n, u, he, hu⟩ | ⟨ts, he, hts⟩ | ⟨u, rfl⟩ |
      rfl | rfl
    · rw [typ_to_dtyp_I]; rfl
    · rw [typ_to_dtyp_VecI]; rfl
    · subst he; rw [typ_to_dtyp_Array]; simp only [tyD5]; exact tyD5_ft u hu
    · subst he; rw [typ_to_dtyp_Struct]; simp only [tyD5]; exact tyD5L_ft ts hts
    · rw [typ_to_dtyp_Pointer]; rfl
    · rw [LowerF3.typ_to_dtyp_FP]; rfl
    · rw [LowerF3.typ_to_dtyp_FP]; rfl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem tyD5L_ft : (ts : List typ) → tyOkL 5 ts = true → tyD5L (ts.map τ) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tyOkL, Bool.and_eq_true] at h
    simp only [List.map_cons, tyD5L, Bool.and_eq_true]
    exact ⟨tyD5_ft t h.1, tyD5L_ft ts h.2⟩
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

mutual
theorem memTyD5_ft : (t : typ) → memTyOk 5 t = true → memTyD5 (τ t) = true
  | t, h => by
    rcases memTyOk5_cases h with ⟨sz, rfl, hb⟩ | ⟨n, sz, rfl, hn, hb⟩ | ⟨n, u, he, hn, hu⟩ |
      ⟨ts, he, hne, hts⟩ | rfl | rfl
    · rw [typ_to_dtyp_I]; exact hb
    · rw [typ_to_dtyp_VecI]; simp [memTyD5, hn, hb]
    · subst he; rw [typ_to_dtyp_Array]; simp only [memTyD5, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hn, memTyD5_ft u hu⟩
    · subst he; rw [typ_to_dtyp_Struct]
      simp only [memTyD5, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
        List.map_eq_nil_iff]
      exact ⟨hne, memTyD5L_ft ts hts⟩
    · rw [LowerF3.typ_to_dtyp_FP]; rfl
    · rw [LowerF3.typ_to_dtyp_FP]; rfl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem memTyD5L_ft : (ts : List typ) → memTyOkL 5 ts = true → memTyD5L (ts.map τ) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    simp only [List.map_cons, memTyD5L, Bool.and_eq_true]
    exact ⟨memTyD5_ft t h.1, memTyD5L_ft ts h.2⟩
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

mutual
/-- `memDt` is `typ_to_dtyp` on F5's memory types. -/
theorem memDt5_eq : (t : typ) → memTyOk 5 t = true → τ t = memDt t
  | t, h => by
    rcases memTyOk5_cases h with ⟨sz, rfl, -⟩ | ⟨n, sz, rfl, -, -⟩ | ⟨n, u, he, -, hu⟩ |
      ⟨ts, he, -, hts⟩ | rfl | rfl
    · rw [typ_to_dtyp_I]; rfl
    · rw [typ_to_dtyp_VecI]; rfl
    · subst he; rw [typ_to_dtyp_Array, memDt5_eq u hu]; rfl
    · subst he; rw [typ_to_dtyp_Struct, memDtL5_eq ts hts]; rfl
    · rw [LowerF3.typ_to_dtyp_FP]; rfl
    · rw [LowerF3.typ_to_dtyp_FP]; rfl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem memDtL5_eq : (ts : List typ) → memTyOkL 5 ts = true → ts.map τ = memDtL ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    rw [List.map_cons, memDt5_eq t h.1, memDtL5_eq ts h.2]; rfl
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

theorem gepSize5_ft (t : typ) (hm : memTyOk 5 t = true) (h : gepSizeOk t = true) :
    gepSizeD (τ t) = true := by
  rw [memDt5_eq env t hm]; exact h

theorem fpTy_ft (t : typ) (h : fpTy t = true) : fpTyD (τ t) = true := by
  cases t <;> simp [fpTy] at h
  rename_i f; cases f <;> simp at h <;> rw [LowerF3.typ_to_dtyp_FP] <;> rfl

mutual
theorem atomD5_ft (gl : List global_id) : (e : exp typ) → atomX 5 gl e = true →
    atomD5 gl (ft_exp (τ) e) = true
  | EXP_Struct fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD5, tfmap_TFunctor_list]; exact atomD5L_ft gl fs h.2
  | EXP_Array fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD5, tfmap_TFunctor_list]; exact atomD5L_ft gl fs h.2
  | EXP_Vector fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD5, tfmap_TFunctor_list]; exact atomD5L_ft gl fs h.2
  | EXP_Cstring fs, h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; simp only [atomD5, tfmap_TFunctor_list]; exact atomD5L_ft gl fs h.2
  | EXP_Zero_initializer, _ => by rw [ft_exp]; rfl
  | EXP_Null, _ => by rw [ft_exp]; rfl
  | EXP_Ident (ID_Local _), _ => by rw [ft_exp]; rfl
  | EXP_Ident (ID_Global g), h => by
    simp only [atomX, Bool.and_eq_true] at h
    rw [ft_exp]; exact h.2
  | EXP_Integer _, _ => by rw [ft_exp]; rfl
  | EXP_Bool _, _ => by rw [ft_exp]; rfl
  | EXP_Undef, _ => by rw [ft_exp]; rfl
  | EXP_Poison, _ => by rw [ft_exp]; rfl
  | EXP_Float (FS_decimal _), _ => by rw [ft_exp]; rfl
  | EXP_Float (FS_hex t _), h => by
    cases t <;> first | (simp [atomX, atom] at h; done) | (rw [ft_exp]; rfl)
  | e, h => by
    cases e <;> first | (simp [atomX, atom] at h; done) | (rw [ft_exp]; rfl) | skip
    all_goals first
      | (rename_i id; cases id <;>
          first
          | (simp [atomX, atom] at h; done)
          | (rw [ft_exp]; rfl)
          | (simp only [atomX, Bool.and_eq_true] at h; rw [ft_exp]; simpa [atomD5, endo] using h))
      | (rename_i fs; simp only [atomX, Bool.and_eq_true] at h
         rw [ft_exp]; simp only [atomD5, tfmap_TFunctor_list]; exact atomD5L_ft gl fs h.2)
      | (rename_i f; rcases f with _ | ⟨t, _⟩ <;> try cases t
         all_goals first | (simp [atomX, atom] at h; done) | (rw [ft_exp]; rfl))
termination_by e => sizeOf e
theorem atomD5L_ft (gl : List global_id) : (fs : List (typ × exp typ)) → atomXL 5 gl fs = true →
    atomD5L gl (fs.map (ft_exp.ftexp (τ))) = true
  | [], _ => rfl
  | (t, e) :: r, h => by
    simp only [atomXL, Bool.and_eq_true] at h
    simp only [List.map_cons, ft_exp.ftexp, atomD5L, Bool.and_eq_true]
    exact ⟨⟨tyD5_ft env t h.1.1, atomD5_ft gl e h.1.2⟩, atomD5L_ft gl r h.2⟩
termination_by fs => sizeOf fs
end

theorem tatom5_ft (gl : List global_id) (x : typ × exp typ) (h : tatom 5 gl x = true) :
    tatomD5 gl (τ x.1, ft_exp (τ) x.2) = true := by
  rcases x with ⟨t, e⟩
  simp only [tatom, Bool.and_eq_true] at h
  simp only [tatomD5, Bool.and_eq_true]
  exact ⟨tyD5_ft env t h.1, atomD5_ft env gl e h.2⟩

mutual
/-- A register type of F5 with no pointer part (`frzNoPtr`) is pointer-free after lowering. -/
theorem ptrFreeD5_ft : (t : typ) → tyOk 5 t = true → frzNoPtr t = true → ptrFreeD (τ t) = true
  | t, h, hf => by
    rcases tyOk5_cases h with ⟨sz, rfl⟩ | ⟨n, sz, rfl⟩ | ⟨n, u, he, hu⟩ | ⟨ts, he, hts⟩ | ⟨u, rfl⟩ |
      rfl | rfl
    · rw [typ_to_dtyp_I]; rfl
    · rw [typ_to_dtyp_VecI]; rfl
    · subst he; simp only [frzNoPtr] at hf; rw [typ_to_dtyp_Array]; simp only [ptrFreeD]
      exact ptrFreeD5_ft u hu hf
    · subst he; simp only [frzNoPtr] at hf; rw [typ_to_dtyp_Struct]; simp only [ptrFreeD]
      exact ptrFreeDL5_ft ts hts hf
    · simp [frzNoPtr] at hf
    · rw [LowerF3.typ_to_dtyp_FP]; rfl
    · rw [LowerF3.typ_to_dtyp_FP]; rfl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem ptrFreeDL5_ft : (ts : List typ) → tyOkL 5 ts = true → frzNoPtr.frzNoPtrL ts = true →
    ptrFreeDL (ts.map τ) = true
  | [], _, _ => rfl
  | t :: ts, h, hf => by
    simp only [tyOkL, frzNoPtr.frzNoPtrL, Bool.and_eq_true] at h hf
    simp only [List.map_cons, ptrFreeDL, Bool.and_eq_true]
    exact ⟨ptrFreeD5_ft t h.1 hf.1, ptrFreeDL5_ft ts h.2 hf.2⟩
termination_by ts => sizeOf ts
end

theorem opF2_5_ft (gl : List global_id) (fr) (e : exp typ) (h : opF2 5 fr gl e = true) :
    opOkD5 fr gl (ft_exp (τ) e) = true := by
  unfold opOkD5
  rw [Bool.or_eq_true]; right
  cases e with
  | OP_IBinop _ t a b =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [Bool.and_eq_true]
    exact ⟨⟨LowerF2.vecInt_ft env _ h.1.1, atomD5_ft env gl _ h.1.2⟩, atomD5_ft env gl _ h.2⟩
  | OP_ICmp _ _ t a b =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [Bool.and_eq_true]
    exact ⟨⟨LowerF2.vecInt_ft env _ h.1.1, atomD5_ft env gl _ h.1.2⟩, atomD5_ft env gl _ h.2⟩
  | OP_Conversion conv t a t' =>
    cases conv with
    | CONV_Pure c =>
      cases c <;> simp only [opF2, Bool.and_eq_true] at h <;> try (simp at h; done)
      all_goals (rw [ft_exp]; simp only [Bool.and_eq_true]
                 exact ⟨⟨LowerF2.vecInt_ft env _ h.1.1, LowerF2.vecInt_ft env _ h.1.2⟩,
                   atomD5_ft env gl _ h.2⟩)
    | _ => simp [opF2] at h
  | OP_Select fm c x y =>
    rcases c with ⟨tc, c⟩
    simp only [opF2, Bool.and_eq_true, Bool.or_eq_true] at h; rw [ft_exp]
    simp only [ft_exp.ftexp, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨⟨h.1.1.1.1, ?_⟩, atomD5_ft env gl _ h.1.1.2⟩, tatom5_ft env gl _ h.1.2⟩, tatom5_ft env gl _ h.2⟩
    rcases h.1.1.1.2 with h1 | h1
    · left; exact Lower.i1Ty_ft env _ h1
    · right; exact LowerF2.vecI1_ft env _ h1
  | OP_ExtractValue v _ =>
    simp only [opF2] at h; rw [ft_exp]; simp only [ft_exp.ftexp]; exact tatom5_ft env gl _ h
  | OP_InsertValue v x _ =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨tatom5_ft env gl _ h.1, tatom5_ft env gl _ h.2⟩
  | OP_ExtractElement v i =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨LowerF2.vecInt_ft env _ h.1.1.1, tatom5_ft env gl _ h.1.1.2⟩, Lower.intTy_ft env _ h.1.2⟩,
      atomD5_ft env gl _ h.2⟩
  | OP_InsertElement v x i =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨⟨LowerF2.vecInt_ft env _ h.1.1.1.1, tatom5_ft env gl _ h.1.1.1.2⟩, tatom5_ft env gl _ h.1.1.2⟩,
      Lower.intTy_ft env _ h.1.2⟩, atomD5_ft env gl _ h.2⟩
  | OP_ShuffleVector v w m =>
    simp only [opF2, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨⟨LowerF2.vecInt_ft env _ h.1.1.1.1, tatom5_ft env gl _ h.1.1.1.2⟩, tatom5_ft env gl _ h.1.1.2⟩,
      LowerF2.vecInt_ft env _ h.1.2⟩, atomD5_ft env gl _ h.2⟩
  | OP_Freeze x =>
    simp only [opF2, tatom, Bool.and_eq_true] at h; rw [ft_exp]; simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨⟨h.1.1, tyD5_ft env _ h.1.2.1⟩, ptrFreeD5_ft env _ h.1.2.1 h.2⟩, atomD5_ft env gl _ h.1.2.2⟩
  | _ => simp [opF2] at h

theorem opF3_5_ft (gl : List global_id) (fr) (e : exp typ) (h : opF3 5 gl e = true) :
    opOkD5 fr gl (ft_exp (τ) e) = true := by
  unfold opOkD5
  rw [Bool.or_eq_true]; right
  cases e with
  | OP_GetElementPtr fl t p idxs =>
    rcases p with ⟨pt, p⟩
    simp only [opF3, Bool.and_eq_true, List.all_eq_true] at h
    rw [ft_exp]
    simp only [ft_exp.ftexp, tfmap_TFunctor_list, Bool.and_eq_true, List.all_eq_true, List.mem_map]
    refine ⟨⟨⟨⟨⟨memTyD5_ft env t h.1.1.1.1.1, LowerF3.ptrD_ft env pt h.1.1.1.1.2⟩,
      atomD5_ft env gl p h.1.1.1.2⟩, by simpa using h.1.1.2⟩, ?_⟩,
      gepSize5_ft env t h.1.1.1.1.1 h.2⟩
    rintro _ ⟨⟨ti, i⟩, hm, rfl⟩
    have := h.1.2 _ hm
    simp only at this
    simp only
    exact ⟨Lower.intTy_ft env _ this.1, atomD5_ft env gl _ this.2⟩
  | _ => simp [opF3] at h

theorem opF5_5_ft (gl : List global_id) (fr) (e : exp typ) (h : opF5 5 gl e = true) :
    opOkD5 fr gl (ft_exp (τ) e) = true := by
  unfold opOkD5
  rw [Bool.or_eq_true]; right
  cases e with
  | OP_FBinop fop fm t a b =>
    simp only [opF5, Bool.and_eq_true] at h; rw [ft_exp]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, fpTy_ft env _ h.1.1.2⟩, atomD5_ft env gl _ h.1.2⟩,
      atomD5_ft env gl _ h.2⟩
  | OP_Fneg fm x =>
    rcases x with ⟨t, a⟩
    simp only [opF5, Bool.and_eq_true] at h; rw [ft_exp]
    simp only [ft_exp.ftexp, Bool.and_eq_true]
    exact ⟨⟨h.1.1, fpTy_ft env _ h.1.2⟩, atomD5_ft env gl _ h.2⟩
  | OP_FCmp _ fm t a b =>
    simp only [opF5, Bool.and_eq_true] at h; rw [ft_exp]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨h.1.1.1, fpTy_ft env _ h.1.1.2⟩, atomD5_ft env gl _ h.1.2⟩, atomD5_ft env gl _ h.2⟩
  | OP_Conversion conv t a t' =>
    cases conv with
    | CONV_Pure c =>
      cases c with
      | Fptrunc fm | Fpext fm =>
        simp only [opF5, Bool.and_eq_true] at h; rw [ft_exp]
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨h.1.1.1, fpTy_ft env _ h.1.1.2⟩, fpTy_ft env _ h.1.2⟩, atomD5_ft env gl _ h.2⟩
      | Fptoui | Fptosi =>
        simp only [opF5, Bool.and_eq_true] at h; rw [ft_exp]
        simp only [Bool.and_eq_true]
        exact ⟨⟨fpTy_ft env _ h.1.1, Lower.intTy_ft env _ h.1.2⟩, atomD5_ft env gl _ h.2⟩
      | Uitofp _ | Sitofp =>
        cases t <;> simp only [opF5] at h <;> try (simp at h; done)
        rename_i sz
        simp only [Bool.and_eq_true] at h
        rw [ft_exp, typ_to_dtyp_I]
        simp only [Bool.and_eq_true]
        refine ⟨atomD5_ft env gl _ h.1, ?_⟩
        have h2 := h.2
        revert h2
        intro h2
        split at h2
        · rw [LowerF3.typ_to_dtyp_FP]; exact h2
        · rw [LowerF3.typ_to_dtyp_FP]; exact h2
        · cases h2
      | _ => simp [opF5] at h
    | CONV_Bitcast =>
      simp only [opF5, Bool.and_eq_true] at h; rw [ft_exp]
      simp only [Bool.and_eq_true]
      refine ⟨?_, atomD5_ft env gl _ h.1⟩
      have h2 := h.2
      revert h2
      intro h2
      split at h2 <;> rename_i sz <;> (try cases h2) <;>
        (simp only [beq_iff_eq] at h2
         have hs : sz = positive.ofNat sz.toNat := (Equiv.Bridge.Num.pos_ofNat_toNat sz).symm
         rw [h2] at hs; subst hs
         rw [typ_to_dtyp_I, LowerF3.typ_to_dtyp_FP]; rfl)
    | _ => simp [opF5] at h
  | _ => simp [opF5] at h

theorem opX5_ft (gl : List global_id) (fr) (e : exp typ) (h : opX 5 fr gl e = true) :
    opOkD5 fr gl (ft_exp (τ) e) = true := by
  simp only [opX, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((h | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩) | ⟨h6, -⟩
  · unfold opOkD5; rw [Bool.or_eq_true]; left; exact Lower.opOk_ft env fr e h
  · exact opF2_5_ft env gl fr e h
  · exact opF3_5_ft env gl fr e h
  · exact opF5_5_ft env gl fr e h
  · exact absurd h6 (by decide)

end Env

/-! ## F3 ⊆ F5 on the D side -/

section Mono5

mutual
theorem tyD5_of_tyD3 : (t : dtyp) → tyD3 t = true → tyD5 t = true
  | .DTYPE_Base b, h => by cases b <;> simp_all [tyD3, tyD5]
  | .DTYPE_Array true _ t, h => by
    cases t with
    | DTYPE_Base b => cases b <;> simp_all [tyD3, tyD5]
    | _ => simp [tyD3] at h
  | .DTYPE_Array false _ t, h => by
    simp only [tyD3, tyD5] at h ⊢; exact tyD5_of_tyD3 t h
  | .DTYPE_Struct false ts, h => by
    simp only [tyD3, tyD5] at h ⊢; exact tyD5L_of_tyD3L ts h
  | .DTYPE_Struct true _, h => by simp [tyD3] at h
termination_by t => sizeOf t
theorem tyD5L_of_tyD3L : (ts : List dtyp) → tyD3L ts = true → tyD5L ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [tyD3L, tyD5L, Bool.and_eq_true] at h ⊢
    exact ⟨tyD5_of_tyD3 t h.1, tyD5L_of_tyD3L ts h.2⟩
termination_by ts => sizeOf ts
end

mutual
theorem atomD5_of_atomD3 (gl : List global_id) : (e : exp dtyp) → atomD3 e = true →
    atomD5 gl e = true
  | EXP_Struct fs, h | EXP_Array fs, h | EXP_Vector fs, h | EXP_Cstring fs, h => by
    simp only [atomD3, atomD5] at h ⊢; exact atomD5L_of_atomD3L gl fs h
  | EXP_Zero_initializer, _ => rfl
  | EXP_Null, _ => rfl
  | EXP_Ident (ID_Global _), h => by simp [atomD3, atomD] at h
  | e, h => by
    cases e <;> first
      | (simp_all [atomD3, atomD5]; done)
      | (simp only [atomD3, atomD5] at h ⊢; exact atomD5L_of_atomD3L gl _ h)
      | (rename_i x; cases x <;> simp_all [atomD3, atomD5, atomD])
      | (rename_i x; cases x <;> (try rename_i x; try cases x) <;> simp_all [atomD3, atomD5, atomD])
termination_by e => sizeOf e
theorem atomD5L_of_atomD3L (gl : List global_id) : (fs : List (dtyp × exp dtyp)) →
    atomD3L fs = true → atomD5L gl fs = true
  | [], _ => rfl
  | (t, e) :: r, h => by
    simp only [atomD3L, atomD5L, Bool.and_eq_true] at h ⊢
    exact ⟨⟨tyD5_of_tyD3 t h.1.1, atomD5_of_atomD3 gl e h.1.2⟩, atomD5L_of_atomD3L gl r h.2⟩
termination_by fs => sizeOf fs
end

theorem tatomD5_of_tatomD3 (gl : List global_id) {x : dtyp × exp dtyp} (h : tatomD3 x = true) :
    tatomD5 gl x = true := by
  rcases x with ⟨t, e⟩
  simp only [tatomD3, tatomD5, Bool.and_eq_true] at h ⊢
  exact ⟨tyD5_of_tyD3 t h.1, atomD5_of_atomD3 gl e h.2⟩

end Mono5

section Env2
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

theorem callX5_ft (G : GR) (C : CA) (hC : LowerF4.CalleesImm C) (envX : Equiv.FragX.Env)
    (names : List function_id) (hs : SigsIn envX.sigs names) (hms : LowerF4.MemSigs envX)
    (hhs : LowerF4.HeapSigs envX) (ha : Bool)
    (id : instr_id) (i : instr typ) (h : callX 5 envX ha id i = true) :
    callOkD5 names envX.libs envX.gl ha id (tfmap (T := instr) (τ) (resolve_instr G C i)) = true := by
  cases i with
  | INSTR_Call fn args anns obs =>
    rcases fn with ⟨t, e⟩
    cases e <;> try (simp [callX] at h; done)
    rename_i idt; cases idt <;> try (simp [callX] at h; done)
    rename_i f
    simp only [callX, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hf, hlib⟩, hobs⟩, hargs⟩, hanns⟩, hty⟩, hnt⟩, hht⟩ := h
    obtain ⟨args', hr, hfst, himm⟩ := LowerF4.resolve_call4 G C hC _ args anns obs (anns_of_callX ha anns hanns)
    rw [hr]
    have hfs : (envX.sigs.find? (fun d => d.1 == f)).isSome := by
      revert hf; cases envX.sigs.find? (fun d => d.1 == f) <;> simp
    have hg : ft_exp (τ) (EXP_Ident (ID_Global f)) = EXP_Ident (ID_Global f) := by
      rw [ft_exp]; rfl
    have hmem : ∀ x ∈ args', x.1 ∈ args.map Prod.fst := by
      intro x hx; rw [← hfst]; exact List.mem_map_of_mem hx
    simp only [List.all_eq_true, Bool.and_eq_true] at hargs
    simp only [tfmap, hg, callOkD5, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hs f hfs, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩, LowerF4.memIntrNoTail_ft env hnt⟩,
      LowerF4.heapNoTail_ft env hht⟩
    rotate_left 5
    rotate_left 1
    · obtain ⟨⟨xn, xft⟩, hx⟩ := Option.isSome_iff_exists.1 hfs
      rw [hx] at hf; dsimp only at hf
      have hA : (args'.map fun x => x.1.1) = args.map fun x => x.1.1 := by
        have h1 : List.map (Prod.fst ∘ Prod.fst) args' = List.map (Prod.fst ∘ Prod.fst) args := by
          rw [← List.map_map, hfst, List.map_map]
        exact h1
      simp only [heapShapeD, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · cases hl : envX.libs.contains f <;> cases hm : (f == nm "malloc") <;>
          simp only [Bool.and_true, Bool.and_false, Bool.not_false, Bool.true_or, Bool.not_true,
            Bool.false_or, Bool.and_self]
        have := (hhs f hl _ hx).1 (by simpa using hm)
        obtain ⟨u, rfl⟩ := LowerF4.sig_malloc this hf
        cases id with
        | IId _ => rfl
        | IVoid _ => simp at hty
      · cases hl : envX.libs.contains f <;> cases hm : (f == nm "free") <;>
          simp only [Bool.and_true, Bool.and_false, Bool.not_false, Bool.true_or, Bool.not_true,
            Bool.false_or, Bool.and_self]
        have := (hhs f hl _ hx).2 (by simpa using hm)
        obtain ⟨rfl, u, hu⟩ := LowerF4.sig_free this hf
        rw [← hA] at hu
        rcases args' with _ | ⟨⟨⟨t1, e1⟩, a1⟩, _ | ⟨x2, _⟩⟩ <;> simp at hu
        subst hu
        have hp : τ (TYPE_Pointer u) = DTYPE_Base DTYPE_Pointer := by
          rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
        rw [Lower.typ_Void]
        cases id with
        | IId _ => simp at hty
        | IVoid _ => simp only [List.map_cons, List.map_nil, hp]
    rotate_right 1
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
      by_cases hlm : envX.libs.contains f = true ∧ memIntrinsic f = true
      · right
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hfs
        have hpm := hms f hlm.1 hlm.2 x hx
        rw [hx] at hf
        obtain ⟨rfl, a, b, c, hab⟩ := LowerF4.sig_mem hpm hf
        have hlen := congrArg List.length hab
        have hlast := congrArg List.getLast? hab
        simp only [List.length_map] at hlen
        have hf2 := congrArg (List.map Prod.fst) hfst
        simp only [List.map_map] at hf2
        rw [Lower.typ_Void]
        cases id with
        | IId _ => simp at hty
        | IVoid _ =>
          have hA : (args'.map fun x => x.1.1) = [a, b, c, TYPE_I 1] := by
            have h1 : List.map (Prod.fst ∘ Prod.fst) args' = List.map (Prod.fst ∘ Prod.fst) args := by
              rw [← List.map_map, hfst, List.map_map]
            exact h1.trans hab
          rcases args' with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _⟩⟩⟩⟩⟩ <;> simp at hA
          rcases x4 with ⟨⟨t4, e4⟩, a4⟩
          simp only at hA; obtain ⟨-, -, -, rfl⟩ := hA
          simp only [memIntrShapeD, Lower.typ_I, Bool.and_eq_true]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · trivial
          · rfl
          · simp only [List.map_cons, List.map_nil, List.getLast?_cons_cons, List.getLast?_singleton,
              Option.map_some]
            rw [Lower.typ_I]; rfl
      · rw [not_and] at hlm
        cases hmi : memIntrinsic f
        · simp [hmi]
        · have hc : envX.libs.contains f = false := by
            cases hc : envX.libs.contains f
            · rfl
            · exact absurd hmi (hlm hc)
          left; simpa using hc
    · have h2 := congrArg (List.map (fun x : texp typ => ft_exp (τ) x.2)) hfst
      simp only [List.map_map] at h2
      have := LowerF4.libArgsOkD_ft env envX.libs envX.gl f _ hlib
      simp only [List.map_map] at this ⊢
      refine (congrArg (libArgsOkD envX.libs envX.gl f) ?_).trans this
      refine Eq.trans ?_ (h2.trans ?_)
      · apply List.map_congr_left; rintro ⟨⟨_, _⟩, _⟩ _; rfl
      · apply List.map_congr_left; rintro ⟨⟨_, _⟩, _⟩ _; rfl
    · simpa using hobs
    · simp only [List.all_map, List.all_eq_true]
      rintro ⟨a, at'⟩ hm
      simp only [Function.comp, Bool.and_eq_true]
      obtain ⟨⟨a0, b0⟩, hm0, he⟩ := List.mem_map.1 (hmem _ hm)
      have h0 := hargs _ hm0
      simp only at he; subst he
      refine ⟨?_, ?_⟩
      · exact tatom5_ft env envX.gl a0 h0.1
      · exact himm (fun x hx => by
          have := (hargs x hx).2; simp at this; simp [this]) _ hm
    · exact LowerF3.anns_ha_ft env ha anns hanns
    · by_cases hv : t = TYPE_Void
      · subst hv; rw [Lower.typ_Void]; cases id <;> simp_all
      · cases id with
        | IVoid _ => revert hty; split <;> simp_all
        | IId _ =>
          have ht : tyOk 5 t = true := by revert hty; split <;> simp_all
          have := tyD5_ft env t ht
          revert this; generalize τ t = dt; intro this
          split <;> simp_all [tyD5]
  | _ => simp [callX] at h


theorem instrX5_ft (G : GR) (C : CA) (hC : LowerF4.CalleesImm C) (fr) (envX : Equiv.FragX.Env)
    (names : List function_id) (hs : SigsIn envX.sigs names) (hms : LowerF4.MemSigs envX)
    (hhs : LowerF4.HeapSigs envX) (ha : Bool)
    (x : instr_id × instr typ) (h : instrX 5 fr envX ha x = true) :
    instrOkD5 fr names envX.libs envX.gl ha
      (endo x.1, tfmap (T := instr) (τ) (resolve_instr G C x.2)) = true := by
  rcases x with ⟨id, i⟩
  simp only [Lower.endo_iid]
  simp only [instrX, Bool.or_eq_true, Bool.and_eq_true] at h
  cases i with
  | INSTR_Comment s => simp [resolve_instr, tfmap, instrOkD5]
  | INSTR_Op op =>
    cases id with
    | IVoid _ => simp [instrOk, instrF3] at h
    | IId _ =>
      simp only [resolve_instr, tfmap, instrOkD5]
      rcases h with (h | h) | ⟨-, h⟩
      · unfold opOkD5; rw [Bool.or_eq_true]
        exact .inl (Lower.opOk_ft env fr op (by simpa [instrOk] using h))
      · exact opX5_ft env envX.gl fr op h
      · simp [instrF3] at h
  | INSTR_Call fn args anns obs =>
    rcases h with (h | h) | ⟨-, h⟩
    · simp [instrOk] at h
    · have := callX5_ft env G C hC envX names hs hms hhs ha id (INSTR_Call fn args anns obs)
        (by cases id <;> exact h)
      revert this
      cases resolve_instr G C (INSTR_Call fn args anns obs) <;> simp [tfmap, instrOkD5, callOkD5]
    · cases id <;> simp [instrF3] at h
  | INSTR_Alloca t anns =>
    cases id with
    | IVoid _ => simp [instrOk, instrF3] at h
    | IId _ =>
      rcases h with (h | h) | ⟨-, h⟩
      · simp [instrOk] at h
      · simp at h
      · simp only [instrF3, Bool.and_eq_true, List.all_eq_true] at h
        simp only [resolve_instr, tfmap, instrOkD5, Bool.and_eq_true, List.all_eq_true,
          List.mem_map]
        refine ⟨memTyD5_ft env t h.1, ?_⟩
        rintro _ ⟨a, ha', rfl⟩
        exact LowerF3.allocaAnn_ft env a (h.2 a ha')
  | INSTR_Load t p anns =>
    rcases p with ⟨pt, p⟩
    cases id with
    | IVoid _ => simp [instrOk, instrF3] at h
    | IId _ =>
      rcases h with (h | h) | ⟨-, h⟩
      · simp [instrOk] at h
      · simp at h
      · simp only [instrF3, Bool.and_eq_true] at h
        simp only [resolve_instr, tfmap, instrOkD5, Bool.and_eq_true]
        exact ⟨⟨⟨memTyD5_ft env t h.1.1.1, LowerF3.ptrD_ft env pt h.1.1.2⟩,
          atomD5_ft env envX.gl p h.1.2⟩, LowerF3.accessAnnOk_ft env anns h.2⟩
  | INSTR_Store v p anns =>
    rcases v with ⟨t, v⟩
    rcases p with ⟨pt, p⟩
    cases id with
    | IId _ => simp [instrOk, instrF3] at h
    | IVoid _ =>
      rcases h with (h | h) | ⟨-, h⟩
      · simp [instrOk] at h
      · simp at h
      · simp only [instrF3, Bool.and_eq_true] at h
        simp only [resolve_instr, tfmap, instrOkD5, Bool.and_eq_true]
        exact ⟨⟨⟨⟨memTyD5_ft env t h.1.1.1.1, atomD5_ft env envX.gl v h.1.1.1.2⟩,
          LowerF3.ptrD_ft env pt h.1.1.2⟩, atomD5_ft env envX.gl p h.1.2⟩,
          LowerF3.accessAnnOk_ft env anns h.2⟩
  | _ => rcases h with (h | h) | ⟨-, h⟩ <;> cases id <;> simp [instrOk, instrF3] at h


theorem termX5_ft (G : GR) (C : CA) (gl : List global_id) (rt : Option typ) (t : terminator typ)
    (h : termX 5 gl rt t = true) :
    termOkD5 gl (tfmap (T := terminator) (τ) (resolve_terminator G C t)) = true := by
  simp only [termX, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · have := Lower.term_ok env G C (rt.map fun _ => ()) true (fun _ => rfl) t h
    revert this
    cases t <;> simp only [resolve_terminator, tfmap, termOkD, termOkD5] <;> try exact id
    · exact fun h => tatomD5_of_tatomD3 gl (LowerF3.tatomD3_of_intAtomD h)
    all_goals simp
  · cases t <;> simp at h
    simp only [resolve_terminator, tfmap, termOkD5]
    exact tatom5_ft env gl _ h.2


theorem phiX5_ft (gl : List global_id) (ph : phi typ) (h : phiX 5 gl ph = true) :
    phiOkD5 gl (tfmap (T := phi) (τ) ph) = true := by
  simp only [phiX, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · have := LowerF3.phiX3_ft env ph (by simp [phiX, h])
    rcases ph with ⟨fm, t, args⟩
    simp only [tfmap, phiOkD3, phiOkD5, Bool.and_eq_true, List.all_eq_true] at this ⊢
    exact ⟨⟨this.1.1, tyD5_of_tyD3 _ this.1.2⟩, fun a ha => atomD5_of_atomD3 gl _ (this.2 a ha)⟩
  · rcases ph with ⟨fm, t, args⟩
    simp only [List.all_eq_true] at h
    simp only [tfmap, phiOkD5, Bool.and_eq_true, List.all_eq_true, List.mem_map]
    refine ⟨⟨h.1.1, tyD5_ft env _ h.1.2⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact atomD5_ft env gl _ (h.2 x hx)


theorem blockX5_ft (D : MD) (G : GR) (C : CA) (hC : LowerF4.CalleesImm C) (fr) (envX : Equiv.FragX.Env)
    (names : List function_id) (hs : SigsIn envX.sigs names) (hms : LowerF4.MemSigs envX)
    (hhs : LowerF4.HeapSigs envX) (ha : Bool)
    (rt : Option typ) (fn : function_id) (b : block typ) (h : blockX 5 fr envX ha rt b = true) :
    blockOkD5 fr names envX.libs envX.gl ha
      (tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))) = true := by
  rcases b with ⟨bid, phis, code, ⟨⟨tid, t⟩, tmd⟩, cm⟩
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hp, hcode⟩, ht, htmd⟩ := h
  have hann : annotate_indirectbr fn (resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩)
      = resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩ := by
    cases t <;> simp [termX, termOk] at ht <;> rfl
  rw [hann]
  simp only [resolve_block, tfmap, blockOkD5, Bool.and_eq_true, List.all_eq_true, List.map_map,
    List.mem_map]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨⟨⟨pid, ph⟩, md⟩, hm, rfl⟩
    have := hp _ hm
    simp only [Function.comp]
    exact ⟨phiX5_ft env envX.gl ph this.1, Lower.md_ok env D md this.2⟩
  · rintro _ ⟨⟨⟨iid, i⟩, md⟩, hm, rfl⟩
    have := hcode _ hm
    simp only [Function.comp]
    exact ⟨instrX5_ft env G C hC fr envX names hs hms hhs ha (iid, i) this.1, Lower.md_ok env D md this.2⟩
  · exact termX5_ft env G C envX.gl rt t ht
  · exact Lower.md_ok env D tmd htmd

theorem def_ok5 (D : MD) (G : GR) (C : CA) (hC : LowerF4.CalleesImm C) (p : Prog)
    (hG : Lower.GroupsInert p G) (fr) (envX : Equiv.FragX.Env)
    (names : List function_id) (hs : SigsIn envX.sigs names) (hms : LowerF4.MemSigs envX)
    (hhs : LowerF4.HeapSigs envX) (d : definition typ (block typ × List (block typ))) (h : defX 5 p fr envX d = true) :
    defOkD5 fr names envX.libs envX.gl (Lower.lowerDef env D G C d) = true := by
  have hou := LowerF4.outputUnused_low env envX.libs D G C d
  have hfo := LowerF4.freeOk_low env envX.libs D G C d
  unfold defOkD5
  rw [LowerF3.hasAlloca_lower env D G C d, hou, hfo]
  unfold defX at h
  simp only at h
  split at h
  · simp at h
  rename_i rt hrt
  simp only [Bool.and_eq_true, List.all_eq_true, show ¬ (6 ≤ 5) from by decide,
    decide_false, Bool.false_and, Bool.false_or] at h
  obtain ⟨⟨⟨⟨⟨⟨hpa1, hpa2⟩, hat⟩, han⟩, hbs⟩, hout⟩, hfree⟩ := h
  simp only [hout, hfree, Bool.and_true]
  generalize hasAllocaDef d = ha at hbs ⊢
  rcases d with ⟨dc, args, b0, bs⟩
  simp only [blocksOf, List.mem_cons] at hbs
  simp only [Lower.lowerDef, resolve_definition, expand_declaration, cfg_of_definition, tfmap,
    Bool.and_eq_true, List.all_eq_true, List.map_map, List.mem_map, List.mem_cons,
    Lower.endo_pa, Lower.endo_fa]
  refine ⟨⟨⟨⟨hpa1, hpa2⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa [List.all_eq_true] using Lower.expand_inert p G hG _ (List.all_eq_true.2 hat)
  · rintro _ ⟨a, ha, rfl⟩; exact Lower.ann_ok env a (han a ha)
  · rintro _ ⟨b, hb, rfl⟩
    rcases hb with rfl | hb
    · exact blockX5_ft env D G C hC fr envX names hs hms hhs _ rt _ _ (hbs _ (.inl rfl))
    · obtain ⟨b', hb', rfl⟩ := hb
      exact blockX5_ft env D G C hC fr envX names hs hms hhs _ rt _ _ (hbs b' (.inr hb'))

end Env2

section Env3
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

/-- `padFree` gives `allocEqD` after lowering: `layoutPF`'s alignment divides its size, and they
are Vellvm's preferred alignment and store size (`GcostF5.lay_ft`), so `pad_to` adds nothing. -/
theorem allocEqD_ft (t : typ) (h : memTyOk 5 t = true) (hp : padFree t = true) :
    allocEqD (τ t) = true := by
  unfold padFree at hp
  obtain ⟨⟨sz, al⟩, hl⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨⟨hs, ha⟩, -, hd⟩ := GcostF5.lay_ft env t h sz al hl
  simp only [allocEqD, beq_iff_eq]
  apply Equiv.Bridge.Num.N_toNat_inj
  have hd' : (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
      (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment (τ t))).toNat ∣
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (τ t)).toNat := by
    rw [ha, hs]; exact hd
  exact GcostF4.pad_to_dvd hd'

theorem global_ok5 (gl : List global_id) (g : global typ) (h : globalOk 5 gl g = true) :
    globalOkD5 gl (tfmap (T := global) (τ) g) = true := by
  rcases g with ⟨gid, gt, gc, ge, gext, galias, gann⟩
  simp only [globalOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hal, hext⟩, hmem⟩, hpf⟩, he⟩, hann⟩ := h
  simp only [globalOkD5, tfmap, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨hal, hext⟩, memTyD5_ft env gt hmem⟩, ?_⟩, ?_⟩, allocEqD_ft env gt hmem hpf⟩
  · cases ge with
    | none => simp at he
    | some e => exact atomD5_ft env gl e he
  · simp only [List.all_eq_true, List.mem_map] at hann ⊢
    rintro _ ⟨a, ha, rfl⟩
    have := hann a ha
    cases a <;> simp_all [globalAnnOk, globalAnnOkD]

end Env3

theorem x3Ok_of_defX5 {p fr envX} {d : definition typ (block typ × List (block typ))}
    (h : defX 5 p fr envX d = true) : x3Ok d = true := by
  unfold defX at h
  simp only at h
  split at h
  · simp at h
  simp only [Bool.and_eq_true] at h
  simpa using h.1.2.2
theorem argvUnused_of_defX5 {p fr envX} {d : definition typ (block typ × List (block typ))}
    (h : defX 5 p fr envX d = true) : argvUnused d = true := by
  have := x3Ok_of_defX5 h
  simp only [x3Ok, Bool.and_eq_true] at this; exact this.1
theorem ptrConstOk_of_defX5 {p fr envX} {d : definition typ (block typ × List (block typ))}
    (h : defX 5 p fr envX d = true) : ptrConstOk d = true := by
  have := x3Ok_of_defX5 h
  simp only [x3Ok, Bool.and_eq_true] at this; exact this.2

/-- The module-size bound of the lowered module is FragX's, computed on the source
(`GcostF5.gcostX_eq` per global; the slots are the same names). -/
theorem lowBoundD_lower5 (p : Prog)
    (hgl : ∀ g ∈ globals p, memTyOk 5 g.g_typ = true ∧ padFree g.g_typ = true) :
    lowBoundD (lower p) = lowBoundX p := by
  unfold lowBoundD lowBoundX
  have hslots : (((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype).filter
      fun d => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic d.dc_name).length =
      (((decls p).map (·.dc_name) ++ defNames p).filter
        fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n).length := by
    have e : (decls p).map (·.dc_name) ++ defNames p =
        ((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype).map (·.dc_name) := by
      rw [List.map_append, ← LowerF4.declNamesD_lower, ← Lower.defNamesD_lower, List.map_map]; rfl
    rw [e, List.filter_map, List.length_map]; rfl
  rw [hslots, LowerF4.lower_globals', List.map_map]
  congr 2
  apply List.map_congr_left
  intro g hg
  obtain ⟨hm, hp⟩ := hgl g hg
  rw [GcostF5.gcostX_eq _ g.g_typ hm hp]
  rcases g with ⟨gid, gt, gc, ge, gext, galias, gann⟩
  rfl

theorem lower_f5fr (fr : Bool) (p : Prog) (h : fxfr? 5 fr p = true) :
    f5frD? fr (lower p) = true := by
  unfold fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨htle, hmain⟩, hnd⟩, hd⟩, hni⟩, hgs, -⟩ := h
  have hgl : ∀ g ∈ globals p, globalOk 5 ((globals p).map (·.g_ident)) g = true := by
    intro g hg
    have := htle _ (LowerF4.mem_globals hg)
    simpa [tleX, tleOk] using this
  have hgsD : globalsSmallD (lower p) = true := by
    have hb := lowBoundD_lower5 p (fun g hg => by
      have := hgl g hg
      simp only [globalOk, Bool.and_eq_true] at this
      exact ⟨this.1.1.1.2, this.1.1.2⟩)
    unfold globalsSmallX at hgs
    unfold globalsSmallD
    rw [hb, LowerF4.lower_globals']
    simpa [List.isEmpty_iff] using hgs
  have hdc : ∀ d ∈ decls p, declOk p d = true := by
    intro d hd'
    have := htle _ (LowerF4.mem_decls hd')
    simpa [tleX, tleOk] using this
  have hC : LowerF4.CalleesImm (callee_attrs p) := by
    apply LowerF4.callees_imm
    intro t ht
    refine ⟨?_, ?_⟩
    · rintro d rfl
      have := htle _ ht
      exact LowerF4.imm_of_declOk (by simpa [tleX, tleOk] using this)
    · rintro d rfl
      have hd' : d ∈ defs p := by
        unfold defs; rw [List.mem_filterMap]; exact ⟨_, ht, rfl⟩
      obtain ⟨h1, h2⟩ := bare_of_defX (hd d hd')
      refine ⟨h1, ?_⟩
      simp only [List.all_eq_true] at h2 ⊢
      intro as has
      simp [List.isEmpty_iff.1 (h2 as has)]
  simp only [f5frD?, Bool.and_eq_true, List.all_eq_true, Lower.defNamesD_lower,
    LowerF4.declNamesD_lower, LowerF4.globNamesD_lower]
  refine ⟨⟨⟨⟨⟨⟨hgsD, ?_⟩, ?_⟩, hmain⟩, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [LowerF4.lower_globals']
    rintro _ hg
    rw [List.mem_map] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    exact global_ok5 _ _ g (hgl g hg)
  · rw [LowerF4.lower_decls']
    rintro _ hd'
    rw [List.mem_map] at hd'
    obtain ⟨d, hd', rfl⟩ := hd'
    exact LowerF4.decl_ok4 _ p _ (Lower.groups_inert p) (LowerF4.groups_noNofree p) d (hdc d hd')
  · rw [decide_eq_true_eq] at hnd ⊢
    refine List.Nodup.perm hnd ?_
    exact List.Perm.append_right _ List.perm_append_comm
  · rw [Lower.lower_defs]
    rintro _ hd'
    rw [List.mem_map] at hd'
    obtain ⟨d, hd', rfl⟩ := hd'
    have hs : SigsIn (defSigs p ++ (decls p).map (fun d => (d.dc_name, d.dc_type)))
        (defNames p ++ (decls p).map (·.dc_name)) := by
      intro f hf
      rw [List.find?_append] at hf
      simp only [List.contains_append, Bool.or_eq_true]
      cases h1 : (defSigs p).find? (fun d => d.1 == f) with
      | some x =>
        left
        have := Lower.calls_rel p f (by rw [h1]; rfl)
        rwa [Lower.defNamesD_lower] at this
      | none =>
        right
        rw [h1] at hf
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
        simp only [Option.none_or] at hx
        have hm := List.mem_of_find?_eq_some hx
        have he := List.find?_some hx
        simp only [List.mem_map] at hm
        obtain ⟨d, hd, rfl⟩ := hm
        simp only [beq_iff_eq] at he
        simp only [List.contains_iff_mem, List.mem_map]
        exact ⟨d, hd, he⟩
    have hms : LowerF4.MemSigs (Equiv.FragX.Env.mk (defSigs p ++ (decls p).map (fun d => (d.dc_name, d.dc_type)))
        ((globals p).map (·.g_ident)) ((decls p).map (·.dc_name))) := by
      intro f _ hmf x hx
      simp only at hx
      rw [List.find?_append] at hx
      cases h1 : (defSigs p).find? (fun d => d.1 == f) with
      | some y =>
        exfalso
        have hm := List.mem_of_find?_eq_some h1
        have he := List.find?_some h1
        simp only [beq_iff_eq] at he
        simp only [defSigs, List.mem_map] at hm
        obtain ⟨d0, hd0, rfl⟩ := hm
        have hn : d0.df_prototype.dc_name ∈ defNames p := by
          rw [Lower.defNames_eq]; exact List.mem_map_of_mem hd0
        have := hni _ hn
        simp only at he; rw [he, LowerF4.memIntrinsic_intr hmf] at this; cases this
      | none =>
        rw [h1, Option.none_or] at hx
        have hm := List.mem_of_find?_eq_some hx
        have he := List.find?_some hx
        simp only [beq_iff_eq] at he
        simp only [List.mem_map] at hm
        obtain ⟨d0, hd0, rfl⟩ := hm
        simp only at he ⊢
        exact LowerF4.memProto_of_declOk (hdc d0 hd0) (by rw [he]; exact hmf)
    have hhs : LowerF4.HeapSigs (Equiv.FragX.Env.mk (defSigs p ++ (decls p).map (fun d => (d.dc_name, d.dc_type)))
        ((globals p).map (·.g_ident)) ((decls p).map (·.dc_name))) := by
      intro f _ x hx
      simp only at hx
      rw [List.find?_append] at hx
      cases h1 : (defSigs p).find? (fun d => d.1 == f) with
      | some y =>
        have hm := List.mem_of_find?_eq_some h1
        have he := List.find?_some h1
        simp only [beq_iff_eq] at he
        simp only [defSigs, List.mem_map] at hm
        obtain ⟨d0, hd0, rfl⟩ := hm
        have hn : d0.df_prototype.dc_name ∈ defNames p := by
          rw [Lower.defNames_eq]; exact List.mem_map_of_mem hd0
        have := hni _ hn
        simp only at he; rw [he] at this
        constructor <;> rintro rfl
        · rw [LowerF4.malloc_intr] at this; cases this
        · rw [LowerF4.free_intr] at this; cases this
      | none =>
        rw [h1, Option.none_or] at hx
        have hm := List.mem_of_find?_eq_some hx
        have he := List.find?_some hx
        simp only [beq_iff_eq] at he
        simp only [List.mem_map] at hm
        obtain ⟨d0, hd0, rfl⟩ := hm
        simp only at he ⊢
        exact ⟨fun hf => LowerF4.mallocProto_of_declOk (hdc d0 hd0) (he.trans hf),
          fun hf => LowerF4.freeProto_of_declOk (hdc d0 hd0) (he.trans hf)⟩
    exact def_ok5 _ _ _ _ hC p (Lower.groups_inert p) fr
      { sigs := defSigs p ++ (decls p).map (fun d => (d.dc_name, d.dc_type)),
        gl := (globals p).map (·.g_ident), libs := (decls p).map (·.dc_name) } _ hs hms hhs d (hd d hd')
  · intro n hn
    exact hni n hn
  · rw [Lower.lower_defs]
    rintro _ hd'
    rw [List.mem_map] at hd'
    obtain ⟨d, hd', rfl⟩ := hd'
    rw [LowerF3.argvUnusedD_lower]
    exact argvUnused_of_defX5 (hd d hd')
  · rw [Lower.lower_defs]
    rintro _ hd'
    rw [List.mem_map] at hd'
    obtain ⟨d, hd', rfl⟩ := hd'
    exact LowerF3.ptrConstOkD_lower _ _ _ _ d (ptrConstOk_of_defX5 (hd d hd'))

end LowerF5
end LowerF5Proof

/-- **Lemma (c), F5**: lowering keeps a program of F5 in F5. -/
def LowerF5 : Prop := ∀ p : Equiv.Fragment.Prog, Equiv.Fragment.InF5 p → InF5D (lower p)

/-- **Lemma (c), F5 with `freeze`**. -/
def LowerF5fr : Prop := ∀ p : Equiv.Fragment.Prog, Equiv.Fragment.InF5fr p → InF5frD (lower p)

theorem lower_F5 : LowerF5 := fun p h => LowerF5.lower_f5fr false p h

theorem lower_F5fr : LowerF5fr := fun p h => LowerF5.lower_f5fr true p h

section BodyProofsF5

open Vellvm.Syntax.DynamicTypes (dtyp dtyp_base)
open Vellvm.Syntax.LLVMAst
open Equiv.Bridge (TyRel TyRelList)

theorem fpArith_fpFTyL {v f} (h : fpArith? v = some f) : fpFTyL f = true := by
  cases v <;> simp [fpArith?] at h <;> subst h <;> rfl

theorem fpArith_tyD5 {v f} (h : fpArith? v = some f) :
    tyD5 (.DTYPE_Base (.DTYPE_FP v)) = true := by
  cases v <;> simp [fpArith?] at h <;> rfl

mutual
theorem tyRel_tyL5 : ∀ {dt t}, TyRel dt t → tyD5 dt = true → tyL5 t = true
  | _, _, .int _, _ => by simp [tyL5]
  | _, _, .ptr, _ => by simp [tyL5]
  | _, _, .fp v _ hv, hd => by
      cases v <;> simp [tyD5] at hd <;> simp [Equiv.Bridge.fpTy?] at hv <;> subst hv <;> rfl
  | _, _, .vec _ _ _ h, hd => by cases h <;> simp_all [tyD5, tyL5]
  | _, _, .arr _ _ _ h, hd => by
      simp only [tyD5, tyL5] at hd ⊢; exact tyRel_tyL5 h hd
  | _, _, .struct p _ _ h, hd => by
      cases p
      · simp only [tyD5, tyL5] at hd ⊢; exact tyRelL_tyL5L h hd
      · simp [tyD5] at hd
  | _, _, .byte _, hd | _, _, .void, hd => by
      simp [tyD5] at hd
theorem tyRelL_tyL5L : ∀ {dts ts}, TyRelList dts ts → tyD5L dts = true → tyL5L ts = true
  | _, _, .nil, _ => by simp [tyL5L]
  | _, _, .cons h hs, hd => by
      simp only [tyD5L, tyL5L, Bool.and_eq_true] at hd ⊢
      exact ⟨tyRel_tyL5 h hd.1, tyRelL_tyL5L hs hd.2⟩
end

mutual
theorem tyRel_memTyL5 : ∀ {dt t}, TyRel dt t → memTyD5 dt = true → memTyL5 t = true
  | _, _, .int _, hd => by simpa [memTyD5, memTyL5, byteWidthL, Equiv.FragX.byteWidth] using hd
  | _, _, .fp v _ hv, hd => by
      cases v <;> simp [memTyD5] at hd <;> simp [Equiv.Bridge.fpTy?] at hv <;> subst hv <;> rfl
  | _, _, .vec _ _ _ h, hd => by
      cases h <;> simp_all [memTyD5, memTyL5, byteWidthL, Equiv.FragX.byteWidth]
  | _, _, .arr _ _ _ h, hd => by
      simp only [memTyD5, memTyL5, Bool.and_eq_true] at hd ⊢; exact ⟨hd.1, tyRel_memTyL5 h hd.2⟩
  | _, _, .struct p _ _ h, hd => by
      cases p
      · simp only [memTyD5, memTyL5, Bool.and_eq_true] at hd ⊢
        refine ⟨?_, tyRelL_memTyL5L h hd.2⟩
        cases h with
        | nil => simp at hd
        | cons _ _ => rfl
      · simp [memTyD5] at hd
  | _, _, .byte _, hd | _, _, .ptr, hd | _, _, .void, hd => by
      simp [memTyD5] at hd
theorem tyRelL_memTyL5L : ∀ {dts ts}, TyRelList dts ts → memTyD5L dts = true → memTyL5L ts = true
  | _, _, .nil, _ => by simp [memTyL5L]
  | _, _, .cons h hs, hd => by
      simp only [memTyD5L, memTyL5L, Bool.and_eq_true] at hd ⊢
      exact ⟨tyRel_memTyL5 h hd.1, tyRelL_memTyL5L hs hd.2⟩
end

mutual
theorem memTyD5_tyD5 : (t : dtyp) → memTyD5 t = true → tyD5 t = true
  | .DTYPE_Base b, h => by
    cases b with
    | DTYPE_FP v => cases v <;> simp_all [memTyD5, tyD5]
    | _ => simp_all [memTyD5, tyD5]
  | .DTYPE_Array true _ t, h => by
    cases t with
    | DTYPE_Base b => cases b <;> simp_all [memTyD5, tyD5]
    | _ => simp [memTyD5] at h
  | .DTYPE_Array false _ t, h => by
    simp only [memTyD5, tyD5, Bool.and_eq_true] at h ⊢; exact memTyD5_tyD5 t h.2
  | .DTYPE_Struct false ts, h => by
    simp only [memTyD5, tyD5, Bool.and_eq_true] at h ⊢; exact memTyD5L_tyD5L ts h.2
  | .DTYPE_Struct true _, h => by simp [memTyD5] at h
theorem memTyD5L_tyD5L : (ts : List dtyp) → memTyD5L ts = true → tyD5L ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyD5L, tyD5L, Bool.and_eq_true] at h ⊢
    exact ⟨memTyD5_tyD5 t h.1, memTyD5L_tyD5L ts h.2⟩
end

theorem intTyD_tyD5 {dt} (h : intTyD dt = true) : tyD5 dt = true := by
  unfold intTyD at h; split at h <;> simp_all [tyD5]

theorem vecIntD_tyD5 {dt} (h : vecIntD dt = true) : tyD5 dt = true := by
  unfold vecIntD at h; split at h <;> simp_all [tyD5]

theorem vecI1D_tyD5 {dt} (h : vecI1D dt = true) : tyD5 dt = true := by
  unfold vecI1D at h; split at h
  · rename_i t; unfold i1TyD at h; split at h <;> simp_all [tyD5]
  · simp at h

mutual
theorem constL5_of_rel {m gl} (hG : GlobOnly m gl) : ∀ {dt e c}, ConstRel m dt e c →
    atomD5 gl e = true → tyD5 dt = true → constL5 c = true
  | _, _, _, .int, _, _ | _, _, _, .bool, _, _ | _, _, _, .null, _, _ => by simp [constL5]
  | _, _, _, .undef ht, _, hd | _, _, _, .poison ht, _, hd => by
      simpa [constL5] using tyRel_tyL5 ht hd
  | _, _, _, .zero ht hz, _, hd => by
      have := tyRel_tyL5 ht hd
      cases hz with
      | zero => simpa [constL5] using this
      | int => simp [constL5]
      | null as => cases as <;> simp_all [constL5, tyL5]
  | _, _, _, .fp hf _, _, _ => by
      simp [constL5, fpArith_fpFTyL hf]
  | _, _, _, .struct _ hcs, ha, _ => by
      simp only [atomD5, constL5] at ha ⊢; exact constsL5_of_rel hG hcs ha
  | _, _, _, .packedStruct _ _, _, hd => by simp [tyD5] at hd
  | _, _, _, .array ht _ _ _ hcs, ha, hd | _, _, _, .cstring ht _ _ hcs, ha, hd => by
      simp only [atomD5, tyD5, constL5, Bool.and_eq_true] at ha hd ⊢
      exact ⟨tyRel_tyL5 ht hd, constsL5_of_rel hG hcs ha⟩
  | _, _, _, .vector (de := de) ht _ _ hcs, ha, hd => by
      have hde : tyD5 de = true := by
        cases ht <;> simp_all [tyD5]
      simp only [atomD5, constL5, Bool.and_eq_true] at ha ⊢
      exact ⟨tyRel_tyL5 ht hde, constsL5_of_rel hG hcs ha⟩
  | _, _, _, .global _ _, _, _ => by simp [constL5]
  | _, _, _, .func hf hn, ha, _ => by
      simp only [atomD5, List.contains_iff_mem] at ha
      exact absurd hn ((hG _ ha).1 _ _ hf)
  | _, _, _, .decl hd hn _, ha, _ => by
      simp only [atomD5, List.contains_iff_mem] at ha
      exact absurd hn ((hG _ ha).2 _ _ hd)
  | _, _, _, .splat _ _ _ _, ha, _ => by
      simp [atomD5, atomD] at ha
theorem constsL5_of_rel {m gl} (hG : GlobOnly m gl) : ∀ {fs cs}, ConstsRel m fs cs →
    atomD5L gl fs = true → constL5L cs = true
  | _, _, .nil, _ => by simp [constL5L]
  | _, _, .cons h hs, ha => by
      simp only [atomD5L, constL5L, Bool.and_eq_true] at ha ⊢
      exact ⟨constL5_of_rel hG h ha.1.2 ha.1.1, constsL5_of_rel hG hs ha.2⟩
end

theorem opdL5_of_rel {m gl sc dt e o} (hG : GlobOnly m gl) (h : OpdRel m sc dt e o)
    (ha : atomD5 gl e = true) (ht : tyD5 dt = true) : opdL5 o = true := by
  cases h with
  | loc => rfl
  | const h => exact constL5_of_rel hG h ha ht

theorem opdL5_of_opdL {o} (h : opdL o = true) : opdL5 o = true := by
  unfold opdL at h; split at h <;> simp_all [opdL5, constL5, tyL5]

theorem intTyL_tyL5 {t} (h : intTyL t = true) : tyL5 t = true := by
  cases t <;> simp_all [intTyL, tyL5]

theorem instL5_of_instL {fr ha i} (h : instL fr false i = true) : instL5 fr ha i = true := by
  unfold instL at h
  split at h <;> simp_all [instL5, opdL5_of_opdL, intTyL_tyL5, intOrVecL, condTyL2]

theorem fpBitcastL_of {dfrom dto src dst} (h : fpBitcast dfrom dto = true) (hs : TyRel dfrom src)
    (hd : TyRel dto dst) : fpBitcastL src dst = true := by
  unfold fpBitcast at h
  split at h <;> first
    | (simp at h; done)
    | (rw [hs.unique (.int _), hd.unique (.fp _ _ rfl)]; rfl)
    | (rw [hs.unique (.fp _ _ rfl), hd.unique (.int _)]; rfl)

theorem gepIdxs_ok5 {m gl sc idxs is} (hG : GlobOnly m gl) (h : GepIdxsRel m sc idxs is)
    (hok : idxs.all (fun (ti, i) => intTyD ti && atomD5 gl i) = true) :
    is.all (fun (_, i) => opdL5 i) = true := by
  induction h with
  | nil => rfl
  | cons ho _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok ⊢
    exact ⟨opdL5_of_rel hG ho hok.1.2 (intTyD_tyD5 hok.1.1), ih hok.2⟩

theorem expInst_ok5 {fr ha m gl sc e i} (hG : GlobOnly m gl) (h : ExpInstRel m sc e i)
    (hok : opOkD5 fr gl e = true) : instL5 fr ha i = true := by
  unfold opOkD5 at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with hok | hok
  · exact instL5_of_instL (expInst_ok (calls := false) h hok)
  cases h with
  | bin => simp [vecIntD] at hok
  | icmp ht h1 h2 =>
    simp only [Bool.and_eq_true] at hok
    have hd := vecIntD_tyD5 hok.1.1
    simp [instL5, intOrVecL, tyRel_vecIntL ht hok.1.1, opdL5_of_rel hG h1 hok.1.2 hd,
      opdL5_of_rel hG h2 hok.2 hd]
  | cast hc hs hd ha =>
    rename_i conv _ _ _ _ _ _ _ _
    simp only [instL5, Bool.and_eq_true, decide_eq_true_eq, intOrVecL, Bool.or_eq_true]
    rcases conv with _ | c | c
    · simp [convTr] at hc
    · rcases c <;> simp only [convTr, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hc
      all_goals
        simp only [Bool.and_eq_true] at hok
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨.inl ⟨⟨by simp, .inr (tyRel_vecIntL hs hok.1.1)⟩, .inr (tyRel_vecIntL hd hok.1.2)⟩,
          opdL5_of_rel hG ha hok.2 (vecIntD_tyD5 hok.1.1)⟩
    · simp at hok
  | select hc ht h0 h1 h2 =>
    rename_i dc _ _ _ _ _ _ _ _ _
    simp only [tatomD5, List.isEmpty_nil, Bool.and_eq_true, Bool.true_and] at hok
    simp only [instL5, Bool.and_eq_true]
    have hcd : tyD5 dc = true := by
      rcases Bool.or_eq_true_iff.1 hok.1.1.1 with h | h
      · exact intTyD_tyD5 (i1_int h)
      · exact vecI1D_tyD5 h
    exact ⟨⟨⟨⟨tyRel_condTyL2 hc hok.1.1.1, tyRel_tyL5 ht hok.1.2.1⟩, opdL5_of_rel hG h0 hok.1.1.2 hcd⟩,
      opdL5_of_rel hG h1 hok.1.2.2 hok.1.2.1⟩, opdL5_of_rel hG h2 hok.2.2 hok.1.2.1⟩
  | freeze ht ha =>
    simp only [Bool.and_eq_true] at hok
    simp [instL5, hok.1.1.1, tyRel_tyL5 ht hok.1.1.2, opdL5_of_rel hG ha hok.2 hok.1.1.2]
  | vbin h1 h2 =>
    simp only [Bool.and_eq_true] at hok
    have hd := vecIntD_tyD5 hok.1.1
    simp [instL5, opdL5_of_rel hG h1 hok.1.2 hd, opdL5_of_rel hG h2 hok.2 hd]
  | extractValue ht ha _ =>
    simp only [tatomD5, Bool.and_eq_true] at hok
    simp [instL5, tyRel_tyL5 ht hok.1, opdL5_of_rel hG ha hok.2 hok.1]
  | insertValue ht het ha hx _ =>
    simp only [tatomD5, Bool.and_eq_true] at hok
    simp [instL5, tyRel_tyL5 ht hok.1.1, tyRel_tyL5 het hok.2.1, opdL5_of_rel hG ha hok.1.2 hok.1.1,
      opdL5_of_rel hG hx hok.2.2 hok.2.1]
  | extractElement ht ha hi =>
    simp only [tatomD5, Bool.and_eq_true] at hok
    simp [instL5, tyRel_vecIntL ht hok.1.1.1, opdL5_of_rel hG ha hok.1.1.2.2 hok.1.1.2.1,
      opdL5_of_rel hG hi hok.2 (intTyD_tyD5 hok.1.2)]
  | insertElement ht hte ha hx hi =>
    simp only [tatomD5, Bool.and_eq_true] at hok
    simp [instL5, tyRel_vecIntL ht hok.1.1.1.1, opdL5_of_rel hG ha hok.1.1.1.2.2 hok.1.1.1.2.1,
      opdL5_of_rel hG hx hok.1.1.2.2 hok.1.1.2.1, opdL5_of_rel hG hi hok.2 (intTyD_tyD5 hok.1.2)]
  | shuffleVector ht h1 h2 _ =>
    simp only [tatomD5, Bool.and_eq_true] at hok
    simp [instL5, tyRel_vecIntL ht hok.1.1.1.1, opdL5_of_rel hG h1 hok.1.1.1.2.2 hok.1.1.1.2.1,
      opdL5_of_rel hG h2 hok.1.1.2.2 hok.1.1.2.1]
  | gep ht hb hidx =>
    simp only [Bool.and_eq_true] at hok
    simp only [instL5, Bool.and_eq_true, beq_self_eq_true, and_true]
    exact ⟨⟨tyRel_memTyL5 ht hok.1.1.1.1.1, opdL5_of_rel hG hb hok.1.1.1.2 rfl⟩,
      gepIdxs_ok5 hG hidx hok.1.2⟩
  | @fbin fop _ _ _ _ op _ _ _ _ hop hf _ hcs h1 h2 =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨⟨_, rfl⟩, _⟩, ha1⟩, ha2⟩ := hok
    have hcs' := hcs rfl
    subst hcs'
    have hop' : op ≠ .frem := by
      cases fop <;> simp [fbinopTr] at hop <;> subst hop <;> simp
    simp [instL5, hop', fmfTr, fpArith_fpFTyL hf, opdL5_of_rel hG h1 ha1 (fpArith_tyD5 hf),
      opdL5_of_rel hG h2 ha2 (fpArith_tyD5 hf)]
  | fneg hf _ h1 =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain ⟨⟨rfl, _⟩, ha1⟩ := hok
    simp [instL5, fmfTr, fpArith_fpFTyL hf, opdL5_of_rel hG h1 ha1 (fpArith_tyD5 hf)]
  | fcmp hf _ h1 h2 =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨rfl, _⟩, ha1⟩, ha2⟩ := hok
    simp [instL5, fcmpFmfTr, fpArith_fpFTyL hf, opdL5_of_rel hG h1 ha1 (fpArith_tyD5 hf),
      opdL5_of_rel hG h2 ha2 (fpArith_tyD5 hf)]
  | fpext _ h1 =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨rfl, _⟩, _⟩, ha1⟩ := hok
    simp [instL5, fmfTr, fcastL5, opdL5_of_rel hG h1 ha1 rfl]
  | fptrunc _ _ h1 =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
    obtain ⟨⟨⟨rfl, _⟩, _⟩, ha1⟩ := hok
    simp [instL5, fmfTr, fcastL5, opdL5_of_rel hG h1 ha1 rfl]
  | @fptoi c _ _ _ _ _ _ ho hf h1 =>
    cases c <;> simp [fptoiTr] at ho <;> subst ho <;>
      simp only [Bool.and_eq_true] at hok <;>
      simp [instL5, fcastL5, fpArith_fpFTyL hf, opdL5_of_rel hG h1 hok.2 (fpArith_tyD5 hf)]
  | @itofp c v _ _ _ _ _ _ ho hf h1 =>
    cases c <;> simp [itofpTr] at ho
    all_goals
      obtain ⟨rfl, rfl⟩ := ho
      simp only [Bool.and_eq_true] at hok
      have ha1 := opdL5_of_rel (ha := hok.1) hG h1 rfl
      cases v <;> simp [fpArith?] at hf <;> subst hf <;> simp_all [instL5, fcastL5]
  | @bitcastF dfrom _ _ _ _ _ hb hs hd h1 =>
    simp only [Bool.and_eq_true] at hok
    have htd : tyD5 dfrom = true := by
      revert hb; unfold fpBitcast; split <;> simp [tyD5]
    simp [instL5, fpBitcastL_of hb hs hd, opdL5_of_rel hG h1 hok.2 htd]

theorem args_ok5 {m gl sc cps args cs} (hG : GlobOnly m gl) (h : ArgsRel m sc cps args cs)
    (hok : args.all (fun (a, attrs) => tatomD5 gl a && attrs.all immargD) = true) :
    cs.all (fun a => tyL5 a.ty && opdL5 a.val && decide (a.attrs = {})) = true ∧
    (cs.map (·.ty)).all tyL5 = true := by
  induction h with
  | nil => simp
  | cons hp _ ht ho _ ih =>
    simp only [List.all_cons, tatomD5, Bool.and_eq_true] at hok
    simp only [List.all_cons, List.map_cons, Bool.and_eq_true, decide_eq_true_eq]
    have := ih hok.2
    exact ⟨⟨⟨⟨tyRel_tyL5 ht hok.1.1.1, opdL5_of_rel hG ho hok.1.1.2 hok.1.1.1⟩,
      immarg_site hok.1.2 hp⟩, this.1⟩, tyRel_tyL5 ht hok.1.1.1, this.2⟩

theorem call_ok5 {m gl sc md dt f args anns obs c names libs id haD haL} (hG : GlobOnly m gl)
    (hdv : DeclsNoVarargs m) (hha : haL = true → haD = true)
    (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true)
    (hw : LLVM2Lean.IR.Inst.shapeOk m (.call c) = .ok ())
    (h : CallRel m sc md dt f args anns obs c)
    (hok : callOkD5 names libs gl haD id (.INSTR_Call (dt, f) args anns obs) = true) :
    callL5 haL c = true := by
  obtain ⟨s, rfl, _, hcallee, hty', hargs, _, _, hcc, hfa,
    hra, _, hmd, htail⟩ := h
  simp only [callOkD5, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, _⟩, _⟩, hargs'⟩, hanns⟩, hty⟩, -⟩, hnt⟩, -⟩ := hok
  have hw' : LLVM2Lean.IR.Call.shapeOk m c = .ok () := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.Check.bind_eq_ok] at hw; exact hw.1
  have hva : c.fty.varargs = false := by
    cases hv : c.fty.varargs
    · rfl
    · have := hty'; simp only [CallTyRel, hv, ite_true] at this
      obtain ⟨⟨d, hd⟩, _⟩ := this
      rw [hd] at hcallee
      cases hcallee with
      | external hdc _ =>
        simp only [LLVM2Lean.IR.Call.shapeOk, hd, hdc, FVM.FrontendKit.Check.bind_eq_ok,
          FVM.FrontendKit.Check.req_eq_ok, beq_iff_eq] at hw'
        rw [← hw'.1, hdv _ _ hdc] at hv; cases hv
  have hty'' := hty'
  simp only [CallTyRel, hva] at hty''
  obtain ⟨hret, hparams⟩ := hty''
  have ha := args_ok5 hG hargs hargs'
  have ht := tail_ok3 hanns
  have hra : c.retAttrs = {} := by
    have hnil : ann_ret_attributes anns = [] := by
      simp only [ann_ret_attributes, List.flatMap_eq_nil_iff]
      intro a ha
      have := List.all_eq_true.1 hanns a ha
      rcases a <;> simp_all [ann_ret_attribute]
    rw [hnil] at hra
    exact hra.nil_eq.1
  have hattrs : c.attrs = {} := by
    have hnil : ann_fun_attributes anns = [] := by
      simp only [ann_fun_attributes, List.flatMap_eq_nil_iff]
      intro a ha
      have := List.all_eq_true.1 hanns a ha
      rcases a <;> simp_all [ann_fun_attribute]
    rw [hnil] at hfa
    exact hfa.nil_call_eq
  rw [htail] at ht
  have ht' : c.tail = .none ∨ (c.tail = .tail ∧ haL = false) ∨ c.tail = .notail := by
    rcases ht with h | ⟨h, h'⟩ | h
    · exact .inl h
    · refine .inr (.inl ⟨h, ?_⟩)
      cases haL
      · rfl
      · rw [hha rfl] at h'; cases h'
    · exact .inr (.inr h)
  have hr : (tyL5 c.fty.ret || decide (c.fty.ret = .void)) = true := by
    split at hty
    · rw [(hret.unique .void)]; simp
    · cases hty
    · simp [tyRel_tyL5 hret hty]
    · cases hty
  simp only [callL5, hcc, hattrs, hra, hmd, hva, hparams, ha.1, ha.2, hr,
    Option.isNone_none, Bool.not_false, Bool.and_true]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_true]
  have hnt' : (match c.callee with
      | .intrinsic _ => decide (c.tail ≠ .tail)
      | _ => true) = true := by
    have hc' := hcallee
    generalize c.callee = cl at hc' ⊢
    cases hc' with
    | defined => rfl
    | external => rfl
    | intrinsic hi =>
      have hm : (memIntr? s).isSome = true := by rw [hi]; rfl
      obtain ⟨hl, hmi⟩ := hdecl s (List.contains_iff_mem.1 hn) hm
      have hlm : (libs.contains (Name s) && Equiv.FragX.memIntrinsic (Name s)) = true := by
        rw [hl, hmi]; rfl
      rw [← htail]; simpa using tailTr_ne_tail hlm hnt
  refine ⟨⟨?_, ht'⟩, hnt'⟩
  generalize c.callee = cl at hcallee
  cases hcallee with
  | defined => rfl
  | external => rfl
  | intrinsic hi =>
    unfold memIntr? at hi
    split at hi <;> simp only [Option.some.injEq, reduceCtorEq] at hi <;> subst hi <;> rfl

theorem inst_ok5 {fr names libs gl haD haL m sc id ins md i} (hG : GlobOnly m gl)
    (hdv : DeclsNoVarargs m) (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true)
    (hw : i.shapeOk m = .ok ())
    (hha : haL = true → haD = true) (h : InstRel m sc id ins md i)
    (hok : instrOkD5 fr names libs gl haD (id, ins) = true) : instL5 fr haL i = true := by
  cases h with
  | op he => exact expInst_ok5 hG he (by simpa [instrOkD5] using hok)
  | call hc =>
    simp only [instrOkD5] at hok
    simp only [instL5]
    exact call_ok5 hG hdv hha hdecl hw hc hok
  | alloca ht _ hcount _ =>
    simp only [instrOkD5, Bool.and_eq_true] at hok
    rw [numElems_none hok.2] at hcount
    cases hcount
    simp [instL5, tyRel_memTyL5 ht hok.1, opdL5, constL5]
  | load ht _ hp _ _ =>
    simp only [instrOkD5, Bool.and_eq_true] at hok
    simp [instL5, tyRel_memTyL5 ht hok.1.1.1, opdL5_of_rel hG hp hok.1.2 rfl]
  | store ht _ hv hp _ =>
    simp only [instrOkD5, Bool.and_eq_true] at hok
    simp [instL5, tyRel_memTyL5 ht hok.1.1.1.1,
      opdL5_of_rel hG hv hok.1.1.1.2 (memTyD5_tyD5 _ hok.1.1.1.1), opdL5_of_rel hG hp hok.1.2 rfl]

theorem code_ok5 {fr names libs gl haD haL m sc code is} (hG : GlobOnly m gl)
    (hdv : DeclsNoVarargs m) (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true)
    (hW : ∀ i ∈ is, i.shapeOk m = .ok ())
    (hha : haL = true → haD = true) (h : CodeRel m sc code is)
    (hok : code.all (fun (i, md) => instrOkD5 fr names libs gl haD i && mdPosOnly md) = true) :
    is.all (instL5 fr haL) = true := by
  induction h with
  | nil => rfl
  | cons hi _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok ⊢
    exact ⟨inst_ok5 hG hdv hdecl (hW _ (List.mem_cons_self ..)) hha hi hok.1.1,
      ih (fun i hi => hW i (List.mem_cons_of_mem _ hi)) hok.2⟩

/-- The φ-nodes of a block of F5. -/
def PhisOk5 (gl : List global_id) (bs : List VBlock) : Prop :=
  ∀ tgt b, findBlock tgt bs = some b → b.blk_phis.all (fun ((_, ph), _) => phiOkD5 gl ph) = true

theorem phiArgs_ok5 {m gl sc src phis os} (hG : GlobOnly m gl) (h : PhiArgsRel m sc src phis os)
    (hok : phis.all (fun ((_, ph), _) => phiOkD5 gl ph) = true) : os.all opdL5 = true := by
  induction h with
  | nil => rfl
  | cons ha ho _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, phiOkD5] at hok ⊢
    refine ⟨opdL5_of_rel hG ho ?_ hok.1.1.2, ih hok.2⟩
    obtain ⟨⟨x, e'⟩, hx, rfl⟩ := List.mem_map.1 (assoc_mem ha)
    exact (List.all_eq_true.1 hok.1.2) _ hx

theorem jump_ok5 {m gl bs w sc src tgt j} (hG : GlobOnly m gl) (hp : PhisOk5 gl bs)
    (h : JumpRel m bs w sc src tgt j) : jumpL5 j = true := by
  obtain ⟨_, _, b, hb, ha⟩ := h
  exact phiArgs_ok5 hG ha (hp _ _ hb)

theorem cases_ok5 {m gl bs w sc src sz brs cs} (hG : GlobOnly m gl) (hp : PhisOk5 gl bs)
    (h : CasesRel m bs w sc src sz brs cs) : cs.all (fun (_, j) => jumpL5 j) = true := by
  induction h with
  | nil => rfl
  | cons hj _ ih => simp only [List.all_cons, Bool.and_eq_true]; exact ⟨jump_ok5 hG hp hj, ih⟩

theorem term_ok5 {m gl bs w sc src ret t t'} (hG : GlobOnly m gl) (hp : PhisOk5 gl bs)
    (h : TermRel m bs w sc src ret t t') (hok : termOkD5 gl t = true) : termL5 t' = true := by
  cases h with
  | ret ht ho =>
    simp only [termOkD5, tatomD5, Bool.and_eq_true] at hok
    exact opdL5_of_rel hG ho hok.2 hok.1
  | retVoid _ => rfl
  | condBr hc h1 h2 =>
    simp only [termOkD5, termOkD, Bool.and_eq_true] at hok
    simp only [termL5, Bool.and_eq_true]
    exact ⟨⟨opdL_of_rel hc hok.2 rfl, jump_ok5 hG hp h1⟩, jump_ok5 hG hp h2⟩
  | br hj => exact jump_ok5 hG hp hj
  | switch hc hd hcs =>
    simp only [termOkD5, termOkD, intAtomD, Bool.and_eq_true] at hok
    simp only [termL5, Bool.and_eq_true]
    exact ⟨⟨opdL_of_rel hc hok.2 hok.1, jump_ok5 hG hp hd⟩, cases_ok5 hG hp hcs⟩
  | unreachable => rfl

theorem phiParams_ok5 {gl phis ts} (h : PhiParamsRel phis ts)
    (hok : phis.all (fun ((_, ph), _) => phiOkD5 gl ph) = true) : ts.all tyL5 = true := by
  induction h with
  | nil => rfl
  | cons ht _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, phiOkD5] at hok ⊢
    exact ⟨tyRel_tyL5 ht hok.1.1.2, ih hok.2⟩

theorem phis_of_blockOk5 {fr names libs gl ha} {b : VBlock}
    (h : blockOkD5 fr names libs gl ha b = true) :
    b.blk_phis.all (fun ((_, ph), _) => phiOkD5 gl ph) = true := by
  simp only [blockOkD5, Bool.and_eq_true, List.all_eq_true] at h ⊢
  intro x hx; exact (h.1.1 x hx).1

theorem block_ok5 {fr names libs gl haD haL m bs w args ret l vb b} (hG : GlobOnly m gl)
    (hdv : DeclsNoVarargs m) (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true)
    (hW : ∀ i ∈ b.insts, LLVM2Lean.IR.Inst.shapeOk m i = .ok ())
    (hha : haL = true → haD = true) (hp : PhisOk5 gl bs)
    (h : BlockRel m bs w args ret l vb b) (hok : blockOkD5 fr names libs gl haD vb = true) :
    blockL5 fr haL l b = true := by
  obtain ⟨sc0, hhead, hland, _, hcode, _, hterm⟩ := h
  have hph := phis_of_blockOk5 hok
  simp only [blockOkD5, Bool.and_eq_true] at hok
  obtain ⟨⟨_, hc⟩, ht⟩ := hok
  simp only [blockL5, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hland, Option.isNone_none,
    and_true]
  refine ⟨⟨?_, code_ok5 hG hdv hdecl hW hha hcode hc⟩, term_ok5 hG hp hterm (by simpa using ht.1)⟩
  by_cases hl : l = 0
  · exact .inl hl
  · simp only [hl, ↓reduceIte] at hhead
    obtain ⟨_, _, _, _, _, hpp, _⟩ := hhead
    exact .inr (phiParams_ok5 hpp hph)

theorem inst_noloc5 {m sc id ins md i fr names libs gl ha} {av : LocalId} (h : InstRel m sc id ins md i)
    (hs : sc[1]? = some (some av)) (hok : instrOkD5 fr names libs gl ha (id, ins) = true)
    (hm : instrMentionsD av ins = false) : instUsesLoc 1 i = false := by
  cases h with
  | op he =>
    simp only [instrMentionsD] at hm
    have hx : ∀ {dt e o}, OpdRel m sc dt e o → mentionsD av e = false → opdIsLoc 1 o = false :=
      fun h hm => opd_noloc h hs hm
    cases he with
    | bin h1 h2 | vbin h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | icmp _ h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | shuffleVector _ h1 h2 _ =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1.1, hx h2 hm.1.2]
    | extractElement _ h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | insertValue _ _ h1 h2 _ =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | cast _ _ _ h1 | bitcastF _ _ _ h1 =>
      simp only [mentionsD] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm]
    | freeze _ h1 =>
      simp only [mentionsD] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm]
    | extractValue _ h1 _ =>
      simp only [mentionsD] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm]
    | select _ _ h1 h2 h3 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1.1, hx h2 hm.1.2, hx h3 hm.2]
    | insertElement _ _ h1 h2 h3 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1.1, hx h2 hm.1.2, hx h3 hm.2]
    | gep _ h1 hi =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      have := gepIdxs_noloc hi hs hm.2
      simp only [List.any_map, Function.comp_def, List.any_eq_false] at this
      simp only [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, List.any_cons, List.any_map,
        Function.comp_def, hx h1 hm.1, Bool.false_or, List.any_eq_false]
      exact this
    | fneg _ _ h1 | fpext _ h1 | fptrunc _ _ h1 | fptoi _ _ h1 | itofp _ _ h1 =>
      simp only [mentionsD] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm]
    | fcmp _ _ h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
    | fbin _ _ _ hcs h1 h2 =>
      simp only [mentionsD, Bool.or_eq_false_iff] at hm
      simp only [instrOkD5, opOkD5, opOkD, Bool.false_or, Bool.and_eq_true,
        List.isEmpty_iff] at hok
      obtain rfl := hcs (by rw [hok.1.1.1.2]; rfl)
      simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, hx h1 hm.1, hx h2 hm.2]
  | call hc =>
    obtain ⟨s, rfl, -, hcal, -, hargs, -⟩ := hc
    simp only [instrMentionsD, Bool.or_eq_false_iff] at hm
    have hA := args_noloc hargs hs hm.2
    simp only [List.any_map, Function.comp_def] at hA
    simp only [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]
    split
    · rename_i p he; rw [he] at hcal; cases hcal
    · simpa [Function.comp_def] using hA
  | alloca _ _ hcnt _ =>
    simp only [instrOkD5, Bool.and_eq_true] at hok
    rw [count_none_of_allocaAnnD hok.2] at hcnt
    cases hcnt
    simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, opdIsLoc]
  | load _ _ ho =>
    simp only [instrMentionsD] at hm
    simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, opd_noloc ho hs hm]
  | store _ _ hv hp =>
    simp only [instrMentionsD, Bool.or_eq_false_iff] at hm
    simp [instUsesLoc, LLVM2Lean.IR.Inst.opdTys, opd_noloc hv hs hm.1, opd_noloc hp hs hm.2]

theorem code_noloc5 {m fr names libs gl ha} {av : LocalId} : ∀ {sc code is}, CodeRel m sc code is →
    sc[1]? = some (some av) →
    code.all (fun (i, md) => instrOkD5 fr names libs gl ha i && mdPosOnly md) = true →
    code.any (fun ((_, i), _) => instrMentionsD av i) = false → is.any (instUsesLoc 1) = false
  | _, _, _, .nil, _, _, _ => rfl
  | _, _, _, .cons hi _ hr, hs, hok, hm => by
    simp only [List.all_cons, List.any_cons, Bool.and_eq_true, Bool.or_eq_false_iff] at hok hm ⊢
    exact ⟨inst_noloc5 hi hs hok.1.1 hm.1, code_noloc5 hr (getElem1_append hs) hok.2 hm.2⟩

theorem argvUnusedL_of_corr5 {m w d fn fr names libs gl} (hR : FuncRel m w d fn)
    (hW : LLVM2Lean.IR.Func.wf m fn = .ok ()) (hok : defOkD5 fr names libs gl d = true)
    (hav : argvUnusedD d = true) : argvUnusedL fn = true := by
  unfold argvUnusedL
  by_cases hn : fn.name = "main"
  · by_cases hl : fn.ty.params.length = 2
    · simp only [hn, hl, bne_self_eq_false, Bool.false_or, Bool.not_eq_true', List.any_eq_false]
      have hlen := hR.len; rw [hl] at hlen
      obtain ⟨a0, av, hargs⟩ : ∃ a0 av, d.df_args = [a0, av] := by
        match h : d.df_args, hlen with
        | [a0, av], _ => exact ⟨a0, av, rfl⟩
      have hmain : Equiv.Fragment.isMain d.df_prototype.dc_name = true := by
        rw [hR.name, hn]; exact name_main_iff.2 rfl
      have hargv : argvOf d = some av := by simp [argvOf, hmain, hargs]
      have h0 := argvUnusedD_of hav hargv
      rw [List.any_eq_false] at h0
      have hBs : ∀ vb ∈ d.df_instrs.blks, blockMentionsD av vb = false :=
        fun vb hvb => Bool.eq_false_iff.2 (h0 vb hvb)
      simp only [defOkD5, Bool.and_eq_true, List.all_eq_true] at hok
      intro b hb
      obtain ⟨l, hlb⟩ := List.getElem?_of_mem hb
      rw [Array.getElem?_toList] at hlb
      obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks l b hlb
      have hvb := List.mem_of_find?_eq_some hf
      obtain ⟨sc0, h1, hC, -, hT⟩ :=
        sc0_argv hR hW hargs (fun p _ => scope_argv hR hW hargs p) hlb hB
      have hbo := hok.1.1.2 vb hvb
      simp only [blockOkD5, Bool.and_eq_true] at hbo
      have hvm := hBs vb hvb
      simp only [blockMentionsD, Bool.or_eq_false_iff] at hvm
      simp only [blockUsesLoc, Bool.or_eq_true, not_or, Bool.not_eq_true]
      exact ⟨code_noloc5 hC h1 hbo.1.2 hvm.1.2,
        term_noloc hT (getElem1_append h1) hBs hvm.2⟩
    · simp [hl]
  · simp [hn]

theorem func_ok5 {fr names libs gl m w d fn} (hG : GlobOnly m gl) (hdv : DeclsNoVarargs m)
    (hdecl : ∀ s, Name s ∈ names → (memIntr? s).isSome = true →
      libs.contains (Name s) = true ∧ Equiv.FragX.memIntrinsic (Name s) = true)
    (hW : ∀ b ∈ fn.blocks.toList, ∀ i ∈ b.insts, LLVM2Lean.IR.Inst.shapeOk m i = .ok ()) (h : FuncRel m w d fn)
    (hok : defOkD5 fr names libs gl d = true) (hWf : LLVM2Lean.IR.Func.wf m fn = .ok ())
    (hav : argvUnusedD d = true) : funcL5 fr fn = true := by
  have hargv := argvUnusedL_of_corr5 h hWf hok hav
  obtain ⟨_, _, _, hra, hpa, hat, _, hcc, hpers, hdead, _, _, _, _, _, _, hblk⟩ := h
  have hha : hasAllocaL fn = true → hasAllocaD d = true := hasAllocaL_le hblk
  simp only [defOkD5, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hp1, hp2⟩, hia⟩, _⟩, hbs⟩, _⟩, _⟩ := hok
  have hat : inertAttrsL fn.attrs = true := hat.inert hia
  have hpa := hpa.all_empty hp2
  have hra : fn.retAttrs = {} := by
    rw [List.isEmpty_iff.1 hp1] at hra; exact hra.nil_eq
  have hbs := List.all_eq_true.1 hbs
  have hp : PhisOk5 gl d.df_instrs.blks := fun tgt b hb =>
    phis_of_blockOk5 (hbs b (List.mem_of_find?_eq_some hb))
  simp only [funcL5, Bool.and_eq_true, decide_eq_true_eq, hat, hcc, hpers, hdead, hra,
    Option.isNone_none, beq_self_eq_true, List.all_eq_true, true_and, hargv, and_true]
  refine ⟨?_, ?_⟩
  · simpa [List.all_eq_true] using hpa
  · rintro ⟨b, l⟩ hx
    rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList] at hx
    obtain ⟨bid, vb, _, hf, hbr⟩ := hblk l b hx
    exact block_ok5 hG hdv hdecl (hW b (Array.mem_toList_iff.2 (Array.mem_of_getElem? hx))) hha hp hbr
      (hbs vb (List.mem_of_find?_eq_some hf))

theorem global_ok5 {m gl g g'} (hG : GlobOnly m gl) (h : GlobalRel m g g')
    (hok : globalOkD5 gl g = true) : globalL5 g' = true := by
  obtain ⟨_, hty, _, _, _, ⟨e, c, he, hc, hcr⟩, _, _, _, hsp, hk, _⟩ := h
  simp only [globalOkD5, Bool.and_eq_true, he] at hok
  have hmt := hok.1.1.1.2
  simp only [globalL5, Bool.and_eq_true, hc, hsp, hk, beq_self_eq_true, decide_true, and_true]
  exact ⟨tyRel_memTyL5 hty hmt, constL5_of_rel hG hcr hok.1.1.2 (memTyD5_tyD5 _ hmt)⟩


theorem declsBuiltin_of_corr5 {q m} (hc : Corr q m) (hds : q.m_declarations.all declOkD = true) :
    DeclsBuiltin m := by
  intro d dc hd
  have hl : ∀ vd ∈ q.m_declarations,
      (Equiv.FragX.libDecls.map (·.1)).contains vd.dc_name = true := by
    intro vd hvd
    have := List.all_eq_true.1 hds vd hvd
    simp only [declOkD, Bool.and_eq_true] at this
    exact this.1.1.1.1.1
  obtain ⟨ws, hw⟩ := hc
  obtain ⟨vd, hk, hr⟩ := CorrWith.decl_at hw hd
  have hmem : vd ∈ q.m_declarations := (List.mem_filter.1 hk).1
  obtain ⟨s, f, hn, hf⟩ := pinned_of_libDecls hk (hl vd hmem)
  have hs : s = dc.name := by
    have := hr.1; rw [hn] at this; injection this with h; exact ofString_inj h
  subst hs
  refine ⟨f, Corr.decl_builtin ⟨ws, hw⟩ hd hf, ?_⟩
  unfold pinnedFn? at hf
  have h2 := (Option.filter_eq_some_iff.1 hf).2
  simp only [Bool.or_eq_true, beq_iff_eq] at h2
  rcases h2 with ((h | h) | h) | h <;> simp [h]

theorem body_of_corr5 {fr : Bool} {q m} (hc : Corr q m) (hdv : DeclsNoVarargs m)
    (hgs : q.m_globals.all (globalOkD5 (globNamesD q)) = true)
    (hds : q.m_declarations.all declOkD = true)
    (hdefs : ∀ d ∈ q.m_definitions,
      defOkD5 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q) d = true)
    (hni : (defNamesD q).all (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (hav : ∀ d ∈ q.m_definitions, argvUnusedD d = true) :
    bodyL5? fr m = true := by
  have hdecl := memIntr_hdecl_of hds hni
  obtain ⟨ws, hm, _, hg, _, _, hd, hn, _, hk, hf, hloop⟩ := hc
  have hG := globOnly_of hg hn
  obtain ⟨_, hmem⟩ := forall3_mem hf
  have hlat : m.mpLatches = [] := by
    match hl : m.mpLatches with
    | [] => rfl
    | (k, l) :: _ =>
      exfalso
      obtain ⟨d, w, bid, vb, hd, _, _, hfb, hpos⟩ := hloop.1 k l (by simp [hl])
      have hok := hdefs d (List.mem_of_getElem? hd)
      simp only [defOkD5, Bool.and_eq_true, List.all_eq_true] at hok
      have hb := hok.1.1.2 vb (List.mem_of_find?_eq_some hfb)
      simp only [blockOkD5, Bool.and_eq_true] at hb
      rw [hb.2.2] at hpos; cases hpos
  have hopen : m.mpOpen = [] := by
    match ho : m.mpOpen with
    | [] => rfl
    | (k, h) :: _ =>
      exfalso
      obtain ⟨l, hl⟩ := hloop.2 k h (by simp [ho])
      rw [hlat] at hl; cases hl
  simp only [bodyL5?, Bool.and_eq_true, hk, hlat, hopen,
    List.isEmpty_nil, Array.all_eq_true', and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g' hg'
    obtain ⟨g, hgq, hr⟩ := forall2_mem_right hg g' (Array.mem_toList_iff.2 hg')
    exact global_ok5 hG hr (List.all_eq_true.1 hgs g hgq)
  · intro d' hd'
    obtain ⟨d, hk, hr⟩ := forall2_mem_right hd d' (Array.mem_toList_iff.2 hd')
    exact decl_ok4 hr (List.all_eq_true.1 hds d (List.mem_filter.1 hk).1)
  · intro fn hfn
    have hfn' := Array.mem_toList_iff.2 hfn
    obtain ⟨d, w, hdm, hr⟩ := hmem fn hfn'
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hfn'
    rw [Array.getElem?_toList] at hk
    have hW := LLVM2Lean.IR.Module.wf_func ((LLVM2Lean.IR.Module.check_iff m).1 hm) hk
    exact func_ok5 hG hdv hdecl (fun b hb i hi => shapeOk_of_check hm hfn' hb hi) hr
      (hdefs d hdm) hW (hav d hdm)

theorem body_of_f5 {fr q m} (hc : Corr q m) (hq : f5frD? fr q = true) : bodyL5? fr m = true := by
  simp only [f5frD?, Bool.and_eq_true] at hq
  obtain ⟨⟨⟨⟨⟨⟨_, hgs⟩, hds⟩, _⟩, _⟩, hdefs⟩, hni, hav, _⟩ := hq
  have hdv := declsNoVarargs_of_builtin (declsBuiltin_of_corr5 hc hds)
  exact body_of_corr5 hc hdv hgs hds (List.all_eq_true.1 hdefs) hni (List.all_eq_true.1 hav)

end BodyProofsF5

/-- **(b)**, F5: on the `Corr` image of a program of F5, the module's bodies are in F5. -/
theorem bodyF5L_of_corr {q m} (hc : Corr q m) (hq : InF5D q) : bodyF5L m := body_of_f5 hc hq

theorem bodyF5frL_of_corr {q m} (hc : Corr q m) (hq : InF5frD q) : bodyF5frL m := body_of_f5 hc hq

/-- **(b')**, F5: the prototypes of a program of F5 with `scalarParamsD5` make the module's
signatures F5's. -/
theorem sigF5L_of_protoRel {p m} (hp : Equiv.Fragment.InF5 p) (hs : scalarParamsD5 p = true)
    (h : ProtoRel p m) : sigF5L m :=
  sig5_of hp hs h

theorem sigF5L_of_protoRel_fr {p m} (hp : Equiv.Fragment.InF5fr p) (hs : scalarParamsD5 p = true)
    (h : ProtoRel p m) : sigF5L m :=
  sig5_of hp hs h

/-- With (c) (`lower_F5`), the module of a `CorrP` pair in F5 is in F5. -/
theorem inF5L_of_corrP {p m} (hd : InF5D (lower p)) (hp : Equiv.Fragment.InF5 p)
    (hi : scalarParamsD5 p = true) (h : CorrP p m) : InF5L m :=
  ⟨bodyF5L_of_corr h.1 hd, sigF5L_of_protoRel hp hi h.2⟩

theorem inF5frL_of_corrP {p m} (hd : InF5frD (lower p)) (hp : Equiv.Fragment.InF5fr p)
    (hi : scalarParamsD5 p = true) (h : CorrP p m) : InF5frL m :=
  ⟨bodyF5frL_of_corr h.1 hd, sigF5L_of_protoRel_fr hp hi h.2⟩

end Equiv.Corr
