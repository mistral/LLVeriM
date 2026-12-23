import Lean
import LLVM2Lean.IR.Syntax.AliasMd

/-!
# Direct `Lean.ToExpr` instances for the core IR syntax

(docs: reading a module, "Modules in proofs")

`ll_def`, `ll_def_file`, `ll_module%`, and `ll_module_file%` (`Frontend/LLDef.lean`) turn an
elaborated `IR.Module` and its `IR.AATable` into closed kernel `Expr`s at elaboration time. Constructing those terms directly
through `Lean.ToExpr` avoids formatting every instruction into Lean source text via `Repr`,
re-parsing that text into a syntax tree, and running the term elaborator and `Meta.zetaReduce`
over the whole module.

This module is meta code (`import Lean`); the core IR syntax stays free of `Lean`.
-/

open Lean

namespace LLVM2Lean.IR

/-! ## Leaf vocabularies (`IR.Basic`, `IR.Ops`, `IR.Target`, `IR.Value.Float.Ops`, `IR.Syntax.Gpu`) -/

deriving instance ToExpr for FTy
deriving instance ToExpr for IBinOp
deriving instance ToExpr for IFlags
deriving instance ToExpr for ICmpPred
deriving instance ToExpr for CastOp
deriving instance ToExpr for CastFlags
deriving instance ToExpr for FCastOp
deriving instance ToExpr for FFlags
deriving instance ToExpr for GepFlags
deriving instance ToExpr for FBinOp
deriving instance ToExpr for FCmpPred
deriving instance ToExpr for FRound
deriving instance ToExpr for FMinMax
deriving instance ToExpr for Target
deriving instance ToExpr for AccSpace
deriving instance ToExpr for Dim
deriving instance ToExpr for SReg
deriving instance ToExpr for GpuIntrinsic
deriving instance ToExpr for GlobalKind
deriving instance ToExpr for LaunchBounds

/-! ## Nested inductives (`Ty`, `Const`)

`Ty` recurses through `List Ty` and `Const` recurses through `List Const` and carries a dependent
`BitVec w`, so both provide explicit structural instances rather than using `deriving`. -/

private def tyTypeExpr : Expr := mkConst ``Ty
private def tyListNil : Expr := mkApp (mkConst ``List.nil [0]) tyTypeExpr
private def tyListCons : Expr := mkApp (mkConst ``List.cons [0]) tyTypeExpr

mutual
private def Ty.toExprAux : Ty → Expr
  | .void => mkConst ``Ty.void
  | .int w => mkApp (mkConst ``Ty.int) (toExpr w)
  | .byte w => mkApp (mkConst ``Ty.byte) (toExpr w)
  | .fp f => mkApp (mkConst ``Ty.fp) (toExpr f)
  | .ptr as => mkApp (mkConst ``Ty.ptr) (toExpr as)
  | .vec n elt => mkApp2 (mkConst ``Ty.vec) (toExpr n) (Ty.toExprAux elt)
  | .arr n elt => mkApp2 (mkConst ``Ty.arr) (toExpr n) (Ty.toExprAux elt)
  | .struct packed fields =>
    mkApp2 (mkConst ``Ty.struct) (toExpr packed) (Ty.toExprList fields)

private def Ty.toExprList : List Ty → Expr
  | [] => tyListNil
  | t :: ts => mkApp2 tyListCons (Ty.toExprAux t) (Ty.toExprList ts)
end

instance : ToExpr Ty where
  toExpr := Ty.toExprAux
  toTypeExpr := tyTypeExpr

deriving instance ToExpr for ConstGepFlags

private def constTypeExpr : Expr := mkConst ``Const
private def constListNil : Expr := mkApp (mkConst ``List.nil [0]) constTypeExpr
private def constListCons : Expr := mkApp (mkConst ``List.cons [0]) constTypeExpr

mutual
private def Const.toExprAux : Const → Expr
  | .int w k => mkApp2 (mkConst ``Const.int) (toExpr w) (toExpr k)
  | .poison t => mkApp (mkConst ``Const.poison) (toExpr t)
  | .undef t => mkApp (mkConst ``Const.undef) (toExpr t)
  | .null as => mkApp (mkConst ``Const.null) (toExpr as)
  | .zero t => mkApp (mkConst ``Const.zero) (toExpr t)
  | .global g as => mkApp2 (mkConst ``Const.global) (toExpr g) (toExpr as)
  | .func f => mkApp (mkConst ``Const.func) (toExpr f)
  | .extern d => mkApp (mkConst ``Const.extern) (toExpr d)
  | .blockaddr f l => mkApp2 (mkConst ``Const.blockaddr) (toExpr f) (toExpr l)
  | .vec elt lanes => mkApp2 (mkConst ``Const.vec) (toExpr elt) (Const.toExprList lanes)
  | .arr elt elts => mkApp2 (mkConst ``Const.arr) (toExpr elt) (Const.toExprList elts)
  | .struct packed fields =>
    mkApp2 (mkConst ``Const.struct) (toExpr packed) (Const.toExprList fields)
  | .bin op fl w a b =>
    mkApp5 (mkConst ``Const.bin) (toExpr op) (toExpr fl) (toExpr w) (Const.toExprAux a)
      (Const.toExprAux b)
  | .cast op fl src dst c =>
    mkApp5 (mkConst ``Const.cast) (toExpr op) (toExpr fl) (toExpr src) (toExpr dst)
      (Const.toExprAux c)
  | .gep fl srcTy base idxs =>
    mkApp4 (mkConst ``Const.gep) (toExpr fl) (toExpr srcTy) (Const.toExprAux base)
      (Const.toExprList idxs)

private def Const.toExprList : List Const → Expr
  | [] => constListNil
  | c :: cs => mkApp2 constListCons (Const.toExprAux c) (Const.toExprList cs)
end

instance : ToExpr Const where
  toExpr := Const.toExprAux
  toTypeExpr := constTypeExpr

/-! ## Instructions, terminators, functions and modules (`IR.Syntax.Ast`) -/

deriving instance ToExpr for Opd
deriving instance ToExpr for FmaOpd
deriving instance ToExpr for Contraction
deriving instance ToExpr for Intrinsic
deriving instance ToExpr for Callee
deriving instance ToExpr for FnTy
deriving instance ToExpr for Access
deriving instance ToExpr for MemEffects
deriving instance ToExpr for CaptureAddress
deriving instance ToExpr for CaptureProvenance
deriving instance ToExpr for Captures
deriving instance ToExpr for AbiAttrs
deriving instance ToExpr for ParamAttrs
deriving instance ToExpr for FnAttrs
deriving instance ToExpr for TailKind
deriving instance ToExpr for ValMd
deriving instance ToExpr for AtomicOrd
deriving instance ToExpr for SyncScope
deriving instance ToExpr for Atomic
deriving instance ToExpr for RmwOp
deriving instance ToExpr for Arg
deriving instance ToExpr for Call
deriving instance ToExpr for Inst
deriving instance ToExpr for Jump

/-- Explicit `ToExpr` for `Term`, whose `switch` constructor carries a dependent `BitVec w`. -/
private def Term.toExprAux : Term → Expr
  | .br j => mkApp (mkConst ``Term.br) (toExpr j)
  | .condBr c t f => mkApp3 (mkConst ``Term.condBr) (toExpr c) (toExpr t) (toExpr f)
  | .switch w c dflt cases =>
    mkApp4 (mkConst ``Term.switch) (toExpr w) (toExpr c) (toExpr dflt) (toExpr cases)
  | .ret v => mkApp (mkConst ``Term.ret) (toExpr v)
  | .invoke c normal unwind =>
    mkApp3 (mkConst ``Term.invoke) (toExpr c) (toExpr normal) (toExpr unwind)
  | .resume e => mkApp (mkConst ``Term.resume) (toExpr e)
  | .unreachable => mkConst ``Term.unreachable
  | .indirectbr addr targets =>
    mkApp2 (mkConst ``Term.indirectbr) (toExpr addr) (toExpr targets)

instance : ToExpr Term where
  toExpr := Term.toExprAux
  toTypeExpr := mkConst ``Term

deriving instance ToExpr for CatchClause
deriving instance ToExpr for LandingPad
deriving instance ToExpr for Block
deriving instance ToExpr for Decl
deriving instance ToExpr for Func
deriving instance ToExpr for Global
deriving instance ToExpr for Kernel
deriving instance ToExpr for Module

/-! ## Alias metadata table (`IR.Syntax.AliasMd`) -/

deriving instance ToExpr for TagRef
deriving instance ToExpr for TagRel
deriving instance ToExpr for AAKind
deriving instance ToExpr for AAMd
deriving instance ToExpr for AATable

end LLVM2Lean.IR
