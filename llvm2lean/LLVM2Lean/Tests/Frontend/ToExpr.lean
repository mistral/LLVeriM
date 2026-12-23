import LLVM2Lean.Frontend.ToExpr
import LLVM2Lean.Frontend.Elab

/-!
# Tests of `LLVM2Lean.Frontend.ToExpr`

Checks that `Lean.toExpr` emits closed, well-typed kernel terms equal by `rfl` to the source
values, covering nested inductives (`Ty`, `Const`), dependent `BitVec w` fields (`Const.int`,
`Term.switch`), constructors with two arguments of the same type (`Const.blockaddr`, `Const.cast`,
`Term.condBr`, `Term.invoke`), negative `Int` ranges (`ConstGepFlags`, `ParamAttrs`), inherited structures
(`Func extends Decl`), full elaborated `IR.Module`s, and `IR.AATable`s.
-/

namespace LLVM2Lean.Tests.Frontend.ToExpr

open Lean Elab Term
open LLVM2Lean.IR

private def sampleTy : Ty :=
  .struct true [.int 32, .ptr 0, .vec 4 (.fp .double), .arr 3 (.struct false [.byte 8, .int 1])]

private def sampleConst : Const :=
  .gep { inbounds := true, inrange := some (-8, 16) } (.arr 4 (.int 32))
    (.global 0 0)
    [.int 64 0, .bin .add { nsw := true } 64 (.int 64 1) (.int 64 2)]

private def sampleTerm : IR.Term :=
  .switch 16 (.loc 0) ⟨1, [.const (.int 32 0)]⟩
    [(0#16, ⟨2, []⟩), (65535#16, ⟨3, [.loc 0]⟩)]

/-- The hand-written instances' constructors with two arguments of the same type, which the kernel
cannot tell apart: each pair holds distinct values, so a swap in the instance fails `rfl`. -/
private def sampleSwapConsts : List Const :=
  [.blockaddr 1 2, .cast .zext {} (.int 8) (.int 32) (.int 8 5)]

private def sampleSwapTerms : List IR.Term :=
  [.condBr (.loc 0) ⟨1, []⟩ ⟨2, []⟩,
   .invoke { callee := .defined 0, fty := { params := [], ret := .int 32 }, args := [] }
     ⟨3, []⟩ ⟨4, []⟩]

private def sampleAA : AATable :=
  { tags := [1, 2],
    noaliasPairs := [(1, 2)],
    undecidedPairs := [],
    stmts := [((0, 0, 1), { tbaa := some (.tag 1), unjudged := [.tbaaStruct true, .scoped] })] }

private def sampleLL : String := "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@g = internal global [4 x i32] [i32 1, i32 2, i32 3, i32 4]

define i32 @f(i32 %x) {
entry:
  switch i32 %x, label %dflt [
    i32 0, label %z
    i32 -1, label %m
  ]
z:
  %p = getelementptr inbounds [4 x i32], ptr @g, i64 0, i64 2
  %v = load i32, ptr %p, !tbaa !2
  ret i32 %v
m:
  ret i32 -1
dflt:
  ret i32 %x
}

!0 = !{!\"root\"}
!1 = !{!\"int\", !0, i64 0}
!2 = !{!1, !1, i64 0}
"

private def elabSample : IR.Module × IR.AATable :=
  match LLVM2Lean.Frontend.parseModule sampleLL with
  | .error e => panic! s!"parse failed: {e}"
  | .ok rm =>
    match LLVM2Lean.Frontend.Elab.elabModuleAA rm { requireTarget := true } with
    | .error e => panic! s!"elab failed: {e}"
    | .ok r => r

local elab "to_expr_ty%" : term => return toExpr sampleTy
local elab "to_expr_const%" : term => return toExpr sampleConst
local elab "to_expr_term%" : term => return toExpr sampleTerm
local elab "to_expr_aa%" : term => return toExpr sampleAA
local elab "to_expr_swap_consts%" : term => return toExpr sampleSwapConsts
local elab "to_expr_swap_terms%" : term => return toExpr sampleSwapTerms
local elab "to_expr_mod%" : term => return toExpr elabSample.1
local elab "to_expr_mod_aa%" : term => return toExpr elabSample.2

example : to_expr_ty% = sampleTy := rfl
example : to_expr_const% = sampleConst := rfl
example : to_expr_term% = sampleTerm := rfl
example : to_expr_aa% = sampleAA := rfl
example : to_expr_swap_consts% = sampleSwapConsts := rfl
example : to_expr_swap_terms% = sampleSwapTerms := rfl

private def emittedMod : IR.Module := to_expr_mod%
private def emittedAA : IR.AATable := to_expr_mod_aa%

#guard reprStr emittedMod == reprStr elabSample.1
#guard emittedAA == elabSample.2
#guard emittedMod.funcs[0]?.map (·.blocks.size) == some 4

-- Projections on `Func` (which `extends Decl`) and `List.getElem?_toArray` reduce cleanly.
example : emittedMod.funcs[0]?.map (·.name) = some "f" := rfl

end LLVM2Lean.Tests.Frontend.ToExpr
