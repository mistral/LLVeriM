import LLVM2Lean.Frontend.LLDef

/-!
# Tests of `LLVM2Lean.Frontend.LLDef`: `ll_def_file`

`ll_def_file` reads `lldef/udiv.ll`, beside this file, and declares what `ll_def` declares on the
same text: the module, its function, its block labels and its alias table.
-/

namespace LLVM2Lean.Tests.Frontend.LLDef

open LLVM2Lean.IR

ll_def_file fileMod "lldef/udiv.ll"

ll_def textMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @f(i32 %n, i32 %d) {
entry:
  %c = icmp eq i32 %d, 0
  br i1 %c, label %return, label %0

0:
  %q = udiv i32 %n, %d
  br label %return

return:
  %r = phi i32 [ 0, %entry ], [ %q, %0 ]
  ret i32 %r
}
"

/-- The file's module is the text's. -/
example : fileMod = textMod := rfl

#guard fileMod.labels_f0 == ["%entry", "%0", "%return"]
#guard fileMod.labels_f0 == textMod.labels_f0
#guard fileMod.aa.noTags

-- `declareModuleExpr` lets downstream front ends (e.g. with custom `Elab.Options`) declare an
-- elaborated `IR.Module` via `ToExpr` with the same `name.f<i>`, `name.get_f<i>`, and
-- `name.labels_f<i>` declarations as `ll_def`.
open Lean Elab Command in
local elab "custom_ll_def " id:ident s:str : command => do
  let opts : LLVM2Lean.Frontend.Elab.Options := { requireTarget := true, noAliasMd := true }
  match (do
      let rm ← LLVM2Lean.Frontend.parseModule s.getString
      let m ← LLVM2Lean.Frontend.elaborateWith opts rm
      m.wf
      pure m) with
  | .error e => throwError "custom_ll_def: {e}"
  | .ok m => declareModuleExpr "custom_ll_def" (← getRef) id s.getString m

custom_ll_def customMod "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @f(i32 %n, i32 %d) {
entry:
  %c = icmp eq i32 %d, 0
  br i1 %c, label %return, label %0

0:
  %q = udiv i32 %n, %d
  br label %return

return:
  %r = phi i32 [ 0, %entry ], [ %q, %0 ]
  ret i32 %r
}
"

example : customMod = textMod := rfl
example : customMod.funcs[0]? = some customMod.f0 := customMod.get_f0
#guard customMod.labels_f0 == ["%entry", "%0", "%return"]

-- `simp [textMod]` / `simp [customMod]` realize `eq_def` (`enableRealizationsForConst`).
example : textMod.funcs[0]? = some textMod.f0 := by simp [textMod]
example : customMod.funcs[0]? = some customMod.f0 := by simp [customMod]

end LLVM2Lean.Tests.Frontend.LLDef
