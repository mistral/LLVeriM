import SvComp.Canonical

/-!
# Tests of `SvComp.Canonical`: `svcomp_def`, `svcomp_def_file`, `svcomp_module%`, `svcomp_module_file%`

Checks direct `ToExpr` literal emission, file-based module loading without string-literal
embedding, optional `(digest := "…")` verification, and rejection of digest mismatches, missing
files, and alias metadata (`proofOptions.noAliasMd`).
-/

namespace SvComp.Tests.Canonical

open LLVM2Lean.IR

svcomp_def_file whileDecr "../../validation/ll/WhileDecr.ll"
svcomp_def_file whileDecrPinned "../../validation/ll/WhileDecr.ll"
  (digest := "74397eeb85870f834f4fa5fa6fa750f92c6ab1d6392794df86cac62a784029f5")

example : whileDecr = svcomp_module_file% "../../validation/ll/WhileDecr.ll" := rfl
example : whileDecrPinned = whileDecr := rfl
example : whileDecrPinned = svcomp_module_file% "../../validation/ll/WhileDecr.ll"
    (digest := "74397eeb85870f834f4fa5fa6fa750f92c6ab1d6392794df86cac62a784029f5") := rfl
example : whileDecr.funcs[0]? = some whileDecr.f0 := whileDecr.get_f0
#guard !whileDecr.labels_f0.isEmpty
#guard (admitModule termConfig whileDecr).toOption.isSome

svcomp_def minimalMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  ret i32 0
}"

svcomp_def minimalPinned "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  ret i32 0
}" (digest := "0425c7b861a8d1956c433a9ee2ba9d0148aa7ea451d243cad77da36e1b111a41")

example : minimalPinned = minimalMod := rfl
example : minimalMod = svcomp_module% "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  ret i32 0
}" (digest := "0425c7b861a8d1956c433a9ee2ba9d0148aa7ea451d243cad77da36e1b111a41") := rfl

/--
error: svcomp_def_file (../../validation/ll/WhileDecr.ll): verified digest mismatch: expected 0000, got 74397eeb85870f834f4fa5fa6fa750f92c6ab1d6392794df86cac62a784029f5
-/
#guard_msgs in
svcomp_def_file badDigest "../../validation/ll/WhileDecr.ll" (digest := "0000")

/--
error: svcomp_def: verified digest mismatch: expected 0000, got 0425c7b861a8d1956c433a9ee2ba9d0148aa7ea451d243cad77da36e1b111a41
-/
#guard_msgs in
svcomp_def badInlineDigest "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  ret i32 0
}" (digest := "0000")

/--
error: svcomp_def: unsupported alias metadata (tbaa ×1): the semantics drops it, so a proof holds for the module without it (--require-no-alias-md; llvm2lean-run --emit-verified writes that module)
-/
#guard_msgs in
svcomp_def badAliasMd "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
  %p = alloca i32, align 4
  store i32 0, ptr %p, align 4, !tbaa !0
  ret i32 0
}
!0 = !{!1, !1, i64 0}
!1 = !{!\"int\", !2, i64 0}
!2 = !{!\"root\"}
"

-- A missing file is an error naming the path as written; the rest of the message is the
-- system's, with the resolved path, so only its start is checked. `elabCommand` logs the error
-- rather than throwing it; restoring the state drops it from the log.
open Lean Elab Command in
run_cmd do
  let s ← get
  elabCommand (← `(command| svcomp_def_file missing "../../validation/ll/does-not-exist.ll"))
  let errs ← ((← get).messages.toList.filter (·.severity == .error)).mapM (·.data.toString)
  set s
  unless errs.any (·.startsWith "svcomp_def_file: cannot read ../../validation/ll/does-not-exist.ll: ") do
    throwError "expected svcomp_def_file to fail on a missing file, got {errs}"

end SvComp.Tests.Canonical
