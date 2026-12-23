import Equiv.Corr.Examples

/-!
# `Corr` on calls of the memory intrinsics

As in `Equiv.Corr.Examples`: the Vellvm side is the dump of Vellvm's OCaml parser, the LLVM2Lean
side the elaborator's module of the same `.ll` file, and the kernel evaluates `corr?`.

* **Non-vacuity**: `Corr` holds of
  - `prv_memintrin.ll` (`llvm.memset.p0.i64` and `llvm.memcpy.p0.p0.i64` through round-tripped
    pointers),
  - `bulk_cap_oob.ll` (`llvm.memset.p0.i64` past an allocation),
  - Vellvm's `tests/ub/intrinsics/memmove.ll` (`llvm.memmove.p0.p0.i64`, with a global source).
  In each, the declarations of the intrinsics are on neither side's list of declarations
  (`keptDecls`), and the calls are `CalleeRel.intrinsic`.
* **Mutations** (of the LLVM2Lean text of `prv_memintrin.ll`, against the unchanged Vellvm program),
  refuted through `Corr.entryCode`: `memcpy` becomes `memmove` (another intrinsic), or
  `memcpy.inline` (which Vellvm does not run as an intrinsic), the length's type `i64` becomes `i32`,
  and the `isvolatile` flag `false` becomes `true`.
-/

namespace Equiv.Corr.ExamplesMemIntr

open Equiv.Corr

/-! ## Non-vacuity -/

def prvV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/provenance/prv_memintrin.ll.v.ast"
def prvM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/provenance/prv_memintrin.ll"

theorem corr_prv : Corr prvV prvM := corr?_sound' (by decide +kernel)

def bulkV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/bulk_cap_oob.ll.v.ast"
def bulkM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/coverage/bulk_cap_oob.ll"

theorem corr_bulk : Corr bulkV bulkM := corr?_sound' (by decide +kernel)

def memmoveV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/ub/intrinsics/memmove.ll.v.ast"
def memmoveM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/ub/intrinsics/memmove.ll"

theorem corr_memmove : Corr memmoveV memmoveM := corr?_sound' (by decide +kernel)

/-- The related calls are calls of LLVM2Lean's intrinsics: the examples are not vacuous. -/
example : (prvM.funcs[0]!.blocks[0]!.insts.filterMap fun
    | .call c => some ((c.callee matches .intrinsic .memset), (c.callee matches .intrinsic .memcpy))
    | _ => none) = [(true, false), (false, true)] := by
  decide +kernel

/-! ## Mutation tests -/

/-- The unmutated text of `prv_memintrin.ll`, as a control for the mutants below. -/
def prvText : LLVM2Lean.IR.Module := ll_text% "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @main() {
  %a = alloca [8 x i8], align 4
  %b = alloca [8 x i8], align 4
  %xa = ptrtoint ptr %a to i64
  %ra = inttoptr i64 %xa to ptr
  %xb = ptrtoint ptr %b to i64
  %rb = inttoptr i64 %xb to ptr
  call void @llvm.memset.p0.i64(ptr %ra, i8 7, i64 8, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr %rb, ptr %ra, i64 8, i1 false)
  %b5 = getelementptr inbounds i8, ptr %b, i64 5
  %v = load i8, ptr %b5, align 1
  %w = zext i8 %v to i32
  ret i32 %w
}
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
"

theorem corr_prvText : Corr prvV prvText := corr?_sound' (by decide +kernel)

/-- `memcpy` becomes `memmove`. -/
def mutMove : LLVM2Lean.IR.Module := ll_text% "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @main() {
  %a = alloca [8 x i8], align 4
  %b = alloca [8 x i8], align 4
  %xa = ptrtoint ptr %a to i64
  %ra = inttoptr i64 %xa to ptr
  %xb = ptrtoint ptr %b to i64
  %rb = inttoptr i64 %xb to ptr
  call void @llvm.memset.p0.i64(ptr %ra, i8 7, i64 8, i1 false)
  call void @llvm.memmove.p0.p0.i64(ptr %rb, ptr %ra, i64 8, i1 false)
  %b5 = getelementptr inbounds i8, ptr %b, i64 5
  %v = load i8, ptr %b5, align 1
  %w = zext i8 %v to i32
  ret i32 %w
}
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)
"

/-- `memcpy` becomes `memcpy.inline` (the elaborator's `memcpyInline`; Vellvm's `lookup_intrinsic`
does not know the name). -/
def mutInline : LLVM2Lean.IR.Module := ll_text% "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @main() {
  %a = alloca [8 x i8], align 4
  %b = alloca [8 x i8], align 4
  %xa = ptrtoint ptr %a to i64
  %ra = inttoptr i64 %xa to ptr
  %xb = ptrtoint ptr %b to i64
  %rb = inttoptr i64 %xb to ptr
  call void @llvm.memset.p0.i64(ptr %ra, i8 7, i64 8, i1 false)
  call void @llvm.memcpy.inline.p0.p0.i64(ptr %rb, ptr %ra, i64 8, i1 false)
  %b5 = getelementptr inbounds i8, ptr %b, i64 5
  %v = load i8, ptr %b5, align 1
  %w = zext i8 %v to i32
  ret i32 %w
}
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memcpy.inline.p0.p0.i64(ptr, ptr, i64, i1)
"

/-- The length of `memcpy` becomes an `i32`. -/
def mutLen32 : LLVM2Lean.IR.Module := ll_text% "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @main() {
  %a = alloca [8 x i8], align 4
  %b = alloca [8 x i8], align 4
  %xa = ptrtoint ptr %a to i64
  %ra = inttoptr i64 %xa to ptr
  %xb = ptrtoint ptr %b to i64
  %rb = inttoptr i64 %xb to ptr
  call void @llvm.memset.p0.i64(ptr %ra, i8 7, i64 8, i1 false)
  call void @llvm.memcpy.p0.p0.i32(ptr %rb, ptr %ra, i32 8, i1 false)
  %b5 = getelementptr inbounds i8, ptr %b, i64 5
  %v = load i8, ptr %b5, align 1
  %w = zext i8 %v to i32
  ret i32 %w
}
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memcpy.p0.p0.i32(ptr, ptr, i32, i1)
"

/-- `memset` is volatile. -/
def mutVolatile : LLVM2Lean.IR.Module := ll_text% "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

define i32 @main() {
  %a = alloca [8 x i8], align 4
  %b = alloca [8 x i8], align 4
  %xa = ptrtoint ptr %a to i64
  %ra = inttoptr i64 %xa to ptr
  %xb = ptrtoint ptr %b to i64
  %rb = inttoptr i64 %xb to ptr
  call void @llvm.memset.p0.i64(ptr %ra, i8 7, i64 8, i1 true)
  call void @llvm.memcpy.p0.p0.i64(ptr %rb, ptr %ra, i64 8, i1 false)
  %b5 = getelementptr inbounds i8, ptr %b, i64 5
  %v = load i8, ptr %b5, align 1
  %w = zext i8 %v to i32
  ret i32 %w
}
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
"

theorem not_corr_mutMove : ¬ Corr prvV mutMove :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)
theorem not_corr_mutInline : ¬ Corr prvV mutInline :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)
theorem not_corr_mutLen32 : ¬ Corr prvV mutLen32 :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)
theorem not_corr_mutVolatile : ¬ Corr prvV mutVolatile :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

end Equiv.Corr.ExamplesMemIntr
