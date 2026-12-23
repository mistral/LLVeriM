import Equiv.Corr.Examples

/-!
# `Corr` on programs declaring `malloc` and `free`

Vellvm makes `malloc` and `free` intrinsics (`lookup_intrinsic`), LLVM2Lean makes their declarations
built-ins (`Decl.builtin?`). `Corr` relates the two (`keptDecls`, `heapDeclOk`, `callNameOk`); the
semantics of the calls is given by (`Equiv/Ops/MemHeap.lean`).

* **Non-vacuity**: `Corr` holds of `useafterfree.ll` (LLVM2Lean's corpus: `malloc`, a store, `free`,
  a load) and of `lib_double_free.ll` (LLVM2Lean's stage-1 corpus: `free` twice). Both runs are UB
  on both sides; relating the programs claims nothing about that.
* **Mutations** (small edits of the LLVM2Lean text, against the unchanged Vellvm program), refuted
  through `Corr.symbols`: `malloc`'s parameter type (`i64` → `i32`, with the call's argument, so
  the declaration is not the built-in), and `free`'s name (`@free` → `@frees`).
-/

namespace Equiv.Corr.ExamplesHeap

open Equiv.Corr

/-! ## Non-vacuity -/

def uafV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/useafterfree.ll.v.ast"
def uafM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/useafterfree.ll"

theorem corr_uaf : Corr uafV uafM := corr?_sound' (by decide +kernel)

def dfreeV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage1/expanded/lib_double_free.ll.v.ast"
def dfreeM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage1/expanded/lib_double_free.ll"

theorem corr_dfree : Corr dfreeV dfreeM := corr?_sound' (by decide +kernel)

/-! ## Mutation tests -/

/-- The unmutated text of `useafterfree.ll`, as a control for the mutants below. -/
def uafText : LLVM2Lean.IR.Module := ll_text% "declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
entry:
  %p = call ptr @malloc(i64 4)
  store i32 9, ptr %p
  call void @free(ptr %p)
  %v = load i32, ptr %p
  ret i32 %v
}"

theorem corr_uafText : Corr uafV uafText := corr?_sound' (by decide +kernel)

/-- `malloc`'s parameter: `i64` becomes `i32` (and the call's argument with it). The declaration is
then not LLVM2Lean's built-in (`Decl.builtin?` checks the C prototype), so `heapDeclOk` fails. -/
def mutMallocTy : LLVM2Lean.IR.Module := ll_text% "declare ptr @malloc(i32)
declare void @free(ptr)
define i32 @main() {
entry:
  %p = call ptr @malloc(i32 4)
  store i32 9, ptr %p
  call void @free(ptr %p)
  %v = load i32, ptr %p
  ret i32 %v
}"

theorem not_corr_mutMallocTy : ¬ Corr uafV mutMallocTy :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

/-- `free`'s name: `@free` becomes `@frees`. -/
def mutFreeName : LLVM2Lean.IR.Module := ll_text% "declare ptr @malloc(i64)
declare void @frees(ptr)
define i32 @main() {
entry:
  %p = call ptr @malloc(i64 4)
  store i32 9, ptr %p
  call void @frees(ptr %p)
  %v = load i32, ptr %p
  ret i32 %v
}"

theorem not_corr_mutFreeName : ¬ Corr uafV mutFreeName :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

end Equiv.Corr.ExamplesHeap
