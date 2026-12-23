import Equiv.Corr.Examples

/-!
# `Corr` with variadic declarations and calls

As in `Equiv.Corr.Examples`: the Vellvm side is the dump of Vellvm's OCaml parser, the LLVM2Lean
side the elaborator's module of the same `.ll` file, and the kernel evaluates `corr?`. A variadic
call is related syntactically (`CallTyRel`): Vellvm's call type is `DTYPE_Pointer` (the erased
`TYPE_Function … true`), LLVM2Lean's is the declaration's variadic type. Corr claims nothing about
varargs semantics: both sides make the call an external one, which `Obs` makes `noClaim`.

* **Non-vacuity**: `Corr` holds of `printf.ll` (one `printf` call with an extra `i32`) and
  `wrap_poison.ll` (an extra `i64` argument that is poison, after a call of a definition).
* **Mutations** (small edits of the LLVM2Lean text, against the unchanged Vellvm program), refuted
  through `Corr.entryCode`: the extra argument `7` becomes `8`; the extra argument is dropped; the
  declaration and the call become non-variadic (`declare i32 @printf(ptr, i32)`), so the call's type
  is `i32`, which Vellvm's erased `DTYPE_Pointer` does not relate to; the fixed parameter is `i64`
  instead of `ptr` (same argument count).
-/

namespace Equiv.Corr.ExamplesVa

open Equiv.Corr

/-! ## Non-vacuity -/

def printfV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/printf.ll.v.ast"
def printfM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/printf.ll"

theorem corr_printf : Corr printfV printfM := corr?_sound' (by decide +kernel)

def wrapPoisonV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/wrap_poison.ll.v.ast"
def wrapPoisonM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/wrap_poison.ll"

theorem corr_wrapPoison : Corr wrapPoisonV wrapPoisonM := corr?_sound' (by decide +kernel)

/-! ## Mutation tests -/

/-- The unmutated text of `printf.ll`, as a control. -/
def printfText : LLVM2Lean.IR.Module := ll_text% "@.s = private constant [4 x i8] c\"%d\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
entry:
  %c = call i32 (ptr, ...) @printf(ptr @.s, i32 7)
  ret i32 3
}"

theorem corr_printfText : Corr printfV printfText := corr?_sound' (by decide +kernel)

/-- The extra argument `7` becomes `8`. -/
def mutExtraArg : LLVM2Lean.IR.Module := ll_text% "@.s = private constant [4 x i8] c\"%d\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
entry:
  %c = call i32 (ptr, ...) @printf(ptr @.s, i32 8)
  ret i32 3
}"

theorem not_corr_mutExtraArg : ¬ Corr printfV mutExtraArg :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- The extra argument is dropped. -/
def mutNoExtra : LLVM2Lean.IR.Module := ll_text% "@.s = private constant [4 x i8] c\"%d\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
entry:
  %c = call i32 (ptr, ...) @printf(ptr @.s)
  ret i32 3
}"

theorem not_corr_mutNoExtra : ¬ Corr printfV mutNoExtra :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- The declaration and the call are not variadic: the call's type is `i32`, not Vellvm's erased
`DTYPE_Pointer`. -/
def mutNotVa : LLVM2Lean.IR.Module := ll_text% "@.s = private constant [4 x i8] c\"%d\\0A\\00\"
declare i32 @printf(ptr, i32)
define i32 @main() {
entry:
  %c = call i32 @printf(ptr @.s, i32 7)
  ret i32 3
}"

theorem not_corr_mutNotVa : ¬ Corr printfV mutNotVa :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- A fixed argument of the wrong type: the declaration's and the call's first
parameter is `i64` instead of `ptr` (its operand `i64 0`, as a `ptr` operand cannot be retyped), with
the argument count unchanged: the count alone does not decide, the fixed parameter's and argument's
type does (`CallTyRel`'s fixed prefix and `ArgsRel`). -/
def mutFixedTy : LLVM2Lean.IR.Module := ll_text% "@.s = private constant [4 x i8] c\"%d\\0A\\00\"
declare i32 @printf(i64, ...)
define i32 @main() {
entry:
  %c = call i32 (i64, ...) @printf(i64 0, i32 7)
  ret i32 3
}"

theorem not_corr_mutFixedTy : ¬ Corr printfV mutFixedTy :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

end Equiv.Corr.ExamplesVa
