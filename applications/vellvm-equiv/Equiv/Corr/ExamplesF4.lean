import Equiv.Corr.Examples

/-!
# `Corr` on F4 corpus programs: global variables and declarations

As in `Equiv.Corr.Examples`: the Vellvm side is the dump of Vellvm's OCaml parser, the LLVM2Lean
side the elaborator's module of the same `.ll` file, and the kernel evaluates `corr?`.

* **Non-vacuity**: `Corr` holds of
  - `putscall.ll` (a `private constant` string, `declare i32 @puts(ptr)`, a call of the declaration
    with the global's address),
  - `global1.ll` (Vellvm's tests: a global `i64` read by `load`),
  - `global3.ll` (Vellvm's tests: globals whose initialisers are other globals' addresses, declared
    before them).
* **Mutations** (one token of the LLVM2Lean text, against the unchanged Vellvm program): refuted
  through `Corr.symbols` (the globals and declarations), the initialiser's string, `constant`, the
  declaration's name, an integer initialiser, the global an initialiser points to, an `align` that
  Vellvm's program does not have; through `Corr.entryCode`, the call's argument (`@s` becomes
  `null`). `corr?` rejects one more: the linkage (`private` dropped, so `m.localGlobals` differs).
-/

namespace Equiv.Corr.ExamplesF4

open Equiv.Corr

/-! ## Non-vacuity -/

def putsV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll.v.ast"
def putsM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll"

theorem corr_puts : Corr putsV putsM := corr?_sound' (by decide +kernel)

def global1V : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/ll/global1.ll.v.ast"
def global1M : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/ll/global1.ll"

theorem corr_global1 : Corr global1V global1M := corr?_sound' (by decide +kernel)

def global3V : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/ll/global3.ll.v.ast"
def global3M : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/ll/global3.ll"

theorem corr_global3 : Corr global3V global3M := corr?_sound' (by decide +kernel)

/-! ## Mutation tests -/

/-- The unmutated text of `putscall.ll`, as a control for the mutants below. -/
def putsText : LLVM2Lean.IR.Module := ll_text% "@s = private constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  ret i32 0
}"

theorem corr_putsText : Corr putsV putsText := corr?_sound' (by decide +kernel)

/-- The initialiser: `c"hi\00"` becomes `c"ho\00"`. -/
def mutInit : LLVM2Lean.IR.Module := ll_text% "@s = private constant [3 x i8] c\"ho\\00\"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  ret i32 0
}"

theorem not_corr_mutInit : ¬ Corr putsV mutInit :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

/-- `constant` becomes `global`. -/
def mutConst : LLVM2Lean.IR.Module := ll_text% "@s = private global [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  ret i32 0
}"

theorem not_corr_mutConst : ¬ Corr putsV mutConst :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

/-- The declaration's name: `@puts` becomes `@putz` (declaration and call). -/
def mutDeclName : LLVM2Lean.IR.Module := ll_text% "@s = private constant [3 x i8] c\"hi\\00\"
declare i32 @putz(ptr)
define i32 @main() {
  %r = call i32 @putz(ptr @s)
  ret i32 0
}"

theorem not_corr_mutDeclName : ¬ Corr putsV mutDeclName :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

/-- The call's argument: `ptr @s` becomes `ptr null`. -/
def mutCallArg : LLVM2Lean.IR.Module := ll_text% "@s = private constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr null)
  ret i32 0
}"

theorem not_corr_mutCallArg : ¬ Corr putsV mutCallArg :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- The linkage: `private` dropped. The global is no longer local (`m.localGlobals = []`), which
`corr?` checks. -/
def mutLinkage : LLVM2Lean.IR.Module := ll_text% "@s = constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @s)
  ret i32 0
}"

example : (corr? putsV mutLinkage).toBool = false := by decide +kernel

/-- An integer initialiser: `12` becomes `13`. -/
def mutInt : LLVM2Lean.IR.Module := ll_text% "@gbl = global i64 13

define i64 @main(i64 %argc, i8** %arcv) {
  %1 = load i64, i64* @gbl
  ret i64 %1
}"

theorem not_corr_mutInt : ¬ Corr global1V mutInt :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

/-- An alignment Vellvm's program does not have: `align 16` on `@gbl`. -/
def mutAlign : LLVM2Lean.IR.Module := ll_text% "@gbl = global i64 12, align 16

define i64 @main(i64 %argc, i8** %arcv) {
  %1 = load i64, i64* @gbl
  ret i64 %1
}"

theorem not_corr_mutAlign : ¬ Corr global1V mutAlign :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

/-- The global an initialiser points to: `@G2 = global i64* @G1` becomes `… @G3`. -/
def mutTarget : LLVM2Lean.IR.Module := ll_text% "@G1 = global i64 17
@G3 = global i64** @G2
@G2 = global i64* @G3

define i64 @main(i64 %argc, i8** %arcv) {
  %x = load i64**, i64*** @G3
  %y = load i64*, i64** %x
  %z = load i64, i64* %y
  ret i64 %z
}"

theorem not_corr_mutTarget : ¬ Corr global3V mutTarget :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

end Equiv.Corr.ExamplesF4
