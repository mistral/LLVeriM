import Equiv.Corr.Examples

/-!
# `Corr` with parameter and return attributes

As in `Equiv.Corr.Examples`: the Vellvm side is the dump of Vellvm's OCaml parser, the LLVM2Lean
side the elaborator's module of the same `.ll` file, and the kernel evaluates `corr?`. `Corr`
relates the attributes faithfully (`Equiv.Corr.Attrs`); it does not claim that their semantics
agree (D-0016 for `noundef`, among others).

* **Non-vacuity**: `Corr` holds of
  - `noundefarg.ll` (`noundef` on a definition's parameter; Vellvm merges it into the call's
    argument, LLVM2Lean keeps it on the callee),
  - `noundef_site.ll` (`noundef` on a call's argument only),
  - `call_param_attr1.ll` (Vellvm's tests: `signext` on both the parameter and the argument, which
    Vellvm's merge lists twice),
  - `deref_ret_poison.ll` (a return attribute `dereferenceable(4)`).
* **Mutations** (one token of the LLVM2Lean text, against the unchanged Vellvm program): refuted
  through `Corr.protoAttrs` (a definition's attributes: `noundef` dropped, `noundef` becoming
  `signext`, `dereferenceable(4)` becoming `dereferenceable(8)`) and `Corr.entryCode` (a call's
  argument: `signext` dropped, `signext` becoming `zeroext`, `noundef` dropped on the call site).
-/

namespace Equiv.Corr.ExamplesAttrs

open Equiv.Corr

/-! ## Non-vacuity -/

def noundefargV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/noundefarg.ll.v.ast"
def noundefargM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/noundefarg.ll"

theorem corr_noundefarg : Corr noundefargV noundefargM := corr?_sound' (by decide +kernel)

def noundefSiteV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/noundef_site.ll.v.ast"
def noundefSiteM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/noundef_site.ll"

theorem corr_noundefSite : Corr noundefSiteV noundefSiteM := corr?_sound' (by decide +kernel)

def signextV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/ll/call_param_attr1.ll.v.ast"
def signextM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/ll/call_param_attr1.ll"

theorem corr_signext : Corr signextV signextM := corr?_sound' (by decide +kernel)

def derefRetV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/coverage/deref_ret_poison.ll.v.ast"
def derefRetM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/coverage/deref_ret_poison.ll"

theorem corr_derefRet : Corr derefRetV derefRetM := corr?_sound' (by decide +kernel)

/-! ## Mutation tests -/

/-- The unmutated text of `noundefarg.ll`, as a control. -/
def noundefargText : LLVM2Lean.IR.Module := ll_text% "define i32 @f(i32 noundef %x) {
  ret i32 %x
}
define i32 @main() {
  %p = add nsw i32 2147483647, 1
  %r = call i32 @f(i32 %p)
  ret i32 0
}"

theorem corr_noundefargText : Corr noundefargV noundefargText := corr?_sound' (by decide +kernel)

/-- `noundef` dropped from the parameter. -/
def mutDropNoundef : LLVM2Lean.IR.Module := ll_text% "define i32 @f(i32 %x) {
  ret i32 %x
}
define i32 @main() {
  %p = add nsw i32 2147483647, 1
  %r = call i32 @f(i32 %p)
  ret i32 0
}"

theorem not_corr_mutDropNoundef : ¬ Corr noundefargV mutDropNoundef :=
  fun h => absurd (Corr.protoAttrs h) (by decide +kernel)

/-- `noundef` becomes `signext`. -/
def mutSignext : LLVM2Lean.IR.Module := ll_text% "define i32 @f(i32 signext %x) {
  ret i32 %x
}
define i32 @main() {
  %p = add nsw i32 2147483647, 1
  %r = call i32 @f(i32 %p)
  ret i32 0
}"

theorem not_corr_mutSignext : ¬ Corr noundefargV mutSignext :=
  fun h => absurd (Corr.protoAttrs h) (by decide +kernel)

/-- The unmutated text of `noundef_site.ll`, as a control. -/
def noundefSiteText : LLVM2Lean.IR.Module := ll_text% "define i32 @f(i32 %x) {
  ret i32 1
}
define i32 @main() {
  %r = call i32 @f(i32 noundef poison)
  ret i32 %r
}"

theorem corr_noundefSiteText : Corr noundefSiteV noundefSiteText := corr?_sound' (by decide +kernel)

/-- `noundef` dropped from the call's argument. -/
def mutSiteDrop : LLVM2Lean.IR.Module := ll_text% "define i32 @f(i32 %x) {
  ret i32 1
}
define i32 @main() {
  %r = call i32 @f(i32 poison)
  ret i32 %r
}"

theorem not_corr_mutSiteDrop : ¬ Corr noundefSiteV mutSiteDrop :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- The unmutated text of `call_param_attr1.ll`, as a control. -/
def signextText : LLVM2Lean.IR.Module := ll_text% "define i8 @foo(i8 signext %arg) {
  ret i8 %arg
}
define i8 @main(i32 %argc, i8** %arcv) {
  %ans = call i8 @foo(i8 signext 5)
  ret i8 %ans
}"

theorem corr_signextText : Corr signextV signextText := corr?_sound' (by decide +kernel)

/-- `signext` dropped from the call's argument (the callee's remains). -/
def mutArgDrop : LLVM2Lean.IR.Module := ll_text% "define i8 @foo(i8 signext %arg) {
  ret i8 %arg
}
define i8 @main(i32 %argc, i8** %arcv) {
  %ans = call i8 @foo(i8 5)
  ret i8 %ans
}"

theorem not_corr_mutArgDrop : ¬ Corr signextV mutArgDrop :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- `signext` becomes `zeroext` on the call's argument. -/
def mutZeroext : LLVM2Lean.IR.Module := ll_text% "define i8 @foo(i8 signext %arg) {
  ret i8 %arg
}
define i8 @main(i32 %argc, i8** %arcv) {
  %ans = call i8 @foo(i8 zeroext 5)
  ret i8 %ans
}"

theorem not_corr_mutZeroext : ¬ Corr signextV mutZeroext :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- `dereferenceable(4)` becomes `dereferenceable(8)` on the return value. -/
def mutDeref8 : LLVM2Lean.IR.Module := ll_text% "define dereferenceable(8) ptr @f() {
  ret ptr poison
}
define i32 @main() {
  %r = call ptr @f()
  ret i32 0
}"

theorem not_corr_mutDeref8 : ¬ Corr derefRetV mutDeref8 :=
  fun h => absurd (Corr.protoAttrs h) (by decide +kernel)

end Equiv.Corr.ExamplesAttrs
