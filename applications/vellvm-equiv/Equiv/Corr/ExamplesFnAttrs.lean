import Equiv.Corr.Examples

/-!
# `Corr` with function attributes on declarations and calls

As in `Equiv.Corr.Examples`: the Vellvm side is the dump of Vellvm's OCaml parser, the LLVM2Lean
side the elaborator's module of the same `.ll` file, and the kernel evaluates `corr?`.
`FnAttrRel` (`Equiv.Corr.FnAttrs`) relates a Vellvm attribute list to the record LLVM2Lean's
elaborator makes of the same list. Corr accepting a pair is a front-end fact, not a claim that the
two semantics agree on the attribute.

* **Non-vacuity**: `Corr` holds of
  - `returns_twice_decl.ll` (`returns_twice` on a declaration that is not called),
  - `returns_twice_call.ll` (`returns_twice` on the declaration and on the call),
  - `readonly-undef.srctgt.ll` (Vellvm's alive2 tests: `readonly` on a called declaration, which
    both front ends read as `memory(read)`),
  - `noreturn-3.srctgt.ll` (alive2: `noreturn` on a called declaration).
* **Mutations** (one token of the LLVM2Lean text, against the unchanged Vellvm program): refuted
  through `Corr.symbols` (a declaration's attribute dropped, `readonly` becoming `readnone`) and
  `Corr.entryCode` (a call's `returns_twice` dropped).
* **Rejections** on the Vellvm side: `convergent` and a string attribute whose key is not listed.
-/

namespace Equiv.Corr.ExamplesFnAttrs

open Equiv.Corr

/-! ## Non-vacuity -/

def rtDeclV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/returns_twice_decl.ll.v.ast"
def rtDeclM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/returns_twice_decl.ll"

theorem corr_rtDecl : Corr rtDeclV rtDeclM := corr?_sound' (by decide +kernel)

def rtCallV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/returns_twice_call.ll.v.ast"
def rtCallM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/returns_twice_call.ll"

theorem corr_rtCall : Corr rtCallV rtCallM := corr?_sound' (by decide +kernel)

def readonlyV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/undef/alive2/calls/readonly-undef.srctgt.ll.v.ast"
def readonlyM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/undef/alive2/calls/readonly-undef.srctgt.ll"

theorem corr_readonly : Corr readonlyV readonlyM := corr?_sound' (by decide +kernel)

def noreturnV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/undef/alive2/attrs/noreturn-3.srctgt.ll.v.ast"
def noreturnM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/undef/alive2/attrs/noreturn-3.srctgt.ll"

theorem corr_noreturn : Corr noreturnV noreturnM := corr?_sound' (by decide +kernel)

/-! ## Mutation tests -/

/-- The unmutated text of `returns_twice_decl.ll`, as a control. -/
def rtDeclText : LLVM2Lean.IR.Module := ll_text% "declare i32 @save_ctx(ptr) returns_twice
define i32 @main() {
entry:
  ret i32 7
}"

theorem corr_rtDeclText : Corr rtDeclV rtDeclText := corr?_sound' (by decide +kernel)

/-- `returns_twice` dropped from the declaration. -/
def mutDeclDrop : LLVM2Lean.IR.Module := ll_text% "declare i32 @save_ctx(ptr)
define i32 @main() {
entry:
  ret i32 7
}"

theorem not_corr_mutDeclDrop : ¬ Corr rtDeclV mutDeclDrop :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

/-- `returns_twice` becomes `cold` on the declaration. -/
def mutDeclCold : LLVM2Lean.IR.Module := ll_text% "declare i32 @save_ctx(ptr) cold
define i32 @main() {
entry:
  ret i32 7
}"

theorem not_corr_mutDeclCold : ¬ Corr rtDeclV mutDeclCold :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

/-- The unmutated text of `returns_twice_call.ll`, as a control. -/
def rtCallText : LLVM2Lean.IR.Module := ll_text% "declare i32 @save_ctx(ptr) returns_twice
define i32 @main() {
entry:
  %b = alloca [64 x i8], align 16
  %r = call i32 @save_ctx(ptr %b) returns_twice
  ret i32 %r
}"

theorem corr_rtCallText : Corr rtCallV rtCallText := corr?_sound' (by decide +kernel)

/-- `returns_twice` dropped from the call (the declaration keeps it). -/
def mutCallDrop : LLVM2Lean.IR.Module := ll_text% "declare i32 @save_ctx(ptr) returns_twice
define i32 @main() {
entry:
  %b = alloca [64 x i8], align 16
  %r = call i32 @save_ctx(ptr %b)
  ret i32 %r
}"

theorem not_corr_mutCallDrop : ¬ Corr rtCallV mutCallDrop :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- The `readonly` declaration of `readonly-undef.srctgt.ll` becomes `readnone`. -/
def mutReadnone : LLVM2Lean.IR.Module := ll_text% "declare i8 @func(i8) readnone

define i8 @src() {
  %V1 = call i8 @func(i8 undef)
  %V2 = call i8 @func(i8 undef)
  %diff = sub i8 %V1, %V2
  ret i8 %diff
}

define i8 @tgt() {
  %V1 = call i8 @func(i8 undef)
  ret i8 0
}"

theorem not_corr_mutReadnone : ¬ Corr readonlyV mutReadnone :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

/-! ## Rejections on Vellvm's side -/

open Vellvm.Syntax.LLVMAst in
/-- `convergent` is rejected (the elaborator does not drop it, and `Corr` does not relate it). -/
theorem not_fnAttr_convergent (site decl a) : ¬ FnAttrRel site decl [FNATTR_Convergent] a := by
  unfold FnAttrRel; cases site <;> cases decl <;> exact Bool.false_ne_true

open Vellvm.Syntax.LLVMAst in
/-- A string attribute whose key is not in the explicit list is rejected, though LLVM2Lean's
elaborator ignores every string attribute. -/
theorem not_fnAttr_unknownKey (site decl a) :
    ¬ FnAttrRel site decl [FNATTR_Key_value (string.ofString "no-such-key", string.ofString "1")] a := by
  have h : fnRaw? decl (FNATTR_Key_value (string.ofString "no-such-key", string.ofString "1")) =
      none := by cases decl <;> decide +kernel
  simp [FnAttrRel, fnAttrs?, List.mapM_cons, h]

end Equiv.Corr.ExamplesFnAttrs
