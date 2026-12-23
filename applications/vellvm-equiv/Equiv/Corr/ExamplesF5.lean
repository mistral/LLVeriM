import Equiv.Corr.Examples

/-!
# `Corr` on F5 corpus programs: floating point

As in `Equiv.Corr.Examples`: the Vellvm side is the dump of Vellvm's OCaml parser, the LLVM2Lean
side the elaborator's module of the same `.ll` file, and the kernel evaluates `corr?`.

* **Non-vacuity**: `Corr` holds of
  - `fnan.ll` (LLVM2Lean's fidelity corpus: `fdiv`, `fadd` with a decimal literal, `bitcast double`
    to `i64`),
  - `hex-float.ll` (Vellvm's tests: a 16-digit hexadecimal `double` literal stored and loaded,
    `fcmp oeq` against a decimal literal),
  - `sitofp.ll` (Vellvm's tests: `sitofp` to `float` and `double`, `float`/`double` returns),
  - `fptrunc.ll` (Vellvm's tests: `fptrunc double` to `float`, with literals that round).
* **Mutations** (one token of the LLVM2Lean text of `fnan.ll`, against the unchanged Vellvm
  program), all refuted through `Corr.entryCode`: the literal (also one ulp away), the operation,
  a fast-math flag, and `frem` (related to nothing: Vellvm has no claim on it).
* **Wide hexadecimal literal** (G4): `not_corr_hexWide`, a 17-digit `double 0x…` literal (no float
  in Vellvm's parse, bits 0 in LLVM2Lean's), is not related (`data/corr-mutants/hexwide.ll`).

`floats.ll` (Vellvm's tests) is not here: `corr?` rejects it for its variadic `printf`, not for its
floating point.
-/

namespace Equiv.Corr.ExamplesF5

open Equiv.Corr

/-! ## Non-vacuity -/

def fnanV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll.v.ast"
def fnanM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/fnan.ll"

theorem corr_fnan : Corr fnanV fnanM := corr?_sound' (by decide +kernel)

def hexFloatV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/ll/hex-float.ll.v.ast"
def hexFloatM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/ll/hex-float.ll"

theorem corr_hexFloat : Corr hexFloatV hexFloatM := corr?_sound' (by decide +kernel)

def sitofpV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/ll/sitofp.ll.v.ast"
def sitofpM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/ll/sitofp.ll"

theorem corr_sitofp : Corr sitofpV sitofpM := corr?_sound' (by decide +kernel)

def fptruncV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/ll/fptrunc.ll.v.ast"
def fptruncM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/ll/fptrunc.ll"

theorem corr_fptrunc : Corr fptruncV fptruncM := corr?_sound' (by decide +kernel)

/-! ## Mutation tests -/

/-- The unmutated text of `fnan.ll`, as a control for the mutants below. -/
def fnanText : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %n = fdiv double 0.0, 0.0
  %x = fadd double %n, 1.0
  %b = bitcast double %x to i64
  %s = lshr i64 %b, 32
  %t = trunc i64 %s to i32
  %r = and i32 %t, 255
  ret i32 %r
}"

theorem corr_fnanText : Corr fnanV fnanText := corr?_sound' (by decide +kernel)

/-- The literal `1.0` becomes `2.0` (`ConstRel.fp` compares the bits). -/
def mutLit : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %n = fdiv double 0.0, 0.0
  %x = fadd double %n, 2.0
  %b = bitcast double %x to i64
  %s = lshr i64 %b, 32
  %t = trunc i64 %s to i32
  %r = and i32 %t, 255
  ret i32 %r
}"

theorem not_corr_mutLit : ¬ Corr fnanV mutLit :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- The literal becomes `1.0000000000000002`, one ulp away. -/
def mutLitUlp : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %n = fdiv double 0.0, 0.0
  %x = fadd double %n, 1.0000000000000002
  %b = bitcast double %x to i64
  %s = lshr i64 %b, 32
  %t = trunc i64 %s to i32
  %r = and i32 %t, 255
  ret i32 %r
}"

theorem not_corr_mutLitUlp : ¬ Corr fnanV mutLitUlp :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- `fadd` becomes `fsub`. -/
def mutOp : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %n = fdiv double 0.0, 0.0
  %x = fsub double %n, 1.0
  %b = bitcast double %x to i64
  %s = lshr i64 %b, 32
  %t = trunc i64 %s to i32
  %r = and i32 %t, 255
  ret i32 %r
}"

theorem not_corr_mutOp : ¬ Corr fnanV mutOp :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- A fast-math flag `nnan` that Vellvm's program does not have (`fmfTr`). -/
def mutFlag : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %n = fdiv double 0.0, 0.0
  %x = fadd nnan double %n, 1.0
  %b = bitcast double %x to i64
  %s = lshr i64 %b, 32
  %t = trunc i64 %s to i32
  %r = and i32 %t, 255
  ret i32 %r
}"

theorem not_corr_mutFlag : ¬ Corr fnanV mutFlag :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- `fadd` becomes `frem`, which `fbinopTr` relates to nothing. -/
def mutFrem : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %n = fdiv double 0.0, 0.0
  %x = frem double %n, 1.0
  %b = bitcast double %x to i64
  %s = lshr i64 %b, 32
  %t = trunc i64 %s to i32
  %r = and i32 %t, 255
  ret i32 %r
}"

theorem not_corr_mutFrem : ¬ Corr fnanV mutFrem :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- `frem` is related to nothing, whatever the operands. -/
theorem fbinopTr_frem : fbinopTr .FRem = none := rfl

/-! ## A hexadecimal `double` literal wider than 64 bits -/

/-- `0x10000000000000001` (17 digits, `2^64 + 1`) on both sides of the same file
(`Equiv/Ops/FloatLit.lean`, obligation G4). Vellvm's parse gives no float for it (`fpLit? = none`;
its OCaml interpreter says "bad double literal"), while LLVM2Lean's `hexIntToVal` reads the bits 0
(its overflow case). `ConstRel.fp` relates a literal through the bits of Vellvm's own parse (`fpLit?`), so no
`Z.of_hex_uint u < 2^64` premise is needed: the wide literal is excluded, not assumed. -/
def hexWideV : VProg := vellvm_prog% "data/corr-mutants/hexwide.ll.v.ast"
def hexWideM : LLVM2Lean.IR.Module := ll_file% "data/corr-mutants/hexwide.ll"

theorem not_corr_hexWide : ¬ Corr hexWideV hexWideM :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- Control: the same file with the 16-digit literal `0x0000000000000001` is related, so
`not_corr_hexWide` fails on the literal's width alone. -/
def hexWideCtlV : VProg := vellvm_prog% "data/corr-mutants/hexwide_ctl.ll.v.ast"
def hexWideCtlM : LLVM2Lean.IR.Module := ll_file% "data/corr-mutants/hexwide_ctl.ll"

theorem corr_hexWideCtl : Corr hexWideCtlV hexWideCtlM := corr?_sound' (by decide +kernel)

end Equiv.Corr.ExamplesF5
