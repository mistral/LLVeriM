import Equiv.Corr.Examples

/-!
# `Corr` on F6 corpus programs: pointer casts

As in `Equiv.Corr.Examples`: the Vellvm side is the dump of Vellvm's OCaml parser, the LLVM2Lean
side the elaborator's module of the same `.ll` file, and the kernel evaluates `corr?`.

* **Non-vacuity**: `Corr` holds of
  - `i2p.ll` (LLVM2Lean's fidelity corpus: `ptrtoint` of an `alloca` to `i64`, `inttoptr` back, a load
    through it),
  - `ptraddr.ll` (`ptrtoint` then `trunc`: the address itself is observed, D-0020),
  - `inttoptr.ll` (Vellvm's tests: `inttoptr` of constants, also from `i32`, and `ptrtoint` back).
* **Mutations** (one token of the LLVM2Lean text of `i2p.ll`, against the unchanged Vellvm program),
  refuted through `Corr.entryCode`: the integer width, a `bitcast` in place of `inttoptr`, the
  operand of `ptrtoint`.
-/

namespace Equiv.Corr.ExamplesF6

open Equiv.Corr

/-! ## Non-vacuity -/

def i2pV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/i2p.ll.v.ast"
def i2pM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/i2p.ll"

theorem corr_i2p : Corr i2pV i2pM := corr?_sound' (by decide +kernel)

def ptraddrV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll.v.ast"
def ptraddrM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/ptraddr.ll"

theorem corr_ptraddr : Corr ptraddrV ptraddrM := corr?_sound' (by decide +kernel)

def inttoptrV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/vellvm/tests/memory/inttoptr.ll.v.ast"
def inttoptrM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/vellvm/tests/memory/inttoptr.ll"

theorem corr_inttoptr : Corr inttoptrV inttoptrM := corr?_sound' (by decide +kernel)

/-! ## Mutation tests -/

/-- The unmutated text of `i2p.ll`, as a control for the mutants below. -/
def i2pText : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %p = alloca i32
  store i32 5, ptr %p
  %i = ptrtoint ptr %p to i64
  %q = inttoptr i64 %i to ptr
  %v = load i32, ptr %q
  ret i32 %v
}"

theorem corr_i2pText : Corr i2pV i2pText := corr?_sound' (by decide +kernel)

/-- `ptrtoint` to `i32` (and `inttoptr` from it): the types differ. -/
def mutWidth : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %p = alloca i32
  store i32 5, ptr %p
  %i = ptrtoint ptr %p to i32
  %q = inttoptr i32 %i to ptr
  %v = load i32, ptr %q
  ret i32 %v
}"

theorem not_corr_mutWidth : ¬ Corr i2pV mutWidth :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- `inttoptr` becomes a `bitcast` of the integer's source pointer. -/
def mutSwap : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %p = alloca i32
  store i32 5, ptr %p
  %i = ptrtoint ptr %p to i64
  %q = bitcast ptr %p to ptr
  %v = load i32, ptr %q
  ret i32 %v
}"

theorem not_corr_mutSwap : ¬ Corr i2pV mutSwap :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

/-- `ptrtoint` of another operand: `%p` becomes `null`. -/
def mutSrc : LLVM2Lean.IR.Module := ll_text% "define i32 @main() {
entry:
  %p = alloca i32
  store i32 5, ptr %p
  %i = ptrtoint ptr null to i64
  %q = inttoptr i64 %i to ptr
  %v = load i32, ptr %q
  ret i32 %v
}"

theorem not_corr_mutSrc : ¬ Corr i2pV mutSrc :=
  fun h => absurd (Corr.entryCode h) (by decide +kernel)

end Equiv.Corr.ExamplesF6
