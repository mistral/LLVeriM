import Equiv.Corr.Examples
import Equiv.Corr.FragmentF2

/-!
# The prototypes of `puts` and `putchar` declarations

Vellvm's lowered declarations have `dc_type = DTYPE_Pointer` (`convert_types`), so `DeclRel` cannot
compare a declaration's type with Vellvm's. `heapDeclOk` instead pins the declarations named
`malloc`, `free`, `puts` and `putchar` (`pinnedFn?`) to LLVM2Lean's built-in at its C prototype
(`Decl.builtin?`). Consumers (`decls_noVarargs_of_libDecls`, `Corr.decl_builtin`): F4's library glue.

* **Instance**: `Corr` holds of `putscall.ll` (LLVM2Lean's stage-0 corpus: `declare i32 @puts(ptr)`
  and a call), and its `puts` declaration is the built-in `.puts` (`putscall_builtin`).
* **Mutations** of the LLVM2Lean text, against the unchanged Vellvm program, refuted through
  `Corr.symbols`: `puts` made variadic (`i32 @puts(ptr, ...)`), which `Corr` accepted before this
  task when the declaration is not called (`uncalled_variadic_puts`, checked by `corr?` on the
  old check `oldHeapDeclOk`); and `putchar` at `i64`, uncalled.
-/

namespace Equiv.Corr.ExamplesDeclType

open Equiv.Corr

/-! ## Instance -/

def putsV : VProg :=
  vellvm_prog% "data/vellvm-ocaml/third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll.v.ast"
def putsM : LLVM2Lean.IR.Module :=
  ll_file% "third_party/llvm2lean/corpus/stage0/fidelity/putscall.ll"

theorem corr_puts : Corr putsV putsM := corr?_sound' (by decide +kernel)

/-- The declaration of `puts` is LLVM2Lean's built-in, through `Corr` alone. -/
theorem putscall_builtin : ∀ dc, putsM.decls[0]? = some dc → dc.builtin? = some .puts := by
  intro dc hd
  have hn : putsM.decls[0]?.map (·.name) = some "puts" := by decide +kernel
  rw [hd] at hn
  have hn : dc.name = "puts" := Option.some.inj hn
  exact Corr.decl_builtin corr_puts hd (by rw [hn]; decide +kernel)

/-! ## Mutations -/

/-- `putscall.ll` with `puts` declared and called variadic. -/
def mutPutsVa : LLVM2Lean.IR.Module := ll_text% "@s = private constant [3 x i8] c\"hi\\00\"
declare i32 @puts(ptr, ...)
define i32 @main() {
  %r = call i32 (ptr, ...) @puts(ptr @s)
  ret i32 0
}"

theorem not_corr_mutPutsVa : ¬ Corr putsV mutPutsVa :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

/-- A program that declares, and does not call, `puts` and `putchar`. -/
def uncalledV : VProg := vellvm_prog% "data/decltype/uncalled.ll.v.ast"
def uncalledM : LLVM2Lean.IR.Module := ll_file% "data/decltype/uncalled.ll"

theorem corr_uncalled : Corr uncalledV uncalledM := corr?_sound' (by decide +kernel)

/-- Its `puts` made variadic. -/
def mutUncalledVa : LLVM2Lean.IR.Module := ll_text% "declare i32 @puts(ptr, ...)
declare i32 @putchar(i32)
define i32 @main() {
  ret i32 0
}"

/-- Its `putchar` at `i64`. -/
def mutUncalledI64 : LLVM2Lean.IR.Module := ll_text% "declare i32 @puts(ptr)
declare i32 @putchar(i64)
define i32 @main() {
  ret i32 0
}"

theorem not_corr_mutUncalledVa : ¬ Corr uncalledV mutUncalledVa :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

theorem not_corr_mutUncalledI64 : ¬ Corr uncalledV mutUncalledI64 :=
  fun h => absurd (Corr.symbols h) (by decide +kernel)

/-- The previous check accepted the variadic
`puts`, so the mutation is caught by the widening and not by another conjunct. -/
def oldHeapDeclOk (dc : LLVM2Lean.IR.Decl) : Bool :=
  match heapFn? (string.ofString dc.name) with
  | some f => decide (dc.builtin? = some f)
  | none => true

theorem uncalled_variadic_puts :
    (mutUncalledVa.decls.toList.all oldHeapDeclOk) = true ∧
    (mutUncalledVa.decls.toList.all heapDeclOk) = false := by decide +kernel

end Equiv.Corr.ExamplesDeclType
