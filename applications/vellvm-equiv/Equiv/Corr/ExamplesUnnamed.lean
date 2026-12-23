import Equiv.Corr.Examples

/-!
# `Corr` with `unnamed_addr` definitions

`m.unnamedFns` is related to the definitions whose prototype carries `unnamed_addr` or
`local_unnamed_addr` (`unnamedFnIds`), in definition order, as the elaborator builds it. Vellvm keeps
the annotation and gives it no meaning; LLVM2Lean makes such a function's address unobservable.
Corr claims nothing about that: it relates the annotation as written (P3 decides what it changes).
Like the elaborator's `unnamedFns` (`fn.sym.unnamedAddr.isSome`), the relation does not tell
`unnamed_addr` from `local_unnamed_addr`.

No corpus program reaches `Corr` with only `unnamed_addr` in its way (all of them also carry function
attributes), so the examples are `recurse.ll` with `@f` annotated: the
Vellvm side is the dump of `recurse.ll` with `ANN_unnamed_addr Unnamed_addr` added to `@f`'s
prototype (exactly what Vellvm's parser adds for `define i32 @f(i32 %n) unnamed_addr`).

* **Non-vacuity**: `Corr` holds of the annotated pair, with `local_unnamed_addr` too.
* **Mutations**, refuted through `Corr.unnamedFns`: the annotation on one side only (either side),
  and the annotation moved to `@main`.
-/

namespace Equiv.Corr.ExamplesUnnamed

open Equiv.Corr Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes

/-- Add an annotation to the prototype of the definition named `f`. -/
def annotate (f : String) (a : annotation dtyp) (p : VProg) : VProg :=
  { p with m_definitions := p.m_definitions.map fun d =>
      if d.df_prototype.dc_name = .Name (string.ofString f) then
        { d with df_prototype := { d.df_prototype with
            dc_annotations := d.df_prototype.dc_annotations ++ [a] } }
      else d }

def recurseUV : VProg := annotate "f" (.ANN_unnamed_addr .Unnamed_addr) Examples.recurseV
def recurseLUV : VProg := annotate "f" (.ANN_unnamed_addr .Local_Unnamed_addr) Examples.recurseV

/-- `recurse.ll` with `@f` `unnamed_addr`. -/
def recurseUM : LLVM2Lean.IR.Module := ll_text% "define i32 @f(i32 %n) unnamed_addr {
  %c = icmp eq i32 %n, 0
  br i1 %c, label %z, label %s
z:
  ret i32 0
s:
  %m = sub i32 %n, 1
  %r = call i32 @f(i32 %m)
  %r1 = add i32 %r, 1
  ret i32 %r1
}
define i32 @main() {
  %r = call i32 @f(i32 1000)
  %t = and i32 %r, 255
  ret i32 %t
}"

/-- `recurse.ll` with `@f` `local_unnamed_addr`. -/
def recurseLUM : LLVM2Lean.IR.Module := ll_text% "define i32 @f(i32 %n) local_unnamed_addr {
  %c = icmp eq i32 %n, 0
  br i1 %c, label %z, label %s
z:
  ret i32 0
s:
  %m = sub i32 %n, 1
  %r = call i32 @f(i32 %m)
  %r1 = add i32 %r, 1
  ret i32 %r1
}
define i32 @main() {
  %r = call i32 @f(i32 1000)
  %t = and i32 %r, 255
  ret i32 %t
}"

example : recurseUM.unnamedFns = [0] := by decide +kernel

/-! ## Non-vacuity -/

theorem corr_recurseU : Corr recurseUV recurseUM := corr?_sound' (by decide +kernel)
theorem corr_recurseLU : Corr recurseLUV recurseLUM := corr?_sound' (by decide +kernel)

/-! ## Mutation tests -/

/-- The annotation only on LLVM2Lean's side. -/
theorem not_corr_onlyM : ¬ Corr Examples.recurseV recurseUM :=
  fun h => absurd h.unnamedFns (by decide +kernel)

/-- The annotation only on Vellvm's side. -/
theorem not_corr_onlyV : ¬ Corr recurseUV Examples.recurseM :=
  fun h => absurd h.unnamedFns (by decide +kernel)

/-- The annotation moved to `@main` on LLVM2Lean's side. -/
def mutMain : LLVM2Lean.IR.Module := ll_text% "define i32 @f(i32 %n) {
  %c = icmp eq i32 %n, 0
  br i1 %c, label %z, label %s
z:
  ret i32 0
s:
  %m = sub i32 %n, 1
  %r = call i32 @f(i32 %m)
  %r1 = add i32 %r, 1
  ret i32 %r1
}
define i32 @main() unnamed_addr {
  %r = call i32 @f(i32 1000)
  %t = and i32 %r, 255
  ret i32 %t
}"

theorem not_corr_mutMain : ¬ Corr recurseUV mutMain :=
  fun h => absurd h.unnamedFns (by decide +kernel)

end Equiv.Corr.ExamplesUnnamed
