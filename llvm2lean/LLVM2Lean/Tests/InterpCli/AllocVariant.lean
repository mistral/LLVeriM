import Interp

/-!
# The assumptions report of a module that names a zeroed variant

A module whose functions or call sites carry `"alloc-variant-zeroed"` with a value is accepted,
and `llvm2lean-run --assumptions` lists the named assumption `alloc-variant-zeroed` with the
variants it names (`Elab.zeroedVariants`, `allocVariantZeroedNote`); a module without the
attribute does not list it. A module that defines a variant it names is refused
(`Elab.checkZeroedVariants`).
-/

namespace LLVM2Lean.Tests.InterpCli.AllocVariant

open LLVM2Lean LLVM2Lean.Interp

/-- The assumptions report of `src`, rendered. -/
def report (src : String) : String := (assumptions "t.ll" src.toUTF8).render

/-- `s` contains `frag`. -/
def has (s frag : String) : Bool := (s.splitOn frag).length > 1

/-- Rust's pattern: an allocator whose declaration names its zeroed variant, and a call whose
result is zeroed by a `memset`. -/
def rustSrc : String := "
declare ptr @__rust_alloc(i64, i64) \"alloc-variant-zeroed\"=\"__rust_alloc_zeroed\"
declare ptr @__rust_alloc_zeroed(i64, i64) allockind(\"alloc,zeroed\")
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define ptr @f() {
  %p = call ptr @__rust_alloc(i64 16, i64 8)
  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 16, i1 false)
  ret ptr %p
}
"

#guard has (report rustSrc) "\"verdict\": \"ok\""
#guard has (report rustSrc) "\"alloc-variant-zeroed\": \"a function that"
#guard has (report rustSrc) "Named here: __rust_alloc_zeroed"

/-- The same module, with the variant defined in it as an alias. -/
def definedSrc : String := rustSrc.replace
  "declare ptr @__rust_alloc_zeroed(i64, i64) allockind(\"alloc,zeroed\")"
  "define ptr @zeroed(i64 %n, i64 %a) {\n  ret ptr null\n}\n\
  @__rust_alloc_zeroed = alias ptr (i64, i64), ptr @zeroed"

#guard has (report definedSrc) "\"verdict\": \"unsupported\""
#guard has (report definedSrc) "the module defines @__rust_alloc_zeroed"

/-- A module without the attribute: the label is not listed. -/
def plainSrc : String := rustSrc.replace " \"alloc-variant-zeroed\"=\"__rust_alloc_zeroed\"" ""

#guard has (report plainSrc) "\"verdict\": \"ok\""
#guard !has (report plainSrc) "alloc-variant-zeroed"

end LLVM2Lean.Tests.InterpCli.AllocVariant
