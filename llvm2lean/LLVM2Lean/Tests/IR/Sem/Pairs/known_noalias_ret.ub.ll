; Closed gap (row "noalias on a return value is dropped"; docs: readings of LangRef, "noalias
; results into storage the caller knows"): a noalias return value "acts like a system memory
; allocation function, returning a pointer to allocated storage disjoint from the storage for any
; other object accessible to the caller" (LangRef c46feed:1534-1538). @f returns @g, which the
; caller reads, so LLVM may forward @g's initial value past the store through %p, reading the call
; as a new object (isNoAliasCall). LLVM2Lean answers unsupported for every non-null result (with or
; without SemCfg.noaliasExact).
@g = global i32 0
define noalias ptr @f() {
  ret ptr @g
}
define i32 @main() {
  %p = call ptr @f()
  store i32 1, ptr %p
  %v = load i32, ptr @g
  ret i32 %v
}
