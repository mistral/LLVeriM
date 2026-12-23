; A callee that only writes its copy makes LLVM infer
; `memory(write, argmem: none)` for @f. The copy reads @g before @f writes it: poison (LangRef
; `memory`), not UB; @f never reads the copy's value, so main returns 0, as natively.
@g = global i64 5
define void @wcopy(ptr byval(i64) align 8 %c) memory(argmem: write) {
  store i64 1, ptr %c, align 8
  ret void
}
define void @f() memory(write, argmem: none) {
  call void @wcopy(ptr byval(i64) align 8 @g)
  ret void
}
define i32 @main() {
  call void @f()
  ret i32 0
}
