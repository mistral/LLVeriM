; `@f(ptr captures(none) %p)` stores `%p` in `@G` and returns; `main` stores 1 to its `alloca`,
; calls `@f`, then the external `@ext`, and loads the `alloca`. `-O2` folds the load to 1 across
; `@ext()` and drops the store (`c93-capnone-copy-ext.O2.ll`): LLVM reads `@ext` as unable to reach
; the `alloca` through the copy in `@G`. Without `captures(none)` the store and the load stay.
; CLANG: no
; LangRef c46feed:3909-3917: after the return, no access goes through a copy of a pointer whose
; provenance the call did not capture. Ours: such an access is UB (the revoked copy).
@G = global ptr null
declare void @ext()
define void @f(ptr captures(none) %p) noinline {
  store ptr %p, ptr @G
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  call void @ext()
  %v = load i32, ptr %a
  ret i32 %v
}
