; An environment step that may not read where a pointer is never gets it: `@f` stores its argument
; to `@G`, calls `@k` (`nounwind`, `memory(inaccessiblemem: readwrite)`), then overwrites `@G` with
; null before calling `@ext`. DSE deletes the first store (`c101-env-keep-unread.dse.ll`): it reads
; a call that only accesses inaccessible memory as no read of `@G`
; (`DeadStoreElimination.cpp:1607-1609`), so `@k` cannot have taken the pointer from there. In the
; control `@fr` the keeper `@kr` may also read other memory, and the store stays. llubi stops at the
; first external call.
; CLANG: no
; LangRef c46feed:2348-2351, 2363-2366: `@k`'s right covers inaccessible memory only, not `@G`.
; Ours, for an environment whose `@ext` writes into the caller's `alloca` through the kept pointer:
; `unsupported` from `main` (`@k` never got `%p`, `envMayLoad`), UB from `ctl` (`@kr` got it: a
; store through the `readonly` parameter); R67, the test `keepUnread` of
; `LLVM2Lean/Tests/IR/Sem/Pairs/Env.lean`.
; ENTRIES: main ctl
; PASSES: dse
@G = global ptr null
declare void @k() nounwind memory(inaccessiblemem: readwrite)
declare void @kr() nounwind memory(read, inaccessiblemem: readwrite)
declare void @ext()
define void @f(ptr readonly %p) {
  store ptr %p, ptr @G
  call void @k()
  store ptr null, ptr @G
  call void @ext()
  ret void
}
define void @fr(ptr readonly %p) {
  store ptr %p, ptr @G
  call void @kr()
  store ptr null, ptr @G
  call void @ext()
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @ctl() {
  %a = alloca i32
  store i32 1, ptr %a
  call void @fr(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
