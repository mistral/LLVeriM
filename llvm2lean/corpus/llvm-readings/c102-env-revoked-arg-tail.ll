; A revoked copy handed back: `@f` stores its `captures(none)` parameter in `main`'s private slot;
; after `@f` returned, `main` hands the copy to `@ext`. `-O2` marks that call `tail`
; (`c102-env-revoked-arg-tail.O2.ll`): TailCallElim reads a pointer loaded back after a `nocapture`
; use as not the `alloca`'s (`TailRecursionElimination.cpp:144-157`), so LLVM assumes `@ext`
; accesses nothing of `main`'s frame (LangRef c46feed:14193-14195). In the control `ctl` the
; parameter of `@fc` keeps its rights after the call, and the call stays plain. llubi stops at the
; external call.
; CLANG: no
; LangRef c46feed:3909-3917: an access through the copy after the return is UB, not the passing.
; Ours: passing it is defined, no legal `@ext` accesses it (`envCands`: `fromArgs` drops what
; `capturesRevoked` revokes); R68, the pair `env_revoked_arg` of `LLVM2Lean/Tests/IR/Sem/Pairs/`.
; ENTRIES: main ctl
declare void @ext(ptr captures(none))
define void @f(ptr captures(none) %p, ptr %slot) noinline {
  store ptr %p, ptr %slot
  ret void
}
define void @fc(ptr %p, ptr %slot) noinline {
  store ptr %p, ptr %slot
  ret void
}
define i32 @main() {
  %a = alloca i32
  %slot = alloca ptr
  store i32 1, ptr %a
  call void @f(ptr %a, ptr %slot)
  %q = load ptr, ptr %slot
  call void @ext(ptr %q)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @ctl() {
  %a = alloca i32
  %slot = alloca ptr
  store i32 1, ptr %a
  call void @fc(ptr %a, ptr %slot)
  %q = load ptr, ptr %slot
  call void @ext(ptr %q)
  %v = load i32, ptr %a
  ret i32 %v
}
