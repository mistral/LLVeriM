; As `c72`, the `tail` callee a declaration: `@f`'s `tail` calls of `pthread_create` and
; `pthread_join` hide its frame while the thread they start reads its `alloca`. BasicAA answers
; `NoModRef` for a `tail` call whatever the callee, and DSE deletes the caller's store
; (`c98-tail-decl-thread.dse.ll`); without `tail` it keeps it.
; LangRef c46feed:14193: as `c01`. Ours (0.3.0): UB over the whole memory; `unsupported` over the
; guessing heap (a `tail` call of a declaration in a module that spawns, from a frame with stack
; objects, while another thread may run: here `pthread_create` may start one, `Module.declMayStart`;
; `tailDeclWhy`, `IR/Concurrency/Thread.lean`);
; the reading this case supports: UB, as `c72` (an open item: the guessing heap logs no hide for a
; declaration).
; PASSES: dse
@tid = global i64 0
@out = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define ptr @reader(ptr %p) noinline {
  %v = load i32, ptr %p
  store i32 %v, ptr @out
  ret ptr null
}
define i32 @f() noinline {
  %a = alloca i32
  store i32 42, ptr %a
  %c = tail call i32 @pthread_create(ptr @tid, ptr null, ptr @reader, ptr %a)
  %id = load i64, ptr @tid
  %j = tail call i32 @pthread_join(i64 %id, ptr null)
  %v = load i32, ptr @out
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f()
  ret i32 %r
}
