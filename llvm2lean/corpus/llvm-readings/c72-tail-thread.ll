; As `c01`, the caller's `alloca` read by a thread the `tail` callee starts and joins: BasicAA
; answers `NoModRef` for the `tail` call, which covers whatever the call does, and DSE deletes the
; caller's store (`c72-tail-thread.dse.ll`).
; CLANG: yes
; LangRef c46feed:14193: as `c01`. Ours (0.2.0): `unsupported` (another thread's load from a
; frame a `tail` call hides, `Bind/Guess.lean`); the reading this case supports: UB, as `c01`.
; PASSES: dse
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
@out = global i32 0
define ptr @reader(ptr %p) noinline {
  %v = load i32, ptr %p
  store i32 %v, ptr @out
  ret ptr null
}
define i32 @g(ptr %p) noinline {
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @reader, ptr %p)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %v = load i32, ptr @out
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32
  store i32 42, ptr %a
  %r = tail call i32 @g(ptr %a)
  ret i32 %r
}
