; As `c77`, with a start routine `@toucher` that updates `@G` and that `@main` passes to
; `pthread_create` only when a local it stored 0 to is not 0. `@toucher`'s address is taken, so its
; update counts and `@G` is kept; a pass before GlobalOpt folds the branch and deletes the call,
; the first GlobalOpt deletes `@toucher`, and the GlobalOpt after the inliner localizes `@G`
; (`c112c-kept-use-dead-routine-threads.O2.ll`): `-O2` changes the exit code from 1 to 2.
; CLANG: yes
; LangRef c46feed:2520-2530 (`norecurse`), as `c76`. Ours: `unsupported`, as `c76`: the update is
; not anchored (R09); the static test of 0.4.0's first draft kept `@G`: defined, exit 1.
@G = internal global i32 0
@arrive = global i32 0
@res = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define internal ptr @toucher(ptr %x) {
  %u = atomicrmw add ptr @G, i32 1 seq_cst
  ret ptr null
}
define internal i32 @f(i32 %id) noinline {
entry:
  store atomic i32 %id, ptr @G seq_cst, align 4
  br label %arrive
arrive:
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst
  br label %spin
spin:
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin
go:
  %v = load atomic i32, ptr @G seq_cst, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}
define ptr @t2(ptr %x) {
  %r = call i32 @f(i32 2)
  store i32 %r, ptr @res
  ret ptr null
}
define i32 @main() {
entry:
  %t = alloca i64
  %u = alloca i64
  %z = alloca i32
  store i32 0, ptr %z, align 4
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r = call i32 @f(i32 1)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %zv = load i32, ptr %z, align 4
  %nz = icmp ne i32 %zv, 0
  br i1 %nz, label %start, label %done
start:
  %c2 = call i32 @pthread_create(ptr %u, ptr null, ptr @toucher, ptr null)
  br label %done
done:
  %r2 = load i32, ptr @res
  %s = add i32 %r, %r2
  ret i32 %s
}
