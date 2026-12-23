; As `c76` without any `norecurse` written: FunctionAttrs infers `norecurse` for `@f` (it calls
; nothing), and GlobalOpt then localizes the global as in `c76` (`c77-norecurse-inferred-threads.O2.ll`):
; `-O2` changes the exit code of a program with no data race and no attribute, from 1 to 2.
; CLANG: yes
; LangRef c46feed:2520-2530 (`norecurse`), as `c76`. Ours: `unsupported`, as `c76`; 0.2.0: defined,
; exit 1.
@G = internal global i32 0
@arrive = global i32 0
@res = global i32 0
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @pthread_join(i64, ptr)
define internal i32 @f(i32 %id) noinline {
entry:
  store atomic i32 %id, ptr @G seq_cst, align 4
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
  %t = alloca i64
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r = call i32 @f(i32 1)
  %id = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res
  %s = add i32 %r, %r2
  ret i32 %s
}
