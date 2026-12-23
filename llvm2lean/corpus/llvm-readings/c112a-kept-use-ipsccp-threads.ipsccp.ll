; ModuleID = 'c112a-kept-use-ipsccp-threads.ll'
source_filename = "c112a-kept-use-ipsccp-threads.ll"

@G = internal global i32 0
@arrive = global i32 0
@res = global i32 0

declare i32 @pthread_create(ptr, ptr, ptr, ptr)

declare i32 @pthread_join(i64, ptr)

declare i32 @pthread_mutex_unlock(ptr)

; Function Attrs: noinline
define internal range(i32 0, 2) i32 @f(i32 range(i32 1, 3) %id, i1 %flag) #0 {
entry:
  store atomic i32 %id, ptr @G seq_cst, align 4
  br label %arrive

arrive:                                           ; preds = %entry
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst, align 4
  br label %spin

spin:                                             ; preds = %spin, %arrive
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin

go:                                               ; preds = %spin
  %v = load atomic i32, ptr @G seq_cst, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}

define ptr @t2(ptr %x) {
  %r = call i32 @f(i32 2, i1 false)
  store i32 %r, ptr @res, align 4
  ret ptr null
}

define i32 @main() {
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r = call i32 @f(i32 1, i1 false)
  %id = load i64, ptr %t, align 4
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res, align 4
  %s = add i32 %r, %r2
  ret i32 %s
}

attributes #0 = { noinline }
