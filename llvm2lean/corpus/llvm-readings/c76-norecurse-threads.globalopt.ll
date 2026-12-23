; ModuleID = 'c76-norecurse-threads.ll'
source_filename = "c76-norecurse-threads.ll"

@arrive = global i32 0
@res = local_unnamed_addr global i32 0

declare i32 @pthread_create(ptr, ptr, ptr, ptr) local_unnamed_addr

declare i32 @pthread_join(i64, ptr) local_unnamed_addr

; Function Attrs: noinline norecurse
define internal fastcc i32 @f(i32 %id) unnamed_addr #0 {
entry:
  %G = alloca i32, align 4
  store i32 0, ptr %G, align 4
  store atomic i32 %id, ptr %G seq_cst, align 4
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst, align 4
  br label %spin

spin:                                             ; preds = %spin, %entry
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin

go:                                               ; preds = %spin
  %v = load atomic i32, ptr %G seq_cst, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}

define ptr @t2(ptr %x) {
  %r = call fastcc i32 @f(i32 2)
  store i32 %r, ptr @res, align 4
  ret ptr null
}

define i32 @main() local_unnamed_addr {
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr %t, ptr null, ptr @t2, ptr null)
  %r = call fastcc i32 @f(i32 1)
  %id = load i64, ptr %t, align 4
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res, align 4
  %s = add i32 %r, %r2
  ret i32 %s
}

attributes #0 = { noinline norecurse }
