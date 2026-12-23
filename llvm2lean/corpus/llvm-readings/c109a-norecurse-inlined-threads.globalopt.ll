; ModuleID = 'c109a-norecurse-inlined-threads.ll'
source_filename = "c109a-norecurse-inlined-threads.ll"

@G1 = internal unnamed_addr global i32 0
@G2 = internal global i32 0
@arrive = global i32 0
@res = local_unnamed_addr global i32 0

declare i32 @pthread_create(ptr, ptr, ptr, ptr) local_unnamed_addr

declare i32 @pthread_join(i64, ptr) local_unnamed_addr

define internal fastcc void @put(i32 %v) unnamed_addr {
  store atomic i32 %v, ptr @G1 seq_cst, align 4
  ret void
}

define internal fastcc i32 @get() unnamed_addr {
  %v = load atomic i32, ptr @G1 seq_cst, align 4
  ret i32 %v
}

define void @store_to(ptr %p, i32 %v) local_unnamed_addr {
  store atomic i32 %v, ptr %p seq_cst, align 4
  ret void
}

define i32 @load_from(ptr %p) local_unnamed_addr {
  %v = load atomic i32, ptr %p seq_cst, align 4
  ret i32 %v
}

; Function Attrs: noinline
define internal fastcc i32 @f(i32 %id) unnamed_addr #0 {
entry:
  call fastcc void @put(i32 %id)
  call void @store_to(ptr @G2, i32 %id)
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst, align 4
  br label %spin

spin:                                             ; preds = %spin, %entry
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin

go:                                               ; preds = %spin
  %v1 = call fastcc i32 @get()
  %v2 = call i32 @load_from(ptr @G2)
  %o1 = icmp eq i32 %v1, %id
  %o2 = icmp eq i32 %v2, %id
  %a = and i1 %o1, %o2
  %r = zext i1 %a to i32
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

attributes #0 = { noinline }
