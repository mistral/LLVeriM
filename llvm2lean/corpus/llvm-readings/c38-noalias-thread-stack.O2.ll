; ModuleID = 'c38-noalias-thread-stack.ll'
source_filename = "c38-noalias-thread-stack.ll"

@gp = local_unnamed_addr global ptr null
@done = local_unnamed_addr global i32 0

declare i32 @pthread_create(ptr, ptr, ptr, ptr) local_unnamed_addr

declare i32 @pthread_join(i64, ptr) local_unnamed_addr

; Function Attrs: norecurse nounwind
define noalias noundef ptr @worker(ptr nofree readnone captures(none) %arg) #0 {
entry:
  %a = alloca i32, align 4
  store i32 0, ptr %a, align 4
  store atomic ptr %a, ptr @gp release, align 8
  br label %wait

wait:                                             ; preds = %wait, %entry
  %d = load atomic i32, ptr @done acquire, align 4
  %z = icmp eq i32 %d, 0
  br i1 %z, label %wait, label %out

out:                                              ; preds = %wait
  ret ptr null
}

; Function Attrs: mustprogress noinline norecurse nounwind willreturn
define noalias ptr @f() local_unnamed_addr #1 {
  %r = load atomic ptr, ptr @gp acquire, align 8
  ret ptr %r
}

define noundef i32 @main() local_unnamed_addr {
entry:
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr nonnull %t, ptr null, ptr nonnull @worker, ptr null)
  br label %spin

spin:                                             ; preds = %spin, %entry
  %q = load atomic ptr, ptr @gp acquire, align 8
  %n = icmp eq ptr %q, null
  br i1 %n, label %spin, label %go

go:                                               ; preds = %spin
  %p = call ptr @f()
  store i32 1, ptr %q, align 4
  store i32 2, ptr %p, align 4
  store atomic i32 1, ptr @done release, align 4
  %tid = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %tid, ptr null)
  ret i32 1
}

attributes #0 = { norecurse nounwind }
attributes #1 = { mustprogress noinline norecurse nounwind willreturn }
