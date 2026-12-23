; ModuleID = 'c112b-kept-use-noreturn-threads.ll'
source_filename = "c112b-kept-use-noreturn-threads.ll"

@arrive = global i32 0
@res = local_unnamed_addr global i32 0
@ext = local_unnamed_addr global i32 0

declare i32 @pthread_create(ptr, ptr, ptr, ptr) local_unnamed_addr

declare i32 @pthread_join(i64, ptr) local_unnamed_addr

; Function Attrs: nofree noinline norecurse noreturn nosync nounwind memory(none)
define internal fastcc void @stop() unnamed_addr #0 {
entry:
  br label %loop

loop:                                             ; preds = %loop, %entry
  br label %loop
}

; Function Attrs: noinline norecurse nounwind
define internal fastcc range(i32 0, 2) i32 @f(i32 range(i32 1, 3) %id) unnamed_addr #1 {
entry:
  %e = load i32, ptr @ext, align 4
  %c.not = icmp eq i32 %e, 0
  br i1 %c.not, label %arrive, label %stuck

stuck:                                            ; preds = %entry
  tail call fastcc void @stop()
  unreachable

arrive:                                           ; preds = %entry
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst, align 4
  br label %spin

spin:                                             ; preds = %spin, %arrive
  %n = load atomic i32, ptr @arrive seq_cst, align 4
  %done = icmp eq i32 %n, 2
  br i1 %done, label %go, label %spin

go:                                               ; preds = %spin
  ret i32 1
}

; Function Attrs: norecurse nounwind
define noalias noundef ptr @t2(ptr nofree readnone captures(none) %x) #2 {
  %r = tail call fastcc i32 @f(i32 2)
  store i32 %r, ptr @res, align 4
  ret ptr null
}

define i32 @main() local_unnamed_addr {
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr nonnull %t, ptr null, ptr nonnull @t2, ptr null)
  %r = call fastcc i32 @f(i32 1)
  %id = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %r2 = load i32, ptr @res, align 4
  %s = add i32 %r2, %r
  ret i32 %s
}

attributes #0 = { nofree noinline norecurse noreturn nosync nounwind memory(none) }
attributes #1 = { noinline norecurse nounwind }
attributes #2 = { norecurse nounwind }
