; ModuleID = 'c109a-norecurse-inlined-threads.ll'
source_filename = "c109a-norecurse-inlined-threads.ll"

@arrive = global i32 0
@res = local_unnamed_addr global i32 0

declare i32 @pthread_create(ptr, ptr, ptr, ptr) local_unnamed_addr

declare i32 @pthread_join(i64, ptr) local_unnamed_addr

; Function Attrs: mustprogress norecurse nounwind willreturn
define void @store_to(ptr nofree captures(none) %p, i32 %v) local_unnamed_addr #0 {
  store atomic i32 %v, ptr %p seq_cst, align 4
  ret void
}

; Function Attrs: mustprogress norecurse nounwind willreturn
define i32 @load_from(ptr nofree captures(none) %p) local_unnamed_addr #0 {
  %v = load atomic i32, ptr %p seq_cst, align 4
  ret i32 %v
}

; Function Attrs: noinline norecurse nounwind
define internal fastcc range(i32 0, 2) i32 @f(i32 range(i32 1, 3) %id) unnamed_addr #1 {
entry:
  %old = atomicrmw add ptr @arrive, i32 1 seq_cst, align 4
  br label %spin

spin:                                             ; preds = %spin, %entry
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

attributes #0 = { mustprogress norecurse nounwind willreturn }
attributes #1 = { noinline norecurse nounwind }
attributes #2 = { norecurse nounwind }
