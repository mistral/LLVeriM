; ModuleID = 'c72-tail-thread.ll'
source_filename = "c72-tail-thread.ll"

@out = local_unnamed_addr global i32 0

declare i32 @pthread_create(ptr, ptr, ptr, ptr) local_unnamed_addr

declare i32 @pthread_join(i64, ptr) local_unnamed_addr

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: read, inaccessiblemem: none, target_mem: none)
define noalias noundef ptr @reader(ptr nofree readonly captures(none) %p) #0 {
  %v = load i32, ptr %p, align 4
  store i32 %v, ptr @out, align 4
  ret ptr null
}

; Function Attrs: noinline
define i32 @g(ptr %p) local_unnamed_addr #1 {
  %t = alloca i64, align 8
  %c = call i32 @pthread_create(ptr nonnull %t, ptr null, ptr nonnull @reader, ptr %p)
  %id = load i64, ptr %t, align 8
  %j = call i32 @pthread_join(i64 %id, ptr null)
  %v = load i32, ptr @out, align 4
  ret i32 %v
}

define i32 @main() local_unnamed_addr {
  %a = alloca i32, align 4
  %r = tail call i32 @g(ptr nonnull %a)
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: read, inaccessiblemem: none, target_mem: none) }
attributes #1 = { noinline }
