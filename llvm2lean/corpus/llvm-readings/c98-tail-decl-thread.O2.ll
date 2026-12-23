; ModuleID = 'c98-tail-decl-thread.ll'
source_filename = "c98-tail-decl-thread.ll"

@tid = global i64 0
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
define i32 @f() local_unnamed_addr #1 {
  %a = alloca i32, align 4
  %c = tail call i32 @pthread_create(ptr nonnull @tid, ptr null, ptr nonnull @reader, ptr nonnull %a)
  %id = load i64, ptr @tid, align 8
  %j = tail call i32 @pthread_join(i64 %id, ptr null)
  %v = load i32, ptr @out, align 4
  ret i32 %v
}

define i32 @main() local_unnamed_addr {
  %r = tail call i32 @f()
  ret i32 %r
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(write, argmem: read, inaccessiblemem: none, target_mem: none) }
attributes #1 = { noinline }
