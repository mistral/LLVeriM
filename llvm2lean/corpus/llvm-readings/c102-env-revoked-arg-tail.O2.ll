; ModuleID = 'c102-env-revoked-arg-tail.ll'
source_filename = "c102-env-revoked-arg-tail.ll"

declare void @ext(ptr captures(none)) local_unnamed_addr

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write)
define void @f(ptr captures(none) %p, ptr nofree writeonly captures(none) initializes((0, 8)) %slot) local_unnamed_addr #0 {
  store ptr %p, ptr %slot, align 8
  ret void
}

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write)
define void @fc(ptr %p, ptr nofree writeonly captures(none) initializes((0, 8)) %slot) local_unnamed_addr #0 {
  store ptr %p, ptr %slot, align 8
  ret void
}

define i32 @main() local_unnamed_addr {
  %a = alloca i32, align 4
  %slot = alloca ptr, align 8
  store i32 1, ptr %a, align 4
  call void @f(ptr nonnull %a, ptr nonnull %slot)
  %q = load ptr, ptr %slot, align 8
  tail call void @ext(ptr %q)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define i32 @ctl() local_unnamed_addr {
  %a = alloca i32, align 4
  %slot = alloca ptr, align 8
  store i32 1, ptr %a, align 4
  call void @fc(ptr nonnull %a, ptr nonnull %slot)
  %q = load ptr, ptr %slot, align 8
  call void @ext(ptr %q)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: write) }
