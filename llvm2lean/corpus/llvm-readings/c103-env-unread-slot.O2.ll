; ModuleID = 'c103-env-unread-slot.ll'
source_filename = "c103-env-unread-slot.ll"

; Function Attrs: memory(write, argmem: readwrite)
declare void @ext1(ptr writeonly) local_unnamed_addr #0

; Function Attrs: memory(write, argmem: readwrite)
declare void @ext1c(ptr) local_unnamed_addr #0

declare void @ext2(ptr readnone) local_unnamed_addr

declare void @ext2c(ptr) local_unnamed_addr

; Function Attrs: memory(readwrite, argmem: none)
declare void @ext3(ptr) local_unnamed_addr #1

; Function Attrs: memory(write)
define void @f1(ptr readonly captures(none) %p) local_unnamed_addr #2 {
  %slot = alloca ptr, align 8
  call void @ext1(ptr nonnull %slot)
  ret void
}

; Function Attrs: memory(write)
define void @f1c(ptr readonly %p) local_unnamed_addr #2 {
  %slot = alloca ptr, align 8
  store ptr %p, ptr %slot, align 8
  call void @ext1c(ptr nonnull %slot)
  ret void
}

define void @f2(ptr readonly captures(none) %p) local_unnamed_addr {
  %slot = alloca ptr, align 8
  call void @ext2(ptr nonnull %slot)
  ret void
}

define void @f2c(ptr readonly %p) local_unnamed_addr {
  %slot = alloca ptr, align 8
  store ptr %p, ptr %slot, align 8
  call void @ext2c(ptr nonnull %slot)
  ret void
}

define void @f3(ptr readonly captures(none) %p) local_unnamed_addr {
  %slot = alloca ptr, align 8
  call void @ext3(ptr nonnull %slot)
  ret void
}

; Function Attrs: memory(write)
define noundef i32 @w1() local_unnamed_addr #2 {
  %slot.i = alloca ptr, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %slot.i)
  call void @ext1(ptr nonnull %slot.i)
  call void @llvm.lifetime.end.p0(ptr nonnull %slot.i)
  ret i32 1
}

; Function Attrs: memory(write)
define i32 @w1c() local_unnamed_addr #2 {
  %slot.i = alloca ptr, align 8
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %slot.i)
  store ptr %a, ptr %slot.i, align 8
  call void @ext1c(ptr nonnull %slot.i)
  call void @llvm.lifetime.end.p0(ptr nonnull %slot.i)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define noundef i32 @w2() local_unnamed_addr {
  %slot.i = alloca ptr, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %slot.i)
  call void @ext2(ptr nonnull %slot.i)
  call void @llvm.lifetime.end.p0(ptr nonnull %slot.i)
  ret i32 1
}

define i32 @w2c() local_unnamed_addr {
  %slot.i = alloca ptr, align 8
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %slot.i)
  store ptr %a, ptr %slot.i, align 8
  call void @ext2c(ptr nonnull %slot.i)
  call void @llvm.lifetime.end.p0(ptr nonnull %slot.i)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

define noundef i32 @w3() local_unnamed_addr {
  %slot.i = alloca ptr, align 8
  call void @llvm.lifetime.start.p0(ptr nonnull %slot.i)
  call void @ext3(ptr nonnull %slot.i)
  call void @llvm.lifetime.end.p0(ptr nonnull %slot.i)
  ret i32 1
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none)
define noundef i32 @main() local_unnamed_addr #3 {
  ret i32 0
}

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #4

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #4

attributes #0 = { memory(write, argmem: readwrite) }
attributes #1 = { memory(readwrite, argmem: none) }
attributes #2 = { memory(write) }
attributes #3 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) }
attributes #4 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
