; ModuleID = 'c70-zero-size-kinds.ll'
source_filename = "c70-zero-size-kinds.ll"

@g = global i32 0
@cg = constant i32 5
@gp = global ptr null

declare ptr @malloc(i64)

declare void @free(ptr)

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg) #0

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #1

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #0

; Function Attrs: nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #0

; Function Attrs: noinline
define ptr @freed() #2 {
  %m = call ptr @malloc(i64 4)
  call void @free(ptr %m)
  ret ptr %m
}

; Function Attrs: noinline
define ptr @frame() #2 {
  %a = alloca i32, align 4
  ret ptr %a
}

define i32 @freed_load() {
  %p = call ptr @freed()
  ret i32 3
}

define i32 @freed_store() {
  %p = call ptr @freed()
  ret i32 3
}

define i32 @freed_memcpy() {
  %p = call ptr @freed()
  ret i32 3
}

define i32 @freed_memset() {
  %p = call ptr @freed()
  ret i32 3
}

define i32 @frame_load() {
  %p = call ptr @frame()
  ret i32 3
}

define i32 @frame_store() {
  %p = call ptr @frame()
  ret i32 3
}

define i32 @frame_memset() {
  %p = call ptr @frame()
  ret i32 3
}

define i32 @lt_load() {
  ret i32 3
}

define i32 @lt_store() {
  ret i32 3
}

define i32 @oob_load() {
  ret i32 3
}

define i32 @oob_store() {
  ret i32 3
}

define i32 @oob_memcpy() {
  ret i32 3
}

define i32 @oob_memset() {
  ret i32 3
}

define i32 @ro_store() {
  ret i32 3
}

define i32 @ro_memset() {
  ret i32 3
}

define i32 @ro_memcpy() {
  ret i32 3
}

; Function Attrs: noinline
define void @peek() #2 {
  ret void
}

define i32 @tail_load() {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp, align 8
  tail call void @peek()
  ret i32 3
}

; Function Attrs: noinline memory(none)
define void @nm() #3 {
  ret void
}

define i32 @nomodref() {
  call void @nm()
  ret i32 3
}

define i32 @main() {
  ret i32 0
}

attributes #0 = { nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #1 = { nocallback nofree nosync nounwind willreturn memory(argmem: write) }
attributes #2 = { noinline }
attributes #3 = { noinline memory(none) }
