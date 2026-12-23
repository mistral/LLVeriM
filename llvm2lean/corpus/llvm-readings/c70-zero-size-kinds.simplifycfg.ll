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
  %v = load {}, ptr %p, align 1
  ret i32 3
}

define i32 @freed_store() {
  %p = call ptr @freed()
  store {} zeroinitializer, ptr %p, align 1
  ret i32 3
}

define i32 @freed_memcpy() {
  %p = call ptr @freed()
  call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr @g, i64 0, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr @g, ptr %p, i64 0, i1 false)
  ret i32 3
}

define i32 @freed_memset() {
  %p = call ptr @freed()
  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 0, i1 false)
  ret i32 3
}

define i32 @frame_load() {
  %p = call ptr @frame()
  %v = load {}, ptr %p, align 1
  ret i32 3
}

define i32 @frame_store() {
  %p = call ptr @frame()
  store {} zeroinitializer, ptr %p, align 1
  ret i32 3
}

define i32 @frame_memset() {
  %p = call ptr @frame()
  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 0, i1 false)
  ret i32 3
}

define i32 @lt_load() {
  %a = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a)
  call void @llvm.lifetime.end.p0(ptr %a)
  %v = load {}, ptr %a, align 1
  ret i32 3
}

define i32 @lt_store() {
  %a = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a)
  call void @llvm.lifetime.end.p0(ptr %a)
  store {} zeroinitializer, ptr %a, align 1
  ret i32 3
}

define i32 @oob_load() {
  %p = getelementptr i8, ptr @g, i64 4096
  %v = load {}, ptr %p, align 1
  ret i32 3
}

define i32 @oob_store() {
  %p = getelementptr i8, ptr @g, i64 4096
  store {} zeroinitializer, ptr %p, align 1
  ret i32 3
}

define i32 @oob_memcpy() {
  %p = getelementptr i8, ptr @g, i64 4096
  call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr @g, i64 0, i1 false)
  ret i32 3
}

define i32 @oob_memset() {
  %p = getelementptr i8, ptr @g, i64 4096
  call void @llvm.memset.p0.i64(ptr %p, i8 0, i64 0, i1 false)
  ret i32 3
}

define i32 @ro_store() {
  store {} zeroinitializer, ptr @cg, align 1
  ret i32 3
}

define i32 @ro_memset() {
  call void @llvm.memset.p0.i64(ptr @cg, i8 0, i64 0, i1 false)
  ret i32 3
}

define i32 @ro_memcpy() {
  call void @llvm.memcpy.p0.p0.i64(ptr @cg, ptr @g, i64 0, i1 false)
  ret i32 3
}

; Function Attrs: noinline
define void @peek() #2 {
  %p = load ptr, ptr @gp, align 8
  %v = load {}, ptr %p, align 1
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
  %v = load {}, ptr @g, align 1
  store {} zeroinitializer, ptr @g, align 1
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
