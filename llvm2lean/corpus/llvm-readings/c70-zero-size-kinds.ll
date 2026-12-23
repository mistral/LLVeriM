; Zero-byte accesses through each kind of bad pointer, one entry function each (llubi runs each
; with `--entry-function`; `main` returns 0): a `{}` load, a `{}` store, `llvm.memcpy` and
; `llvm.memset` of length 0 (each entry returns 3), through a freed heap block (`freed_*`), an `alloca` of a frame that
; returned (`frame_*`), an `alloca` after `llvm.lifetime.end` (`lt_*`), a pointer 4096 bytes past a
; 4-byte global (`oob_*`), a constant global (`ro_*`), a caller's `alloca` read by a `tail`
; callee (`tail_load`), and a `memory(none)` function's global (`nomodref`). InstCombine deletes
; every zero-byte access (`c70-zero-size-kinds.instcombine.ll`); SimplifyCFG keeps them
; (`c70-zero-size-kinds.simplifycfg.ll`); no pass folds their path.
; ENTRIES: freed_load freed_store freed_memcpy freed_memset frame_load frame_store frame_memset lt_load lt_store oob_load oob_store oob_memcpy oob_memset ro_store ro_memset ro_memcpy tail_load nomodref
; CLANG: no
; LangRef c46feed: a zero-size access names no byte; whether such an access through these pointers
; is UB is not stated. Ours (0.2.0): `unsupported` (`Mem.check`); the reading this case supports:
; llubi's, per entry.
; PASSES: instcombine simplifycfg
@g = global i32 0
@cg = constant i32 5
@gp = global ptr null
declare ptr @malloc(i64)
declare void @free(ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
define ptr @freed() noinline {
  %m = call ptr @malloc(i64 4)
  call void @free(ptr %m)
  ret ptr %m
}
define ptr @frame() noinline {
  %a = alloca i32, align 4
  ret ptr %a
}
define i32 @freed_load() {
  %p = call ptr @freed()
  %v = load {}, ptr %p
  ret i32 3
}
define i32 @freed_store() {
  %p = call ptr @freed()
  store {} zeroinitializer, ptr %p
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
  %v = load {}, ptr %p
  ret i32 3
}
define i32 @frame_store() {
  %p = call ptr @frame()
  store {} zeroinitializer, ptr %p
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
  %v = load {}, ptr %a
  ret i32 3
}
define i32 @lt_store() {
  %a = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a)
  call void @llvm.lifetime.end.p0(ptr %a)
  store {} zeroinitializer, ptr %a
  ret i32 3
}
define i32 @oob_load() {
  %p = getelementptr i8, ptr @g, i64 4096
  %v = load {}, ptr %p
  ret i32 3
}
define i32 @oob_store() {
  %p = getelementptr i8, ptr @g, i64 4096
  store {} zeroinitializer, ptr %p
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
  store {} zeroinitializer, ptr @cg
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
define void @peek() noinline {
  %p = load ptr, ptr @gp
  %v = load {}, ptr %p
  ret void
}
define i32 @tail_load() {
  %a = alloca i32, align 4
  store ptr %a, ptr @gp
  tail call void @peek()
  ret i32 3
}
define void @nm() noinline memory(none) {
  %v = load {}, ptr @g
  store {} zeroinitializer, ptr @g
  ret void
}
define i32 @nomodref() {
  call void @nm()
  ret i32 3
}
define i32 @main() {
  ret i32 0
}
