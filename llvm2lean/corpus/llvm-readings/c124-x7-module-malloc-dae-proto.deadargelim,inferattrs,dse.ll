; ModuleID = 'c124-x7-module-malloc-dae-proto.ll'
source_filename = "c124-x7-module-malloc-dae-proto.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

@flag = global i32 0
@len = global i64 0
@buf = global [8 x i8] zeroinitializer

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: write)
declare void @llvm.memset.p0.i64(ptr writeonly captures(none), i8, i64, i1 immarg) #0

; Function Attrs: noinline
define internal ptr @malloc(i64 %n) #1 {
  store i64 %n, ptr @len, align 8
  store i32 1, ptr @flag, align 4
  ret ptr @buf
}

define i32 @main() {
  %v = load i32, ptr @flag, align 4
  ret i32 %v
}

; Function Attrs: nofree nounwind willreturn allockind("alloc,zeroed") allocsize(0,1) memory(inaccessiblemem: readwrite, errnomem: write)
declare noalias noundef ptr @calloc(i64 noundef, i64 noundef) #2

attributes #0 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: write) }
attributes #1 = { noinline }
attributes #2 = { nofree nounwind willreturn allockind("alloc,zeroed") allocsize(0,1) memory(inaccessiblemem: readwrite, errnomem: write) "alloc-family"="malloc" }
