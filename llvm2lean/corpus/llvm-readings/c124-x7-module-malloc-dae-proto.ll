; The reading "a module's own definition that a pass gives a C library function's prototype": the
; module defines `@malloc` as an internal function of two parameters, `(i64, i32)`, whose second is
; dead, and `main` calls it and zeroes the block. DeadArgElim removes the dead parameter, so the
; function is `ptr (i64)`, the library's prototype (`Transforms/IPO/DeadArgumentElimination.cpp`);
; TargetLibraryInfo recognises a function by its name and prototype, whatever its linkage
; (`TargetLibraryInfoImpl::getLibFunc`, `Analysis/TargetLibraryInfo.cpp`: 1191-1209), and InferFunctionAttrs
; gives it `allockind`, so DSE deletes the zeroing and the then-dead allocation
; (`isRemovableAlloc`, `Transforms/Utils/Local.cpp`: 439): under `deadargelim,inferattrs,dse` the
; module's own `malloc` is no longer called, and `main` returns 0 where the program returned 1
; (`c124-x7-module-malloc-dae-proto.deadargelim,inferattrs,dse.ll`); `-O2` keeps the call. llubi
; runs the input: exit 1. Ours: refused, `unsupported` at elaboration (X7): a definition under a C
; allocation name whose parameters contain the library's, in order (`Module.protoFits`), as
; ArgPromotion and DeadArgElim can make it the library's prototype.
; CLANG: no
; PASSES: deadargelim,inferattrs,dse
target triple = "x86_64-unknown-linux-gnu"

@flag = global i32 0
@len = global i64 0
@buf = global [8 x i8] zeroinitializer

declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)

define internal ptr @malloc(i64 %n, i32 %dead) noinline {
  store i64 %n, ptr @len
  store i32 1, ptr @flag
  ret ptr @buf
}

define i32 @main() {
  %m = call ptr @malloc(i64 8, i32 0)
  call void @llvm.memset.p0.i64(ptr %m, i8 0, i64 8, i1 false)
  %v = load i32, ptr @flag
  ret i32 %v
}
