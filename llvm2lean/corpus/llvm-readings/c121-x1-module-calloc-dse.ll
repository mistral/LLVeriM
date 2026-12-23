; The reading "a module's own `calloc` that a pass calls": the module defines `@calloc` (the library's
; prototype, `ptr (i64, i64)`) and `main` calls `malloc` and zeroes the block with `llvm.memset`
; (64 bytes: InstCombine turns a smaller one into a store first). Once InferFunctionAttrs gives
; `malloc` `allockind("alloc,uninitialized")`, DSE folds the pair into one call of `calloc`
; (`DSEState::tryFoldIntoCalloc`, `Transforms/Scalar/DeadStoreElimination.cpp`: 2267-2362, which
; emits it with `emitCalloc`: `Transforms/Utils/BuildLibCalls.cpp`, `emitLibCall`, a call by the
; library's name, with the library's attributes written onto the module's definition too). The
; compiled program therefore calls the module's `calloc`, which sets `@flag`, so `main` returns 1
; where the program returned 0 (`c121-x1-module-calloc-dse.inferattrs,dse.ll`, and `-O2`). llubi
; runs the input with its own `malloc`: exit 0. Ours: refused, `unsupported` at elaboration (X1): a
; module that defines `calloc` at the library's prototype and has a function other than `calloc`
; that may call `malloc` (`Module.mallocCallers`); the semantics runs the module's `calloc` only
; where the program calls it.
; CLANG: no
; PASSES: inferattrs,dse
target triple = "x86_64-unknown-linux-gnu"

@flag = global i32 0
@buf = global [64 x i8] zeroinitializer
@sink = global ptr null

declare ptr @malloc(i64)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)

define ptr @calloc(i64 %n, i64 %s) noinline {
  store i32 1, ptr @flag
  ret ptr @buf
}

define i32 @main() {
  %m = call ptr @malloc(i64 64)
  call void @llvm.memset.p0.i64(ptr %m, i8 0, i64 64, i1 false)
  store ptr %m, ptr @sink
  %v = load i32, ptr @flag
  ret i32 %v
}
