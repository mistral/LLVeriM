; The reading "a module's own `malloc` that a pass calls": the module defines `@malloc` (the library's
; prototype) and `main` calls `realloc(NULL, 8)`. InstCombine's LibCallSimplifier turns `realloc` of
; a null pointer into `malloc` (`optimizeRealloc`, `Transforms/Utils/SimplifyLibCalls.cpp`: 1728-1732,
; through `emitMalloc`, a call by the library's name): the compiled program calls the module's
; `malloc`, which sets `@flag`, so `main` returns 1 where the program returned 0
; (`c122-x2-module-malloc-realloc-null.instcombine.ll`). `-O2` makes the same fold. llubi has no
; `realloc` (its error on the input). Ours: refused, `unsupported` at elaboration (X2): a module
; that defines `malloc` at the library's prototype and a `realloc` the semantics recognises (or whose
; address a module takes); the semantics' `realloc` of null allocates itself, never calling the
; module's `malloc`.
; CLANG: no
; PASSES: instcombine
target triple = "x86_64-unknown-linux-gnu"

@flag = global i32 0
@buf = global [8 x i8] zeroinitializer
@sink = global ptr null

declare ptr @realloc(ptr, i64)

define ptr @malloc(i64 %n) noinline {
  store i32 1, ptr @flag
  ret ptr @buf
}

define i32 @main() {
  %m = call ptr @realloc(ptr null, i64 8)
  store ptr %m, ptr @sink
  %v = load i32, ptr @flag
  ret i32 %v
}
