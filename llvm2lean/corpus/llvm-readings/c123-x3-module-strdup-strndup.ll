; The reading "a module's own `strdup` that a pass calls": the module defines `@strdup` (the library's
; prototype) and `main` calls `strndup` on a constant string with a bound that covers it. InstCombine's
; LibCallSimplifier turns the call into `strdup` of the same string once the bound is at least the
; length (`optimizeStrNDup`, `Transforms/Utils/SimplifyLibCalls.cpp`: 702-712, through `emitStrDup`, a
; call by the library's name): the compiled program calls the module's `strdup`, which sets `@flag`,
; so `main` returns 1 where the program returned 0 (`c123-x3-module-strdup-strndup.instcombine.ll`).
; `-O2` makes the same fold. llubi has no `strndup` (its error on the input). Ours: refused,
; `unsupported` at elaboration (X3): a module that defines `strdup` at the library's prototype and
; calls `strndup`; the semantics' `strndup` copies by itself.
; CLANG: no
; PASSES: instcombine
target triple = "x86_64-unknown-linux-gnu"

@flag = global i32 0
@buf = global [8 x i8] zeroinitializer
@sink = global ptr null
@str = private constant [4 x i8] c"abc\00"

declare ptr @strndup(ptr, i64)

define ptr @strdup(ptr %s) noinline {
  store i32 1, ptr @flag
  ret ptr @buf
}

define i32 @main() {
  %m = call ptr @strndup(ptr @str, i64 10)
  store ptr %m, ptr @sink
  %v = load i32, ptr @flag
  ret i32 %v
}
