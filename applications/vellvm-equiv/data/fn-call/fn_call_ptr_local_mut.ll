; LLVM2Lean-side mutation of fn_call_ptr_local.ll with @main calling @wr7
; in place of @wr9 (FnF4PtrLocalExamples, localMutM). @main allocates %p, stores 5, then calls
; @wr7(%p); @wr7 writes 7 through %p and returns what it reads back, so @main returns 14 = 7 + 7.
; Both callees are defined, so the mutated program is not UB (N4); it is not a CorrWith pair with
; fn_call_ptr_local.ll, and the check is at the conclusion (not_callRet_9_7).
define i32 @wr9(ptr %p) {
  store i32 9, ptr %p, align 4
  %x = load i32, ptr %p, align 4
  ret i32 %x
}

define i32 @wr7(ptr %p) {
  store i32 7, ptr %p, align 4
  %x = load i32, ptr %p, align 4
  ret i32 %x
}

define i32 @main() {
  %p = alloca i32, align 4
  store i32 5, ptr %p, align 4
  %r = call i32 @wr7(ptr %p)
  %y = load i32, ptr %p, align 4
  %s = add i32 %r, %y
  ret i32 %s
}
