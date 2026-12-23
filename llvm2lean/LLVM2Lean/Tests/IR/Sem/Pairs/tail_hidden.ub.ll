; A `tail` callee given a pointer into its caller's frame: a store there is UB (the frame is torn
; down before the callee runs, and a store to a stack object outside its lifetime is UB); in `main2`
; the callee loads instead: UB too, the block being the caller's `alloca` under a call without a
; `byval` argument, which LLVM reads as not accessing it (`corpus/llvm-readings/c01-tail-hide.ll`).
define void @w(ptr %p) {
  store i32 1, ptr %p, align 4
  ret void
}

define i32 @r(ptr %p) {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

define i32 @main() {
  %a = alloca i32, align 4
  store i32 3, ptr %a, align 4
  tail call void @w(ptr %a)
  ret i32 0
}

define i32 @main2() {
  %a = alloca i32, align 4
  store i32 3, ptr %a, align 4
  %v = tail call i32 @r(ptr %a)
  ret i32 %v
}
