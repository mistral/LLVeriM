; The constant expression `add nsw (i32 2147483647, i32 1)` overflows. LLVM's parser folds it to
; `i32 -2147483648` and drops `nsw` (LLVM2Lean follows); Vellvm evaluates it with its flag: poison,
; then UB at the branch. Reduced from llvm2lean corpus/stage0/checker/const_fold.ll.
define i32 @main() {
entry:
  %c = icmp eq i32 add nsw (i32 2147483647, i32 1), -2147483648
  br i1 %c, label %yes, label %no
yes:
  ret i32 1
no:
  ret i32 2
}
