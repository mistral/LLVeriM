; A global whose initialiser is `undef` is undefined in every byte, its padding included (read as
; poison; LLVM folds a load from such a constant global to undef), so the branch on the padding
; byte 3 is UB (on undef, UB in LLVM as well). llubi 23.1.6 returns 0.
%struct.s = type { [3 x i8], i32 }
@g = dso_local global %struct.s undef, align 8
define i32 @main() {
entry:
  %p = getelementptr inbounds i8, ptr @g, i64 3
  %v = load i8, ptr %p, align 1
  %c = icmp eq i8 %v, 0
  br i1 %c, label %a, label %b
a:
  ret i32 0
b:
  ret i32 1
}
