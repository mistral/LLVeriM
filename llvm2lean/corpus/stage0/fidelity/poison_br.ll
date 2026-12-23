define i32 @main() {
entry:
  %a = add nsw i32 2147483647, 1
  %c = icmp sgt i32 %a, 0
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 0
}
