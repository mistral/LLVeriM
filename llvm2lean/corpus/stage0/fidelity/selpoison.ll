define i32 @main() {
entry:
  %a = add nsw i32 2147483647, 1
  %c = icmp sgt i32 %a, 0
  %s = select i1 %c, i32 1, i32 1
  ret i32 %s
}
