define i32 @main() {
entry:
  %a = add nuw nsw i32 1, 2
  %b = or disjoint i32 %a, 8
  %c = icmp samesign ult i32 %b, 100
  %d = zext nneg i32 %b to i64
  %e = trunc nuw i64 %d to i32
  %p = alloca [4 x i32], align 16
  %q = getelementptr inbounds nuw i8, ptr %p, i64 4
  store i32 %e, ptr %q, align 4
  %v = load i32, ptr %q, align 4
  %s = select i1 %c, i32 %v, i32 0
  ret i32 %s
}
