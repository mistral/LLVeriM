define i32 @main() {
entry:
  br label %h
h:
  %i = phi i32 [0, %entry], [%i1, %h]
  %s = phi i32 [0, %entry], [%s1, %h]
  %s1 = add i32 %s, %i
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 10000000
  br i1 %c, label %h, label %e
e:
  %r = and i32 %s1, 255
  ret i32 %r
}
