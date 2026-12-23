define i32 @main() {
entry:
  br label %h
h:
  %i = phi i32 [0, %entry], [%i1, %h]
  %i1 = add i32 %i, 1
  %c = icmp ult i32 %i1, 2
  br i1 %c, label %h, label %e
e:
  ret i32 %i1
}
