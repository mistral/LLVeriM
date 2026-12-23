; P3d F5: a loop on double with an fcmp-controlled branch and a phi of double
define i32 @main() {
entry:
  br label %loop
loop:
  %x = phi double [ 1.0, %entry ], [ %y, %loop ]
  %y = fmul double %x, 2.0
  %c = fcmp olt double %y, 100.0
  br i1 %c, label %loop, label %done
done:
  %r = fptosi double %y to i32
  ret i32 %r
}
