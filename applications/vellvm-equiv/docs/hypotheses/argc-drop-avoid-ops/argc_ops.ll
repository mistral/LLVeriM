; argc-drop avoid.ops rule 6: an argc @main whose body is
; opRunOn_rest's arms on argc's value: integer and vector arithmetic, icmp, select, freeze, trunc,
; zext, sext, bitcast, the float conversions and operations. Scalars only: the run's checker
; (ArgvStrLockExamples.valOffB) does not check vector or aggregate registers (argv unused).
define i32 @main(i32 %argc, ptr %argv) {
  %a = add i32 %argc, 1
  %c = icmp sgt i32 %a, 0
  %s = select i1 %c, i32 %a, i32 0
  %fz = freeze i32 %s
  %t = trunc i32 %fz to i8
  %z = zext i8 %t to i32
  %x = sext i8 %t to i32
  %b = bitcast i32 %x to float
  %d = fpext float %b to double
  %h = fadd double %d, 1.0
  %n = fneg double %h
  %k = fcmp olt double %n, 0.0
  %i = fptosi double %h to i32
  %r = add i32 %z, %i
  ret i32 %r
}
