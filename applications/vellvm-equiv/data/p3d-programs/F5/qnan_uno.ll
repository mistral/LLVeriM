; P3d F5: D-0011-adjacent (D-0011, allowed): an operation on a quiet NaN whose result is used only through
; `fcmp uno`, which does not read the payload; D-0011 (the payload of the NaN result) cannot show.
define i32 @main() {
entry:
  %n = fadd double 0x7FF8000000000000, 3.14
  %u = fcmp uno double %n, 0.0
  %o = fcmp ord double %n, %n
  %a = zext i1 %u to i32
  %b = zext i1 %o to i32
  %s = shl i32 %b, 1
  %r = or i32 %a, %s
  ret i32 %r
}
