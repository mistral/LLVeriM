; P3d F5: fcmp on float (ordered and unordered predicates), zext of the i1 results
define i32 @main() {
entry:
  %x = fadd float 1.0, 2.0
  %lt = fcmp olt float %x, 4.0
  %eq = fcmp oeq float %x, 3.0
  %un = fcmp uno float %x, %x
  %a = zext i1 %lt to i32
  %b = zext i1 %eq to i32
  %c = zext i1 %un to i32
  %s = add i32 %a, %b
  %t = shl i32 %c, 2
  %r = or i32 %s, %t
  ret i32 %r
}
