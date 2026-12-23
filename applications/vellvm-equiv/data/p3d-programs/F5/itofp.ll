; P3d F5: sitofp/uitofp from i32 (to float) and i64 (to double), back with fptosi/fptoui
define i32 @main() {
entry:
  %a = sitofp i32 -7 to float
  %b = uitofp i64 40 to double
  %c = fpext float %a to double
  %d = fadd double %b, %c
  %r = fptoui double %d to i32
  ret i32 %r
}
