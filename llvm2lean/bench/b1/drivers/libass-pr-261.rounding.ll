; ---- libass-pr-261, probe: the fix also changes rounding for in-range alphas ----
; mult_alpha(100, 50): exact value 255 - 155*205/255 = 130.4.  Buggy truncates the quotient
; (255 - 124 = 131); fixed rounds to nearest (150 - (5000 + 127)/255 = 130).
define i32 @main() {
  %r = call i32 @mult_alpha(i32 100, i32 50)
  %c = call i32 @chk(i32 1, i32 %r, i32 130)
  ret i32 %c
}
