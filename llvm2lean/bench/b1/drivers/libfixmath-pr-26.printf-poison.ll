; ---- libfixmath-pr-26, probe: is the poison result caught without a noundef parameter? ----
; Passes fix16_abs(INT32_MIN) straight to printf (a C driver would mark it noundef; this one
; does not), to see whether printf's argument check reports the poison.
@.p.fmt = private unnamed_addr constant [4 x i8] c"%d\0A\00"

define i32 @main() {
  %r = call i32 @fix16_abs(i32 -2147483648)
  %p = call i32 (ptr, ...) @printf(ptr @.p.fmt, i32 %r)
  ret i32 0
}
