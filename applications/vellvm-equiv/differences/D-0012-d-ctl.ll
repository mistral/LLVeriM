; control for D-0012-d: store i16 254 (byte 0xfe, excess bits of the i65 zero): the load is defined on both sides, %c is true, sdiv i1 true, true overflows: UB on both
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
define i32 @main() {
entry:
  %p = alloca i65, align 16
  store i65 -5, ptr %p
  %q = getelementptr inbounds i8, ptr %p, i64 7
  store i16 254, ptr %q, align 1
  %v = load i65, ptr %p
  %c = icmp sgt i65 %v, 0
  %d = sdiv i1 %c, true
  ret i32 31
}
