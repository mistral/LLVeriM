; startlink-nowrapgep witness: x1.ll (docs/hypotheses/startlink-x1/) plus a `nusw` round
; trip off %c. The linked run places %c at address 1, the unlinked run at 16 (x1's corner). The
; first gep leaves %c's object, so its `nusw` verdict reads the address (Gep.lean:206-212):
; 1 - 5 wraps below 0 (poison, then a load through poison: UB), 16 - 5 does not (the round trip
; gives %c back, and main returns 7).
declare ptr @malloc(i64)

define i32 @main() {
  %b = alloca i32, align 8
  %c = alloca i8, align 1
  store i32 5, ptr %b, align 8
  store i8 7, ptr %c, align 1
  %q = getelementptr nusw i8, ptr %c, i64 -5
  %p = getelementptr nusw i8, ptr %q, i64 5
  %v = load i8, ptr %p, align 1
  %r = zext i8 %v to i32
  ret i32 %r
}
