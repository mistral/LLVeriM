; ---- zstd-pr-2779: FSE_NCountWriteBound(maxSymbolValue, tableLog), header-size bound ----
; want = the fixed bound ((v+1)*t + 6)/8 + 3, or 512 (FSE_NCOUNTBOUND) when v = 0;
; for t = 1 this is (v + 7)/8 + 3, the property's formula.
; main returns the number of mismatches (0 = all correct).
; #1..#3 are bug inputs (the buggy ((v+1)*t >> 3) + 3 is one byte short); #4..#7 agree.
define i32 @main() {
  %r1 = call i64 @FSE_NCountWriteBound(i32 1, i32 1)
  %c1 = call i32 @chk64(i32 1, i64 %r1, i64 4)
  %r2 = call i64 @FSE_NCountWriteBound(i32 9, i32 1)
  %c2 = call i32 @chk64(i32 2, i64 %r2, i64 5)
  %r3 = call i64 @FSE_NCountWriteBound(i32 2, i32 5)
  %c3 = call i32 @chk64(i32 3, i64 %r3, i64 5)
  %r4 = call i64 @FSE_NCountWriteBound(i32 0, i32 1)
  %c4 = call i32 @chk64(i32 4, i64 %r4, i64 512)
  %r5 = call i64 @FSE_NCountWriteBound(i32 7, i32 1)
  %c5 = call i32 @chk64(i32 5, i64 %r5, i64 4)
  %r6 = call i64 @FSE_NCountWriteBound(i32 15, i32 1)
  %c6 = call i32 @chk64(i32 6, i64 %r6, i64 5)
  %r7 = call i64 @FSE_NCountWriteBound(i32 255, i32 12)
  %c7 = call i32 @chk64(i32 7, i64 %r7, i64 387)
  %s2 = add i32 %c1, %c2
  %s3 = add i32 %s2, %c3
  %s4 = add i32 %s3, %c4
  %s5 = add i32 %s4, %c5
  %s6 = add i32 %s5, %c6
  %s7 = add i32 %s6, %c7
  ret i32 %s7
}
