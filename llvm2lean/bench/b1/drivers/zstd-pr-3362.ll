; ---- zstd-pr-3362: ZSTD_compressBound(n) = n + n/256 + (n < 128 KiB ? (128 KiB - n) >> 11 : 0) ----
; want = ERROR(srcSize_wrong) = (size_t)-72 above ZSTD_MAX_INPUT_SIZE = 0xFF00FF00FF00FF00,
; else the formula.  main returns the number of mismatches (0 = all correct).
; #1, #2 are bug inputs (the sum wraps: to 2^56 - 2, and to exactly 0); #3..#6 agree
; (#6 is the threshold itself, whose bound is SIZE_MAX, printed as -1).
define i32 @main() {
  %r1 = call i64 @ZSTD_compressBound(i64 -1)                     ; SIZE_MAX
  %c1 = call i32 @chk64(i32 1, i64 %r1, i64 -72)
  %r2 = call i64 @ZSTD_compressBound(i64 18374966859414961921)   ; threshold + 1
  %c2 = call i32 @chk64(i32 2, i64 %r2, i64 -72)
  %r3 = call i64 @ZSTD_compressBound(i64 0)
  %c3 = call i32 @chk64(i32 3, i64 %r3, i64 64)
  %r4 = call i64 @ZSTD_compressBound(i64 1000)
  %c4 = call i32 @chk64(i32 4, i64 %r4, i64 1066)
  %r5 = call i64 @ZSTD_compressBound(i64 1048576)                ; 1 MiB
  %c5 = call i32 @chk64(i32 5, i64 %r5, i64 1052672)
  %r6 = call i64 @ZSTD_compressBound(i64 18374966859414961920)   ; threshold
  %c6 = call i32 @chk64(i32 6, i64 %r6, i64 -1)
  %s2 = add i32 %c1, %c2
  %s3 = add i32 %s2, %c3
  %s4 = add i32 %s3, %c4
  %s5 = add i32 %s4, %c5
  %s6 = add i32 %s5, %c6
  ret i32 %s6
}
