; ---- snappy-pr-242: MaxCompressedLength(n) = 32 + n + n/6, saturating at SIZE_MAX ----
; want = SIZE_MAX (printed as -1) above the fixed cutoff (SIZE_MAX - 32)/7*6 when the sum
; would wrap, else 32 + n + n/6.  main returns the number of mismatches (0 = all correct).
; #1, #2 are bug inputs (the u64 sum wraps to a small, undersized length); #3..#6 agree
; (#6 is the cutoff 15811494920322472782 itself).
define i32 @main() {
  %r1 = call i64 @_ZN6snappy19MaxCompressedLengthEm(i64 -1)                    ; SIZE_MAX
  %c1 = call i32 @chk64(i32 1, i64 %r1, i64 -1)
  %r2 = call i64 @_ZN6snappy19MaxCompressedLengthEm(i64 16000000000000000000)
  %c2 = call i32 @chk64(i32 2, i64 %r2, i64 -1)
  %r3 = call i64 @_ZN6snappy19MaxCompressedLengthEm(i64 0)
  %c3 = call i32 @chk64(i32 3, i64 %r3, i64 32)
  %r4 = call i64 @_ZN6snappy19MaxCompressedLengthEm(i64 6000)
  %c4 = call i32 @chk64(i32 4, i64 %r4, i64 7032)
  %r5 = call i64 @_ZN6snappy19MaxCompressedLengthEm(i64 1099511627776)         ; 2^40
  %c5 = call i32 @chk64(i32 5, i64 %r5, i64 1282763565770)
  %r6 = call i64 @_ZN6snappy19MaxCompressedLengthEm(i64 15811494920322472782)
  %c6 = call i32 @chk64(i32 6, i64 %r6, i64 18446744073709551611)
  %s2 = add i32 %c1, %c2
  %s3 = add i32 %s2, %c3
  %s4 = add i32 %s3, %c4
  %s5 = add i32 %s4, %c5
  %s6 = add i32 %s5, %c6
  ret i32 %s6
}
