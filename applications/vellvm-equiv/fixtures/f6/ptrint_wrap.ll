; rule 6, StoreInRange's BadPtrIntRange arm, mutation (D-0045 at ptrtoint): %x wrapped
; below 0 (two geps of -2^63, the same bits as %x), then ptrtoint to i128. Vellvm's address is
; %x - 2^64, so the i128 has high half 2^64 - 1. LLVM2Lean's address is 64-bit, zero-extended, so
; the high half is 0.
define i32 @main() {
  %x = alloca i32, align 4
  store i32 42, ptr %x, align 4
  %w1 = getelementptr i8, ptr %x, i64 -9223372036854775808
  %w = getelementptr i8, ptr %w1, i64 -9223372036854775808
  %i = ptrtoint ptr %w to i128
  %h = lshr i128 %i, 64
  %r = trunc i128 %h to i32
  ret i32 %r
}
