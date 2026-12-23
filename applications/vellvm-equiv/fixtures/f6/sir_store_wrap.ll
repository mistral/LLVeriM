; rule 6, StoreInRange mutation (store only, no memcpy): sir_store_ok.ll with the stored
; pointer's address wrapped past 2^64 (two geps of -2^63; same bits as %x). The store's pointer leaf
; is out of [0, 2^64). D-0045-b's case without the llvm.memcpy.
define i32 @main() {
  %x = alloca i32, align 4
  store i32 42, ptr %x, align 4
  %w1 = getelementptr i8, ptr %x, i64 -9223372036854775808
  %w = getelementptr i8, ptr %w1, i64 -9223372036854775808
  %s = alloca ptr, align 8
  store ptr %w, ptr %s, align 8
  %q = load ptr, ptr %s, align 8
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
