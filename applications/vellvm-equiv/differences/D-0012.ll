; A load of i4 from a byte written as i8 0xf5 (from Vellvm's tests/ll/store-zext.ll,
; store_i8_load_i4). LangRef c46feed:12474-12479: poison, the excess bits are not zero; LangRef
; llvmorg-20.1.0: undefined, the value was not written at the same type.
define i64 @main() {
  %p = alloca i8
  store i8 245, ptr %p                  ; 0xf5
  %v = load i4, ptr %p                  ; 0x5 in Vellvm, poison in LLVM2Lean
  %r = zext i4 %v to i64
  ret i64 %r
}
