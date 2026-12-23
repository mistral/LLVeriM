; A callee whose argument is `initializes((0, 4))` loads before it stores (from Vellvm's
; tests/ub/call-ptr-attrs.ll, call_init_reads_first). LangRef c46feed:1867-1884: the load gives
; poison; LangRef llvmorg-20.1.0 states no value for it.
define i32 @init_reads_first(ptr initializes((0, 4)) %p) {
  %v = load i32, ptr %p
  store i32 1, ptr %p
  ret i32 %v
}

define i32 @main() {
  %a = alloca i32
  store i32 9, ptr %a
  %v = call i32 @init_reads_first(ptr %a)
  ret i32 %v
}
