; A volatile first write to a byte of an initializes range: UB (LangRef c46feed:1881-1882).
; Reduced from third_party/vellvm/tests/ub/call-ptr-attrs.ll (@init_volatile, ASSERT UB 335).
define void @init_volatile(ptr initializes((0, 4)) %p) {
  store volatile i32 1, ptr %p
  ret void
}

define i32 @main() {
  %a = alloca i32
  call void @init_volatile(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
