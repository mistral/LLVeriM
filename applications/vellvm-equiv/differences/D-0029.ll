; A store through a readonly pointer argument: UB (LangRef c46feed:1830-1831).
; Reduced from third_party/vellvm/tests/ub/call-ptr-attrs.ll (@readonly_writes, ASSERT UB 42).
define void @readonly_writes(ptr readonly %p) {
  store i32 1, ptr %p
  ret void
}

define i32 @main() {
  %a = alloca i32
  store i32 0, ptr %a
  call void @readonly_writes(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
