; A load, after the call, through a copy of a captures(address) argument: UB (LangRef c46feed:3909-3912).
; Reduced from third_party/vellvm/tests/ub/call-ptr-attrs.ll (@captures_address_load, ASSERT UB 167).
@slot = global ptr null

define void @stash_address(ptr captures(address) %p) {
  store ptr %p, ptr @slot
  ret void
}

define i32 @main() {
  %a = alloca i32
  store i32 5, ptr %a
  call void @stash_address(ptr %a)
  %p = load ptr, ptr @slot
  %v = load i32, ptr %p
  ret i32 %v
}
