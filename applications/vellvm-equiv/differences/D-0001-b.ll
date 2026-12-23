; reduced from third_party/vellvm/tests/ub/call-param-attrs.ll:261-263 and :301-312 (deref_dangling, ASSERT UB 308)
define i32 @take_deref4(ptr dereferenceable(4) %p) {
  ret i32 0
}

define ptr @escape_local() {
  %p = alloca i32
  ret ptr %p
}

define i32 @main() {
  %p = call ptr @escape_local()
  %r = call i32 @take_deref4(ptr %p)
  ret i32 %r
}
