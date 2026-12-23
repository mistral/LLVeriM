; A free, during the call, of a nofreeobj argument's object through another pointer: UB
; (LangRef c46feed:1595-1598). Reduced from third_party/vellvm/tests/ub/call-ptr-attrs-nofreeobj.ll
; (@nofreeobj_frees_other, ASSERT UB 17).
declare ptr @malloc(i64)
declare void @free(ptr)

define void @nofreeobj_frees_other(ptr nofreeobj %p, ptr %q) {
  call void @free(ptr %q)
  ret void
}

define i32 @main() {
  %p = call ptr @malloc(i64 4)
  call void @nofreeobj_frees_other(ptr %p, ptr %p)
  ret i32 7
}
