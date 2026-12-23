; The environment may read `%a` through `@G` while `@f` runs, and `@f` modifies it through its
; `noalias` parameter (under the exact `noalias` check).
@G = global ptr null
declare void @ext()
define void @f(ptr noalias %p) {
  call void @ext()
  store i32 2, ptr %p
  ret void
}
define i32 @main() {
  %a = alloca i32
  store i32 1, ptr %a
  store ptr %a, ptr @G
  call void @f(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
