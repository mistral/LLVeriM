; ModuleID = 'c66-delete-addr0.ll'
source_filename = "c66-delete-addr0.ll"

declare ptr @_Znwm(i64)

declare void @_ZdlPv(ptr)

define i32 @main() {
  %m = call dereferenceable_or_null(4) ptr @_Znwm(i64 4)
  store i32 7, ptr %m, align 4
  %a = ptrtoint ptr %m to i64
  %n = sub i64 0, %a
  %z = getelementptr i8, ptr %m, i64 %n
  call void @_ZdlPv(ptr %z)
  %v = load i32, ptr %m, align 4
  call void @_ZdlPv(ptr %m)
  ret i32 %v
}
