; ModuleID = 'c66-delete-addr0.ll'
source_filename = "c66-delete-addr0.ll"

declare ptr @_Znwm(i64)

declare void @_ZdlPv(ptr)

define i32 @main() {
  %m = call ptr @_Znwm(i64 4)
  store i32 7, ptr %m, align 4
  %a = ptrtoint ptr %m to i64
  %n = sub i64 0, %a
  %z = getelementptr i8, ptr %m, i64 %n
  call void @_ZdlPv(ptr %z)
  %d = sub i64 %a, %a
  %z2 = inttoptr i64 %d to ptr
  call void @_ZdlPv(ptr %z2)
  %v = load i32, ptr %m, align 4
  call void @_ZdlPv(ptr %m)
  ret i32 %v
}
