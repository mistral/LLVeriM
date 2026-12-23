@_ZTIi = external constant ptr
@gp = global ptr null
@gq = global ptr null
define void @b(ptr byval(i64) align 8 %x) {
  store ptr %x, ptr @gp, align 8
  %e = call ptr @__cxa_allocate_exception(i64 4)
  store i32 1, ptr %e, align 4
  call void @__cxa_throw(ptr %e, ptr @_ZTIi, ptr null)
  unreachable
}
define void @a(ptr byval(i64) align 8 %y) {
  store ptr %y, ptr @gq, align 8
  call void @b(ptr byval(i64) align 8 %y)
  ret void
}
define i32 @main() personality ptr @__gxx_personality_v0 {
  %s = alloca i64, align 8
  store i64 5, ptr %s, align 8
  invoke void @a(ptr byval(i64) align 8 %s)
          to label %ok unwind label %lp
ok:
  ret i32 1
lp:
  %l = landingpad { ptr, i32 }
          catch ptr null
  %x = extractvalue { ptr, i32 } %l, 0
  %c = call ptr @__cxa_begin_catch(ptr %x)
  call void @__cxa_end_catch()
  %P = load ptr, ptr @gp, align 8
  %v = load i64, ptr %s, align 8
  %t = trunc i64 %v to i32
  ret i32 %t
}
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
