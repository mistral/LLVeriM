; nounwind: the cleanup pad of the nounwind @mid resumes the exception of @thr: unwinding out of a nounwind function (leave, the resume terminator).
@_ZTIi = external constant ptr
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
define void @thr() {
  %e = call ptr @__cxa_allocate_exception(i64 4)
  store i32 1, ptr %e, align 4
  call void @__cxa_throw(ptr %e, ptr @_ZTIi, ptr null)
  unreachable
}
define void @mid() nounwind personality ptr @__gxx_personality_v0 {
entry:
  invoke void @thr() to label %ok unwind label %cleanup
ok:
  ret void
cleanup:
  %l = landingpad { ptr, i32 } cleanup
  resume { ptr, i32 } %l
}
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  invoke void @mid() to label %ok unwind label %lp
ok:
  ret i32 0
lp:
  %l = landingpad { ptr, i32 } catch ptr null
  %x = extractvalue { ptr, i32 } %l, 0
  %c = call ptr @__cxa_begin_catch(ptr %x)
  call void @__cxa_end_catch()
  ret i32 9
}
