; A fresh exception thrown from the handler and caught again: ret 9.
@_ZTIi = external constant ptr
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_free_exception(ptr)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  %e = call ptr @__cxa_allocate_exception(i64 4)
  store i32 1, ptr %e, align 4
  invoke void @__cxa_throw(ptr %e, ptr @_ZTIi, ptr null) to label %ok unwind label %lp
ok:
  ret i32 0
lp:
  %l = landingpad { ptr, i32 } catch ptr null
  %x = extractvalue { ptr, i32 } %l, 0
  %e2 = call ptr @__cxa_allocate_exception(i64 4)
  store i32 2, ptr %e2, align 4
  invoke void @__cxa_throw(ptr %e2, ptr @_ZTIi, ptr null) to label %ok unwind label %lp2
lp2:
  %l2 = landingpad { ptr, i32 } catch ptr null
  %x2 = extractvalue { ptr, i32 } %l2, 0
  %c = call ptr @__cxa_begin_catch(ptr %x2)
  call void @__cxa_end_catch()
  ret i32 9
}
