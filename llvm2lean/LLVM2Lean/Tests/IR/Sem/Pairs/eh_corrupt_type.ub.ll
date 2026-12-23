; A stack address written over the type-info field of a caught exception's header (C++ UB): __cxa_begin_catch finds no type-info global there (Eh.thrownType).
@_ZTIi = external constant ptr
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_free_exception(ptr)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  %a = alloca i32, align 4
  %e = call ptr @__cxa_allocate_exception(i64 4)
  store i32 1, ptr %e, align 4
  invoke void @__cxa_throw(ptr %e, ptr @_ZTIi, ptr null) to label %ok unwind label %lp
ok:
  ret i32 0
lp:
  %l = landingpad { ptr, i32 } catch ptr null
  %x = extractvalue { ptr, i32 } %l, 0
  %h = getelementptr i8, ptr %x, i64 -32
  store ptr %a, ptr %h, align 8
  %c = call ptr @__cxa_begin_catch(ptr %x)
  call void @__cxa_end_catch()
  ret i32 9
}
