; Inside a catch handler, `@ext` holds `%a` for the call only (`captures(none)`) and stores a
; pointer to the same block in the caught exception's thrown value, which `@E` points to; it then
; calls back `@cb`, which loads that copy through `@E` and writes through it while the call still
; runs, when the copy keeps its permissions (LangRef c46feed:3914-3932): defined.
@_ZTIPv = external constant ptr
@E = global ptr null
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
declare void @ext(ptr captures(none), ptr)
define void @cb() {
  %e = load ptr, ptr @E
  %q = load ptr, ptr %e
  store i32 7, ptr %q
  ret void
}
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  %a = alloca i32
  store i32 1, ptr %a
  %x = call ptr @__cxa_allocate_exception(i64 8)
  store ptr null, ptr %x
  invoke void @__cxa_throw(ptr %x, ptr @_ZTIPv, ptr null) to label %u unwind label %lp
u:
  unreachable
lp:
  %l = landingpad { ptr, i32 } catch ptr null
  %p = extractvalue { ptr, i32 } %l, 0
  %c = call ptr @__cxa_begin_catch(ptr %p)
  store ptr %c, ptr @E
  call void @ext(ptr %a, ptr @cb)
  call void @__cxa_end_catch()
  %v = load i32, ptr %a
  ret i32 %v
}
