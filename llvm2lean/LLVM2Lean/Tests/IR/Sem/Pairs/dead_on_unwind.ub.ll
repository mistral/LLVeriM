; dead_on_unwind (LangRef "Parameter Attributes"): @thr writes through the parameter, then
; unwinds, so what it wrote is poison in main's landing pad, which branches on it.
@_ZTIi = external constant ptr
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
define void @thr(ptr dead_on_unwind %p, i1 %t) {
entry:
  store i32 5, ptr %p, align 4
  br i1 %t, label %throw, label %done
throw:
  %e = call ptr @__cxa_allocate_exception(i64 4)
  store i32 1, ptr %e, align 4
  call void @__cxa_throw(ptr %e, ptr @_ZTIi, ptr null)
  unreachable
done:
  ret void
}
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  %a = alloca i32, align 4
  store i32 0, ptr %a, align 4
  invoke void @thr(ptr %a, i1 true) to label %join unwind label %lp
lp:
  %l = landingpad { ptr, i32 } catch ptr null
  %x = extractvalue { ptr, i32 } %l, 0
  %c = call ptr @__cxa_begin_catch(ptr %x)
  call void @__cxa_end_catch()
  br label %join
join:
  %v = load i32, ptr %a, align 4
  %k = icmp eq i32 %v, 5
  br i1 %k, label %y, label %n
y:
  ret i32 5
n:
  ret i32 6
}
