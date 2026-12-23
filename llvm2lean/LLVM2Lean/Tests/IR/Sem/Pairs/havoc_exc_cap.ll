; unsupported in llvm2lean-run: a caught exception object of 5,000,000 bytes is reachable by the
; environment at the call of @ext, and havocking its thrown value exceeds SemCfg.bulkLimit (4 MiB,
; Callback.envExcEffects, envGuard). Without the cap (the reference semantics): ret 9.
@_ZTIi = external constant ptr
declare ptr @__cxa_allocate_exception(i64)
declare void @__cxa_throw(ptr, ptr, ptr)
declare i32 @__gxx_personality_v0(...)
declare ptr @__cxa_begin_catch(ptr)
declare void @__cxa_end_catch()
declare void @ext()
define i32 @main() personality ptr @__gxx_personality_v0 {
entry:
  %e = call ptr @__cxa_allocate_exception(i64 5000000)
  invoke void @__cxa_throw(ptr %e, ptr @_ZTIi, ptr null) to label %ok unwind label %lp
ok:
  ret i32 0
lp:
  %l = landingpad { ptr, i32 } catch ptr null
  %x = extractvalue { ptr, i32 } %l, 0
  %c = call ptr @__cxa_begin_catch(ptr %x)
  call void @ext()
  call void @__cxa_end_catch()
  ret i32 9
}
