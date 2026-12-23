; llvm.eh.typeid.for of @_ZTIi, a type-info global: ret 0.
@_ZTIi = external constant ptr
define i32 @main() {
  %a = alloca i32, align 4
  %s = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi)
  ret i32 0
}
declare i32 @llvm.eh.typeid.for.p0(ptr)
