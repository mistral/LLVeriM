; llvm.eh.typeid.for of @_ZTIi: ret 0.
@_ZTIi = external constant ptr
define i32 @main() {
  %t = inttoptr i64 8 to ptr
  %s = call i32 @llvm.eh.typeid.for.p0(ptr @_ZTIi)
  ret i32 0
}
declare i32 @llvm.eh.typeid.for.p0(ptr)
