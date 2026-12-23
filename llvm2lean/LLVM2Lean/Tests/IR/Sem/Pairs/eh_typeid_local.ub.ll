; llvm.eh.typeid.for of a stack address: not a type-info global (Eh.typeidFor).
@_ZTIi = external constant ptr
define i32 @main() {
  %a = alloca i32, align 4
  %s = call i32 @llvm.eh.typeid.for.p0(ptr %a)
  ret i32 0
}
declare i32 @llvm.eh.typeid.for.p0(ptr)
