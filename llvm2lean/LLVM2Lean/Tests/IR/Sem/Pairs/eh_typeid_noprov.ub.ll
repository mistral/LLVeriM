; llvm.eh.typeid.for of a pointer without provenance (inttoptr): not a type-info global (Eh.typeidFor).
@_ZTIi = external constant ptr
define i32 @main() {
  %t = inttoptr i64 8 to ptr
  %s = call i32 @llvm.eh.typeid.for.p0(ptr %t)
  ret i32 0
}
declare i32 @llvm.eh.typeid.for.p0(ptr)
