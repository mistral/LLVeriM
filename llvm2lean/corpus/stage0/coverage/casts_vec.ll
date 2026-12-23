; ret 12: vector ptrtoint/inttoptr, ptrtoaddr, bitcast ptr to ptr, bitcast of an fp vector (castVal, bitcastVal).
define i32 @main() {
  %a = alloca i32
  %b = alloca i32
  %pv0 = insertelement <2 x ptr> poison, ptr %a, i32 0
  %pv = insertelement <2 x ptr> %pv0, ptr %b, i32 1
  %iv = ptrtoint <2 x ptr> %pv to <2 x i64>
  %qv = inttoptr <2 x i64> %iv to <2 x ptr>
  %q = extractelement <2 x ptr> %qv, i32 1
  store i32 7, ptr %a
  %pa = ptrtoaddr ptr %a to i64
  %pb = bitcast ptr %b to ptr
  store i32 5, ptr %pb
  %f = bitcast <2 x float> <float 1.0, float 2.0> to i64
  %ft = trunc i64 %f to i32
  %x = load i32, ptr %a
  %y = load i32, ptr %b
  %r = add i32 %x, %y
  ret i32 %r
}
