; double_mem_call.ll with `<2 x float>` for `double`, not in InF5.
define <2 x float> @f(<2 x float> %x) {
entry:
  %p = alloca <2 x float>, align 8
  store <2 x float> %x, ptr %p, align 8
  %y = load <2 x float>, ptr %p, align 8
  ret <2 x float> %y
}

define i32 @main() {
entry:
  %a = call <2 x float> @f(<2 x float> zeroinitializer)
  ret i32 0
}
