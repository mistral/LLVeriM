; P3d F3: instrF3: vector store/load (memTyOk 3: integer vector) and an element getelementptr
define i32 @main() {
  %p = alloca <4 x i32>, align 8
  store <4 x i32> <i32 1, i32 2, i32 3, i32 4>, ptr %p, align 4
  %q = getelementptr inbounds i32, ptr %p, i64 3
  %x = load i32, ptr %q, align 4
  %v = load <4 x i32>, ptr %p, align 4
  %y = extractelement <4 x i32> %v, i32 1
  %r = mul i32 %x, %y
  ret i32 %r
}
