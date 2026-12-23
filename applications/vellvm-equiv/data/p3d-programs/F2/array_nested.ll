; P3d F2: opF2: insertvalue/extractvalue on a nested aggregate (tyOk 2: array of structs)
define i32 @main() {
  %a = insertvalue [2 x {i32, i32}] zeroinitializer, i32 7, 1, 0
  %b = insertvalue [2 x {i32, i32}] %a, i32 5, 1, 1
  %p = extractvalue [2 x {i32, i32}] %b, 1
  %x = extractvalue {i32, i32} %p, 0
  %y = extractvalue {i32, i32} %p, 1
  %r = mul i32 %x, %y
  ret i32 %r
}
