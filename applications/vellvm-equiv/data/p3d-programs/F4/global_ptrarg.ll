; P3d F4: globalOk: a struct global passed as ptr to a defined function; constant aggregate store
@g = global {i32, i32} {i32 1, i32 2}

define i32 @sum(ptr %p) {
  %s = load {i32, i32}, ptr %p, align 4
  %a = extractvalue {i32, i32} %s, 0
  %b = extractvalue {i32, i32} %s, 1
  %r = add i32 %a, %b
  ret i32 %r
}

define i32 @main() {
  store {i32, i32} {i32 20, i32 22}, ptr @g, align 4
  %r = call i32 @sum(ptr @g)
  ret i32 %r
}
