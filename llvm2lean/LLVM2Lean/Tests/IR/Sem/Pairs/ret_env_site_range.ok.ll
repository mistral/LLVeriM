; F1 on an environment frame, control: 0 is inside the call site's range [0, 1).
declare noundef i32 @ext()
define i32 @main() {
  %r = call range(i32 0, 1) i32 @ext()
  ret i32 5
}
