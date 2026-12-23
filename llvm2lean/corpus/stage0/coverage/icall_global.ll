; unsupported: indirect call through the address of a global variable, which LangRef gives no
; consequence (Callee.resolve).
@x = global i32 0
define i32 @main() {
  %r = call i32 @x()
  ret i32 %r
}
