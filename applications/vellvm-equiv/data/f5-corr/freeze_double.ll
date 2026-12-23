; a `freeze double`, in InF5fr and not in InF5 (the _fr statements' instance).
define i32 @main() {
entry:
  %f = freeze double 2.5
  %r = fptosi double %f to i32
  ret i32 %r
}
