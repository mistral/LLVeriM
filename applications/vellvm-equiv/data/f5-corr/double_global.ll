; a `double` global with a float literal initialiser (rule-6 instance of ModF4's F5 clause).
@d = global double 2.5

define i32 @main() {
entry:
  %x = load double, ptr @d, align 8
  %r = fptosi double %x to i32
  ret i32 %r
}
