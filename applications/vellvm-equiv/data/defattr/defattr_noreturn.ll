; P2.4g-defattr mutation: noreturn on a definition (not inert): Corr relates it, F1 excludes it.
define i32 @f(i32 %x) #0 {
  %y = add i32 %x, 1
  ret i32 %y
}

define i32 @main() noinline nounwind optnone {
  %r = call i32 @f(i32 41)
  ret i32 %r
}

attributes #0 = { noreturn nounwind }
