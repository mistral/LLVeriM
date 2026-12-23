; P2.4g-defattr mutation: memory(none) on a definition (not inert), excluded.
define i32 @f(i32 %x) #0 {
  %y = add i32 %x, 1
  ret i32 %y
}

define i32 @main() nounwind memory(none) {
  %r = call i32 @f(i32 41)
  ret i32 %r
}

attributes #0 = { nofree nosync nounwind uwtable "frame-pointer"="all" }
