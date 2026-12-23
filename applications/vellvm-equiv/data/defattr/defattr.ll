; P2.4g-defattr: definitions with inert function attributes (nounwind, optnone, noinline, an
; attribute group with nofree/nosync/uwtable and a string attribute) are related by Corr and in F1.
define i32 @f(i32 %x) #0 {
  %y = add i32 %x, 1
  ret i32 %y
}

define i32 @main() noinline nounwind optnone {
  %r = call i32 @f(i32 41)
  ret i32 %r
}

attributes #0 = { nofree nosync nounwind uwtable "frame-pointer"="all" }
