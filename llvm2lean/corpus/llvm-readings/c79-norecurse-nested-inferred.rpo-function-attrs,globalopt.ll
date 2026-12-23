; ModuleID = 'c79-norecurse-nested-inferred.ll'
source_filename = "c79-norecurse-nested-inferred.ll"

; Function Attrs: noinline norecurse
define internal fastcc i32 @f(ptr %h, i32 %v) unnamed_addr #0 {
entry:
  %G = alloca i32, align 4
  store i32 0, ptr %G, align 4
  store i32 %v, ptr %G, align 4
  %nn = icmp ne ptr %h, null
  br i1 %nn, label %call, label %done

call:                                             ; preds = %entry
  call void %h()
  br label %done

done:                                             ; preds = %call, %entry
  %r = load i32, ptr %G, align 4
  ret i32 %r
}

; Function Attrs: noinline norecurse
define void @c() #0 {
  %x = call fastcc i32 @f(ptr null, i32 2)
  ret void
}

; Function Attrs: norecurse
define i32 @main() local_unnamed_addr #1 {
  %r = call fastcc i32 @f(ptr @c, i32 1)
  ret i32 %r
}

attributes #0 = { noinline norecurse }
attributes #1 = { norecurse }
