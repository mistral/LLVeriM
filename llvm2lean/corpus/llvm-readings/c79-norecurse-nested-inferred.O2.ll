; ModuleID = 'c79-norecurse-nested-inferred.ll'
source_filename = "c79-norecurse-nested-inferred.ll"

@G = internal unnamed_addr global i32 0

; Function Attrs: noinline norecurse
define internal fastcc range(i32 0, 3) i32 @f(ptr nofree readonly captures(address_is_null) %h, i32 range(i32 1, 3) %v) unnamed_addr #0 {
entry:
  store i32 %v, ptr @G, align 4
  %nn.not = icmp eq ptr %h, null
  br i1 %nn.not, label %done, label %call

call:                                             ; preds = %entry
  tail call void %h(), !callees !0
  %r.pre = load i32, ptr @G, align 4
  br label %done

done:                                             ; preds = %call, %entry
  %r = phi i32 [ %r.pre, %call ], [ %v, %entry ]
  ret i32 %r
}

; Function Attrs: noinline norecurse
define void @c() #0 {
  %x = tail call fastcc i32 @f(ptr null, i32 2)
  ret void
}

; Function Attrs: norecurse
define range(i32 0, 3) i32 @main() local_unnamed_addr #1 {
  %r = tail call fastcc i32 @f(ptr nonnull @c, i32 1)
  ret i32 %r
}

attributes #0 = { noinline norecurse }
attributes #1 = { norecurse }

!0 = !{ptr @c}
