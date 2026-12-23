; ModuleID = 'c80-norecurse-over-time.ll'
source_filename = "c80-norecurse-over-time.ll"

@out = local_unnamed_addr global i32 0

; Function Attrs: noinline norecurse
define internal fastcc i32 @f(i32 %v, i32 %k) unnamed_addr #0 {
entry:
  %G = alloca i32, align 4
  store i32 0, ptr %G, align 4
  store i32 %v, ptr %G, align 4
  %t = icmp ne i32 %k, 0
  br i1 %t, label %call, label %done

call:                                             ; preds = %entry
  call void @g(i32 0)
  br label %done

done:                                             ; preds = %call, %entry
  %r = load i32, ptr %G, align 4
  ret i32 %r
}

; Function Attrs: noinline
define void @g(i32 %k) local_unnamed_addr #1 {
entry:
  %t = icmp ne i32 %k, 0
  br i1 %t, label %call, label %done

call:                                             ; preds = %entry
  %x = call fastcc i32 @f(i32 5, i32 0)
  store i32 %x, ptr @out, align 4
  br label %done

done:                                             ; preds = %call, %entry
  ret void
}

define i32 @main() local_unnamed_addr {
  %a = call fastcc i32 @f(i32 1, i32 1)
  call void @g(i32 1)
  %b = load i32, ptr @out, align 4
  %s = add i32 %a, %b
  ret i32 %s
}

attributes #0 = { noinline norecurse }
attributes #1 = { noinline }
