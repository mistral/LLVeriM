; ModuleID = 'c55-norecurse-cycle.ll'
source_filename = "c55-norecurse-cycle.ll"

; Function Attrs: noinline norecurse
define i32 @rec(i32 %n) local_unnamed_addr #0 {
entry:
  %cell = alloca i32, align 4
  store i32 0, ptr %cell, align 4
  store i32 %n, ptr %cell, align 4
  %c = icmp eq i32 %n, 0
  br i1 %c, label %done, label %again

again:                                            ; preds = %entry
  %n1 = sub i32 %n, 1
  %r = call i32 @rec(i32 %n1)
  br label %done

done:                                             ; preds = %again, %entry
  %v = load i32, ptr %cell, align 4
  ret i32 %v
}

define i32 @main() local_unnamed_addr {
  %r = call i32 @rec(i32 2)
  ret i32 %r
}

attributes #0 = { noinline norecurse }
