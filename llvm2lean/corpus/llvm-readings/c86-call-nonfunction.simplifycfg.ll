; ModuleID = 'c86-call-nonfunction.ll'
source_filename = "c86-call-nonfunction.ll"

@sel = global i32 0
@gv = global i32 0

define i32 @main() {
entry:
  %a = alloca i32, align 4
  %s = load i32, ptr @sel, align 4
  switch i32 %s, label %done [
    i32 0, label %cg
    i32 1, label %ca
    i32 2, label %ci
  ]

cg:                                               ; preds = %entry
  call void @gv()
  br label %done

ca:                                               ; preds = %entry
  call void %a()
  br label %done

ci:                                               ; preds = %entry
  call void inttoptr (i64 4096 to ptr)()
  br label %done

done:                                             ; preds = %ci, %ca, %cg, %entry
  %r = phi i32 [ 1, %cg ], [ 2, %ca ], [ 3, %ci ], [ 0, %entry ]
  ret i32 %r
}
