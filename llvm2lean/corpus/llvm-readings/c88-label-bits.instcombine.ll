; ModuleID = 'c88-label-bits.ll'
source_filename = "c88-label-bits.ll"

@g = global i32 0
@sink = global i64 0

define i32 @main() {
entry:
  store i64 ptrtoint (ptr blockaddress(@main, %bb) to i64), ptr @sink, align 8
  indirectbr ptr blockaddress(@main, %bb), [label %bb]

bb:                                               ; preds = %entry
  %r = and i32 ptrtoint (ptr blockaddress(@main, %bb) to i32), 7
  %r10 = add nuw nsw i32 %r, 10
  ret i32 %r10
}
