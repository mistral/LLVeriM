; A call-site range with the declaration's noundef (LangRef c46feed:1325-1326: "the intersection of
; their implied semantics applies"): puts returns a nonnegative count (1 here, 2 in llubi), outside
; [0, 1), so poison, and the declaration's noundef makes that UB. A check of the
; declaration's attributes alone, before the call site's range, misses it.
@.s = private constant [3 x i8] c"hi\00"
declare noundef i32 @puts(ptr)
define i32 @main() {
  %r = call range(i32 0, 1) i32 @puts(ptr @.s)
  ret i32 5
}
