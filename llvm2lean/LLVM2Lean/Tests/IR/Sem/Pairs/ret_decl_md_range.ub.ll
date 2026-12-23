; !range metadata on a call with the declaration's noundef: puts returns 1 (2 in llubi), outside
; [0, 1), so the metadata makes it poison, which the declaration's noundef makes UB here: the
; metadata and the attributes are checked at once (checkAttrsAll). llubi applies the metadata
; after the attributes and returns 5. Finding F1b; UB by composition; an llubi difference.
@.s = private constant [3 x i8] c"hi\00"
declare noundef i32 @puts(ptr)
define i32 @main() {
  %r = call i32 @puts(ptr @.s), !range !0
  ret i32 5
}
!0 = !{i32 0, i32 1}
