; !range metadata on a call to a definition that returns noundef: 7 is outside [0, 1), so the
; metadata makes it poison, which @f's noundef makes UB here (checkAttrsAll: every source at
; once). llubi checks @f's noundef on 7, then applies the metadata, and returns 5. Finding F3; UB by
; composition of !range's poison return and noundef; an llubi difference.
define noundef i32 @f() {
  ret i32 7
}
define i32 @main() {
  %r = call i32 @f(), !range !0
  ret i32 5
}
!0 = !{i32 0, i32 1}
