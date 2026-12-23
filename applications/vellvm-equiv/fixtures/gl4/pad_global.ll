; GlobalsLive4: a global with padding (D-0027).
; {i8, i32} has 3 padding bytes after the i8, so FragmentX.padFree rejects it and
; GlobalPtr's "no padding" clause fails at its block.
@s = global {i8, i32} {i8 1, i32 2}

define i32 @main() {
  ret i32 0
}
