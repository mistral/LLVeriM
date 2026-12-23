; D-0035: a silent cycle in a `mustprogress` function. Vellvm diverges (no rule for the
; attribute); LLVM2Lean reports UB (LangRef c46feed:2968-2969). Same as
; ../../llvm2lean/corpus/stage0/fidelity/mustprogress.ll.
define i32 @main() mustprogress {
entry:
  br label %h
h:
  br label %h
}
