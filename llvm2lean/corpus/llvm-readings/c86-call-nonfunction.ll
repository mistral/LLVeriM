; Calls through pointers that designate no function, a label address and poison aside, one path
; each, chosen by `@sel` (0 here, so the run takes the call through a global variable): a global
; variable (`@gv`), the caller's own `alloca`, and an integer address (`inttoptr` of 4096). No pass
; marks any of the three paths unreachable or deletes a call (`c86-call-nonfunction.instcombine.ll`,
; `c86-call-nonfunction.simplifycfg.ll`); InstCombine and SimplifyCFG act only on a null or `undef`
; callee (`c59`). llubi resolves a callee by its address among the functions' and reports any other
; as UB ("Indirect call through invalid function pointer", `Interpreter.cpp:2063-2067`).
; CLANG: no
; LangRef c46feed: no text gives a call through such a pointer a meaning. Ours (0.2.0):
; `unsupported` (`Callee.resolve`); the reading this case supports: llubi's, UB.
; PASSES: instcombine simplifycfg
@sel = global i32 0
@gv = global i32 0
define i32 @main() {
entry:
  %a = alloca i32, align 4
  %s = load i32, ptr @sel, align 4
  switch i32 %s, label %done [ i32 0, label %cg
                               i32 1, label %ca
                               i32 2, label %ci ]
cg:
  call void @gv()
  br label %done
ca:
  call void %a()
  br label %done
ci:
  call void inttoptr (i64 4096 to ptr)()
  br label %done
done:
  %r = phi i32 [ 1, %cg ], [ 2, %ca ], [ 3, %ci ], [ 0, %entry ]
  ret i32 %r
}
