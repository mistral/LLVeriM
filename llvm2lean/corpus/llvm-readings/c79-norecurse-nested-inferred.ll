; `main` calls `@f`, which calls the `norecurse` function `@c` through a pointer, and `@c` calls
; `@f` again: `@f` (no attribute) has two activations on the stack, `@c` one. `@f` stores its
; argument to an internal global, makes the call, then loads the global: the outer activation reads
; the inner one's 2. At `-O2` FunctionAttrs infers `norecurse` for `@f` top down (its only callers
; are `norecurse`; `c79-norecurse-nested-inferred.O2.ll`, exit 2); once GlobalOpt runs after it
; (`opt -passes='lto<O2>'`, or `rpo-function-attrs,globalopt`:
; `c79-norecurse-nested-inferred.rpo-function-attrs,globalopt.ll`) the global is localized and the
; outer activation reads its own 1.
; A reading that judges only the stack copies of `norecurse` functions (`@c` once) finds no UB in
; the input.
; CLANG: yes
; LangRef c46feed:2520-2530: a `norecurse` function never occurs inside a cycle in the dynamic call
; graph; here `@c` is in the cycle `@f` -> `@c` -> `@f`. Ours: UB (`enterActive`: `@c` is on a cycle
; of the call stack; the test `nestedInferred` of `LLVM2Lean/Tests/IR/Sem/Pending.lean`).
; PASSES: rpo-function-attrs,globalopt
@G = internal global i32 0
define internal i32 @f(ptr %h, i32 %v) noinline {
entry:
  store i32 %v, ptr @G
  %nn = icmp ne ptr %h, null
  br i1 %nn, label %call, label %done
call:
  call void %h()
  br label %done
done:
  %r = load i32, ptr @G
  ret i32 %r
}
define void @c() noinline norecurse {
  %x = call i32 @f(ptr null, i32 2)
  ret void
}
define i32 @main() norecurse {
  %r = call i32 @f(ptr @c, i32 1)
  ret i32 %r
}
