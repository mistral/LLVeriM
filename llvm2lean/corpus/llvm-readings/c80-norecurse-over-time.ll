; A `norecurse` cycle closed over time: `main` calls `@f`, which calls `@g` (given 0, `@g` calls
; nothing) and returns; later `main` calls `@g`, which calls `@f`. No stack holds a cycle: `@f`
; calls `@g` only when its second argument is not 0. `@f` stores to an internal global before it
; loads it, and GlobalOpt localizes the global (`c80-norecurse-over-time.globalopt.ll`): each
; activation still reads its own store, exit 6.
; CLANG: no
; LangRef c46feed:2520-2530: the dynamic call graph holds the cycle `@f` -> `@g` -> `@f` over time,
; on no stack. Ours: defined, exit 6.
; PASSES: globalopt
@G = internal global i32 0
@out = global i32 0
define internal i32 @f(i32 %v, i32 %k) noinline norecurse {
entry:
  store i32 %v, ptr @G
  %t = icmp ne i32 %k, 0
  br i1 %t, label %call, label %done
call:
  call void @g(i32 0)
  br label %done
done:
  %r = load i32, ptr @G
  ret i32 %r
}
define void @g(i32 %k) noinline {
entry:
  %t = icmp ne i32 %k, 0
  br i1 %t, label %call, label %done
call:
  %x = call i32 @f(i32 5, i32 0)
  store i32 %x, ptr @out
  br label %done
done:
  ret void
}
define i32 @main() {
  %a = call i32 @f(i32 1, i32 1)
  call void @g(i32 1)
  %b = load i32, ptr @out
  %s = add i32 %a, %b
  ret i32 %s
}
