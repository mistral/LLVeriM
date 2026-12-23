; As `c83`, the caller's load on a path the run never takes (`@flag` is 0); `@leak` also counts its
; calls in `@cnt`, so its call stays where it is. The Attributor gives `@leak`'s result
; `dereferenceable(4)` (`c85-frame-load-speculated.attributor.ll`): it reads the returned frame's
; `alloca` as still loadable without UB after the return, the reading of a load outside the
; lifetime as poison (c46feed:3830-3832). With that attribute SimplifyCFG hoists the load above the
; branch (`c85-frame-load-speculated.attributor,simplifycfg.ll`), so the run executes it; `opt -O2
; -attributor-enable=full` does the same (not stored: the recheck runs passes, not options).
; CLANG: no
; LangRef c46feed:12323-12327 against :3830-3832. Ours (0.2.0): exit 6 (the load is never run);
; on the hoisted form the load gives poison (`Mem.endAll`), the `select` drops it, exit 6. The
; reading this case supports: the Attributor's, a load from a returned frame is not UB.
; PASSES: attributor simplifycfg attributor,simplifycfg
@flag = global i32 0
@cnt = global i32 0
define ptr @leak() noinline {
  %a = alloca i32, align 4
  store i32 7, ptr %a, align 4
  %k = load i32, ptr @cnt, align 4
  %k1 = add i32 %k, 1
  store i32 %k1, ptr @cnt, align 4
  ret ptr %a
}
define i32 @main() {
entry:
  %p = call ptr @leak()
  %c0 = load i32, ptr @flag, align 4
  %c = icmp ne i32 %c0, 0
  br i1 %c, label %then, label %join
then:
  %v = load i32, ptr %p, align 4
  br label %join
join:
  %x = phi i32 [ %v, %then ], [ 5, %entry ]
  %n = load i32, ptr @cnt, align 4
  %s = add i32 %x, %n
  ret i32 %s
}
