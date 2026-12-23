
; ---- B1 driver, shared part: appended after the case's target.ll ----
@.chk.fmt = private unnamed_addr constant [24 x i8] c"#%d: got %d, want %d%s\0A\00"
@.chk.ok = private unnamed_addr constant [1 x i8] c"\00"
@.chk.bad = private unnamed_addr constant [10 x i8] c"  <-- BUG\00"

declare i32 @printf(ptr, ...)

; Prints one line per input and returns 1 when `got` differs from the specified value `want`.
; The parameters are `noundef`, as Clang emits for a C `int` parameter: passing a poison result is UB.
define i32 @chk(i32 noundef %id, i32 noundef %got, i32 noundef %want) {
  %bad = icmp ne i32 %got, %want
  %tag = select i1 %bad, ptr @.chk.bad, ptr @.chk.ok
  %r = call i32 (ptr, ...) @printf(ptr @.chk.fmt, i32 %id, i32 %got, i32 %want, ptr %tag)
  %n = zext i1 %bad to i32
  ret i32 %n
}

@.chk64.fmt = private unnamed_addr constant [28 x i8] c"#%d: got %lld, want %lld%s\0A\00"

; As @chk, for 64-bit results.
define i32 @chk64(i32 noundef %id, i64 noundef %got, i64 noundef %want) {
  %bad = icmp ne i64 %got, %want
  %tag = select i1 %bad, ptr @.chk.bad, ptr @.chk.ok
  %r = call i32 (ptr, ...) @printf(ptr @.chk64.fmt, i32 %id, i64 %got, i64 %want, ptr %tag)
  %n = zext i1 %bad to i32
  ret i32 %n
}
