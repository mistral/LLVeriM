; A volatile cmpxchg and a volatile atomicrmw: each runs as the atomic one; exit status 42.
define i32 @main() {
entry:
  %w = alloca i32, align 4
  %q = alloca i64, align 8
  store i32 3, ptr %w, align 4
  store i64 4, ptr %q, align 8
  %r = cmpxchg volatile ptr %w, i32 3, i32 30 seq_cst seq_cst, align 4
  %ok = extractvalue { i32, i1 } %r, 1
  %o = atomicrmw volatile add ptr %q, i64 8 monotonic, align 8
  %vw = load i32, ptr %w, align 4
  %vq = load i64, ptr %q, align 8
  %eq = trunc i64 %vq to i32
  %s = add i32 %vw, %eq
  %res = select i1 %ok, i32 %s, i32 0
  ret i32 %res
}
