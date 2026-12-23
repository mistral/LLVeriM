; A store by a function whose memory(read) forbids writes: immediate UB (LangRef c46feed:2334-2336).
; Reduced from third_party/vellvm/tests/ub/call-fn-attrs.ll (@mem_read_writes_global, ASSERT UB 99).
@g = global i32 0

define void @mem_read_writes_global() memory(read) {
  store i32 1, ptr @g
  ret void
}

define i32 @main() {
  call void @mem_read_writes_global()
  %v = load i32, ptr @g
  ret i32 %v
}
