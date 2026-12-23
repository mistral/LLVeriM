; llvm.trap: the run ends in Outcome.trap (llvm2lean-run: ret abort); llubi does not support it. For a Lean #guard.
define i32 @main() {
  call void @llvm.trap()
  ret i32 0
}
declare void @llvm.trap()
