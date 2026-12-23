; UB: indirect call through a block address (Step.lean codeTy). llubi: invalid function pointer.
define i32 @g() {
entry:
  br label %bb
bb:
  ret i32 1
}
define i32 @main() {
  %r = call i32 blockaddress(@g, %bb)()
  ret i32 %r
}
