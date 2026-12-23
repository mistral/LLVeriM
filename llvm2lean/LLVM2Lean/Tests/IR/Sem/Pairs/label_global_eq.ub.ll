; A label address compared with a pointer to data, from memory: UB as well.
@tbl = global [2 x ptr] [ptr blockaddress(@main, %a), ptr blockaddress(@main, %b)]
@g = global i32 0
define i32 @main() {
entry:
  %p = load ptr, ptr @tbl
  %c = icmp eq ptr %p, @g
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 2
}
