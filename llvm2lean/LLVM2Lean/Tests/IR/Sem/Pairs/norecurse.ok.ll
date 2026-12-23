; norecurse: the same function on an argument that does not recurse.
define i32 @f(i32 %n) norecurse {
entry:
  %c = icmp eq i32 %n, 0
  br i1 %c, label %z, label %s
z:
  ret i32 0
s:
  %m = sub i32 %n, 1
  %r = call i32 @f(i32 %m)
  %r1 = add i32 %r, 1
  ret i32 %r1
}
define i32 @main() {
  %r = call i32 @f(i32 0)
  ret i32 %r
}
