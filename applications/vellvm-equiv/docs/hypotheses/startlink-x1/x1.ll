; startlink-x1 witness: an F4 main whose 1-byte align-1 alloca the linked run places at
; address 1, while the unlinked run places it at 16 under every LibOk oracle.
; The malloc declaration makes the link add @__llvm2lean.errno (Start.needsErrno), placed at 16.
; %b is placed low (oracle answer 8), so floor = 12 and the bump candidate alignUp 16 12 = 16 is
; errno's block in the linked run; Layout.decode falls back to its `align` candidate 1.
declare ptr @malloc(i64)

define i32 @main() {
  %b = alloca i32, align 8
  %c = alloca i8, align 1
  store i32 5, ptr %b, align 8
  store i8 7, ptr %c, align 1
  %v = load i8, ptr %c, align 1
  %r = zext i8 %v to i32
  ret i32 %r
}
