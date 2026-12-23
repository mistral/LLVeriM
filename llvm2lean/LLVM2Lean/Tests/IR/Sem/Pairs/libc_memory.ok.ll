; malloc declared memory(inaccessiblemem: readwrite), as LLVM infers it: ret 0.
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  ret i32 0
}
declare ptr @malloc(i64) memory(inaccessiblemem: readwrite)
