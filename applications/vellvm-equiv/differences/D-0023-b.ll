; D-0023 instance: `free` declared `nofree` through an attribute group, called on a block malloc'd before the call. Vellvm ignores FNATTR_Nofree (ret 0); LLVM2Lean: UB "nofree: a function frees memory that existed when it was called". F4..F6 exclude it (FragX.declOk free clause).
declare ptr @malloc(i64)
declare void @free(ptr) #0
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i32 7, ptr %p, align 4
  call void @free(ptr %p)
  ret i32 0
}
attributes #0 = { nofree nounwind }
