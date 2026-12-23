; Mutation of ptr_callee_out.ll for ArgvStrSimTopPcoExamples (rule 6 of .sim.top): @main passes
; @put a second slot %y holding 0, in place of %x holding argc. LLVM2Lean returns 0, not 1.
define void @put(ptr %out, ptr %x) {
  store ptr %x, ptr %out, align 8
  ret void
}

define i32 @get(ptr %slot) {
  %p = load ptr, ptr %slot, align 8
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

define i32 @main(i32 %argc, ptr %argv) {
  %x = alloca i32, align 4
  %y = alloca i32, align 4
  %slot = alloca ptr, align 8
  store i32 %argc, ptr %x, align 4
  store i32 0, ptr %y, align 4
  call void @put(ptr %slot, ptr %y)
  %v = call i32 @get(ptr %slot)
  ret i32 %v
}
