; AlignedRun does not follow from UB-freedom (D-0009, global variant).
; A [32 x i8] global: Vellvm logs it at its preferred alignment 1 (declAlign), so the
; `load i32, align 4` is RunHypF3.BadAlign; LLVM2Lean places a global larger than 128 bits at
; 16 (Ty.globalAlign, DataLayout.lean:160), so the same load is aligned and defined at every oracle.
@g = global [32 x i8] c"\01\02\03\04\05\06\07\08\09\0A\0B\0C\0D\0E\0F\10\11\12\13\14\15\16\17\18\19\1A\1B\1C\1D\1E\1F\20"
define i32 @main() {
  %v = load i32, ptr @g, align 4
  ret i32 %v
}
