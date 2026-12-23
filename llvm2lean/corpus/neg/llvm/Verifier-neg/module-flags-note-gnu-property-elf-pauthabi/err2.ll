
; RUN: not llvm-as err2.ll -o /dev/null 2>&1 | FileCheck %s

!llvm.module.flags = !{!0}

!0 = !{i32 1, !"aarch64-elf-pauthabi-version", i32 31}
