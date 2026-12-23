# tinygo_longjmp for x86-64, as TinyGo v0.45.0's runtime does it: rbx = frame, rsp = JumpSP, rbp = the
# frame pointer saved at offset 16, jump to JumpPC.
# TinyGo's code is under the BSD 3-Clause License; see llvm2lean/THIRD-PARTY.md.
    .text
    .globl tinygo_longjmp
    .type tinygo_longjmp, @function
tinygo_longjmp:
    movq %rdi, %rbx
    movq 0(%rdi), %rsp
    movq 16(%rdi), %rbp
    movq 8(%rdi), %rax
    jmpq *%rax
    .section .note.GNU-stack,"",@progbits
