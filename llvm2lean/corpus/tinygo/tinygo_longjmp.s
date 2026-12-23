# tinygo_longjmp for x86-64, as TinyGo's runtime does it: rbx = frame, rsp = JumpSP, jump to JumpPC.
# TinyGo's code is under the BSD 3-Clause License; see llvm2lean/THIRD-PARTY.md.
    .text
    .globl tinygo_longjmp
    .type tinygo_longjmp, @function
tinygo_longjmp:
    movq %rdi, %rbx
    movq 0(%rdi), %rsp
    movq 8(%rdi), %rax
    jmpq *%rax
    .section .note.GNU-stack,"",@progbits
