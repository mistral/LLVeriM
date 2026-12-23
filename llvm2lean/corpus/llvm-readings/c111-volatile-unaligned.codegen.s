	.att_syntax
	.file	"c111-volatile-unaligned.ll"
	.text
	.globl	ld32                            # -- Begin function ld32
	.prefalign	4, .Lfunc_end0, nop
	.type	ld32,@function
ld32:                                   # @ld32
# %bb.0:
	movl	(%rdi), %eax
	retq
.Lfunc_end0:
	.size	ld32, .Lfunc_end0-ld32
                                        # -- End function
	.globl	st64                            # -- Begin function st64
	.prefalign	4, .Lfunc_end1, nop
	.type	st64,@function
st64:                                   # @st64
# %bb.0:
	movq	%rsi, (%rdi)
	retq
.Lfunc_end1:
	.size	st64, .Lfunc_end1-st64
                                        # -- End function
	.globl	stf                             # -- Begin function stf
	.prefalign	4, .Lfunc_end2, nop
	.type	stf,@function
stf:                                    # @stf
# %bb.0:
	movsd	%xmm0, (%rdi)
	retq
.Lfunc_end2:
	.size	stf, .Lfunc_end2-stf
                                        # -- End function
	.globl	stfc                            # -- Begin function stfc
	.prefalign	4, .Lfunc_end3, nop
	.type	stfc,@function
stfc:                                   # @stfc
# %bb.0:
	movabsq	$4607182418800017408, %rax      # imm = 0x3FF0000000000000
	movq	%rax, (%rdi)
	retq
.Lfunc_end3:
	.size	stfc, .Lfunc_end3-stfc
                                        # -- End function
	.globl	pk                              # -- Begin function pk
	.prefalign	4, .Lfunc_end4, nop
	.type	pk,@function
pk:                                     # @pk
# %bb.0:
	movl	1(%rdi), %eax
	retq
.Lfunc_end4:
	.size	pk, .Lfunc_end4-pk
                                        # -- End function
	.globl	pks                             # -- Begin function pks
	.prefalign	4, .Lfunc_end5, nop
	.type	pks,@function
pks:                                    # @pks
# %bb.0:
	movl	%esi, 1(%rdi)
	retq
.Lfunc_end5:
	.size	pks, .Lfunc_end5-pks
                                        # -- End function
	.globl	main                            # -- Begin function main
	.prefalign	4, .Lfunc_end6, nop
	.type	main,@function
main:                                   # @main
# %bb.0:
	movl	$7, -4(%rsp)
	movl	-4(%rsp), %eax
	retq
.Lfunc_end6:
	.size	main, .Lfunc_end6-main
                                        # -- End function
	.section	".note.GNU-stack","",@progbits
	.addrsig
