	.att_syntax
	.file	"c125-contract-fdiv.ll"
	.section	.rodata.cst8,"aM",@progbits,8
	.p2align	3, 0x0                          # -- Begin function viadiv
.LCPI0_0:
	.quad	0x3fe0000000000000              # double 0.5
	.text
	.globl	viadiv
	.prefalign	4, .Lfunc_end0, nop
	.type	viadiv,@function
viadiv:                                 # @viadiv
# %bb.0:
	vfmadd132sd	.LCPI0_0(%rip), %xmm1, %xmm0 # xmm0 = (xmm0 * mem) + xmm1
	retq
.Lfunc_end0:
	.size	viadiv, .Lfunc_end0-viadiv
                                        # -- End function
	.section	.rodata.cst8,"aM",@progbits,8
	.p2align	3, 0x0                          # -- Begin function keep
.LCPI1_0:
	.quad	0x4008000000000000              # double 3
	.text
	.globl	keep
	.prefalign	4, .Lfunc_end1, nop
	.type	keep,@function
keep:                                   # @keep
# %bb.0:
	vdivsd	.LCPI1_0(%rip), %xmm0, %xmm0
	vaddsd	%xmm1, %xmm0, %xmm0
	retq
.Lfunc_end1:
	.size	keep, .Lfunc_end1-keep
                                        # -- End function
	.section	.rodata.cst8,"aM",@progbits,8
	.p2align	3, 0x0                          # -- Begin function plain
.LCPI2_0:
	.quad	0x3fe0000000000000              # double 0.5
	.text
	.globl	plain
	.prefalign	4, .Lfunc_end2, nop
	.type	plain,@function
plain:                                  # @plain
# %bb.0:
	vmulsd	.LCPI2_0(%rip), %xmm0, %xmm0
	vaddsd	%xmm1, %xmm0, %xmm0
	retq
.Lfunc_end2:
	.size	plain, .Lfunc_end2-plain
                                        # -- End function
	.globl	main                            # -- Begin function main
	.prefalign	4, .Lfunc_end3, nop
	.type	main,@function
main:                                   # @main
# %bb.0:
	movl	$14, %eax
	retq
.Lfunc_end3:
	.size	main, .Lfunc_end3-main
                                        # -- End function
	.section	".note.GNU-stack","",@progbits
	.addrsig
