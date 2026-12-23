	.att_syntax
	.file	"c107-contract-cross.ll"
	.text
	.globl	viaslot                         # -- Begin function viaslot
	.prefalign	4, .Lfunc_end0, nop
	.type	viaslot,@function
viaslot:                                # @viaslot
# %bb.0:
	vfmadd213sd	%xmm2, %xmm1, %xmm0     # xmm0 = (xmm1 * xmm0) + xmm2
	retq
.Lfunc_end0:
	.size	viaslot, .Lfunc_end0-viaslot
                                        # -- End function
	.globl	viamem                          # -- Begin function viamem
	.prefalign	4, .Lfunc_end1, nop
	.type	viamem,@function
viamem:                                 # @viamem
# %bb.0:
	vmulsd	%xmm1, %xmm0, %xmm0
	vmovsd	%xmm0, (%rdi)
	vaddsd	%xmm2, %xmm0, %xmm0
	retq
.Lfunc_end1:
	.size	viamem, .Lfunc_end1-viamem
                                        # -- End function
	.globl	viacall                         # -- Begin function viacall
	.prefalign	4, .Lfunc_end2, nop
	.type	viacall,@function
viacall:                                # @viacall
# %bb.0:
	vfmadd213sd	%xmm2, %xmm1, %xmm0     # xmm0 = (xmm1 * xmm0) + xmm2
	retq
.Lfunc_end2:
	.size	viacall, .Lfunc_end2-viacall
                                        # -- End function
	.globl	main                            # -- Begin function main
	.prefalign	4, .Lfunc_end3, nop
	.type	main,@function
main:                                   # @main
# %bb.0:
	movl	$21, %eax
	retq
.Lfunc_end3:
	.size	main, .Lfunc_end3-main
                                        # -- End function
	.section	".note.GNU-stack","",@progbits
	.addrsig
