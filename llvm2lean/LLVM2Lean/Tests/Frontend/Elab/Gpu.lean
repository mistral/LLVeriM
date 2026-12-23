import LLVM2Lean.Tests.Frontend.Elab.AddrSpace

/-!
# Tests of the GPU constructs in the front end

(docs: threads and GPU launches, "GPU kernels in the front end")

Under `Options.gpu`, an `nvptx64` module elaborates with its kernels and their launch annotations
(`IR.Module.kernels`), the GPU intrinsics (`IR.GpuIntrinsic`), `convergent` on definitions, on
calls to definitions and on calls of GPU intrinsics (`IR.FnAttrs.convergent`), and the globals the
launch gives, with their kind (`IR.GlobalKind`). The module below has each, in the shapes Clang 23
writes for CUDA kernels (as in `LLVM2Lean/Tests/IR/Concurrency/Launch/*.ll`). Then what stays `unsupported`,
each with its reason, and what is unchanged without the GPU mode or on x86-64.
-/

namespace LLVM2Lean.Tests.Frontend.Elab.Gpu

open LLVM2Lean FVM LLVM2Lean.Frontend LLVM2Lean.IR LLVM2Lean.Tests.Frontend.Elab
open LLVM2Lean.Tests.Frontend.Elab.AddrSpace

/-! ## A kernel module -/

/-- A kernel with shared memory, a barrier, the thread's index, a convergent device function,
a space test, an `externally_initialized` constant, CUDA's `threadIdx` declaration and dynamic
shared memory. -/
def kernelSrc : String := nv "
%struct.__cuda_builtin_threadIdx_t = type { i8 }

@tile = internal unnamed_addr addrspace(3) global [16 x float] undef, align 4
@coef = dso_local addrspace(4) externally_initialized constant [2 x float] [float 1.0, float 2.0], align 4
@threadIdx = extern_weak dso_local addrspace(1) global %struct.__cuda_builtin_threadIdx_t, align 1
@dyn = external dso_local addrspace(3) global [0 x float], align 4

define internal void @dev(ptr %p) #1 {
  store float 0.0, ptr %p, align 4
  ret void
}

define dso_local ptx_kernel void @k(ptr noundef %out) #0 {
  %t = tail call noundef i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %i = zext i32 %t to i64
  %s = getelementptr inbounds [16 x float], ptr addrspace(3) @tile, i64 0, i64 %i
  %c = load float, ptr addrspace(4) @coef, align 4
  store float %c, ptr addrspace(3) %s, align 4
  tail call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  call void @dev(ptr %out) #2
  %sh = tail call i1 @llvm.nvvm.isspacep.shared(ptr %out)
  ret void
}

declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x() #3
declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #4
declare i1 @llvm.nvvm.isspacep.shared(ptr captures(none)) #3

attributes #0 = { convergent mustprogress nounwind \"nvvm.reqntid\"=\"16,16\" \"nvvm.minctasm\"=\"2\" \"uniform-work-group-size\" }
attributes #1 = { convergent nounwind }
attributes #2 = { convergent nounwind }
attributes #3 = { nocallback nofree nosync nounwind speculatable willreturn memory(none) }
attributes #4 = { convergent nocallback nounwind }
"

#guard gpuOk kernelSrc
-- Without the GPU mode, the triple is rejected first.
#guard rejects kernelSrc "GPU mode"

/-- The kernel's calls, in order. -/
def kernelCalls (m : IR.Module) : List Call :=
  (block m 1 0).insts.filterMap fun | .call c => some c | _ => none

#guard match elabGpu kernelSrc with
  | .ok m =>
    -- The kernel and its annotation (`"nvvm.minctasm"` is a hint, dropped).
    m.kernels == [{ fn := 1, launch := { reqntid := some [16, 16] } }] &&
    m.funcs.toList.map (·.cc) == [none, some ptxKernelCC] &&
    -- `convergent` kept on both definitions.
    m.funcs.toList.map (·.attrs.convergent) == [true, true] &&
    -- The globals with their kinds.
    m.globals.toList.map (fun g => (g.name, g.kind)) ==
      [("tile", .plain), ("coef", .externInit), ("threadIdx", .builtinVar), ("dyn", .dynShared)]
  | .error _ => false

#guard match elabGpu kernelSrc with
  | .ok m => match kernelCalls m with
    | [c₁, c₂, c₃, c₄] =>
      (c₁.callee matches .intrinsic (.gpu (.sreg .tid .x))) && !c₁.attrs.convergent &&
      -- The barrier's call is convergent by the intrinsic's table, without a call-site attribute.
      (c₂.callee matches .intrinsic (.gpu .barrierSync)) && c₂.attrs.convergent &&
      c₂.fty == { params := [.int 32], ret := .void } &&
      -- The call-site `convergent` on a call to a definition.
      (c₃.callee matches .defined 0) && c₃.attrs.convergent &&
      (c₄.callee matches .intrinsic (.gpu (.isspacep 3))) && c₄.fty == { params := [.ptr], ret := .int 1 }
    | _ => false
  | .error _ => false

-- The externally initialised constant keeps its initialiser, which is not its initial value.
#guard match elabGpu kernelSrc with
  | .ok m => (m.globals[1]?).any fun g => g.isConst && g.init.isSome && g.space == 4
  | .error _ => false

/-- `kernelSrc` with the kernel's attribute group `#0` replaced by `attrs`. -/
def withKernelAttrs (attrs : String) : String :=
  kernelSrc.replace "attributes #0 = { convergent mustprogress nounwind \"nvvm.reqntid\"=\"16,16\" \"nvvm.minctasm\"=\"2\" \"uniform-work-group-size\" }"
    s!"attributes #0 = \{ {attrs} }"

#guard match elabGpu (withKernelAttrs "nounwind \"nvvm.maxntid\"=\"256\"") with
  | .ok m => m.kernels == [{ fn := 1, launch := { maxntid := some [256] } }] && m.check &&
      (m.funcs[1]?).any (!·.attrs.convergent)
  | .error _ => false
-- Extents are trimmed, as LLVM's upgrade reads them; a missing extent is not written.
#guard match elabGpu (withKernelAttrs "\"nvvm.reqntid\"=\"32, 4, 2\"") with
  | .ok m => m.kernels.map (·.launch.reqntid) == [some [32, 4, 2]]
  | .error _ => false

/-! ## What stays `unsupported`, named -/

-- A kernel declaration, a kernel of another convention, a kernel with a result.
#guard gpuRejects (nv "declare ptx_kernel void @k()") "only a definition of convention ptx_kernel"
#guard gpuRejects (nv "define spir_kernel void @k() {
  ret void
}") "only a definition of convention ptx_kernel"
#guard gpuRejects (nv "define ptx_kernel i32 @k() {
  ret i32 0
}") "with a result"
-- Launch annotations: on a kernel only, positive extents, no clusters.
#guard gpuRejects (nv "define void @f() \"nvvm.reqntid\"=\"16\" {
  ret void
}") "not a kernel"
#guard gpuRejects (withKernelAttrs "\"nvvm.reqntid\"=\"0\"") "positive extents"
#guard gpuRejects (withKernelAttrs "\"nvvm.maxntid\"=\"1,2,3,4\"") "positive extents"
#guard gpuRejects (withKernelAttrs "\"nvvm.reqntid\"=\"x\"") "not extents"
#guard gpuRejects (withKernelAttrs "\"nvvm.cluster_dim\"=\"2\"") "clusters"
#guard gpuRejects (withKernelAttrs "\"nvvm.blocksareclusters\"") "clusters"
-- A write to a grid-constant parameter is UB the semantics does not check.
#guard gpuRejects (nv "define ptx_kernel void @k(i32 \"nvvm.grid_constant\" %x) {
  ret void
}") "nvvm.grid_constant"
-- The legacy annotations, which LLVM upgrades.
#guard gpuRejects (nv "define void @k() {
  ret void
}
!nvvm.annotations = !{!0}
!0 = !{ptr @k, !\"kernel\", i32 1}") "nvvm.annotations"
-- `convergent` on a declaration and on a call to one: the environment does not model it.
#guard gpuRejects (nv "declare void @ext() convergent") "convergent on a declaration"
#guard gpuRejects (nv "declare void @ext()
define void @f() {
  call void @ext() convergent
  ret void
}") "convergent on a call"
-- The other NVPTX intrinsics, each family with its reason.
#guard gpuRejects (nv "declare void @llvm.nvvm.barrier0()
define void @f() {
  call void @llvm.nvvm.barrier0()
  ret void
}") "an old name, which LLVM 23 upgrades"
#guard gpuRejects (nv "declare void @llvm.nvvm.barrier.cta.sync.all(i32)
define void @f() {
  call void @llvm.nvvm.barrier.cta.sync.all(i32 0)
  ret void
}") "a barrier other than"
#guard gpuRejects (nv "declare void @llvm.nvvm.membar.gl()
define void @f() {
  call void @llvm.nvvm.membar.gl()
  ret void
}") "PTX fence"
#guard gpuRejects (nv "declare i32 @llvm.nvvm.shfl.sync.down.i32(i32, i32, i32, i32)
define i32 @f(i32 %x) {
  %r = call i32 @llvm.nvvm.shfl.sync.down.i32(i32 -1, i32 %x, i32 1, i32 31)
  ret i32 %r
}") "warp collective"
#guard gpuRejects (nv "declare i32 @llvm.nvvm.read.ptx.sreg.laneid()
define i32 @f() {
  %r = call i32 @llvm.nvvm.read.ptx.sreg.laneid()
  ret i32 %r
}") "not a GPU intrinsic of the semantics"
-- The synchronization scopes of nvptx64, named as the target's.
#guard gpuRejects (nv "define i32 @f(ptr %p) {
  %x = atomicrmw add ptr %p, i32 1 syncscope(\"block\") monotonic
  ret i32 %x
}") "the synchronization scopes of nvptx64"
-- A GPU intrinsic at another type than its own: LLVM rejects the declaration.
#guard gpuRejects (nv "declare i64 @llvm.nvvm.read.ptx.sreg.tid.x()
define i64 @f() {
  %r = call i64 @llvm.nvvm.read.ptx.sreg.tid.x()
  ret i64 %r
}") "a type its intrinsic does not have"
-- `extern_weak` other than a CUDA built-in variable, and a built-in variable of another type.
#guard gpuRejects (nv "@w = extern_weak addrspace(1) global i32, align 4") "extern_weak linkage"
#guard gpuRejects (nv "@threadIdx = extern_weak addrspace(1) global i32, align 1")
  "extern_weak linkage"

/-! ## Unchanged without the GPU mode, and on x86-64 -/

-- Kernels, GPU intrinsics and `externally_initialized` stay rejected on x86-64, in either mode.
#guard rejects "define ptx_kernel void @k() {
  ret void
}" "kernels need the GPU mode"
#guard ((elabGpu "define ptx_kernel void @k() {
  ret void
}").toOption.isNone)
#guard rejects "declare i32 @llvm.nvvm.read.ptx.sreg.tid.x()
define i32 @f() {
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  ret i32 %t
}" "GPU intrinsics need the GPU mode"
#guard gpuRejects "declare i32 @llvm.nvvm.read.ptx.sreg.tid.x()
define i32 @f() {
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  ret i32 %t
}" "GPU intrinsics need the GPU mode"
#guard rejects "@g = externally_initialized global i32 0" "externally_initialized"
-- `convergent` on an x86-64 definition is dropped, at a call site rejected, as before.
#guard match elabGpu "define void @f() convergent {
  ret void
}" with
  | .ok m => m.check && (m.funcs[0]?).any (!·.attrs.convergent) && m.kernels.isEmpty
  | .error _ => false
#guard rejects "define void @g() {
  ret void
}
define void @f() {
  call void @g() convergent
  ret void
}" "convergent on a call"

end LLVM2Lean.Tests.Frontend.Elab.Gpu
