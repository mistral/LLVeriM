; A launch's kernel calls a helper `@f` that stores the thread's id to an internal global of space
; 0, waits at the barrier and loads it back; `@h` does the same with a global of space 1. The layout
; LLVM gives NVPTX has no `A`, so its alloca space is 0 (`TargetParser/TargetDataLayout.cpp:458-475`).
; At `-O2` FunctionAttrs infers `norecurse` for both helpers and GlobalOpt makes `@G` a local of `@f`,
; which folds to `ret i32 1` (`c109b-norecurse-launch-space0.O2.ll`), while it keeps `@H`: it
; localizes a global of the alloca space only (`Transforms/IPO/GlobalOpt.cpp:1485`). In the input
; every thread reads the last store after the barrier, so all but one read another thread's id.
; Clang puts CUDA's and HIP's device globals, function-local statics included, in space 1.
; Ours: the launch is `unsupported` at its start (`Module.launchLocalizable`, R09).
target datalayout = "e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64"
target triple = "nvptx64-nvidia-cuda"

@G = internal global i32 0, align 4
@H = internal addrspace(1) global i32 0, align 4

define internal i32 @f(i32 %id) noinline {
entry:
  store i32 %id, ptr @G, align 4
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %v = load i32, ptr @G, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}

define internal i32 @h(i32 %id) noinline {
entry:
  store i32 %id, ptr addrspace(1) @H, align 4
  call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %v = load i32, ptr addrspace(1) @H, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}

define ptx_kernel void @k(ptr %out) {
entry:
  %t = call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %r = call i32 @f(i32 %t)
  %r2 = call i32 @h(i32 %t)
  %s = add i32 %r, %r2
  %i = zext i32 %t to i64
  %p = getelementptr inbounds i32, ptr %out, i64 %i
  store i32 %s, ptr %p, align 4
  ret void
}

declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32)
declare i32 @llvm.nvvm.read.ptx.sreg.tid.x()
