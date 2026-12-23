; ModuleID = 'c109b-norecurse-launch-space0.ll'
source_filename = "c109b-norecurse-launch-space0.ll"
target datalayout = "e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64"
target triple = "nvptx64-nvidia-cuda"

@H = internal unnamed_addr addrspace(1) global i32 0, align 4

; Function Attrs: noinline norecurse nounwind
define internal fastcc range(i32 0, 2) i32 @f(i32 range(i32 0, 1024) %id) unnamed_addr #0 {
entry:
  tail call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  ret i32 1
}

; Function Attrs: noinline norecurse nounwind
define internal fastcc range(i32 0, 2) i32 @h(i32 range(i32 0, 1024) %id) unnamed_addr #0 {
entry:
  store i32 %id, ptr addrspace(1) @H, align 4
  tail call void @llvm.nvvm.barrier.cta.sync.aligned.all(i32 0)
  %v = load i32, ptr addrspace(1) @H, align 4
  %own = icmp eq i32 %v, %id
  %r = zext i1 %own to i32
  ret i32 %r
}

; Function Attrs: norecurse nounwind
define ptx_kernel void @k(ptr nofree writeonly captures(none) %out) local_unnamed_addr #1 {
entry:
  %t = tail call i32 @llvm.nvvm.read.ptx.sreg.tid.x()
  %r = tail call fastcc i32 @f(i32 %t)
  %r2 = tail call fastcc i32 @h(i32 %t)
  %s = add nuw nsw i32 %r2, %r
  %i = zext nneg i32 %t to i64
  %p = getelementptr inbounds nuw [4 x i8], ptr %out, i64 %i
  store i32 %s, ptr %p, align 4
  ret void
}

; Function Attrs: convergent nocallback nounwind
declare void @llvm.nvvm.barrier.cta.sync.aligned.all(i32) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none)
declare noundef range(i32 0, 1024) i32 @llvm.nvvm.read.ptx.sreg.tid.x() #3

attributes #0 = { noinline norecurse nounwind }
attributes #1 = { norecurse nounwind }
attributes #2 = { convergent nocallback nounwind }
attributes #3 = { mustprogress nocallback nofree nosync nounwind speculatable willreturn memory(none) }
