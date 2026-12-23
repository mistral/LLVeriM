; ModuleID = 'c89-cmpxchg-poison.ll'
source_filename = "c89-cmpxchg-poison.ll"

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #0

; Function Attrs: mustprogress noinline norecurse nounwind willreturn
define i32 @dead() local_unnamed_addr #1 {
  %a = alloca i32, align 4
  call void @llvm.lifetime.end.p0(ptr nonnull %a)
  %r = cmpxchg ptr %a, i32 6, i32 9 seq_cst seq_cst, align 4
  %v = extractvalue { i32, i1 } %r, 0
  ret i32 %v
}

; Function Attrs: mustprogress norecurse nounwind willreturn
define range(i32 0, 4) i32 @main() local_unnamed_addr #2 {
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
  %r = cmpxchg ptr %a, i32 poison, i32 9 seq_cst seq_cst, align 4
  %ok = extractvalue { i32, i1 } %r, 1
  %okz = zext i1 %ok to i32
  %m = load i32, ptr %a, align 4
  %is9 = icmp eq i32 %m, 9
  %two = select i1 %is9, i32 2, i32 0
  %s = or disjoint i32 %two, %okz
  %d = call i32 @dead()
  ret i32 %s
}

attributes #0 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #1 = { mustprogress noinline norecurse nounwind willreturn }
attributes #2 = { mustprogress norecurse nounwind willreturn }
