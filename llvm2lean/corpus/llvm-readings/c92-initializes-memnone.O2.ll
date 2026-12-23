; ModuleID = 'c92-initializes-memnone.ll'
source_filename = "c92-initializes-memnone.ll"

; Function Attrs: nofree nosync memory(none)
declare void @h(ptr initializes((0, 4))) local_unnamed_addr #0

declare void @h2(ptr noalias, ptr initializes((0, 4))) local_unnamed_addr

; Function Attrs: nofree nosync memory(argmem: write)
define noundef i32 @f(ptr nofree writeonly captures(address) initializes((0, 4)) %p) local_unnamed_addr #1 {
  store i32 5, ptr %p, align 4
  tail call void @h(ptr nonnull %p)
  ret i32 5
}

define i32 @g(ptr initializes((0, 4)) %p) local_unnamed_addr {
  store i32 5, ptr %p, align 4
  tail call void @h2(ptr nonnull %p, ptr nonnull %p)
  %v = load i32, ptr %p, align 4
  ret i32 %v
}

attributes #0 = { nofree nosync memory(none) }
attributes #1 = { nofree nosync memory(argmem: write) }
