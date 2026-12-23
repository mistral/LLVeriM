; ModuleID = 'c101-env-keep-unread.ll'
source_filename = "c101-env-keep-unread.ll"

@G = local_unnamed_addr global ptr null

; Function Attrs: nounwind memory(inaccessiblemem: readwrite)
declare void @k() local_unnamed_addr #0

; Function Attrs: nounwind memory(read, inaccessiblemem: readwrite)
declare void @kr() local_unnamed_addr #1

declare void @ext() local_unnamed_addr

define void @f(ptr readonly captures(none) %p) local_unnamed_addr {
  tail call void @k()
  store ptr null, ptr @G, align 8
  tail call void @ext()
  ret void
}

define void @fr(ptr readonly %p) local_unnamed_addr {
  store ptr %p, ptr @G, align 8
  tail call void @kr()
  store ptr null, ptr @G, align 8
  tail call void @ext()
  ret void
}

define noundef i32 @main() local_unnamed_addr {
  tail call void @k()
  store ptr null, ptr @G, align 8
  tail call void @ext()
  ret i32 1
}

define i32 @ctl() local_unnamed_addr {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  store ptr %a, ptr @G, align 8
  call void @kr()
  store ptr null, ptr @G, align 8
  call void @ext()
  %v = load i32, ptr %a, align 4
  ret i32 %v
}

attributes #0 = { nounwind memory(inaccessiblemem: readwrite) }
attributes #1 = { nounwind memory(read, inaccessiblemem: readwrite) }
