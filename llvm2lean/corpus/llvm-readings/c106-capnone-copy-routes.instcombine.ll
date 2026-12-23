; ModuleID = 'c106-capnone-copy-routes.ll'
source_filename = "c106-capnone-copy-routes.ll"

@observed = global ptr null
@g_rmw = global i64 0
@g_cx = global i64 0

; Function Attrs: noinline
define ptr @id(ptr captures(none) %p) #0 {
  ret ptr %p
}

; Function Attrs: noinline
define void @st(ptr captures(none) %p) #0 {
  store ptr %p, ptr @observed, align 8
  ret void
}

; Function Attrs: noinline
define void @leak_rmw(ptr captures(none) %p) #0 {
  %t = alloca ptr, align 8
  store ptr %p, ptr %t, align 8
  %i = atomicrmw or ptr %t, i64 0 seq_cst, align 8
  store i64 %i, ptr @g_rmw, align 4
  ret void
}

; Function Attrs: noinline
define void @leak_cx(ptr captures(none) %p) #0 {
  %t = alloca ptr, align 8
  store ptr %p, ptr %t, align 8
  %pr = cmpxchg ptr %t, i64 0, i64 0 seq_cst seq_cst, align 8
  %i = extractvalue { i64, i1 } %pr, 0
  store i64 %i, ptr @g_cx, align 4
  ret void
}

define i32 @ret_copy() {
  %a = alloca i32, align 4
  %r = call ptr @id(ptr nonnull %a)
  ret i32 0
}

define i32 @glob_copy() {
  %a = alloca i32, align 4
  call void @st(ptr nonnull %a)
  ret i32 0
}

define i32 @rmw_copy() {
  %a = alloca i32, align 4
  call void @leak_rmw(ptr nonnull %a)
  ret i32 0
}

define i32 @cmpxchg_copy() {
  %a = alloca i32, align 4
  call void @leak_cx(ptr nonnull %a)
  ret i32 0
}

define i32 @main() {
  ret i32 0
}

attributes #0 = { noinline }
