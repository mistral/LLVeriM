; `opt -passes=function-attrs` output: `@f` is `nosync` because `@g` is `memory(none)`,
; which makes no access, so cannot synchronize: defined.
source_filename = "ns2.ll"
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"

declare i32 @g(i32) #0

declare i32 @gi(i32) #1

define i32 @f(i32 %x) #2 {
  %r = call i32 @g(i32 %x)
  ret i32 %r
}

define i32 @fi(i32 %x) #1 {
  %r = call i32 @gi(i32 %x)
  ret i32 %r
}

define noundef i32 @main() #2 {
  %a = call i32 @f(i32 1)
  ret i32 0
}

attributes #0 = { memory(none) }
attributes #1 = { memory(inaccessiblemem: readwrite) }
attributes #2 = { nofree nosync memory(none) }
