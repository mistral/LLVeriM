; claim: LangRef c46feed:5624-5627 allows ptrtoint and arithmetic on a block address "so long as the
; original value is reconstituted before the indirectbr". Ours: `unsupported` at the
; `ptrtoint` (ledger row R38: inspecting the bits is UB, which the semantics does not follow; docs:
; readings of LangRef, "Inspecting a label address"). llubi: ret 7.
target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
target triple = "x86_64-unknown-linux-gnu"
define i32 @main() {
entry:
  %i = ptrtoint ptr blockaddress(@main, %a) to i64
  %j = add i64 %i, 8
  %k = sub i64 %j, 8
  %p = inttoptr i64 %k to ptr
  indirectbr ptr %p, [label %a]
a:
  ret i32 7
}
