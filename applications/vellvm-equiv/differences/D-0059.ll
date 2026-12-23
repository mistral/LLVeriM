; D-0059: a {ptr} load over a pointer's bytes 0-3 and integer bytes 4-7 (RunHypF6 clause 6 NoPtrMix,
; arm 1 BadFragPtrLoad). Vellvm: i32 0 (a provenance-less pointer at the address the bytes give);
; LLVM2Lean fd07: unsupported (addrRead) at every oracle. Found as ptrmix-witness-fd07/agg_fragbits.ll.
define i32 @main() {
  %x = alloca i32, align 4
  %d = alloca ptr, align 8
  store ptr %x, ptr %d, align 8
  %h = getelementptr i8, ptr %d, i64 4
  store i32 0, ptr %h, align 4
  %v = load {ptr}, ptr %d, align 8
  %q = extractvalue {ptr} %v, 0
  %c = icmp eq ptr %q, null
  %r = zext i1 %c to i32
  ret i32 %r
}
