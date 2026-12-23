import LLVM2Lean.Tests.IR.Sem.Pairs.Run

/-!
# UB/control pairs: the memory's access rules and the layout and contents of globals

Two rules of module initialisation (`IR.initModule`), each pinned by a program that is UB and a
control that differs in the rule's premise: the alignment of a global without `align`
(`IR.Global.blockAlign`, docs: modules and global values, "Alignment of a global without align") and
the zero padding of a global's initialiser (`IR.encodeInit`, docs: readings of LangRef, "Padding of
a global's initialiser"). GCC's torture tests `20071120-1` and `921117-1`, defined natively, depend
on these rules.

Then the access rules where the semantics answers `unsupported` rather than UB, or reads what
LangRef gives (docs: pointers, "Accesses through an address without provenance"): pointers without
provenance, a `tail` call's hidden frame (the C library's reads there too), a failed `cmpxchg` and
one on a dead object, integer leaves of aggregates.

Last, the alignment of an access after `llvm.ptrmask`, which sets the offset from the run's address:
the mask's anchor aligns the address on every layout, so the access is defined.
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.Memory

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-- An `align 16` load 16 bytes into a `[32 x i8]` global without `align`: misaligned under some
layout when the global is `linkonce_odr` (only the ABI alignment, 1, is known); aligned when it
is `internal`, which gets the preferred alignment, 16 for a global over 128 bits. -/
def globalAlign : Pair := ⟨include_str "global_align.ub.ll", include_str "global_align.ok.ll"⟩
#guard ubWith "misaligned access" globalAlign.ub
#guard verdict globalAlign.ok == .ret 0

/-- An `i64` over the padding byte of `{ [3 x i8], i32 }`: poison after a `store` of the struct
(padding "filled with undef", LangRef `store`), so the branch on it is UB; zero in a global
initialised with `zeroinitializer`. -/
def initPadding : Pair := ⟨include_str "init_padding.ub.ll", include_str "init_padding.ok.ll"⟩
#guard ubWith "br on poison" initPadding.ub
#guard verdict initPadding.ok == .ret 0

/-- A global initialised with `undef` is poison in every byte, padding included (`encodeInit`). -/
def initPaddingUndef : Pair :=
  ⟨include_str "init_padding_undef.ub.ll", include_str "init_padding_undef.ok.ll"⟩
#guard ubWith "br on poison" initPaddingUndef.ub
#guard verdict initPaddingUndef.ok == .ret 0
-- The tail past the store size too: `x86_fp80` stores 10 bytes in a 16-byte block.
#guard ubWith "br on poison" "@h = global x86_fp80 undef, align 16
define i32 @main() {
  %p = getelementptr inbounds i8, ptr @h, i64 12
  %v = load i8, ptr %p, align 1
  %c = icmp eq i8 %v, 0
  br i1 %c, label %a, label %b
a:
  ret i32 0
b:
  ret i32 1
}"

/-- **The run answers `unsupported`, and its message contains `needle`.** -/
def unsuppWith (needle src : String) (fname := "main") : Bool :=
  match verdict src (fname := fname) with
  | .unsupported why => hasSub why needle
  | _ => false

/-! ## Pointers without provenance (docs: pointers, "inttoptr: an address without provenance") -/

/-- A load through `inttoptr (ptrtoint %a)`: the pointer is based on `%a`
(`LangRef c46feed:3869-3871`), the one contributor of its integer's slice, whose block holds the
address, so the load reads `%a` (`provRes`, `PPtr.resolveR`; docs: pointers, "Resolving a pointer
made from an integer"), as llubi's 7, in a module whose every definition is `optnone`; as written,
LLVM's passes may move the cast across the exposure, so the load is `unsupported`
(`StG.exposureStands`; ledger R36). The control loads through `%a`. -/
def inttoptr : Pair := ⟨include_str "inttoptr.ub.ll", include_str "inttoptr.ok.ll"⟩
#guard unsuppWith "without provenance" inttoptr.ub
#guard verdict (inttoptr.ub.replace " {\n" " noinline optnone {\n") == .ret 7
#guard verdict inttoptr.ok == .ret 7

/-- A load through the address 0 without provenance is UB (the null pointer); the control loads
through the alloca. -/
def noprovNull : Pair := ⟨include_str "noprov_null.ub.ll", include_str "noprov_null.ok.ll"⟩
#guard ubWith "null pointer dereference" noprovNull.ub
#guard verdict noprovNull.ok == .ret 7

/-- `getelementptr inbounds` off a pointer without provenance whose only contributing block is the
alloca: the `inbounds` rule relative to it (`inboundsNoprov`; docs: memory access and addressing
operations, "getelementptr inbounds without provenance"), in bounds (4); without the flag the
address arithmetic is exact (4). -/
def gepNoprov : Pair := ⟨include_str "gep_noprov.ub.ll", include_str "gep_noprov.ok.ll"⟩
#guard verdict gepNoprov.ub == .ret 4
#guard verdict gepNoprov.ok == .ret 4

/-- `getelementptr nusw` past its object is defined unless the address computation wraps, decided
on this run's address (`LangRef c46feed:12979-12981`); with `inbounds` it is poison, and the branch
on it UB. -/
def gepNuswOob : Pair := ⟨include_str "gep_nusw_oob.ub.ll", include_str "gep_nusw_oob.ok.ll"⟩
#guard ubWith "br on poison" gepNuswOob.ub
#guard verdict gepNuswOob.ok == .ret 1
#guard verdict ((include_str "gep_nusw_oob.ok.ll").replace "nusw" "nuw") == .ret 1

/-! ## A `tail` call's hidden frame (docs: calls, "Tail calls") -/

/-- A `tail` callee storing through a pointer into its caller's frame is UB (a store to a stack
object outside its lifetime); the control's call is not `tail`. A `tail` callee loading through
one (`main2`) is UB too: the block is the caller's `alloca` and the call passes no `byval`
argument, which LLVM reads as the call not accessing it (`Mem.tailAllocaMsg`, `c01`). -/
def tailHidden : Pair := ⟨include_str "tail_hidden.ub.ll", include_str "tail_hidden.ok.ll"⟩
#guard ubWith "store to a caller's stack during a tail call" tailHidden.ub
#guard ubWith "load from a caller's alloca during a tail call" tailHidden.ub (fname := "main2")
#guard verdict tailHidden.ok == .ret 1

/-- **A `tail` or `musttail` callee's read of its caller's `alloca`** where the call passes no
`byval` argument: UB (`Mem.tailAllocaMsg`; LLVM 23.1.6's BasicAA reads the call as not accessing it,
`corpus/llvm-readings/c40` to `c46`), through a `musttail` call, a `tail` `llvm.memcpy`, a nested
call, a dynamic `alloca` and a failed `cmpxchg`. The controls: no `tail` (defined), the `alloca`
passed `byval` and read through the copy (defined), the read after the reveal (defined). -/
def tailAlloca : Pair := ⟨include_str "tail_alloca.ub.ll", include_str "tail_alloca.ok.ll"⟩
#guard ubWith "load from a caller's alloca during a tail call" tailAlloca.ub
#guard ubWith "load from a caller's alloca during a tail call" tailAlloca.ub (fname := "main2")
#guard ubWith "load from a caller's alloca during a tail call" tailAlloca.ub (fname := "main3")
#guard ubWith "load from a caller's alloca during a tail call" tailAlloca.ub (fname := "main4")
#guard ubWith "load from a caller's alloca during a tail call" tailAlloca.ub (fname := "main5")
#guard verdict tailAlloca.ok == .ret 42
#guard verdict tailAlloca.ok (fname := "main2") == .ret 7
#guard verdict tailAlloca.ok (fname := "main3") == .ret 5
-- Without the marker the reads are defined.
#guard verdict (tailAlloca.ub.replace "musttail call" "call") == .ret 42
#guard verdict (tailAlloca.ub.replace "tail call i32 @mid" "call i32 @mid") (fname := "main3")
  == .ret 42

/-- **Hides LLVM does not exploit** stay `unsupported` (`Mem.hiddenRead`): a call with a `byval`
argument, which BasicAA leaves out for every `alloca` (`c41`); the register save area `va_start`
makes in the frame (`c42`); the caller's own `byval` parameter (`c43`); a `byval` call after a
call without one, whose mark the reveal cleared. -/
def tailAllocaKept : String := include_str "tail_alloca_kept.ll"
#guard unsuppWith "load from a caller's stack during a tail call" tailAllocaKept
#guard unsuppWith "load from a caller's stack during a tail call" tailAllocaKept (fname := "main2")
#guard unsuppWith "load from a caller's stack during a tail call" tailAllocaKept (fname := "main3")
#guard unsuppWith "load from a caller's stack during a tail call" tailAllocaKept (fname := "main4")

/-! ## A failed `cmpxchg` is a load (`LangRef c46feed:12711-12713`) -/

/-- On a constant: the successful `cmpxchg` writes and is UB, the failed one (the control) is a
load and returns the value read. -/
def cmpxchgRoFail : Pair := ⟨include_str "cmpxchg_ro_fail.ub.ll", include_str "cmpxchg_ro_fail.ok.ll"⟩
#guard ubWith "store to read-only memory" cmpxchgRoFail.ub
#guard verdict cmpxchgRoFail.ok == .ret 5

/-- A `cmpxchg` on a stack object outside its lifetime reads poison, and its comparison with poison
is `unsupported` (`cmpxchgEq`), never a failed `cmpxchg`; on a live object it fails and returns the
value read. -/
def cmpxchgDead : Pair := ⟨include_str "cmpxchg_dead.ub.ll", include_str "cmpxchg_dead.ok.ll"⟩
#guard unsuppWith "cmpxchg: a comparison with a poison value" cmpxchgDead.ub
#guard verdict cmpxchgDead.ok == .ret 5

/-- A `volatile` `cmpxchg` on a constant: before it is known to succeed its access is checked as a
read (`volatilePre`), so the failed one is a load and returns the value read, and the successful
one writes and is UB (`Mem.rmw`). -/
def casVolatileRo (cmp : String) : String := s!"
@k = constant i32 5, align 4
define i32 @main() \{
  %r = cmpxchg volatile ptr @k, i32 {cmp}, i32 9 seq_cst seq_cst, align 4
  %v = extractvalue \{ i32, i1 } %r, 0
  ret i32 %v
}"
#guard verdict (casVolatileRo "6") == .ret 5
#guard ubWith "store to read-only memory" (casVolatileRo "5")

/-- Bytes a `writeonly` parameter has not written read as poison (`LangRef c46feed:1838-1841`,
`:2337-2340`), and so do an `initializes` parameter's unmarked bytes (`:1883`), so whether the
`cmpxchg` succeeds is not known: `unsupported` after its read's UB. The rules of a write are not
decided there: on a dead object or a constant only a successful one would be UB. -/
def casPoisoned (param pre arg : String) : String := s!"
declare void @llvm.lifetime.end.p0(ptr)
@k = constant i32 5, align 4
define i32 @cas(ptr {param} %p) \{
  %r = cmpxchg ptr %p, i32 0, i32 1 seq_cst seq_cst, align 4
  ret i32 0
}
define i32 @main() \{
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
{pre}
  %r = call i32 @cas(ptr {arg})
  ret i32 %r
}"
#guard unsuppWith "cmpxchg of bytes it reads as poison" (casPoisoned "writeonly" "" "%a")
#guard unsuppWith "cmpxchg of bytes it reads as poison"
  (casPoisoned "writeonly" "  call void @llvm.lifetime.end.p0(ptr %a)" "%a")
#guard unsuppWith "cmpxchg of bytes it reads as poison" (casPoisoned "initializes((0, 4))" "" "@k")

/-- Through a `readonly` parameter or under `memory(argmem: read)` or `memory(read)`, a successful
`cmpxchg` writes and is UB (`LangRef c46feed:1830-1831`, `:2334-2336`). A failed one writes nothing
(`:12711-12713`), and LLVM's `opt -O2` forwards the caller's store past such a call as past a
read, so it is defined and returns 5: its write is judged after its memory operation, only when it
succeeded (`checkCasWrite`). Under `memory(argmem: none)` it is UB either way, as a read under
`none` (`noneReadWhy`), judged before the comparison (`checkRmw`). -/
def casLimited (param fnAttr : String) (init : Nat) : String := s!"
define i32 @cas(ptr {param} %p) {fnAttr} \{
  %r = cmpxchg ptr %p, i32 0, i32 1 seq_cst seq_cst, align 4
  %v = extractvalue \{ i32, i1 } %r, 0
  ret i32 %v
}
define i32 @main() \{
  %a = alloca i32, align 4
  store i32 {init}, ptr %a, align 4
  %r = call i32 @cas(ptr %a)
  ret i32 %r
}"
#guard ubWith "readonly: a store through the parameter" (casLimited "readonly" "" 0)
#guard ubWith "memory(...): the function writes" (casLimited "" "memory(argmem: read)" 0)
#guard ubWith "memory(...): the function writes" (casLimited "" "memory(read)" 0)
#guard verdict (casLimited "readonly" "" 5) == .ret 5
#guard verdict (casLimited "" "memory(argmem: read)" 5) == .ret 5
#guard verdict (casLimited "" "memory(read)" 5) == .ret 5
#guard [0, 5].all fun init =>
  ubWith "memory(...): the function reads memory its memory(...) gives the right none"
    (casLimited "" "memory(argmem: none)" init)

/-- Through a `noalias` parameter (`SemCfg.noaliasExact`), a failed `cmpxchg` is a read
(`LangRef c46feed:12711-12713`), recorded as one by the parameter's shadow, so a read of the byte
through another pointer after it is defined and returns 5; a successful one modifies the byte
through the parameter, and that read is UB (LangRef `noalias`). -/
def casNoalias (cmp : Nat) : String := s!"
define i32 @na(ptr noalias %p, ptr %q) \{
  %r = cmpxchg ptr %p, i32 {cmp}, i32 1 seq_cst seq_cst, align 4
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define i32 @main() \{
  %a = alloca i32, align 4
  store i32 5, ptr %a, align 4
  %v = call i32 @na(ptr %a, ptr %a)
  ret i32 %v
}"
#guard verdict (casNoalias 0) { noaliasExact := true } == .ret 5
#guard ubWith "noalias: a byte modified and accessed both through the parameter and not"
  (casNoalias 5) { noaliasExact := true }

/-- A C library read of a block a `tail` call hides (`strlen`; a `memcpy` source in `main2`) is UB,
the object being outside its lifetime, as a dead one (`Mem.readCStr`, `Libc.cArea`); without
`tail` both read the live object. -/
def libcTailHidden : Pair :=
  ⟨include_str "libc_tail_hidden.ub.ll", include_str "libc_tail_hidden.ok.ll"⟩
#guard ubWith "C string: the object's lifetime has ended" libcTailHidden.ub
#guard ubWith "library call: the object's lifetime has ended" libcTailHidden.ub (fname := "main2")
#guard verdict libcTailHidden.ok == .ret 2
#guard verdict libcTailHidden.ok (fname := "main2") == .ret 3

/-! ## Pointer bytes read as an integer through an aggregate leaf

(docs: readings of LangRef, "Pointer bytes read through an integer leaf") -/

/-- A stored pointer loaded as `{ i64 }`: the leaf reads the address bytes, as a scalar `i64` load
does (`Ty.intMask`), so it equals `ptrtoint` and both programs return 1 (the first was poison
before the integer leaves were resolved). -/
def ptrAggInt : Pair := ⟨include_str "ptr_agg_int.ub.ll", include_str "ptr_agg_int.ok.ll"⟩
#guard verdict ptrAggInt.ub == .ret 1
#guard verdict ptrAggInt.ok == .ret 1

/-! ## Alignment after `llvm.ptrmask` (`Root.mask`, `Ptr.maskAligns`)

LangRef judges an access's `align` on its address (`LangRef c46feed:12402-12405`). `llvm.ptrmask`
sets the offset from the run's address, so the block's alignment and the offset alone do not show
how aligned the masked address is; the mask's anchor does, on every layout. `assume` reads the
anchor, and so does the access rule (`Fixed.alignsFor`): an access the anchor aligns beyond its
block's alignment is defined, as LangRef makes it, and the rules tested before alignment (bounds,
a freed block) and after it (a `tail` call's hide) answer as for any access. clang lowers
`__builtin_align_down(p, 64)` to a mask and `__builtin_align_up` to a `getelementptr` and a mask;
`opt -O2` keeps such a load and marks the mask's result `align 64` (`corpus/llvm-readings/`, the
ptrmask row). -/

/-- `@main` masks `%a + off` with `mask`, `%a` an `alloca [256 x i8], align 16` filled with 7, and
loads an `i8` at `align al`, `extra` bytes past the masked pointer, after `assume`. -/
def maskedLoad (off mask extra al : String) (assume := "") : String :=
  "declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.assume(i1)
define i32 @main() {
  %a = alloca [256 x i8], align 16
  call void @llvm.memset.p0.i64(ptr %a, i8 7, i64 256, i1 false)
  %p = getelementptr inbounds i8, ptr %a, i64 " ++ off ++ "
  %m = call ptr @llvm.ptrmask.p0.i64(ptr %p, i64 " ++ mask ++ ")
  %q = getelementptr inbounds i8, ptr %m, i64 " ++ extra ++ "
" ++ assume ++ "  %v = load i8, ptr %q, align " ++ al ++ "
  %r = zext i8 %v to i32
  ret i32 %r
}"

/-- `assume` that `%q` is aligned to 64. -/
def assume64 : String := "  call void @llvm.assume(i1 true) [ \"align\"(ptr %q, i64 64) ]\n"

-- Aligned down, or up, to 64: `assume`'s `align 64` holds on every layout (the anchor), so the
-- run is defined; without the mask it is violated on some layout.
#guard verdict (maskedLoad "100" "-64" "0" "1" assume64) == .ret 7
#guard verdict (maskedLoad "163" "-64" "0" "1" assume64) == .ret 7
#guard verdict (maskedLoad "100" "-64" "64" "1" assume64) == .ret 7
#guard (match verdict (maskedLoad "64" "-1" "0" "1" assume64) with | .ub _ => true | _ => false)
-- An access at the block's alignment after the mask is defined; 32 bytes past it the address is
-- 64-aligned on no layout: UB.
#guard verdict (maskedLoad "100" "-64" "0" "16") == .ret 7
#guard ubWith "misaligned access" (maskedLoad "100" "-64" "32" "64")
#guard ubWith "misaligned access" (maskedLoad "64" "-16" "0" "64")
-- An `align 64` (or `align 32`) access the anchor aligns, in a block aligned to 16: defined, the
-- address is aligned on every layout (`Fixed.alignsFor`, LangRef c46feed:12402-12405).
#guard verdict (maskedLoad "100" "-64" "0" "64") == .ret 7
#guard verdict (maskedLoad "100" "-32" "0" "32") == .ret 7
#guard verdict (maskedLoad "163" "-64" "64" "64") == .ret 7
-- The anchor aligns to 64, not to 128: UB.
#guard ubWith "misaligned access" (maskedLoad "100" "-64" "0" "128")
-- The rules before alignment come first: out of bounds (a `getelementptr` without `inbounds`).
#guard ubWith "out-of-bounds access"
  ((maskedLoad "100" "-64" "256" "64").replace "inbounds i8, ptr %m" "i8, ptr %m")

/-- `maskedLoad`'s program with its load replaced by `access`, which goes through `%q` and leaves
`%v : i8`. -/
def maskedWith (off mask extra access : String) : String :=
  (maskedLoad off mask extra "1").replace "  %v = load i8, ptr %q, align 1\n" access

-- A store, atomic accesses and an access of no byte the anchor aligns: defined.
#guard verdict (maskedWith "100" "-64" "0"
  "  store i8 9, ptr %q, align 64\n  %v = load i8, ptr %q, align 1\n") == .ret 9
#guard verdict (maskedWith "100" "-64" "0" "  %v = load atomic i8, ptr %q seq_cst, align 64\n")
  == .ret 7
#guard verdict (maskedWith "100" "-64" "0"
  "  store atomic i8 9, ptr %q seq_cst, align 64\n  %v = load i8, ptr %q, align 1\n") == .ret 9
#guard verdict (maskedWith "100" "-64" "0" "  %v = atomicrmw add ptr %q, i8 1 seq_cst, align 64\n")
  == .ret 7
#guard verdict (maskedWith "100" "-64" "0"
  "  %z = load {}, ptr %q, align 64\n  %v = load i8, ptr %q, align 1\n") == .ret 7

/-- A heap block of 256 bytes, masked 100 bytes in to 64, freed, then loaded at `align 64` through
the mask: the freed block's UB comes before alignment. -/
def maskedFreed : String := "declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @main() {
  %a = call ptr @malloc(i64 256)
  %p = getelementptr inbounds i8, ptr %a, i64 100
  %m = call ptr @llvm.ptrmask.p0.i64(ptr %p, i64 -64)
  call void @free(ptr %a)
  %v = load i8, ptr %m, align 64
  %r = zext i8 %v to i32
  ret i32 %r
}"
#guard ubWith "use after free" maskedFreed
#guard ubWith "use after free" (maskedFreed.replace "align 64" "align 1")

/-- The caller masks a pointer into its `alloca` to 64 and passes it to `@g`, which loads at
`align 64`, through a `tail` call without a `byval` argument: the anchored access passes alignment
and meets the tail-call rule, UB (`Mem.tailAllocaMsg`; `tailAlloca` above). Without `tail`,
defined. -/
def maskedTail : String := "declare ptr @llvm.ptrmask.p0.i64(ptr, i64)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define i32 @g(ptr %q) {
  %v = load i8, ptr %q, align 64
  %r = zext i8 %v to i32
  ret i32 %r
}
define i32 @main() {
  %a = alloca [256 x i8], align 16
  call void @llvm.memset.p0.i64(ptr %a, i8 7, i64 256, i1 false)
  %p = getelementptr inbounds i8, ptr %a, i64 100
  %m = call ptr @llvm.ptrmask.p0.i64(ptr %p, i64 -64)
  %r = tail call i32 @g(ptr %m)
  ret i32 %r
}"
#guard ubWith "load from a caller's alloca during a tail call" maskedTail
#guard verdict (maskedTail.replace "tail call" "call") == .ret 7

end LLVM2Lean.Tests.IR.Sem.Pairs.Memory
