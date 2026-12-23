import LLVM2Lean.Tests.IR.Sem.Pairs.Run

/-!
# UB/control pairs for rules no corpus file reached

A coverage measurement of the interpreter on the differential corpus found UB rules that no
differential-test file reaches and that llubi cannot run (C++ exceptions,
`llvm.stacksave`/`stackrestore`, `llvm.trap`, `realloc`), so they are pinned here instead of in
the corpus. The other proposed tests are corpus files (`corpus/stage0/coverage/`). The rules of
the memory model (`Memory/Mem.lean`) are here; those of the C library and of the C++ runtime,
exit processing and environment frames are in `CoverageLibc.lean` and `CoverageRuntime.lean`.
-/

namespace LLVM2Lean.Tests.IR.Sem.Pairs.Coverage

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Sem.Pairs

/-- A `nounwind` function whose cleanup pad resumes the exception it caught: unwinding out of a
`nounwind` function is UB (LangRef `nounwind`); the control does not mark it `nounwind`. -/
def resumeNounwind : Pair :=
  ⟨include_str "resume_nounwind.ub.ll", include_str "resume_nounwind.ok.ll"⟩
#guard ubWith "unwinding out of a nounwind function" resumeNounwind.ub
#guard verdict resumeNounwind.ok == .ret 9

/-- The run answers `unsupported`, and its message contains `needle`. -/
def unsuppWith (needle src : String) : Bool :=
  match verdict src with
  | .unsupported why => hasSub why needle
  | _ => false

/-- Restoring a stack token that a callee saved and then returned: the token is not live in the
current frame, an operand LangRef gives no rule for (`unsupported`, `Mem.restoreNotLive`); the
control restores its own token. -/
def stackrestore : Pair := ⟨include_str "stackrestore.ub.ll", include_str "stackrestore.ok.ll"⟩
#guard unsuppWith "stackrestore of a token that is not live in the current frame" stackrestore.ub
#guard verdict stackrestore.ok == .ret 4

-- `llvm.trap` ends the run in `Outcome.trap` (llubi does not support the intrinsic).
#guard verdict (include_str "trap.ll") == .outcome .trap

/-! ## The memory model (`Memory/Mem.lean`) -/

/-- `llvm.stackrestore(ptr poison)`: LangRef gives no rule for an operand `llvm.stacksave` did not
return (`unsupported`, `Mem.restoreNotToken`); the control restores the token its frame saved. -/
def stackrestorePoison : Pair :=
  ⟨include_str "stackrestore_poison.ub.ll", include_str "stackrestore_poison.ok.ll"⟩
#guard unsuppWith "stackrestore of a poison or provenance-less token" stackrestorePoison.ub
#guard verdict stackrestorePoison.ok == .ret 0

/-- `lifetime.start` of an `alloca` that a `stackrestore` popped: LangRef gives no rule for starting
a popped object again (`unsupported`, `Mem.startRestored`). `Module.wf` makes every marker's
argument an `alloca` of the function or `poison`, so a `stackrestore` is the one way to pop that
`alloca` first. The control starts its lifetime before the restore. -/
def lifetimeRestored : Pair :=
  ⟨include_str "lifetime_restored.ub.ll", include_str "lifetime_restored.ok.ll"⟩
#guard unsuppWith "lifetime.start of an alloca that an llvm.stackrestore popped" lifetimeRestored.ub
#guard verdict lifetimeRestored.ok == .ret 3

-- `lifetime.end` of an `alloca` that a `stackrestore` popped is a no-op, as on any dead `alloca`
-- (`LangRef c46feed:24702-24703`; `Mem.lifetime`): defined (no UB side).
#guard verdict (include_str "lifetime_end_restored.ll") == .ret 7

/-- A store to an `alloca` that a `stackrestore` popped: the object is dead, outside its lifetime
(`Mem.stackrestore` ends it); the control stores before the restore. -/
def storeRestored : Pair := ⟨include_str "store_restored.ub.ll", include_str "store_restored.ok.ll"⟩
#guard ubWith "store to a stack object outside its lifetime" storeRestored.ub
#guard verdict storeRestored.ok == .ret 3

/-- `realloc` of a pointer without provenance (`inttoptr`): it may be based on a `malloc` block,
which the semantics does not track (`unsupported`, `Mem.noprovFree`); the control's null is
`malloc` (`Mem.realloc`). -/
def reallocNoprov : Pair :=
  ⟨include_str "realloc_noprov.ub.ll", include_str "realloc_noprov.ok.ll"⟩
#guard unsuppWith "free of a pointer without provenance (inttoptr)" reallocNoprov.ub
#guard verdict reallocNoprov.ok == .ret 0

/-- `realloc` to size 0 of a non-null block: implementation-defined in C17 (7.22.3p1); glibc's
documented choice frees the block and returns null (the named target fact `realloc-zero-frees`,
`Libc.execAlloc`), so a load of the old block after it is a use after free; the control grows the
block and keeps its bytes. -/
def reallocZero : Pair := ⟨include_str "realloc_zero.ub.ll", include_str "realloc_zero.ok.ll"⟩
#guard ubWith "use after free" reallocZero.ub
#guard verdict reallocZero.ok == .ret 5

/-- `realloc` of an `alloca`: only a pointer `malloc` returned may be reallocated; the control
reallocates a `malloc` block. -/
def reallocAlloca : Pair := ⟨include_str "realloc_alloca.ub.ll", include_str "realloc_alloca.ok.ll"⟩
#guard ubWith "realloc of a pointer not returned by malloc" reallocAlloca.ub
#guard verdict reallocAlloca.ok == .ret 5

/-! ## Realloc's preserved-byte read obeys caller effects and read shadows -/

/-- The source is initialized before the restricted call; an optional write inside the call
marks only the bytes it writes. The result's `noundef` makes copied poison observable. -/
def reallocReadSrc (attr write : String) (size : Nat := 8) : String := "
declare ptr @malloc(i64)
declare ptr @realloc(ptr, i64)
define i32 @use(i32 noundef %x) { ret i32 %x }
define i32 @copy(ptr " ++ attr ++ " %p) {
" ++ write ++ "
  %q = call ptr @realloc(ptr %p, i64 " ++ toString size ++ ")
  %fail = icmp eq ptr %q, null
  br i1 %fail, label %zero, label %read
read:
  %v = load i32, ptr %q, align 4
  %r = call i32 @use(i32 %v)
  ret i32 %r
zero:
  ret i32 0
}
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i32 42, ptr %p, align 4
  %r = call i32 @copy(ptr %p)
  ret i32 %r
}"

#guard ubWith "readnone: an access through the parameter" (reallocReadSrc "readnone" "")
#guard verdict (reallocReadSrc "" "") == .ret 42
#guard ubWith "violates noundef" (reallocReadSrc "writeonly" "")
#guard verdict (reallocReadSrc "writeonly" "  store i32 42, ptr %p, align 4") == .ret 42
#guard ubWith "violates noundef"
  (reallocReadSrc "writeonly" "  store i8 42, ptr %p, align 1")
#guard ubWith "violates noundef" (reallocReadSrc "initializes((0, 4))" "")
#guard verdict (reallocReadSrc "initializes((0, 4))" "  store i32 42, ptr %p, align 4") == .ret 42
-- Shrinking copies only the prefix; a huge request fails without reading it.
#guard verdict (reallocReadSrc "" "" 4) == .ret 42
#guard verdict (reallocReadSrc "readnone" "" (2 ^ 63)) == .ret 0
#guard verdict (reallocReadSrc "readnone" "") { heapLimit := some 4 } == .ret 0
-- Both failure paths preserve the old block, so neither violates nofree.
#guard verdict (reallocReadSrc "nofree" "" (2 ^ 63)) == .ret 0
#guard verdict (reallocReadSrc "nofree" "") { heapLimit := some 4 } == .ret 0
#guard ubWith "nofree: a free through a pointer based on a nofree parameter during the call"
  (reallocReadSrc "nofree" "")

/-- Exact noalias must also see the read of the preserved bytes through an aliased parameter. -/
def reallocNoaliasSrc (attr : String) : String := "
declare ptr @malloc(i64)
declare ptr @realloc(ptr, i64)
define i32 @copy(ptr " ++ attr ++ " %p, ptr %other) {
  store i32 42, ptr %other, align 4
  %q = call ptr @realloc(ptr %p, i64 8)
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  %r = call i32 @copy(ptr %p, ptr %p)
  ret i32 %r
}"

#guard ubWith "noalias: a byte modified and accessed both through the parameter and not"
  (reallocNoaliasSrc "noalias") { noaliasExact := true }
#guard verdict (reallocNoaliasSrc "") { noaliasExact := true } == .ret 42
-- Ten module-address choices, then malloc success/address; realloc success is choice 12.
#guard verdict (reallocReadSrc "readnone" "") (o := ⟨fun i => if i == 12 then 1 else 0, fun _ => 0⟩)
  == .ret 0

-- A failed copy neither poisons nor frees the old bytes; the caller can still read them.
#guard verdict ((reallocReadSrc "writeonly" "").replace
  "%r = call i32 @copy(ptr %p)\n  ret i32 %r"
  "%r = call i32 @copy(ptr %p)\n  %old = load i32, ptr %p, align 4\n  ret i32 %old")
  (o := ⟨fun i => if i == 12 then 1 else 0, fun _ => 0⟩) == .ret 42

-- Null has no old bytes even under a readnone parameter.
#guard verdict "
declare ptr @realloc(ptr, i64)
define i32 @f(ptr readnone %p) {
  %q = call ptr @realloc(ptr %p, i64 4)
  store i32 7, ptr %q, align 4
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define i32 @main() {
  %r = call i32 @f(ptr null)
  ret i32 %r
}" == .ret 7

/-- An oracle whose every internal answer is `4096`: each block is placed at address 4096 when
that address is admissible (`Layout.decode`), so a block allocated after another died reuses its
addresses. -/
def reuse4096 : Orc := ⟨fun _ => 4096, fun _ => 0⟩

/-- `llvm.memcpy` from a dead `alloca` into a live one that took its addresses, two bytes apart:
different blocks whose ranges overlap in the address space (`Mem.addrOverlap`;
`LangRef c46feed:16700-16702`: the ranges must be "either equal or non-overlapping"). The rule
depends on the layout: at the zero
oracle (bump allocation) the blocks are disjoint and the copy is defined, so no corpus run reaches
it. The control copies from the same address, which `memcpy` allows: defined at the zero oracle,
and `unsupported` at `reuse4096`, where it reads the dead `%a` that `%b` took (`Mem.reusedRead`). The
overlap's UB comes before that refusal (`Mem.copySrc`). -/
def memcpyAddrOverlap : Pair :=
  ⟨include_str "memcpy_addr_overlap.ub.ll", include_str "memcpy_addr_overlap.ok.ll"⟩
#guard ubWith "memcpy with ranges overlapping in the address space" memcpyAddrOverlap.ub
  (o := reuse4096)
#guard verdict memcpyAddrOverlap.ub == .ret 0
#guard verdict memcpyAddrOverlap.ok == .ret 0
#guard match verdict memcpyAddrOverlap.ok (o := reuse4096) with
  | .unsupported w => hasSub w "load from a dead stack object whose addresses an alive block has taken"
  | _ => false

/-! ## `llvm.bitreverse`, `llvm.ushl.sat`, `llvm.sshl.sat`

Wired in `IR.Intrinsic` (`IUnIntr.bitreverse`, `IBinIntr.ushlSat`/`sshlSat`). The corpus files of
`corpus/stage0/coverage/`, which agree with llubi, run here through the elaborator, `Module.wf` and
the semantics: every check of the defined ones holds (`ret 255`, one bit per check), and a poison
lane (a shift amount at least the width, read unsigned; a poison operand) makes the branch on it UB.
-/

/-- A file of `corpus/stage0/coverage/`. -/
def probe : String → String
  | "bitreverse" => include_str "../../../../../corpus/stage0/coverage/bitreverse.ll"
  | "shl_sat" => include_str "../../../../../corpus/stage0/coverage/shl_sat.ll"
  | "ushl_sat_oor" => include_str "../../../../../corpus/stage0/coverage/ushl_sat_oor.ll"
  | "sshl_sat_oor" => include_str "../../../../../corpus/stage0/coverage/sshl_sat_oor.ll"
  | "bitreverse_poison" => include_str "../../../../../corpus/stage0/coverage/bitreverse_poison.ll"
  | _ => ""

#guard verdict (probe "bitreverse") == .ret 255
#guard verdict (probe "shl_sat") == .ret 255
#guard ubWith "br on poison" (probe "ushl_sat_oor")
#guard ubWith "br on poison" (probe "sshl_sat_oor")
#guard ubWith "br on poison" (probe "bitreverse_poison")

end LLVM2Lean.Tests.IR.Sem.Pairs.Coverage
