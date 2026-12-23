import LLVM2Lean.Tests.IR.Sem.EndToEnd
import LLVM2Lean.Tests.IR.Sem.Libc
import LLVM2Lean.Tests.IR.Progress.Detect
import LLVM2Lean.IR.Sem.Harness
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.Tests.IR.Sjlj.Run

/-!
# Volatile accesses and `returns_twice`

`Inst.exec` (`IR/Sem/Inst.lean`): a volatile `load` or `store` of 1, 2, 4 or 8 bytes (`volatileOk`),
at any alignment on x86-64 and at a multiple of its size on another target, runs as the plain
access after a `sideeffect` event; other types and widths, and other alignments on another target,
are `unsupported`, after the access's decided UB (a poison pointer, an overestimated
alignment, the access check in the module's memory: `volatilePre`). A volatile `llvm.memcpy`,
`llvm.memmove` or `llvm.memset` runs as the plain one in the same order (`volatileBulk`; its
destination's `initializes` UB tested without a change of state). A volatile `cmpxchg` or
`atomicrmw` runs as the atomic one, with the event. Each is `unsupported` when a live activation's `memory(...)` excludes inaccessible memory,
which a volatile access may touch (`volatileEffects`: LangRef leaves whether it does to the target),
and outside the module's memory (`StG.volatileReaches`: null, no provenance, a freed or dead
block, a `tail`-hidden one LLVM does not read as unaccessed, out of bounds; LangRef leaves such an
access to the target). A volatile
`store` to an unmarked `initializes` byte through its parameter is UB, as an atomic one is
(`checkInstEffect`, `checkAtomicWrite`); a volatile `load` of one reads poison, as a plain one does.
A module that may spawn threads (it declares `pthread_create`) keeps its volatile accesses: they
run, also across a non-local jump (`semJL`), and the module has no UB verdict across threads
(`Module.noVolatile`, `IR/Concurrency/Safety.lean`; the threaded runs and `--race-rule`'s answer
to a racing volatile read are in `LLVM2Lean/Tests/InterpCli/Races.lean`). A module that targets
`nvptx64` and has a volatile access is rejected; a call to another thread start (`clone`,
`GOMP_parallel`, ...) is `unsupported`.

`Callee.resolve` (`IR/Sem/Step.lean`) and `exitStep` (`IR/Sem/Callback.lean`): entering a declaration
through a call or a call site marked `returns_twice` (`FnAttrs.returnsTwice`) is `unsupported`;
declaring one, and calling a defined function so marked, runs.
-/

namespace LLVM2Lean.Tests.IR.Sem.Volatile

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend LLVM2Lean.IR.Harness
open LLVM2Lean.Tests.IR.Sem.EndToEnd (runText result)

/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

def i32 (k : BitVec 32) : Opd := .const (.int 32 k)
def i64 (k : BitVec 64) : Opd := .const (.int 64 k)

/-- A list of instructions run in order on target `tgt`, each result pushed; `allocaStep` for an
`alloca`. -/
def runInsts (ρ : Env) (is : List Inst) (tgt : Target := .x86) : M Env :=
  match is with
  | [] => pure ρ
  | (.alloca t cw c a sd) :: is => do
    runInsts (ρ.push (← allocaStep {} ρ false sd t cw c a)) is tgt
  | i :: is => do runInsts (ρ.push (← i.exec ρ (tgt := tgt))) is tgt

/-- The last value a straight-line run defines. -/
def last? (is : List Inst) : Option Val := (value? (runInsts #[] is)).bind (·.back?)

/-- The events a straight-line run emits. -/
def events? (is : List Inst) : Option (List Event) := (runAt (runInsts #[] is)).map (·.1)

/-! ## Widths and alignments -/

-- Through null a volatile `i32` load is `unsupported` (LangRef leaves an access outside the module's
-- memory to the target, `LangRef c46feed:4059-4063`); the plain one is UB.
#guard isUnsupported ((Inst.load (.int 32) (.const .null) 0 true).exec #[])
#guard isUB ((Inst.load (.int 32) (.const .null) 0 false).exec #[])
-- Through poison it is UB, as the plain one.
#guard isUB ((Inst.load (.int 32) (.const (.poison .ptr)) 0 true).exec #[])
-- `i128`, `i24`, `i1`, a vector and an aggregate stay `unsupported`.
#guard isUnsupported ((Inst.load (.int 128) (.const .null) 0 true).exec #[])
#guard isUnsupported ((Inst.load (.int 24) (.const .null) 0 true).exec #[])
#guard isUnsupported ((Inst.load (.int 1) (.const .null) 0 true).exec #[])
#guard isUnsupported ((Inst.load (.vec 2 (.int 32)) (.const .null) 0 true).exec #[])
#guard isUnsupported ((Inst.store (.int 128) (.const (.int 128 0)) (.const .null) 0 true).exec #[])
#guard isUnsupported ((Inst.store (.arr 2 (.int 8)) (.const (.zero (.arr 2 (.int 8))))
  (.const .null) 0 true).exec #[])
-- `x86_fp80` and `fp128` stay `unsupported`.
#guard isUnsupported ((Inst.load (.fp .x86_fp80) (.const .null) 16 true).exec #[])
#guard isUnsupported ((Inst.load (.fp .fp128) (.const .null) 16 true).exec #[])

/-! ## Alignment and the target -/

/-- A volatile store of `v` at type `t` and alignment `al`, then a volatile load of it, at offset
`off` of a fresh 8-aligned block of 24 bytes, on target `tgt`. -/
def underAligned (t : Ty) (v : Opd) (off al : Nat) (tgt : Target) : M Env :=
  runInsts #[] [.alloca (.arr 24 (.int 8)) 64 (i64 1) 8,
    .gep {} (.int 8) (.loc 0) [(64, .const (.int 64 (BitVec.ofNat 64 off)))] 0,
    .store t v (.loc 1) al true, .load t (.loc 1) al true] tgt

-- On x86-64 the backend never splits a scalar access for its alignment (`volatileOk`): an `i32` at
-- alignment 1 and offset 1, and an `i64` at alignment 4 and offset 12, run as the plain accesses.
#guard (value? (underAligned (.int 32) (i32 7) 1 1 .x86)).bind (·.back?) == some (.int 32 (.val 7))
#guard (value? (underAligned (.int 64) (i64 9) 12 4 .x86)).bind (·.back?) ==
  some (.int 64 (.val 9))
-- On another target the same accesses are `unsupported`: the backend may split them.
#guard isUnsupported (underAligned (.int 32) (i32 7) 1 1 .nvptx)
#guard isUnsupported (underAligned (.int 64) (i64 9) 12 4 .nvptx)
-- Aligned to their size, they run there too.
#guard (value? (underAligned (.int 32) (i32 7) 4 4 .nvptx)).bind (·.back?) ==
  some (.int 32 (.val 7))
#guard (value? (underAligned (.int 64) (i64 9) 8 8 .nvptx)).bind (·.back?) ==
  some (.int 64 (.val 9))
-- The declared alignment stays an assumption: an address it does not divide is UB on x86-64.
#guard isUB (underAligned (.int 32) (i32 7) 1 2 .x86)
#guard isUB (underAligned (.int 64) (i64 9) 12 8 .x86)

/-! ## Values and the event -/

-- A volatile store, then a volatile load, of `i32` and of `i64` (explicit alignment 8).
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .store (.int 32) (i32 7) (.loc 0) 0 true,
  .load (.int 32) (.loc 0) 0 true] == some (.int 32 (.val 7))
#guard last? [.alloca (.int 64) 64 (i64 1) 0, .store (.int 64) (i64 9) (.loc 0) 8 true,
  .load (.int 64) (.loc 0) 8 true] == some (.int 64 (.val 9))
-- `half`, `bfloat` and the byte type `b16` (2 bytes) run.
#guard (last? [.alloca (.fp .half) 64 (i64 1) 0, .store (.fp .half) (.const (.zero (.fp .half)))
  (.loc 0) 0 true, .load (.fp .half) (.loc 0) 0 true]).isSome
#guard (last? [.alloca (.fp .bfloat) 64 (i64 1) 0, .store (.fp .bfloat)
  (.const (.zero (.fp .bfloat))) (.loc 0) 0 true, .load (.fp .bfloat) (.loc 0) 0 true]).isSome
#guard (last? [.alloca (.byte 16) 64 (i64 1) 0, .store (.byte 16) (.const (.zero (.byte 16)))
  (.loc 0) 0 true, .load (.byte 16) (.loc 0) 0 true]).isSome
-- Out of the block's bounds, a volatile load is `unsupported`.
#guard isUnsupported (runInsts #[] [.alloca (.int 32) 64 (i64 1) 0,
  .gep {} (.int 32) (.loc 0) [(64, i64 1)] 0, .load (.int 32) (.loc 1) 0 true])
-- A volatile store read back by a plain load, and the reverse.
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .store (.int 32) (i32 5) (.loc 0) 0 true,
  .load (.int 32) (.loc 0) 0 false] == some (.int 32 (.val 5))
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .store (.int 32) (i32 6) (.loc 0) 0 false,
  .load (.int 32) (.loc 0) 0 true] == some (.int 32 (.val 6))
-- Each volatile access emits `sideeffect`, a plain one nothing.
#guard events? [.alloca (.int 32) 64 (i64 1) 0, .store (.int 32) (i32 7) (.loc 0) 0 true,
  .load (.int 32) (.loc 0) 0 true] == some [.sideeffect, .sideeffect]
#guard events? [.alloca (.int 32) 64 (i64 1) 0, .store (.int 32) (i32 7) (.loc 0) 0 false,
  .load (.int 32) (.loc 0) 0 false] == some []
-- The decided UB of a volatile access comes before its refusals: a poison pointer at a width the
-- semantics does not run (`i24`), a misaligned address without provenance, a poison pointer of a
-- volatile `cmpxchg` or `atomicrmw`.
#guard isUB ((Inst.load (.int 24) (.const (.poison .ptr)) 0 true).exec #[])
#guard isUB (runInsts #[] [.cast .inttoptr {} (.int 64) .ptr (i64 4097),
  .load (.int 32) (.loc 0) 4 true])
#guard isUB ((Inst.cmpxchg (.int 32) (.const (.poison .ptr)) (i32 0) (i32 1) 4 false true .seqCst
  .seqCst .system).exec #[])
#guard isUB ((Inst.atomicrmw .add (.int 32) (.const (.poison .ptr)) (i32 1) 4 true
  ⟨.seqCst, .system⟩).exec #[])
-- Outside the module's memory and aligned: `unsupported` (the target's semantics).
#guard isUnsupported (runInsts #[] [.cast .inttoptr {} (.int 64) .ptr (i64 4096),
  .load (.int 32) (.loc 0) 4 true])

/-! ## End to end -/

/-- The run's result is `unsupported` with a message that contains `msg` (`result` prints the
outcome with `repr`, which may break a long line). -/
def refused (r msg : String) : Bool :=
  r.startsWith "outcome LLVM2Lean.IR.Outcome.unsupported" && (r.splitOn msg).length == 2

/-- Volatile fields of a packed struct, as Clang emits them for x86-64: `align 1` on an `i32` at
offset 1 and an `i64` at offset 5. -/
def packed : String := "
%struct.S = type <{ i8, i32, i64 }>
define i32 @packedV() {
entry:
  %s = alloca %struct.S, align 1
  %i = getelementptr inbounds %struct.S, ptr %s, i32 0, i32 1
  store volatile i32 7, ptr %i, align 1
  %l = getelementptr inbounds %struct.S, ptr %s, i32 0, i32 2
  store volatile i64 9, ptr %l, align 1
  %v = load volatile i32, ptr %i, align 1
  %w = load volatile i64, ptr %l, align 1
  %t = trunc i64 %w to i32
  %r = add i32 %v, %t
  ret i32 %r
}
"

-- The module's target is x86-64, so the under-aligned volatile accesses run.
#guard result (runText packed "packedV") == "16"


def prog : String := "
define i32 @flagLoop() {
entry:
  %f = alloca i32, align 4
  store volatile i32 0, ptr %f, align 4
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %j, %loop ]
  %v = load volatile i32, ptr %f, align 4
  store volatile i32 %i, ptr %f, align 4
  %j = add i32 %i, 1
  %c = icmp slt i32 %j, 5
  br i1 %c, label %loop, label %done
done:
  %w = load volatile i32, ptr %f, align 4
  ret i32 %w
}
define i32 @casV() {
  %p = alloca i32, align 4
  store i32 3, ptr %p, align 4
  %r = cmpxchg volatile ptr %p, i32 3, i32 8 seq_cst seq_cst, align 4
  %o = extractvalue { i32, i1 } %r, 0
  %v = load volatile i32, ptr %p, align 4
  %s = add i32 %o, %v
  ret i32 %s
}
define i32 @rmwV() {
  %p = alloca i32, align 4
  store i32 40, ptr %p, align 4
  %o = atomicrmw volatile add ptr %p, i32 2 monotonic, align 4
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define void @vst(ptr initializes((0, 4)) %p) {
  store volatile i32 1, ptr %p, align 4
  ret void
}
define void @vstMarked(ptr initializes((0, 4)) %p) {
  store i32 1, ptr %p, align 4
  store volatile i32 2, ptr %p, align 4
  ret void
}
define void @vstOther(ptr initializes((0, 4)) %p, ptr %q) {
  store volatile i32 3, ptr %q, align 4
  store i32 1, ptr %p, align 4
  ret void
}
define void @vstOutside(ptr initializes((0, 4)) %p) {
  %h = getelementptr i8, ptr %p, i64 4
  store volatile i32 5, ptr %h, align 4
  store i32 1, ptr %p, align 4
  ret void
}
define void @vstAtomic(ptr initializes((0, 4)) %p) {
  store i32 1, ptr %p, align 4
  store atomic volatile i32 2, ptr %p seq_cst, align 4
  ret void
}
define void @vstAtomicUnmarked(ptr initializes((0, 4)) %p) {
  store atomic volatile i32 2, ptr %p seq_cst, align 4
  store i32 1, ptr %p, align 4
  ret void
}
define i32 @vld(ptr initializes((0, 4)) %p) {
  %v = load volatile i32, ptr %p, align 4
  store i32 1, ptr %p, align 4
  ret i32 %v
}
define i32 @useNu(i32 noundef %x) {
  ret i32 %x
}
define void @vstPart(ptr initializes((0, 4)) %p) {
  %q = getelementptr i8, ptr %p, i64 2
  store volatile i32 1, ptr %q, align 4
  ret void
}
define i32 @vstPartMarked(ptr initializes((0, 4)) %p) {
  %q = getelementptr i8, ptr %p, i64 2
  store i16 0, ptr %q, align 4
  store volatile i32 5, ptr %q, align 4
  %v = load i32, ptr %q, align 4
  ret i32 %v
}
define void @argInaccW(ptr %p) memory(argmem: readwrite, inaccessiblemem: write) {
  store volatile i32 8, ptr %p, align 4
  ret void
}
define i32 @rdOnly(ptr %p) memory(read) {
  %v = load volatile i32, ptr %p, align 4
  ret i32 %v
}
define void @argOnly(ptr %p) memory(argmem: readwrite) {
  store volatile i32 5, ptr %p, align 4
  ret void
}
define void @argInacc(ptr %p) memory(argmem: readwrite, inaccessiblemem: readwrite) {
  store volatile i32 6, ptr %p, align 4
  ret void
}
define i32 @mainVld() {
  %a = alloca i32, align 4
  store i32 3, ptr %a, align 4
  %v = call i32 @vld(ptr %a)
  %r = call i32 @useNu(i32 %v)
  ret i32 %r
}
define i32 @mainVstPart() {
  %a = alloca i64, align 8
  %p = getelementptr i8, ptr %a, i64 2
  call void @vstPart(ptr %p)
  ret i32 0
}
define i32 @mainVstPartMarked() {
  %a = alloca i64, align 8
  %p = getelementptr i8, ptr %a, i64 2
  %v = call i32 @vstPartMarked(ptr %p)
  ret i32 %v
}
define i32 @mainArgInaccW() {
  %a = alloca i32, align 4
  call void @argInaccW(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define i32 @mainRdOnly() {
  %a = alloca i32, align 4
  store i32 4, ptr %a, align 4
  %v = call i32 @rdOnly(ptr %a)
  ret i32 %v
}
define i32 @mainArgOnly() {
  %a = alloca i32, align 4
  call void @argOnly(ptr %a)
  ret i32 0
}
define i32 @mainArgInacc() {
  %a = alloca i32, align 4
  call void @argInacc(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define i32 @mainVstAtomicUnmarked() {
  %a = alloca i32, align 4
  call void @vstAtomicUnmarked(ptr %a)
  ret i32 0
}
define i32 @mainVst() {
  %a = alloca i32, align 4
  call void @vst(ptr %a)
  ret i32 0
}
define i32 @mainVstMarked() {
  %a = alloca i32, align 4
  call void @vstMarked(ptr %a)
  ret i32 0
}
define i32 @mainVstOther() {
  %a = alloca i32, align 4
  call void @vstOther(ptr %a, ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define i32 @mainVstOutside() {
  %a = alloca i64, align 8
  call void @vstOutside(ptr %a)
  %h = getelementptr i8, ptr %a, i64 4
  %v = load i32, ptr %h, align 4
  ret i32 %v
}
define i32 @mainVstAtomic() {
  %a = alloca i32, align 4
  call void @vstAtomic(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
"

#guard result (runText prog "flagLoop") == "4"
#guard result (runText prog "casV") == "11"
#guard result (runText prog "rmwV") == "42"
-- A volatile store to a byte of the range not yet marked: UB (LangRef `initializes`: "If the byte
-- is stored with a volatile or atomic write, the behavior is undefined"); after a plain store marked
-- it, defined (`checkInstEffect`, as `checkAtomicWrite`).
#guard result (runText prog "mainVst") == "ub"
#guard result (runText prog "mainVstMarked") == "0"
-- An atomic volatile store to a byte not yet marked: UB, exactly (`checkAtomicWrite`).
#guard result (runText prog "mainVstAtomicUnmarked") == "ub"
-- Through a pointer not based on the parameter, or outside its range: defined.
#guard result (runText prog "mainVstOther") == "1"
#guard result (runText prog "mainVstOutside") == "5"
-- An atomic volatile store after the plain one is judged by the atomic check, exactly: defined.
#guard result (runText prog "mainVstAtomic") == "2"
-- A volatile load of an unmarked byte reads poison, as a plain one (`LangRef c46feed:1883`): UB at
-- the `noundef` argument, where memory's 3 would be defined.
#guard result (runText prog "mainVld") == "ub"
-- A volatile `i32` store at `p + 2` under `initializes((0, 4))`: two bytes of the range, unmarked,
-- and two outside it: UB; once a plain `i16` store marked the two, defined.
#guard result (runText prog "mainVstPart") == "ub"
#guard result (runText prog "mainVstPartMarked") == "5"
/-- The refusal of a volatile access under a `memory(...)` without inaccessible memory's write. -/
def inaccMsg : String := "volatile access under a memory(...) that excludes inaccessible memory"

-- `memory(...)` without inaccessible memory's write: `unsupported` (a volatile access may touch
-- inaccessible memory, as the target decides); with it, defined. Under `inaccessiblemem: write`
-- too: a read of inaccessible state the target's access may make before writing it is poison
-- (`LangRef c46feed:2337-2340`), not UB, and the module never observes it.
#guard refused (result (runText prog "mainRdOnly")) inaccMsg
#guard refused (result (runText prog "mainArgOnly")) inaccMsg
#guard result (runText prog "mainArgInacc") == "6"
#guard result (runText prog "mainArgInaccW") == "8"

/-- The refusal of a volatile access outside the module's memory. -/
def outsideMsg : String := "volatile access outside the module's memory"

-- A stack block outside its lifetime: `unsupported` (a non-dereferenceable address, `LangRef
-- c46feed:4878-4880`); the plain load reads poison. The caller's `alloca` under a `tail` call is in
-- the module's memory: the volatile load is UB as the plain one is (`Mem.tailAllocaMsg`: the
-- caller's `alloca` under a call without `byval`, which LLVM reads as not accessing it; for a
-- volatile load too, `corpus/llvm-readings/c71-tail-volatile.ll`, where DSE deletes the caller's
-- store). A volatile store there is UB as the plain one is (`hiddenVst`; `-O2` folds the caller's
-- reload to its own store across the callee's volatile store, `c99-volatile-hidden-store.ll`'s
-- `plain`). Another hidden block LLVM's rule leaves out (`BasicAliasAnalysis.cpp:943-947`): the
-- caller's `alloca` under a call with a `byval` argument, the caller's own `byval` copy. No pass
-- acts there (`c99`'s `byval`) and llubi ignores `tail` (ledger row R28), so a volatile store
-- or load there is `unsupported` (`StG.volatileReaches`), where the plain store is UB and the plain
-- load `unsupported` (`Mem.hiddenRead`).
def deadHidden : String := "
declare void @llvm.lifetime.start.p0(ptr)
declare void @llvm.lifetime.end.p0(ptr)
define i32 @dead() {
  %a = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr %a)
  store i32 1, ptr %a, align 4
  call void @llvm.lifetime.end.p0(ptr %a)
  %v = load volatile i32, ptr %a, align 4
  ret i32 0
}
define i32 @peek(ptr %p) {
  %v = load volatile i32, ptr %p, align 4
  ret i32 %v
}
define i32 @peekPlain(ptr %p) {
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
define i32 @hidden() {
  %a = alloca i32, align 4
  store i32 3, ptr %a, align 4
  %r = tail call i32 @peek(ptr %a)
  ret i32 %r
}
define i32 @hiddenPlain() {
  %a = alloca i32, align 4
  store i32 3, ptr %a, align 4
  %r = tail call i32 @peekPlain(ptr %a)
  ret i32 %r
}
define void @poke(ptr %p) {
  store volatile i32 2, ptr %p, align 4
  ret void
}
define i32 @hiddenVst() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  tail call void @poke(ptr %a)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define void @pokeByval(ptr %p, ptr byval(i32) align 4 %b) {
  store volatile i32 2, ptr %p, align 4
  ret void
}
define i32 @peekByval(ptr %p, ptr byval(i32) align 4 %b) {
  %v = load volatile i32, ptr %p, align 4
  ret i32 %v
}
define i32 @hiddenVstByval() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 0, ptr %b, align 4
  store i32 1, ptr %a, align 4
  tail call void @pokeByval(ptr %a, ptr byval(i32) align 4 %b)
  %v = load i32, ptr %a, align 4
  ret i32 %v
}
define i32 @hiddenVldByval() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 0, ptr %b, align 4
  store i32 3, ptr %a, align 4
  %r = tail call i32 @peekByval(ptr %a, ptr byval(i32) align 4 %b)
  ret i32 %r
}
define i32 @ownCopy(ptr byval(i32) align 4 %c) {
  tail call void @poke(ptr %c)
  %v = load i32, ptr %c, align 4
  ret i32 %v
}
define i32 @hiddenVstOwnCopy() {
  %a = alloca i32, align 4
  store i32 1, ptr %a, align 4
  %r = call i32 @ownCopy(ptr byval(i32) align 4 %a)
  ret i32 %r
}
"

#guard refused (result (runText deadHidden "dead")) outsideMsg
#guard (match runText deadHidden "hiddenVst" with
  | .ok (.error (.ub why)) =>
    (why.splitOn "store to a caller's stack during a tail call").length == 2
  | _ => false)
#guard refused (result (runText deadHidden "hiddenVstByval")) outsideMsg
#guard refused (result (runText deadHidden "hiddenVldByval")) outsideMsg
#guard refused (result (runText deadHidden "hiddenVstOwnCopy")) outsideMsg
#guard (match runText deadHidden "hidden" with
  | .ok (.error (.ub why)) =>
    (why.splitOn "load from a caller's alloca during a tail call").length == 2
  | _ => false)
#guard (match runText deadHidden "hiddenPlain" with
  | .ok (.error (.ub why)) =>
    (why.splitOn "load from a caller's alloca during a tail call").length == 2
  | _ => false)

/-- The other volatile paths on a block a `tail` call hides (`StG.volatileReaches`): the
callee's `poke` runs `body` on the caller's `alloca` `%a`. Without a `byval` argument LLVM reads the
call as not accessing `%a` (`BlockMeta.noModRef`), so the volatile operation gets the plain one's
check and is UB as it is; with one (`byval`) BasicAA's rule leaves `%a` out, and the operation is
`unsupported` (`outsideMsg`; `volatileBulk`'s message for `memset` and `memcpy`). -/
def hiddenOp (body : String) (byval : Bool) : String :=
  let bv := if byval then ", ptr byval(i32) align 4 %b" else ""
  s!"
@src = global i32 9
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define void @poke(ptr %p{bv}) \{
  {body}
  ret void
}
define i32 @main() \{
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 0, ptr %b, align 4
  store i32 1, ptr %a, align 4
  tail call void @poke(ptr %a{bv})
  %v = load i32, ptr %a, align 4
  ret i32 %v
}"

/-- The four operations: `atomicrmw`, `cmpxchg`, and a volatile `memset` and `memcpy` destination. -/
def hiddenOps : List String :=
  ["%o = atomicrmw volatile add ptr %p, i32 1 seq_cst, align 4",
   "%o = cmpxchg volatile ptr %p, i32 1, i32 2 seq_cst seq_cst, align 4",
   "call void @llvm.memset.p0.i64(ptr align 4 %p, i8 2, i64 4, i1 true)",
   "call void @llvm.memcpy.p0.p0.i64(ptr align 4 %p, ptr align 4 @src, i64 4, i1 true)"]

#guard hiddenOps.all fun b => result (runText (hiddenOp b false) "main") == "ub"
-- `memset` and `memcpy` refuse with their own message (`volatileBulk`).
#guard hiddenOps.all fun b =>
  refused (result (runText (hiddenOp b true) "main")) "outside the module's memory: the target's semantics"

/-- A `va_start` area under a `tail` call: the register save area, a block of the variadic
callee's frame its `tail` call hides and no IR `alloca` (`IR/Sem/VaList.lean`), which `poke`'s
volatile store reaches through the tag's `reg_save_area` field: `unsupported`. -/
def hiddenVaArea : String := "
declare void @llvm.va_start.p0(ptr)
declare void @llvm.va_end.p0(ptr)
define void @poke(ptr %p) {
  store volatile i32 2, ptr %p, align 4
  ret void
}
define i32 @va(i32 %n, ...) {
  %ap = alloca [24 x i8], align 16
  call void @llvm.va_start.p0(ptr %ap)
  %f = getelementptr i8, ptr %ap, i64 16
  %rs = load ptr, ptr %f, align 8
  tail call void @poke(ptr %rs)
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 0
}
define i32 @main() {
  %r = call i32 (i32, ...) @va(i32 0, i32 7)
  ret i32 %r
}"

#guard refused (result (runText hiddenVaArea "main")) outsideMsg

/-! ## Outside the module's memory under a restricting root or right

A volatile access outside the module's memory is `unsupported` after its own decided UB (a poison
pointer, an overestimated alignment): the effect check, which judges the pointer's roots
(`captures`, `inrange`), the activations' `memory(...)` and the parameters' shadows, is skipped for
it (`checkInstEffect`; `volatileBulk` for the memory intrinsics). Each pin below has a twin in the
module's memory, where that check's UB stays first, so that reversing the order flips one of the
two. -/

def restricted : String := "
@slot = global ptr null
declare ptr @malloc(i64)
declare void @free(ptr)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define void @keep(ptr captures(none) %p) {
  store ptr %p, ptr @slot, align 8
  ret void
}
define ptr @kept(i1 %dead) {
  %m = call ptr @malloc(i64 8)
  call void @keep(ptr %m)
  br i1 %dead, label %f, label %l
f:
  call void @free(ptr %m)
  br label %l
l:
  %q = load ptr, ptr @slot, align 8
  ret ptr %q
}
define i32 @capStore() {
  %q = call ptr @kept(i1 true)
  store volatile i32 1, ptr %q, align 4
  ret i32 0
}
define i32 @capStoreLive() {
  %q = call ptr @kept(i1 false)
  store volatile i32 1, ptr %q, align 4
  ret i32 0
}
define i32 @capStoreMisaligned() {
  %q = call ptr @kept(i1 true)
  %q2 = getelementptr i8, ptr %q, i64 2
  store volatile i32 1, ptr %q2, align 4
  ret i32 0
}
define i32 @capLoad() {
  %q = call ptr @kept(i1 true)
  %v = load volatile i32, ptr %q, align 4
  ret i32 0
}
define i32 @capLoadLive() {
  %q = call ptr @kept(i1 false)
  %v = load volatile i32, ptr %q, align 4
  ret i32 0
}
define i32 @capRmw() {
  %q = call ptr @kept(i1 true)
  %o = atomicrmw volatile add ptr %q, i32 1 seq_cst, align 4
  ret i32 0
}
define i32 @capRmwLive() {
  %q = call ptr @kept(i1 false)
  %o = atomicrmw volatile add ptr %q, i32 1 seq_cst, align 4
  ret i32 0
}
define i32 @capCas() {
  %q = call ptr @kept(i1 true)
  %o = cmpxchg volatile ptr %q, i32 0, i32 1 seq_cst seq_cst, align 4
  ret i32 0
}
define i32 @capCasLive() {
  %q = call ptr @kept(i1 false)
  %o = cmpxchg volatile ptr %q, i32 0, i32 1 seq_cst seq_cst, align 4
  ret i32 0
}
define void @inacc(ptr %p, i64 %o) memory(inaccessiblemem: readwrite) {
  %e = getelementptr i8, ptr %p, i64 %o
  store volatile i32 1, ptr %e, align 4
  ret void
}
define i32 @rightOut() {
  %a = alloca [2 x i32], align 8
  call void @inacc(ptr %a, i64 8)
  ret i32 0
}
define i32 @rightIn() {
  %a = alloca [2 x i32], align 8
  call void @inacc(ptr %a, i64 4)
  ret i32 0
}
define void @ro(ptr readonly %p, i64 %o) {
  %e = getelementptr i8, ptr %p, i64 %o
  store volatile i32 1, ptr %e, align 4
  ret void
}
define i32 @roOut() {
  %a = alloca [2 x i32], align 8
  call void @ro(ptr %a, i64 8)
  ret i32 0
}
define i32 @roIn() {
  %a = alloca [2 x i32], align 8
  call void @ro(ptr %a, i64 4)
  ret i32 0
}
define void @roSet(ptr readonly %p, i64 %o) {
  %e = getelementptr i8, ptr %p, i64 %o
  call void @llvm.memset.p0.i64(ptr %e, i8 1, i64 4, i1 true)
  ret void
}
define i32 @roSetOut() {
  %a = alloca [2 x i32], align 8
  call void @roSet(ptr %a, i64 8)
  ret i32 0
}
define i32 @roSetIn() {
  %a = alloca [2 x i32], align 8
  call void @roSet(ptr %a, i64 4)
  ret i32 0
}
define i32 @capSet() {
  %q = call ptr @kept(i1 true)
  call void @llvm.memset.p0.i64(ptr %q, i8 1, i64 4, i1 true)
  ret i32 0
}
define i32 @capSetLive() {
  %q = call ptr @kept(i1 false)
  call void @llvm.memset.p0.i64(ptr %q, i8 1, i64 4, i1 true)
  ret i32 0
}
"

-- Through the `captures(none)` root of an ended call (`rootsForbid`), into a freed block:
-- `unsupported`, for a `store`, a `load`, an `atomicrmw` and a `cmpxchg`; into the live block, UB.
#guard refused (result (runText restricted "capStore")) outsideMsg
#guard result (runText restricted "capStoreLive") == "ub"
#guard refused (result (runText restricted "capLoad")) outsideMsg
#guard result (runText restricted "capLoadLive") == "ub"
#guard refused (result (runText restricted "capRmw")) outsideMsg
#guard result (runText restricted "capRmwLive") == "ub"
#guard refused (result (runText restricted "capCas")) outsideMsg
#guard result (runText restricted "capCasLive") == "ub"
-- The access's own decided UB (an overestimated alignment) still comes first.
#guard result (runText restricted "capStoreMisaligned") == "ub"
-- A write `memory(inaccessiblemem: readwrite)` forbids, past the end of the caller's `alloca`:
-- `unsupported`; inside it, UB.
#guard refused (result (runText restricted "rightOut")) outsideMsg
#guard result (runText restricted "rightIn") == "ub"
-- A write through a `readonly` parameter, past the end of its block: `unsupported`; inside, UB.
#guard refused (result (runText restricted "roOut")) outsideMsg
#guard result (runText restricted "roIn") == "ub"
-- The same for a volatile `llvm.memset` (`volatileBulk`).
#guard refused (result (runText restricted "roSetOut")) "outside the module's memory"
#guard result (runText restricted "roSetIn") == "ub"
#guard refused (result (runText restricted "capSet")) "outside the module's memory"
#guard result (runText restricted "capSetLive") == "ub"

/-- A module that may spawn threads (it declares `pthread_create`) with a volatile access: it
elaborates and runs (`checkVolatileThreads` rejects only `nvptx64`). -/
def threaded : String := "
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
define i32 @main() {
  %f = alloca i32, align 4
  store volatile i32 1, ptr %f, align 4
  ret i32 0
}
"

/-- Elaborate on the CPU. -/
def elabCpu (s : String) : Except String IR.Module := do
  elaborate (← parseModule s)

/-- The module of `s` has no volatile access (`Module.noVolatile`), and the elaborator's test
(`instVolatile`) agrees. -/
def noVol (s : String) : Option Bool :=
  match elabCpu s with
  | .ok m =>
    if m.noVolatile == !m.funcs.any (·.blocks.any (·.insts.any Elab.instVolatile)) then
      some m.noVolatile
    else none
  | .error _ => none

#guard result (runText threaded "main") == "0"
#guard result (runText (threaded.replace "store volatile" "store") "main") == "0"
-- The verdict UB across threads asks for no volatile access (`Module.ThreadsUB`).
#guard noVol threaded == some false
#guard noVol (threaded.replace "store volatile" "store") == some true
-- A volatile `llvm.memcpy` (or `memset`) counts as a volatile access; a plain one does not.
def threadedCopy (vol : String) : String := s!"
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main() \{
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 1, ptr %a
  call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %a, i64 4, i1 {vol})
  ret i32 0
}
"
#guard result (runText (threadedCopy "true") "main") == "0"
#guard result (runText (threadedCopy "false") "main") == "0"
#guard noVol (threadedCopy "true") == some false
#guard noVol (threadedCopy "false") == some true
-- `i1 zeroinitializer` is the literal false (LLVM's null value of `i1`), a plain copy.
#guard result (runText (threadedCopy "zeroinitializer") "main") == "0"
#guard noVol (threadedCopy "zeroinitializer") == some true
-- An operand that is not a literal counts as volatile.
#guard noVol ((threadedCopy "%c").replace "define i32 @main() {" "define i32 @main(i1 %c) {") ==
  some false

-- A volatile local across a non-local jump in a module that may spawn threads (C's
-- `volatile`-qualified object under `setjmp`, `optnone`): the module elaborates, and the landing
-- keeps the local (as `LLVM2Lean/Tests/IR/Sjlj/Memory.lean`'s `volatile`). The local's address is
-- not shared, so no other thread races with it.
ll_def sjThreadedLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i32 @pthread_create(ptr, ptr, ptr, ptr)
declare i32 @_setjmp(ptr) returns_twice
declare void @longjmp(ptr, i32) noreturn nounwind
define void @jumper(ptr %b) {
  call void @longjmp(ptr %b, i32 1)
  unreachable
}
define i32 @volatile() noinline optnone {
entry:
  %b = alloca [200 x i8], align 16
  %x = alloca i32, align 4
  store volatile i32 1, ptr %x, align 4
  %r = call i32 @_setjmp(ptr %b) returns_twice
  %z = icmp eq i32 %r, 0
  br i1 %z, label %first, label %second
first:
  store volatile i32 2, ptr %x, align 4
  call void @jumper(ptr %b)
  unreachable
second:
  %v = load volatile i32, ptr %x, align 4
  ret i32 %v
}
"

#guard LLVM2Lean.Tests.IR.Sjlj.resJ sjThreadedLL "volatile" == "2"
#guard !sjThreadedLL.noVolatile

/-- A `nvptx64` module, whose kernels run as launched threads, with a volatile `load` (`vol` is
`"volatile "`) or a plain one. -/
def gpuVol (vol : String) : String :=
  "target datalayout = \"e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64\"\n\
   target triple = \"nvptx64-nvidia-cuda\"\n\
   define i32 @f(ptr %p) {\n  %v = load " ++ vol ++ "i32, ptr %p, align 4\n  ret i32 %v\n}"

/-- Elaborate in the GPU mode. -/
def elabGpu (s : String) : Except String IR.Module := do
  elaborateWith { gpu := true } (← parseModule s)

/-- Thread starts the semantics does not run: a call to one is `unsupported` (`Decl.isStdLib`),
before a second thread exists, so their threads never run the module's code as sequential
callbacks. -/
def otherStarts : String := "
declare i32 @clone(ptr, ptr, i32, ptr)
declare void @GOMP_parallel(ptr, ptr, i32, i32)
define void @body(ptr %d) {
  ret void
}
define i32 @viaClone() {
  %r = call i32 @clone(ptr @body, ptr null, i32 0, ptr null)
  ret i32 %r
}
define i32 @viaGomp() {
  call void @GOMP_parallel(ptr @body, ptr null, i32 0, i32 0)
  ret i32 0
}
"

#guard refused (result (runText otherStarts "viaClone")) "call to @clone: a standard-library"
#guard refused (result (runText otherStarts "viaGomp")) "call to @GOMP_parallel: a standard-library"

-- In the GPU mode the volatile load is rejected (`checkVolatileThreads`, `nvptx64` only); the
-- plain one elaborates.
#guard match elabGpu (gpuVol "volatile ") with
  | .error e => (e.splitOn "may run more than one thread").length == 2
  | .ok _ => false
#guard match elabGpu (gpuVol "") with
  | .ok m => m.target == .nvptx
  | .error _ => false

/-! ## Progress

A `mustprogress` loop that polls a volatile object interacts with the environment at each volatile
load (LangRef `mustprogress`, `LangRef c46feed:2960-2963`): the run times out, where the same loop
over a plain load is a silent cycle, UB (`corpus/stage0/fidelity/volatile_spin.ll`). -/

def spin (vol : String) : String := s!"define i32 @main() mustprogress \{
entry:
  %f = alloca i32, align 4
  store i32 0, ptr %f, align 4
  br label %spin
spin:
  %v = load {vol}i32, ptr %f, align 4
  %z = icmp eq i32 %v, 0
  br i1 %z, label %spin, label %done
done:
  ret i32 0
}
"

#guard LLVM2Lean.Tests.IR.Progress.Detect.verdict (spin "volatile ") 2000 2000 == "timeout"
#guard LLVM2Lean.Tests.IR.Progress.Detect.verdict (spin "") 2000 2000 == "ub"

/-! ## `returns_twice` -/

def twice : String := "
declare i32 @save_ctx(ptr) returns_twice
declare i32 @plain_ctx(ptr)
declare i32 @__gxx_personality_v0(...)
define i32 @once(ptr %p) returns_twice {
  ret i32 0
}
define i32 @declared() {
  ret i32 3
}
define i32 @called() {
  %b = alloca [64 x i8], align 16
  %r = call i32 @save_ctx(ptr %b)
  ret i32 %r
}
define i32 @siteMarked() {
  %b = alloca [64 x i8], align 16
  %r = call i32 @plain_ctx(ptr %b) returns_twice
  ret i32 %r
}
define i32 @siteGroup() {
  %b = alloca [64 x i8], align 16
  %r = call i32 @plain_ctx(ptr %b) #0
  ret i32 %r
}
define i32 @unmarked() {
  %b = alloca [64 x i8], align 16
  %r = call i32 @plain_ctx(ptr %b)
  ret i32 0
}
define i32 @indirect(i1 %c) {
  %b = alloca [64 x i8], align 16
  %f = select i1 %c, ptr @save_ctx, ptr @plain_ctx
  %r = call i32 %f(ptr %b)
  ret i32 0
}
define i32 @indirectSite() {
  %b = alloca [64 x i8], align 16
  %f = select i1 true, ptr @plain_ctx, ptr @save_ctx
  %r = call i32 %f(ptr %b) returns_twice
  ret i32 0
}
define i32 @invoked() personality ptr @__gxx_personality_v0 {
entry:
  %b = alloca [64 x i8], align 16
  %r = invoke i32 @save_ctx(ptr %b) to label %ok unwind label %lp
ok:
  ret i32 %r
lp:
  %x = landingpad { ptr, i32 } cleanup
  ret i32 9
}
define i32 @definition() {
  %b = alloca [64 x i8], align 16
  %r = call i32 @once(ptr %b) returns_twice
  ret i32 %r
}
attributes #0 = { returns_twice }
"

/-- The refusal of a call that enters `@f`, which may return twice. -/
def twiceMsg (f : String) : String :=
  s!"call to @{f}, which may return twice (returns_twice): non-local jumps are not modelled"

-- Declared, never called: the module runs.
#guard result (runText twice "declared") == "3"
-- Called directly, through a call site so marked (also by an attribute group), or by `invoke`:
-- `unsupported`.
#guard refused (result (runText twice "called")) (twiceMsg "save_ctx")
#guard refused (result (runText twice "siteMarked")) (twiceMsg "plain_ctx")
#guard refused (result (runText twice "siteGroup")) (twiceMsg "plain_ctx")
#guard refused (result (runText twice "invoked")) (twiceMsg "save_ctx")
-- The same declaration through a call site that is not marked: an environment frame, which runs.
#guard result (runText twice "unmarked") == "0"
-- Through a pointer, the callee reached decides: the marked declaration is refused, the other runs;
-- a marked call site refuses any declaration it reaches.
#guard refused (result (runText twice "indirect" [.int 1 (.val 1)])) (twiceMsg "save_ctx")
#guard result (runText twice "indirect" [.int 1 (.val 0)]) == "0"
#guard refused (result (runText twice "indirectSite")) (twiceMsg "plain_ctx")
-- A defined function so marked returns once: the call runs.
#guard result (runText twice "definition") == "0"

/-- An exit handler that may return twice (`exitStep`): registered by `main`, refused when exit
processing calls it. -/
def twiceHandler : String := "
@__dso_handle = external hidden global i8
declare i32 @__cxa_atexit(ptr, ptr, ptr)
declare void @ctx_handler(ptr) returns_twice
define i32 @main() {
  %1 = call i32 @__cxa_atexit(ptr @ctx_handler, ptr null, ptr @__dso_handle)
  ret i32 0
}"

#guard LLVM2Lean.Tests.IR.Sem.Libc.run twiceHandler ==
  ("unsupported: exit handler @ctx_handler, which may return twice (returns_twice): non-local jumps are not modelled", "")

-- The attribute survives `ll_def`, as a field of the declaration's attributes.
ll_def twiceLL "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i32 @plain_ctx(ptr)
declare i32 @save_ctx(ptr) returns_twice
define i32 @main() {
  ret i32 0
}
"

#guard twiceLL.decls.toList.map (·.attrs.returnsTwice) == [false, true]

/-! ## Volatile `llvm.memcpy`, `llvm.memmove`, `llvm.memset` (`volatileBulk`)

The plain operation after a `sideeffect` event; `unsupported` outside the module's memory and under
a `memory(...)` that excludes inaccessible memory, the latter after the operation's decided UB. -/

def bulk : String := "
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memcpy.inline.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @cpy() {
  %a = alloca i32
  %b = alloca i32
  store i32 7, ptr %a
  call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %a, i64 4, i1 true)
  %v = load i32, ptr %b
  ret i32 %v
}
define i32 @mov() {
  %a = alloca [8 x i8], align 4
  store i32 7, ptr %a
  %b = getelementptr i8, ptr %a, i64 2
  call void @llvm.memmove.p0.p0.i64(ptr %b, ptr %a, i64 4, i1 true)
  %v = load i8, ptr %b
  %r = zext i8 %v to i32
  ret i32 %r
}
define i32 @set() {
  %a = alloca i32
  call void @llvm.memset.p0.i64(ptr %a, i8 1, i64 4, i1 true)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @outside() {
  %p = inttoptr i64 4096 to ptr
  call void @llvm.memset.p0.i64(ptr %p, i8 1, i64 4, i1 true)
  ret i32 0
}
define i32 @oob() {
  %a = alloca i32
  call void @llvm.memset.p0.i64(ptr %a, i8 1, i64 8, i1 true)
  ret i32 0
}
define i32 @zero() {
  %p = inttoptr i64 4096 to ptr
  call void @llvm.memset.p0.i64(ptr %p, i8 1, i64 0, i1 true)
  ret i32 0
}
define void @inNone(ptr %a) memory(none) {
  call void @llvm.memset.p0.i64(ptr %a, i8 1, i64 4, i1 true)
  ret void
}
define i32 @excluded() {
  %a = alloca i32
  call void @inNone(ptr %a)
  ret i32 0
}
define void @overlapNone(ptr %a) memory(argmem: readwrite) {
  %b = getelementptr i8, ptr %a, i64 2
  call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %a, i64 4, i1 true)
  ret void
}
define i32 @overlapExcluded() {
  %a = alloca [8 x i8]
  call void @overlapNone(ptr %a)
  ret i32 0
}
define void @initSet(ptr initializes((0, 4)) %p) {
  call void @llvm.memset.p0.i64(ptr %p, i8 1, i64 4, i1 true)
  ret void
}
define i32 @initializesUnmarked() {
  %a = alloca i32
  call void @initSet(ptr %a)
  ret i32 0
}
define i32 @poisonOutside() {
  %p = inttoptr i64 4096 to ptr
  call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr poison, i64 4, i1 true)
  ret i32 0
}
@ro = constant i32 0
define void @roNone() memory(readwrite, inaccessiblemem: none) {
  call void @llvm.memset.p0.i64(ptr @ro, i8 1, i64 4, i1 true)
  ret void
}
define i32 @readOnlyExcluded() {
  call void @roNone()
  ret i32 0
}
define void @cpyNone(ptr %a, ptr %b) memory(argmem: readwrite) {
  call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %a, i64 4, i1 true)
  ret void
}
define i32 @equalExcluded() {
  %a = alloca i32
  call void @cpyNone(ptr %a, ptr %a)
  ret i32 0
}
define void @woMov(ptr writeonly %p) {
  call void @llvm.memmove.p0.p0.i64(ptr %p, ptr %p, i64 4, i1 true)
  ret void
}
define i32 @writeonlyMove() {
  %a = alloca i32
  store i32 7, ptr %a
  call void @woMov(ptr %a)
  %v = load i32, ptr %a
  ret i32 %v
}
define i32 @oobOverlap() {
  %a = alloca [8 x i8], align 4
  %s = getelementptr i8, ptr %a, i64 2
  %d = getelementptr i8, ptr %a, i64 5
  call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 true)
  ret i32 0
}
define i32 @oobOverlapInline() {
  %a = alloca [8 x i8], align 4
  %s = getelementptr i8, ptr %a, i64 2
  %d = getelementptr i8, ptr %a, i64 5
  call void @llvm.memcpy.inline.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 true)
  ret i32 0
}"

-- Run as the plain operation.
#guard result (runText bulk "cpy") == "7"
#guard result (runText bulk "mov") == "7"
#guard result (runText bulk "set") == "16843009"
-- Outside the module's memory: the target's semantics. Out of a live block too (LangRef lets a
-- volatile operation reach addresses that are not memory). A zero length touches nothing.
#guard refused (result (runText bulk "outside")) "outside the module's memory"
#guard refused (result (runText bulk "oob")) "outside the module's memory"
#guard result (runText bulk "zero") == "0"
-- Under `memory(none)`, which excludes inaccessible memory: `unsupported` (the write through the
-- argument is UB first: `memory(none)` forbids it).
#guard result (runText bulk "excluded") == "ub"
-- Under `memory(argmem: readwrite)` (inaccessible memory excluded), overlapping ranges of a copy
-- are UB before the refusal.
#guard result (runText bulk "overlapExcluded") == "ub"
#guard refused (result (runText (bulk.replace "i64 2\n  call void @llvm.memcpy" "i64 4\n  call void @llvm.memcpy")
  "overlapExcluded")) "excludes inaccessible memory"
-- A volatile write to an `initializes` byte not yet written is UB (`LangRef c46feed:1881-1882`), as
-- for a volatile `store`.
#guard result (runText bulk "initializesUnmarked") == "ub"
#guard result (runText (bulk.replace "i8 1, i64 4, i1 true)
  ret void
}
define i32 @initializesUnmarked"
  "i8 1, i64 4, i1 false)
  ret void
}
define i32 @initializesUnmarked") "initializesUnmarked") == "0"
-- A poison operand is UB before the other operand's refusal (outside the module's memory).
#guard result (runText bulk "poisonOutside") == "ub"
-- A write to read-only memory is UB before the `inaccessiblemem` refusal.
#guard result (runText bulk "readOnlyExcluded") == "ub"
-- A plain `llvm.memcpy` of equal ranges under the refusal: the refusal's own message, not
-- `memcpy.inline`'s.
#guard refused (result (runText bulk "equalExcluded")) "excludes inaccessible memory"
-- Through a `writeonly` parameter, a copy's source bytes not yet written by the function read as
-- poison (`LangRef c46feed:2339-2340`), so `memmove(p, p, 4)` leaves poison, volatile or not: the
-- volatile one's destination check does not mark the bytes written before the source's read.
#guard result (runText bulk "writeonlyMove") == "other value"
#guard result (runText (bulk.replace "ptr %p, i64 4, i1 true)" "ptr %p, i64 4, i1 false)")
  "writeonlyMove") == "other value"
#guard result (runText (bulk.replace "define void @woMov(ptr writeonly %p)"
  "define void @woMov(ptr %p)") "writeonlyMove") == "7"
-- A copy's ranges that overlap from different addresses are UB before the refusal of a
-- destination outside the module's memory (past its block's end), for `memcpy` and
-- `memcpy.inline`; `memmove` allows the overlap, so it is refused.
#guard result (runText bulk "oobOverlap") == "ub"
#guard result (runText bulk "oobOverlapInline") == "ub"
#guard refused (result (runText (bulk.replace
  "call void @llvm.memcpy.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 true)"
  "call void @llvm.memmove.p0.p0.i64(ptr %d, ptr %s, i64 4, i1 true)") "oobOverlap"))
  "outside the module's memory"

/-- The events of a `memset` of 4 bytes of an 8-byte block, run directly (`Intrinsic.exec`), with
`isvolatile` `vol`. -/
def memsetEvents (vol : BitVec 1) : Option (List Event) :=
  (runAt (do
    let p ← liftMem (·.alloca 8 8 false 0)
    Intrinsic.exec .memset [.ptr (.val p), .int 8 (.val 1), .int 64 (.val 4), .int 1 (.val vol)]
      { params := [.ptr, .int 8, .int 64, .int 1], ret := .void } : M Val)).map (·.1)
-- The volatile `memset` emits `sideeffect`; the plain one nothing.
#guard memsetEvents 1 == some [.sideeffect]
#guard memsetEvents 0 == some []

end LLVM2Lean.Tests.IR.Sem.Volatile
