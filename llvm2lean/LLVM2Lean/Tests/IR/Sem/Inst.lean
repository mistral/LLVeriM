import LLVM2Lean.IR.Sem.Step
import LLVM2Lean.IR.Sem.Harness

/-!
# Tests for `LLVM2Lean.IR.Sem.Inst` and `LLVM2Lean.IR.Sem.Intrinsic`

Runs at the all-zero oracles (unless stated) from a state whose memory is `Mem.empty` with one
frame.
-/

namespace LLVM2Lean.Tests.IR.Sem.Inst
open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Harness
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

def i8 (k : BitVec 8) : Opd := .const (.int 8 k)
def i32 (k : BitVec 32) : Opd := .const (.int 32 k)
def i64 (k : BitVec 64) : Opd := .const (.int 64 k)

/-- One instruction in `ρ` as the frame step runs it: an `alloca` through `allocaStep` (the
production path, at the default configuration, outside the entry block), any other through
`Inst.exec`. -/
def step (ρ : Env) : Inst → M Val
  | .alloca t cw c a sd => allocaStep {} ρ false sd t cw c a
  | i => i.exec ρ

/-- An instruction in the empty environment. -/
def ex (i : Inst) : M Val := step #[] i

/-- Run a list of instructions, pushing each result; the final environment. -/
def runInsts (ρ : Env) : List Inst → M Env
  | [] => pure ρ
  | i :: is => do runInsts (ρ.push (← step ρ i)) is

/-- The last value a straight-line run defines. -/
def last? (is : List Inst) (o : Orc := Orc.zero) : Option Val :=
  (value? (runInsts #[] is) o).bind (·.back?)

/-! ## Arithmetic -/

-- `udiv i8 1, 0` is UB; `sdiv i8 -128, -1` is UB.
#guard isUB (ex (Inst.bin .udiv {} 8 (i8 1) (i8 0)))
#guard isUB (ex (Inst.bin .sdiv {} 8 (i8 0x80) (i8 0xFF)))
-- `add nsw i8 127, 1` is poison; without `nsw` it wraps.
#guard value? (ex (Inst.bin .add { nsw := true } 8 (i8 127) (i8 1))) == some (.int 8 .poison)
#guard value? (ex (Inst.bin .add {} 8 (i8 127) (i8 1))) == some (.int 8 (.val 0x80))
-- Integer `icmp`, `trunc nuw`.
#guard value? (ex (Inst.icmp .slt false (.int 8) (i8 0xFF) (i8 0))) == some (.int 1 (.val 1))
#guard value? (ex (Inst.cast .trunc { nuw := true } (.int 32) (.int 8) (i32 256))) ==
  some (.int 8 .poison)

/-! ## `freeze` -/

-- `freeze i32 poison` is the oracle's answer, truncated to the width.
#guard value? (ex (Inst.freeze (.int 32) (.const (.poison (.int 32))))) ⟨fun _ => 42, fun _ => 0⟩ ==
  some (.int 32 (.val 42))
#guard value? (ex (Inst.freeze (.int 8) (.const (.poison (.int 8))))) ⟨fun _ => 0x1FF, fun _ => 0⟩ ==
  some (.int 8 (.val 0xFF))
-- One choice per leaf, in order; defined leaves are kept (their choice is still consumed).
#guard value? (ex (Inst.freeze (.vec 3 (.int 8)) (.const (.vec (.int 8) [.poison (.int 8), .int 8 7,
    .poison (.int 8)])))) ⟨fun i => i + 10, fun _ => 0⟩ ==
  some (.vec [.int 8 (.val 10), .int 8 (.val 7), .int 8 (.val 12)])
-- A poison pointer freezes to an address without provenance.
#guard value? (ex (Inst.freeze .ptr (.const (.poison .ptr)))) ⟨fun _ => 8, fun _ => 0⟩ ==
  some (.ptr (.noprov 8))

/-! ## Memory -/

-- alloca + store + load round trip.
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .store (.int 32) (i32 0xDEADBEEF) (.loc 0) 0 false,
  .load (.int 32) (.loc 0) 0 false] == some (.int 32 (.val 0xDEADBEEF))
-- An array alloca, a gep to the second element, a store there and a load back.
#guard last? [.alloca (.int 16) 32 (i32 4) 0,
  .gep { inbounds := true } (.int 16) (.loc 0) [(64, i64 3)],
  .store (.int 16) (.const (.int 16 0x1234)) (.loc 1) 0 false,
  .load (.int 16) (.loc 1) 0 false] == some (.int 16 (.val 0x1234))
-- Loading uninitialised memory gives poison; with `!noundef` it is UB.
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .load (.int 32) (.loc 0) 0 false] ==
  some (.int 32 .poison)
#guard isUB (runInsts #[] [.alloca (.int 32) 64 (i64 1) 0,
  .load (.int 32) (.loc 0) 0 false { noundef := true }])
-- `!range [0, 10)` on a loaded 42 makes it poison.
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .store (.int 32) (i32 42) (.loc 0) 0 false,
  .load (.int 32) (.loc 0) 0 false { range := some [(0, 10)] }] == some (.int 32 .poison)
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .store (.int 32) (i32 7) (.loc 0) 0 false,
  .load (.int 32) (.loc 0) 0 false { range := some [(0, 10)] }] == some (.int 32 (.val 7))
-- Load through a poison pointer is UB; through `inttoptr` (no provenance) `unsupported`, but at
-- the address 0, UB (the null pointer).
#guard isUB (ex (Inst.load (.int 32) (.const (.poison .ptr)) 0 false))
#guard isUnsupported
  (ex (Inst.load (.int 32) (.const (.cast .inttoptr {} (.int 64) .ptr (.int 64 16))) 0 false))
#guard isUB (ex (Inst.load (.int 32) (.const (.cast .inttoptr {} (.int 64) .ptr (.int 64 0))) 0 false))
-- A volatile load runs as the plain one in the module's memory; through null, or of a volatile
-- `i128`, it is unsupported, not UB (`LLVM2Lean/Tests/IR/Sem/Volatile.lean`).
#guard isUnsupported (ex (Inst.load (.int 32) (.const .null) 0 true))
#guard isUnsupported (ex (Inst.load (.int 128) (.const .null) 0 true))
-- An alloca with a poison count is UB.
#guard isUB (ex (Inst.alloca (.int 8) 32 (.const (.poison (.int 32))) 0))
/-- The internal choices a run of `x` read (the state's counter, `HasTicks`). -/
def intChoices {α : Type} (x : M α) : Option Nat :=
  (runAt x).map fun (_, _, s) => HasTicks.tick s .int
-- An alloca of 2^63 bytes or more is UB at every oracle, found before its address is chosen
-- (`allocaStep`): the run reads no internal choice. A smaller one reads one, its address.
#guard isUB (ex (Inst.alloca (.int 8) 64 (i64 (-1)) 0))
#guard intChoices (ex (Inst.alloca (.int 8) 64 (i64 (-1)) 0)) == some 0
#guard isUB (ex (Inst.alloca (.int 64) 64 (i64 (2 ^ 60)) 0))
#guard intChoices (ex (Inst.alloca (.int 64) 64 (i64 (2 ^ 60)) 0)) == some 0
#guard intChoices (ex (Inst.alloca (.int 8) 64 (i64 1) 0)) == some 1
-- Calls are executed by the frame step (`Sem/Step.lean`), never by `Inst.exec`.
def trapCall : Call := { callee := .intrinsic .trap, fty := { params := [], ret := .void }, args := [] }
#guard !isUB (ex (Inst.call trapCall)) && !isUnsupported (ex (Inst.call trapCall))

/-! ## `getelementptr` -/

-- `gep inbounds i32, p, 2` on a 4-byte alloca is out of bounds: poison; without flags it is not.
#guard last? [.alloca (.int 32) 64 (i64 1) 0,
  .gep { inbounds := true } (.int 32) (.loc 0) [(64, i64 2)]] == some (.ptr .poison)
#guard last? [.alloca (.int 32) 64 (i64 1) 0,
  .gep {} (.int 32) (.loc 0) [(64, i64 2)]] == some (.ptr (.val ⟨1, 8, []⟩))
-- One past the end is in bounds.
#guard last? [.alloca (.int 32) 64 (i64 1) 0,
  .gep { inbounds := true } (.int 32) (.loc 0) [(64, i64 1)]] == some (.ptr (.val ⟨1, 4, []⟩))
-- Struct field offsets: `gep {i8, i32}, p, 0, 1` is offset 4.
#guard last? [.alloca (.struct false [.int 8, .int 32]) 64 (i64 1) 0,
  .gep { inbounds := true } (.struct false [.int 8, .int 32]) (.loc 0) [(64, i64 0), (32, i32 1)]]
  == some (.ptr (.val ⟨1, 4, []⟩))
-- A negative index wraps the offset; `nuw` with a negative index is poison.
#guard last? [.alloca (.int 32) 64 (i64 1) 0,
  .gep {} (.int 32) (.loc 0) [(64, i64 (-1))]] == some (.ptr (.val ⟨1, -4, []⟩))
#guard last? [.alloca (.int 32) 64 (i64 2) 0,
  .gep { nuw := true } (.int 32) (.loc 0) [(64, i64 (-1))]] == some (.ptr .poison)
-- `nusw` or `nuw` alone past the object: defined, the address does not wrap; `inbounds`: poison.
#guard last? [.alloca (.int 32) 64 (i64 2) 0,
  .gep { nusw := true } (.int 32) (.loc 0) [(64, i64 4)]] == some (.ptr (.val ⟨1, 16, []⟩))
#guard last? [.alloca (.int 32) 64 (i64 2) 0,
  .gep { nuw := true } (.int 32) (.loc 0) [(64, i64 4)]] == some (.ptr (.val ⟨1, 16, []⟩))
#guard last? [.alloca (.int 32) 64 (i64 2) 0,
  .gep { inbounds := true } (.int 32) (.loc 0) [(64, i64 4)]] == some (.ptr .poison)
-- Off the object, `nusw`/`nuw` are poison when the address computation wraps on this run's
-- address (`blockAddr?`; the zero oracle puts the alloca at 16): 16 - 32 wraps, 16 - 4 does not;
-- a negative offset from the middle of a block stays in it; two `nuw` steps of 2^63 - 1 pass 2^64.
#guard last? [.alloca (.int 32) 64 (i64 1) 0,
  .gep { nusw := true } (.int 8) (.loc 0) [(64, i64 (-32))]] == some (.ptr .poison)
#guard last? [.alloca (.int 32) 64 (i64 1) 0,
  .gep { nusw := true } (.int 8) (.loc 0) [(64, i64 (-4))]] == some (.ptr (.val ⟨1, -4, []⟩))
#guard last? [.alloca (.int 32) 64 (i64 4) 0, .gep {} (.int 8) (.loc 0) [(64, i64 8)],
  .gep { nusw := true } (.int 8) (.loc 1) [(64, i64 (-8))]] == some (.ptr (.val ⟨1, 0, []⟩))
#guard last? [.alloca (.int 32) 64 (i64 1) 0,
  .gep { nuw := true } (.int 8) (.loc 0) [(64, i64 (2 ^ 63 - 1))]] ==
  some (.ptr (.val ⟨1, 2 ^ 63 - 1, []⟩))
#guard last? [.alloca (.int 32) 64 (i64 1) 0,
  .gep { nuw := true } (.int 8) (.loc 0) [(64, i64 (2 ^ 63 - 1))],
  .gep { nuw := true } (.int 8) (.loc 1) [(64, i64 (2 ^ 63 - 1))]] == some (.ptr .poison)

/-- A value with its pointer's `inttoptr` stamp dropped (`PPtr.noprov`'s `st`): the tests below
check the address. -/
private def noStamp : Val → Val
  | .ptr (.noprov a r s _) => .ptr (.noprov a r s)
  | v => v

-- `nusw`/`nuw` on an address without provenance check wrapping exactly.
#guard value? (ex (Inst.gep { nuw := true } (.int 8) (.const (.cast .inttoptr {} (.int 64) .ptr (.int 64 16)))
  [(64, i64 (-1))])) == some (.ptr .poison)
#guard (value? (ex (Inst.gep { nusw := true } (.int 8) (.const (.cast .inttoptr {} (.int 64) .ptr (.int 64 16)))
  [(64, i64 (-1))]))).map noStamp == some (.ptr (.noprov 15))
-- `inbounds` with all-zero indices is always the base, even without provenance.
#guard (value? (ex (Inst.gep { inbounds := true } (.int 8) (.const (.cast .inttoptr {} (.int 64) .ptr (.int 64 16)))
  [(64, i64 0)]))).map noStamp == some (.ptr (.noprov 16))

/-! ## Pointer `icmp` and `ptrtoint`

(docs: conversion and other operations, "Comparing pointers with icmp") -/

-- Pointers compare by address. At the zero oracle blocks are bump-allocated at 16-byte boundaries
-- (the first `i32` alloca is at 16): same-block order is offset order, two allocas differ, an
-- alloca is not null.
#guard last? [.alloca (.int 32) 64 (i64 2) 0, .gep {} (.int 32) (.loc 0) [(64, i64 1)],
  .icmp .ult false .ptr (.loc 0) (.loc 1)] == some (.int 1 (.val 1))
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .alloca (.int 32) 64 (i64 1) 0,
  .icmp .eq false .ptr (.loc 0) (.loc 1)] == some (.int 1 (.val 0))
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .icmp .ne false .ptr (.loc 0) (.const .null)] ==
  some (.int 1 (.val 1))
-- `ptrtoint` of an alloca is its address.
#guard last? [.alloca (.int 32) 64 (i64 1) 0, .cast .ptrtoint {} .ptr (.int 64) (.loc 0)] ==
  some (.int 64 (.val 16))

-- `!nonnull` on a loaded null pointer is poison; on an alloca's address it holds.
#guard last? [.alloca .ptr 64 (i64 1) 0, .store .ptr (.const .null) (.loc 0) 0 false,
  .load .ptr (.loc 0) 0 false { nonnull := true }] == some (.ptr .poison)
#guard last? [.alloca .ptr 64 (i64 1) 0, .store .ptr (.loc 0) (.loc 0) 0 false,
  .load .ptr (.loc 0) 0 false { nonnull := true, align := some 8 }] == some (.ptr (.val ⟨1, 0, []⟩))

/-! ## Aggregates and vectors -/

#guard value? (ex (Inst.extractValue (.struct false [.int 8, .int 32])
  (.const (.struct false [.int 8 1, .int 32 2])) [1])) == some (.int 32 (.val 2))
#guard value? (ex (Inst.shuffleVector (.vec 2 (.int 8)) (.const (.vec (.int 8) [.int 8 1, .int 8 2]))
  (.const (.vec (.int 8) [.int 8 3, .int 8 4])) [some 3, none, some 0])) ==
  some (.vec [.int 8 (.val 4), .int 8 .poison, .int 8 (.val 1)])
#guard value? (ex (Inst.select (.int 1) (.int 8) (.const (.int 1 0)) (i8 1) (i8 2))) ==
  some (.int 8 (.val 2))

/-! ## Intrinsics -/

def fty2 (t : Ty) : FnTy := { params := [t, t], ret := t }

#guard value? (Intrinsic.exec .smax [.int 8 (.val 0xFF), .int 8 (.val 1)] (fty2 (.int 8))) ==
  some (.int 8 (.val 1))
#guard value? (Intrinsic.exec .uaddSat [.int 8 (.val 200), .int 8 (.val 100)] (fty2 (.int 8))) ==
  some (.int 8 (.val 255))
#guard value? (Intrinsic.exec .ctlz [.int 8 (.val 0), .int 1 (.val 1)]
  { params := [.int 8, .int 1], ret := .int 8 }) == some (.int 8 .poison)
#guard value? (Intrinsic.exec .ctpop [.vec [.int 8 (.val 3), .int 8 (.val 0xFF)]]
  { params := [.vec 2 (.int 8)], ret := .vec 2 (.int 8) }) ==
  some (.vec [.int 8 (.val 2), .int 8 (.val 8)])
#guard value? (Intrinsic.exec .bswap [.int 16 (.val 0x1234)] { params := [.int 16], ret := .int 16 })
  == some (.int 16 (.val 0x3412))
#guard value? (Intrinsic.exec .fshl [.int 8 (.val 0x12), .int 8 (.val 0x34), .int 8 (.val 4)]
  { params := [.int 8, .int 8, .int 8], ret := .int 8 }) == some (.int 8 (.val 0x23))
#guard value? (Intrinsic.exec .saddWithOverflow [.int 8 (.val 127), .int 8 (.val 1)]
  { params := [.int 8, .int 8], ret := .struct false [.int 8, .int 1] }) ==
  some (.agg [.int 8 (.val 0x80), .int 1 (.val 1)])
#guard value? (Intrinsic.exec .fabs [.int 32 (.val 0xBF800000)] { params := [.fp .float], ret := .fp .float })
  == some (.int 32 (.val 0x3F800000))
#guard value? (Intrinsic.exec .copysign [.int 64 (.val 0x3FF0000000000000), .int 64 (.val 0x8000000000000000)]
  (fty2 (.fp .double))) == some (.int 64 (.val 0xBFF0000000000000))
-- `assume false` is UB; `trap` traps; `sideeffect` emits its event.
#guard isUB (Intrinsic.exec .assume [.int 1 (.val 0)] { params := [.int 1], ret := .void })
#guard (match res (Intrinsic.exec .trap [] { params := [], ret := .void }) with
  | some (.error .trap) => true | _ => false)
#guard (runAt (Intrinsic.exec .sideeffect [] { params := [], ret := .void })).map (·.1) ==
  some [Event.sideeffect]
#guard isUnsupported (Intrinsic.exec .objectsize [] { params := [], ret := .int 64 })
-- memset 4 bytes of 0xAB then load an `i32`.
def memsetFty : FnTy := { params := [.ptr, .int 8, .int 64, .int 1], ret := .void }
#guard value? (do
    let p ← (ex (Inst.alloca (.int 32) 64 (i64 1) 0))
    let _ ← Intrinsic.exec .memset [p, .int 8 (.val 0xAB), .int 64 (.val 4), .int 1 (.val 0)] memsetFty
    (Inst.load (.int 32) (.loc 0) 0 false).exec #[p]) == some (.int 32 (.val 0xABABABAB))
-- A poison length is UB.
#guard isUB (do
    let p ← (ex (Inst.alloca (.int 32) 64 (i64 1) 0))
    Intrinsic.exec .memset [p, .int 8 (.val 0), .int 64 .poison, .int 1 (.val 0)] memsetFty)
-- lifetime.end then load: poison; then store: UB.
#guard value? (do
    let p ← (ex (Inst.alloca (.int 32) 64 (i64 1) 0))
    let _ ← (Inst.store (.int 32) (i32 1) (.loc 0) 0 false).exec #[p]
    let _ ← Intrinsic.exec .lifetimeEnd [p] { params := [.ptr], ret := .void }
    (Inst.load (.int 32) (.loc 0) 0 false).exec #[p]) == some (.int 32 .poison)
#guard isUB (do
    let p ← (ex (Inst.alloca (.int 32) 64 (i64 1) 0))
    let _ ← Intrinsic.exec .lifetimeEnd [p] { params := [.ptr], ret := .void }
    (Inst.store (.int 32) (i32 1) (.loc 0) 0 false).exec #[p])

end LLVM2Lean.Tests.IR.Sem.Inst
