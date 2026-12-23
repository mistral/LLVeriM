import LLVM2Lean.IR.Memory.Atomic
import LLVM2Lean.IR.Memory.CStr

/-!
# Executable tests for `LLVM2Lean.IR.Memory.Mem`

Each test runs a short sequence of memory operations from a memory with one function frame and
checks the value read or the UB raised (docs: instructions, "UB and poison of each memory
instruction"). `isUB` matches any `Outcome.ub`.
-/

namespace LLVM2Lean.Tests.IR.Memory.Mem
open FVM
open LLVM2Lean.IR

/-- A memory with one function frame, as inside `main`. -/
def m0 : Mem := Mem.empty.pushFrame

/-- Did the run raise immediate UB? -/
def isUB {α : Type} : Except Outcome α → Bool
  | .error (.ub _) => true
  | _ => false

/-- Did the run answer `unsupported`? -/
def isUnsupported {α : Type} : Except Outcome α → Bool
  | .error (.unsupported _) => true
  | _ => false

/-- Did the run end normally with `v`? -/
def isOk {α : Type} [BEq α] (r : Except Outcome α) (v : α) : Bool :=
  match r with
  | .ok x => x == v
  | .error _ => false

instance : BEq Val := ⟨fun a b => decide (a = b)⟩

def i8 (n : Nat) : Val := .int 8 (.val (BitVec.ofNat 8 n))
def i32 (n : Nat) : Val := .int 32 (.val (BitVec.ofNat 32 n))
def i64 (n : Nat) : Val := .int 64 (.val (BitVec.ofNat 64 n))

/-- `p = alloca t; store t v, p; load t, p`. -/
def roundTrip (t : Ty) (v : Val) : Except Outcome Val := do
  let (p, m) ← m0.alloca t.allocSize t.abiAlign false 0
  let m ← m.store t (.val p) v t.abiAlign
  m.load t (.val p) t.abiAlign

-- Round trips at i8, i32, i64, i20, ptr, a padded struct, an array, a vector.
#guard isOk (roundTrip (.int 8) (i8 200)) (i8 200)
#guard isOk (roundTrip (.int 32) (i32 0xDEADBEEF)) (i32 0xDEADBEEF)
#guard isOk (roundTrip (.int 64) (i64 (2 ^ 63 + 5))) (i64 (2 ^ 63 + 5))
#guard isOk (roundTrip (.int 20) (.int 20 (.val 0xABCDE))) (.int 20 (.val 0xABCDE))
#guard isOk (roundTrip .ptr (.ptr (.val ⟨7, 12, []⟩))) (.ptr (.val ⟨7, 12, []⟩))
#guard isOk (roundTrip (.int 32) (.int 32 .poison)) (.int 32 .poison)
/-- `{ i8, i32, ptr }`: 3 padding bytes after the `i8`. -/
def S : Ty := .struct false [.int 8, .int 32, .ptr]
def sv : Val := .agg [i8 1, i32 2, .ptr (.val ⟨3, 4, []⟩)]
#guard isOk (roundTrip S sv) sv
#guard isOk (roundTrip (.arr 3 (.int 20)) (.agg [.int 20 (.val 1), .int 20 .poison, .int 20 (.val 3)]))
  (.agg [.int 20 (.val 1), .int 20 .poison, .int 20 (.val 3)])
#guard isOk (roundTrip (.vec 8 (.int 1)) (.vec ((List.range 8).map fun i => .int 1 (.val (BitVec.ofNat 1 i)))))
  (.vec ((List.range 8).map fun i => .int 1 (.val (BitVec.ofNat 1 i))))

-- Uninitialised memory is poison.
#guard isOk (do let (p, m) ← m0.alloca 4 4 false 0; m.load (.int 32) (.val p) 4) (.int 32 .poison)

-- The padding of a stored struct is poison: reading it as an integer gives poison.
#guard isOk (do
  let (p, m) ← m0.alloca 16 8 false 0
  let m ← m.store S (.val p) sv 8
  m.load (.int 8) (.val { p with off := 1 }) 1) (.int 8 .poison)

-- One poison bit poisons the whole integer: store an `i8` poison into the second byte of an i16.
#guard isOk (do
  let (p, m) ← m0.alloca 2 2 false 0
  let m ← m.store (.int 16) (.val p) (.int 16 (.val 0x1234)) 2
  let m ← m.store (.int 8) (.val { p with off := 1 }) (.int 8 .poison) 1
  m.load (.int 16) (.val p) 2) (.int 16 .poison)

-- A nonzero excess bit makes an `i20` load poison (`LangRef c46feed:12475-12479`).
#guard isOk (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m ← m.store (.int 32) (.val p) (i32 0xFFFFFFFF) 4
  m.load (.int 20) (.val p) 4) (.int 20 .poison)

-- A pointer read as an integer is its address (the byte type's `bitcast` rule applied to loads by
-- analogy, `LangRef c46feed:13692-13698`; here 16, the zero oracle's first stack address), byte by
-- byte; an integer read as a pointer has no provenance.
#guard isOk (do
  let (p, m) ← m0.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val p)) 8
  m.load (.int 64) (.val p) 8) (i64 16)
#guard isOk (do
  let (p, m) ← m0.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val { p with off := 0x0102 })) 8
  m.load (.int 16) (.val p) 8) (.int 16 (.val 0x0112))
-- A `{ ptr, i64 }` load keeps the pointer field's provenance.
#guard (do
  let (p, m) ← m0.alloca 16 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val p)) 8
  let v ← m.load (.struct false [.ptr, .int 64]) (.val p) 8
  pure (v == Val.agg [.ptr (.val p), .int 64 .poison])) matches .ok true
-- Integer lanes of a vector read pointer bytes as the address too (`Ty.intMask`): 16 and 0.
#guard isOk (do
  let (p, m) ← m0.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val p)) 8
  m.load (.vec 2 (.int 32)) (.val p) 8) (.vec [i32 16, i32 0])
-- So does the integer leaf of a structure, and the pointer leaf keeps its provenance.
#guard (do
  let (p, m) ← m0.alloca 16 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val p)) 8
  let m ← m.store .ptr (.val { p with off := 8 }) (.ptr (.val p)) 8
  let v ← m.load (.struct false [.int 64, .ptr]) (.val p) 8
  pure (v == Val.agg [i64 16, .ptr (.val p)])) matches .ok true
-- An array of integers too.
#guard isOk (do
  let (p, m) ← m0.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val p)) 8
  m.load (.arr 2 (.int 32)) (.val p) 8) (.agg [i32 16, i32 0])
-- A pointer read from fragments that are not one pointer's in order is not refused
-- (`Fixed.loadHidesAddr`): the load reads the address of their bits (`loadBytesBy`), as `bitcast`
-- from a byte type does. A structure's pointer field of such fragments is refused.
#guard (do
  let (p, m) ← m0.alloca 16 8 false 0
  let (q, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val p)) 8
  let m ← m.store .ptr (.val q) (.ptr (.val q)) 8
  let m ← m.memcpy (.val { p with off := 4 }) (.val q) 4
  let k ← m.check p 8 8 .read
  let one ← m.check q 8 8 .read
  let k16 ← m.check p 16 8 .read
  pure (Fixed.loadHidesAddr m.fixedOf .ptr (m.bytesOf k p 8),
    Fixed.loadHidesAddr m.fixedOf .ptr (m.bytesOf one q 8),
    Fixed.loadHidesAddr m.fixedOf (.int 64) (m.bytesOf k p 8),
    Fixed.loadHidesAddr m.fixedOf (.struct false [.ptr, .int 64]) (m.bytesOf k16 p 16)))
  matches .ok (false, false, false, true)
-- So the load the semantics runs (`Mem.loadU`), and `Mem.load`, give a pointer without provenance
-- at the bits' address: fragments beside a data byte (`p`), one pointer's fragments out of order
-- (`q`), and the fragments of two pointers (`r`). A poison bit among the bytes makes the pointer
-- poison instead (`z`). An access through such a pointer answers `unsupported`.
#guard (do
  let (p, m) ← m0.alloca 8 8 false 0
  let (q, m) ← m.alloca 8 8 false 0
  let (r, m) ← m.alloca 8 8 false 0
  let (s, m) ← m.alloca 8 8 false 0
  let (z, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val p)) 8
  let m ← m.store (.int 8) (.val p) (i8 0) 1
  let m ← m.store .ptr (.val r) (.ptr (.val q)) 8
  let m ← m.memcpy (.val q) (.val { r with off := 4 }) 4
  let m ← m.memcpy (.val { q with off := 4 }) (.val r) 4
  let m ← m.store .ptr (.val s) (.ptr (.val s)) 8
  let m ← m.memcpy (.val { r with off := 4 }) (.val s) 4
  let m ← m.store .ptr (.val z) (.ptr (.val s)) 8
  let m ← m.store (.int 8) (.val z) (.int 8 .poison) 1
  let ap := (m.addrOf p).getD 0
  let aq := (m.addrOf q).getD 0
  let as := (m.addrOf s).getD 0
  let ar : BitVec 64 := (aq &&& 0xFFFFFFFF) ||| (as <<< 32)
  pure (isOk (m.loadU .ptr (.val p) 8) (.ptr (.noprov ((ap >>> 8) <<< 8))),
    isOk (m.loadU .ptr (.val q) 8) (.ptr (.noprov ((aq >>> 32) ||| (aq <<< 32)))),
    isOk (m.loadU .ptr (.val r) 8) (.ptr (.noprov ar)),
    isOk (m.load .ptr (.val r) 8) (.ptr (.noprov ar)),
    isOk (m.loadU .ptr (.val z) 8) (.ptr .poison),
    isUnsupported (m.loadU (.int 8) (.noprov ar) 1),
    aq != 0 && as != 0))
  matches .ok (true, true, true, true, true, true, true)
-- The fragments of a pointer based on a parameter (a `Root.arg` root), mixed with a data byte, are
-- refused: a live `captures` may keep that address private, which a pointer load does not check.
#guard (do
  let (p, m) ← m0.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val { p with tags := [.arg 1 0] })) 8
  let m ← m.store (.int 8) (.val p) (i8 0) 1
  pure (isUnsupported (m.loadU .ptr (.val p) 8), isOk (m.load .ptr (.val p) 8) (.ptr .poison)))
  matches .ok (true, true)
-- An `unnamed_addr` constant's fragments read as an integer are refused; as a pointer, not.
#guard (do
  let (g, m) ← m0.allocGlobal 8 8 true 0 (unnamed := true)
  let (p, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val g)) 8
  let k ← m.check p 8 8 .read
  pure (Fixed.loadHidesAddr m.fixedOf (.int 64) (m.bytesOf k p 8),
    Fixed.loadHidesAddr m.fixedOf .ptr (m.bytesOf k p 8))) matches .ok (true, false)
-- Not when the leaf also holds a poison bit, which makes it poison whatever the address: four of
-- those fragments beside four poison bytes; beside four zero bytes, refused.
#guard (do
  let (g, m) ← m0.allocGlobal 8 8 true 0 (unnamed := true)
  let (p, m) ← m.alloca 8 8 false 0
  let (q, m) ← m.alloca 8 8 false 0
  let (z, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val g)) 8
  let m ← m.memcpy (.val q) (.val p) 4
  let m ← m.store (.int 64) (.val z) (i64 0) 8
  let m ← m.memcpy (.val z) (.val p) 4
  let kq ← m.check q 8 8 .read
  let kz ← m.check z 8 8 .read
  pure (Fixed.loadHidesAddr m.fixedOf (.int 64) (m.bytesOf kq q 8),
    Fixed.loadHidesAddr m.fixedOf (.int 64) (m.bytesOf kz z 8))) matches .ok (false, true)
#guard isOk (do
  let (p, m) ← m0.alloca 8 8 false 0
  let m ← m.store (.int 64) (.val p) (i64 42) 8
  m.load .ptr (.val p) 8) (.ptr (.noprov 42))

-- ... and accessing through it is `unsupported` (the object it is based on is not tracked; docs:
-- pointers, "Accesses through an address without provenance").
#guard isUnsupported (do
  let (p, m) ← m0.alloca 8 8 false 0
  let m ← m.store (.int 64) (.val p) (i64 42) 8
  let q ← m.load .ptr (.val p) 8
  match q with
  | .ptr q => m.load (.int 8) q 1
  | _ => pure .unit)

-- A pointer stored and reloaded keeps its provenance: store through it reaches the right block.
#guard isOk (do
  let (p, m) ← m0.alloca 8 8 false 0
  let (q, m) ← m.alloca 4 4 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val q)) 8
  let q' ← m.load .ptr (.val p) 8
  let .ptr q' := q' | pure .unit
  let m ← m.store (.int 32) q' (i32 9) 4
  m.load (.int 32) (.val q) 4) (i32 9)

-- Out of bounds, misaligned, null, poison pointer: UB.
#guard isUB (do let (p, m) ← m0.alloca 4 4 false 0; m.load (.int 32) (.val { p with off := 4 }) 4)
#guard isUB (do let (p, m) ← m0.alloca 4 4 false 0; m.load (.int 64) (.val p) 8)
#guard isUB (do let (p, m) ← m0.alloca 8 4 false 0; m.load (.int 64) (.val p) 8)
#guard isUB (do let (p, m) ← m0.alloca 8 8 false 0; m.load (.int 32) (.val { p with off := 2 }) 4)
#guard isUB (m0.load (.int 32) (.val Ptr.null) 4)
#guard isUB (m0.load (.int 32) .poison 4)
-- A block with alignment 0 accepts no access (no alignment check passes vacuously).
#guard isUB (do let (p, m) ← m0.alloca 4 0 false 0; m.load (.int 8) (.val p) 1)
-- `<0 x i8>` has no memory layout.
#guard (do let (p, m) ← m0.alloca 4 4 false 0; m.load (.vec 0 (.int 8)) (.val p) 1) matches
  .error (.unsupported _)
-- A wrapped "negative" offset is out of bounds.
#guard isUB (do let (p, m) ← m0.alloca 8 8 false 0; m.load (.int 8) (.val { p with off := -1 }) 1)

-- Heap: use after free, double free, free of a stack block, family mismatch, free(null).
def heap : Except Outcome (Ptr × Mem) := m0.malloc .malloc 8 16 true 0
#guard isUB (do let (p, m) ← heap; let m ← m.free .malloc (.val p); m.load (.int 8) (.val p) 1)
#guard isUB (do let (p, m) ← heap; let m ← m.free .malloc (.val p); m.free .malloc (.val p))
#guard isUB (do let (p, m) ← m0.alloca 8 8 false 0; m.free .malloc (.val p))
#guard isUB (do let (p, m) ← heap; m.free .new (.val p))
#guard isUB (do let (p, m) ← heap; m.free .malloc (.val { p with off := 1 }))
#guard isOk (do let m ← m0.free .malloc (.val Ptr.null); pure m.blocks.size) 1
#guard (m0.malloc .malloc 8 16 false 0).toOption.map (·.1) = some Ptr.null

-- Frames: popping ends exactly the callee's allocas: dead, not freed. A load through an old
-- pointer reads poison, a store is UB (`LangRef c46feed:3830-3832`), a `free` of it is UB.
#guard isOk (do
  let m := m0.pushFrame
  let (p, m) ← m.alloca 4 4 false 0
  let m ← m.store (.int 32) (.val p) (i32 5) 4
  let m ← m.popFrame
  m.load (.int 32) (.val p) 4) (.int 32 .poison)
#guard isUB (do
  let m := m0.pushFrame
  let (p, m) ← m.alloca 4 4 false 0
  let m ← m.popFrame
  m.store (.int 32) (.val p) (i32 5) 4)
#guard isUB (do
  let m := m0.pushFrame
  let (p, m) ← m.alloca 4 4 false 0
  let m ← m.popFrame
  m.free .malloc (.val p))

-- The reuse rule: once an alive block takes the addresses of a dead one (an `alloca` placed at
-- the popped `alloca`'s address, the oracle's answer), a load through the old pointer is
-- `unsupported` (`Mem.reusedRead`); a store through it is still UB, and so is an out-of-bounds
-- load, decided first. Without the reuse (the bump pointer, answer 0) the load reads poison.
/-- An `alloca` popped with its frame, then another `alloca` in the outer frame at its address
(`reuse := true`) or at the bump pointer (`false`): the old pointer and the memory. -/
def popThenAlloca (reuse : Bool) : Except Outcome (Ptr × Mem) := do
  let (p, m) ← m0.pushFrame.alloca 4 4 false 0
  let m ← m.popFrame
  let c := if reuse then ((m.addrOf p).map (·.toNat)).getD 0 else 0
  let (_, m) ← m.alloca 4 4 false c
  return (p, m)
#guard isUnsupported (do let (p, m) ← popThenAlloca true; m.load (.int 32) (.val p) 4)
#guard isUB (do let (p, m) ← popThenAlloca true; m.store (.int 32) (.val p) (i32 5) 4)
#guard isUB (do
  let (p, m) ← popThenAlloca true
  m.load (.int 32) (.val { p with off := 4 }) 4)
#guard isOk (do let (p, m) ← popThenAlloca false; m.load (.int 32) (.val p) 4) (.int 32 .poison)
#guard (do let (p, m) ← popThenAlloca true; pure (m.livenessOf p.blk).reused) matches .ok true
#guard (do let (p, m) ← popThenAlloca false; pure (m.livenessOf p.blk).reused) matches .ok false
-- The same after `lifetime.end` in the frame: dead, then reused.
#guard isUnsupported (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m ← m.lifetime false (.val p)
  let (_, m) ← m.alloca 4 4 false (((m.addrOf p).map (·.toNat)).getD 0)
  m.load (.int 32) (.val p) 4)
-- A `memcpy` from the dead block into the one that took its addresses: from the same address the
-- source's read is `unsupported`; two bytes apart the ranges overlap in the address space, UB,
-- decided before that refusal (`Mem.copySrc`). Without the reuse the copy is defined.
/-- The popped `alloca`'s pointer, the new `alloca`'s, and the memory (as `popThenAlloca`). -/
def popThenAlloca2 (reuse : Bool) : Except Outcome (Ptr × Ptr × Mem) := do
  let (p, m) ← m0.pushFrame.alloca 8 4 false 0
  let m ← m.popFrame
  let c := if reuse then ((m.addrOf p).map (·.toNat)).getD 0 else 0
  let (q, m) ← m.alloca 8 4 false c
  return (p, q, m)
#guard isUnsupported (do let (p, q, m) ← popThenAlloca2 true; m.memcpy (.val q) (.val p) 4)
#guard isUB (do
  let (p, q, m) ← popThenAlloca2 true
  m.memcpy (.val q) (.val { p with off := 2 }) 4)
#guard (do let (p, q, m) ← popThenAlloca2 false; m.memcpy (.val q) (.val p) 4) matches .ok _
#guard (do
  let (p, q, m) ← popThenAlloca2 false
  m.memcpy (.val q) (.val { p with off := 2 }) 4) matches .ok _
#guard isOk (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m ← m.store (.int 32) (.val p) (i32 5) 4
  let m := m.pushFrame
  let (_, m) ← m.alloca 4 4 false 0
  let m ← m.popFrame
  m.load (.int 32) (.val p) 4) (i32 5)
-- A heap block survives the frame that allocated it.
#guard isOk (do
  let m := m0.pushFrame
  let (p, m) ← m.malloc .malloc 4 16 true 0
  let m ← m.store (.int 32) (.val p) (i32 6) 4
  let m ← m.popFrame
  m.load (.int 32) (.val p) 4) (i32 6)

-- Lifetime: dead load is poison, dead store is UB, start resets the contents.
#guard isOk (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m ← m.store (.int 32) (.val p) (i32 5) 4
  let m ← m.lifetime false (.val p)
  m.load (.int 32) (.val p) 4) (.int 32 .poison)
#guard isUB (do let (p, m) ← m0.alloca 4 4 true 0; m.store (.int 32) (.val p) (i32 5) 4)
#guard isOk (do
  let (p, m) ← m0.alloca 4 4 true 0
  let m ← m.lifetime true (.val p)
  let m ← m.store (.int 32) (.val p) (i32 5) 4
  let m ← m.lifetime true (.val p)
  m.load (.int 32) (.val p) 4) (.int 32 .poison)

-- memcpy: copies fragments; overlapping ranges are UB; memmove allows them; memset.
#guard isOk (do
  let (p, m) ← m0.alloca 8 8 false 0
  let (q, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val ⟨9, 1, []⟩)) 8
  let m ← m.memcpy (.val q) (.val p) 8
  m.load .ptr (.val q) 8) (.ptr (.val ⟨9, 1, []⟩))
#guard isUB (do let (p, m) ← m0.alloca 8 8 false 0; m.memcpy (.val { p with off := 2 }) (.val p) 4)
#guard isOk (do
  let (p, m) ← m0.alloca 8 8 false 0
  let m ← m.store (.int 32) (.val p) (i32 0x04030201) 4
  let m ← m.memmove (.val { p with off := 1 }) (.val p) 4
  m.load (.int 32) (.val { p with off := 1 }) 1) (i32 0x04030201)
#guard isOk (do
  let (p, m) ← m0.alloca 8 8 false 0
  let m ← m.store (.int 32) (.val p) (i32 0x04030201) 4
  let m ← m.memmove (.val { p with off := 1 }) (.val p) 4
  m.load (.int 8) (.val { p with off := 4 }) 1) (i8 4)
#guard isOk (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m ← m.memset (.val p) (.val 0xAB) 4
  m.load (.int 32) (.val p) 4) (i32 0xABABABAB)
#guard isOk (do let m ← m0.memcpy .poison .poison 0; pure m.blocks.size) 1

-- Globals and functions: constants and functions are read-only.
#guard isUB (do
  let (g, m) ← m0.allocGlobal 4 4 true 0
  let m ← m.initGlobal g.blk (.int 32) (i32 1)
  m.store (.int 32) (.val g) (i32 2) 4)
#guard isOk (do
  let (g, m) ← m0.allocGlobal 4 4 true 0
  let m ← m.initGlobal g.blk (.int 32) (i32 1)
  m.load (.int 32) (.val g) 4) (i32 1)
#guard isUB (do let (f, m) ← m0.allocFunc 0; m.load (.int 8) (.val f) 1)

-- stacksave/stackrestore ends the blocks allocated after the token (dead, not freed): a load
-- through an old pointer reads poison, a store is UB.
#guard isOk (do
  let (t, m) ← m0.stacksave 0
  let (p, m) ← m.alloca 4 4 false 0
  let m ← m.store (.int 32) (.val p) (i32 5) 4
  let m ← m.stackrestore (.val t)
  m.load (.int 32) (.val p) 4) (.int 32 .poison)
#guard isUB (do
  let (t, m) ← m0.stacksave 0
  let (p, m) ← m.alloca 4 4 false 0
  let m ← m.stackrestore (.val t)
  m.store (.int 32) (.val p) (i32 5) 4)
-- A lifetime marker on an `alloca` the restore popped: its end is a no-op (a load still reads
-- poison), its start `unsupported` (`Mem.startRestored`).
#guard isOk (do
  let (t, m) ← m0.stacksave 0
  let (p, m) ← m.alloca 4 4 false 0
  let m ← m.stackrestore (.val t)
  let m ← m.lifetime false (.val p)
  m.load (.int 32) (.val p) 4) (.int 32 .poison)
#guard isUnsupported (do
  let (t, m) ← m0.stacksave 0
  let (p, m) ← m.alloca 4 4 false 0
  let m ← m.stackrestore (.val t)
  m.lifetime true (.val p))
-- A restore of poison, of an address without provenance or of a token of no frame is
-- `unsupported` (LangRef has no rule for it).
#guard isUnsupported (m0.stackrestore .poison)
#guard isUnsupported (m0.stackrestore (.noprov 16))
#guard isUnsupported (do
  let (p, m) ← m0.alloca 4 4 false 0
  m.stackrestore (.val p))

-- A tail call hides the caller's stack: a store there is UB, a load `unsupported`, an
-- out-of-bounds load UB still.
#guard isUB (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m := (m.setFrameHidden true).pushFrame
  m.store (.int 32) (.val p) (i32 1) 4)
#guard isUnsupported (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m := (m.setFrameHidden true).pushFrame
  m.load (.int 32) (.val p) 4)
#guard isUB (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m := (m.setFrameHidden true).pushFrame
  m.load (.int 64) (.val p) 4)
-- A hide LLVM exploits (`noModRef`, the caller's `alloca` under a call without `byval`): a load
-- there is UB, after the rules the hide does not decide (an out-of-bounds load reports its own
-- UB); unmarked again it is `unsupported`, and the mark alone, without the hide, decides nothing.
#guard (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m := ((m.setFrameHidden true).setNoModRef [p.blk] true).pushFrame
  m.load (.int 32) (.val p) 4) matches .error (.ub "load from a caller's alloca during a tail call \
    (LLVM reads the call as not accessing it)")
#guard (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m := ((m.setFrameHidden true).setNoModRef [p.blk] true).pushFrame
  m.load (.int 64) (.val p) 4) matches .error (.ub "out-of-bounds access")
#guard isUnsupported (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m := (((m.setFrameHidden true).setNoModRef [p.blk] true).setNoModRef [p.blk] false).pushFrame
  m.load (.int 32) (.val p) 4)
#guard isOk (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m ← m.store (.int 32) (.val p) (i32 5) 4
  let m := (m.setNoModRef [p.blk] true).pushFrame
  m.load (.int 32) (.val p) 4) (i32 5)
-- A failed `cmpxchg` there reads, UB too.
#guard (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m := ((m.setFrameHidden true).setNoModRef [p.blk] true).pushFrame
  m.rmw (.int 32) (.val p) 4 fun _ old => .ok (old, none)) matches .error (.ub _)

-- Provenance-less accesses: UB at address 0, `unsupported` elsewhere; so are `free` and `realloc`.
#guard isUB (m0.load (.int 8) (.noprov 0) 1)
#guard isUnsupported (m0.load (.int 8) (.noprov 16) 1)
#guard isUnsupported (m0.store (.int 8) (.noprov 16) (i8 1) 1)
#guard isOk ((m0.free .malloc (.noprov 0)).map fun _ => i8 0) (i8 0)
#guard isUnsupported (m0.free .malloc (.noprov 16))
#guard isUnsupported (m0.realloc (.noprov 16) 8 true 0)
#guard isUB (m0.free .malloc .poison)
-- `realloc(p, 0)` is `unsupported` (implementation-defined, C17 7.22.3p1).
#guard isUnsupported (do
  let (p, m) ← m0.malloc .malloc 4 16 true 0
  m.realloc (.val p) 0 true 0)

-- A failed `cmpxchg` is a load: defined on read-only memory; a write there is UB.
#guard (do
  let (g, m) ← m0.allocGlobal 4 4 true 0
  let (r, _) ← m.rmw (.int 32) (.val g) 4 fun _ old => .ok (old, none)
  pure r) matches .ok _
#guard isUB (do
  let (g, m) ← m0.allocGlobal 4 4 true 0
  m.rmw (.int 32) (.val g) 4 fun _ old => .ok (old, some (i32 1)))
-- On a dead stack object it reads poison.
#guard isOk (do
  let (p, m) ← m0.alloca 4 4 true 0
  let (r, _) ← m.rmw (.int 32) (.val p) 4 fun _ old => .ok (old, none)
  pure r) (.int 32 .poison)

/-! ## Check order: the UB the standard decides first, `unsupported` last

Each guard combines a refusal with a check whose UB the standard decides on the same step. -/

-- `realloc(p, 0)` of a freed block, or of a block `malloc` did not return, is UB: the block's test
-- comes before the size's (C17 7.22.3.5p3).
#guard isUB (do
  let (p, m) ← m0.malloc .malloc 4 16 true 0
  let m ← m.free .malloc (.val p)
  m.realloc (.val p) 0 true 0)
#guard isUB (do
  let (p, m) ← m0.alloca 4 4 false 0
  m.realloc (.val p) 0 true 0)
#guard isUB (do
  let (p, m) ← m0.malloc .malloc 4 16 true 0
  m.realloc (.val { p with off := 1 }) 0 true 0)
-- A provenance-less access at a misaligned address, or over a range that wraps, is UB: the address
-- alone decides.
#guard isUB (m0.load (.int 32) (.noprov 17) 4)
#guard isUB (m0.store (.int 64) (.noprov (-4)) (i64 1) 1)
#guard isUnsupported (m0.load (.int 32) (.noprov 16) 4)
-- Through another space the address 0 without provenance is that space's null: `unsupported`, as
-- its null block; through space 0, UB.
#guard isUnsupported (m0.loadVia { via := 1 } (.int 8) (.noprov 0) 1)
#guard isUB (m0.loadVia {} (.int 8) (.noprov 0) 1)
-- A bulk copy answers either operand's UB before the other's refusal, in both orders; a refusal
-- only when neither is UB.
#guard isUB (do
  let (p, m) ← m0.alloca 4 4 false 0
  m.memcpy (.val p) (.noprov 16) 8)
#guard isUB (do
  let (p, m) ← m0.alloca 4 4 false 0
  m.memcpy (.noprov 16) (.val p) 8)
#guard isUB (m0.memmove .poison (.noprov 16) 4)
#guard isUB (m0.memmove (.noprov 16) .poison 4)
#guard isUnsupported (do
  let (p, m) ← m0.alloca 4 4 false 0
  m.memcpy (.val p) (.noprov 16) 4)
-- A source a `tail` call hides (`hiddenRead`) and a read-only destination: UB; a writable one:
-- `unsupported`.
#guard isUB (do
  let (g, m) ← m0.allocGlobal 4 4 true 0
  let (p, m) ← m.alloca 4 4 false 0
  let m := (m.setFrameHidden true).pushFrame
  m.memcpy (.val g) (.val p) 4)
#guard isUnsupported (do
  let (g, m) ← m0.allocGlobal 4 4 false 0
  let (p, m) ← m.alloca 4 4 false 0
  let m := (m.setFrameHidden true).pushFrame
  m.memmove (.val g) (.val p) 4)
-- A read-modify-write on a block a `tail` call hides: UB when its update writes (an `atomicrmw`
-- always does), `unsupported` when it does not (a failed `cmpxchg`), UB out of bounds either way.
#guard isUB (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m := (m.setFrameHidden true).pushFrame
  m.rmw (.int 32) (.val p) 4 fun _ old => .ok (old, some (i32 1)))
#guard isUnsupported (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m := (m.setFrameHidden true).pushFrame
  m.rmw (.int 32) (.val p) 4 fun _ old => .ok (old, none))
#guard isUB (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m := (m.setFrameHidden true).pushFrame
  m.rmw (.int 64) (.val p) 4 fun _ old => .ok (old, none))
-- A C string read of a block a `tail` call hides is UB: the object is outside its lifetime
-- (C17 6.2.4p2), as a dead one.
#guard isUB (do
  let (p, m) ← m0.alloca 4 4 false 0
  let m ← m.store (.int 32) (.val p) (i32 0) 4
  let m := (m.setFrameHidden true).pushFrame
  m.readCStr (.val p))

end LLVM2Lean.Tests.IR.Memory.Mem
