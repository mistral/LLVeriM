import LLVM2Lean.IR.Memory.Atomic
import LLVM2Lean.IR.Memory.CStr
import LLVM2Lean.IR.Sem.State

/-!
# The load's refusal: unspecified bytes and address bits the model does not give

`Mem.loadU` (what `Inst.load`'s request runs), `Mem.rmw` and `Mem.readCStr` refuse a leaf of the
loaded type that reads an unspecified byte (`Byte.unspec`, `Bytes.unspecHit`) or address bits the
model does not give (`Fixed.loadHidesAddr`), after the access's decided UB (docs: memory, "Bytes";
memory, "Reads of unspecified bytes"). An unspecified byte is what `llvm.va_end` leaves in its tag:
written here as one `b192` store, as `vaEndExec` writes it. Each test fails if its rule is reversed.
-/

namespace LLVM2Lean.Tests.IR.Memory.Unspec
open FVM
open LLVM2Lean.IR

/-- A memory with one function frame, as inside `main`. -/
def m0 : Mem := Mem.empty.pushFrame

/-- The run raised immediate UB. -/
def isUB {α : Type} : Except Outcome α → Bool
  | .error (.ub _) => true
  | _ => false

/-- The run ended with the error `e`. -/
def isErr {α : Type} (r : Except Outcome α) (e : Outcome) : Bool :=
  match r with
  | .error e' => decide (e' = e)
  | .ok _ => false

instance : BEq Val := ⟨fun a b => decide (a = b)⟩

/-- The run ended normally with `v`. -/
def isOk {α : Type} [BEq α] (r : Except Outcome α) (v : α) : Bool :=
  match r with
  | .ok x => x == v
  | .error _ => false

def i8 (n : Nat) : Val := .int 8 (.val (BitVec.ofNat 8 n))
def i32 (n : Nat) : Val := .int 32 (.val (BitVec.ofNat 32 n))
def i64 (n : Nat) : Val := .int 64 (.val (BitVec.ofNat 64 n))

/-- `n` unspecified bytes. -/
def unspecs (n : Nat) : List Byte := List.replicate n Byte.unspec

/-- A 24-byte tag whose bytes `llvm.va_end` made unspecified (one `b192` store). -/
def ended : Except Outcome (Ptr × Mem) := do
  let (p, m) ← m0.alloca 24 8 false 0
  let m ← m.store (.byte 192) (.val p) (.byte (unspecs 24)) 1
  pure (p, m)

/-! ## A read of a marked byte at a leaf is refused; `Mem.load` reads it as poison -/

-- An integer read (`gp_offset`), a pointer read (`overflow_arg_area`, as `va_arg` reads it), a
-- `b192` read of the whole tag: `unsupported`, the unspecified byte's refusal.
#guard isErr (do let (p, m) ← ended; m.loadU (.int 32) (.val p) 4) Mem.unspecRead
#guard isErr (do let (p, m) ← ended; m.loadU .ptr (.val { p with off := 8 }) 8) Mem.unspecRead
#guard isErr (do let (p, m) ← ended; m.loadU (.byte 192) (.val p) 1) Mem.unspecRead
-- `Mem.load` itself (whose laws the proofs use) reads the integer as poison and keeps the bytes of
-- a byte type.
#guard isOk (do let (p, m) ← ended; m.load (.int 32) (.val p) 4) (.int 32 .poison)
#guard isOk (do let (p, m) ← ended; m.load (.byte 192) (.val p) 1) (.byte (unspecs 24))

/-! ## A write clears the mark; a copy carries it; a masked read sees poison -/

#guard isOk (do
  let (p, m) ← ended
  let m ← m.store (.int 32) (.val p) (i32 7) 4
  m.loadU (.int 32) (.val p) 4) (i32 7)
-- The bytes the store did not write keep the mark.
#guard isErr (do
  let (p, m) ← ended
  let m ← m.store (.int 32) (.val p) (i32 7) 4
  m.loadU (.int 32) (.val { p with off := 4 }) 4) Mem.unspecRead
-- `memcpy` and `memmove` of the tag (what `va_copy` is) carry the mark to the destination.
#guard isErr (do
  let (p, m) ← ended
  let (q, m) ← m.alloca 24 8 false 0
  let m ← m.memcpy (.val q) (.val p) 24
  m.loadU (.int 32) (.val q) 4) Mem.unspecRead
#guard isErr (do
  let (p, m) ← ended
  let (q, m) ← m.alloca 24 8 false 0
  let m ← m.memmove (.val q) (.val p) 24
  m.loadU .ptr (.val { q with off := 16 }) 8) Mem.unspecRead
-- `realloc` carries it too.
#guard isErr (do
  let (p, m) ← m0.malloc .malloc 24 16 true 0
  let m ← m.store (.byte 192) (.val p) (.byte (unspecs 24)) 1
  let (q, m) ← m.realloc (.val p) 32 true 0
  m.loadU (.int 64) (.val q) 8) Mem.unspecRead
-- A read masked as unwritten (`maskUnread`, a `writeonly` or `initializes` read) sees poison.
#guard isOk (do
  let (p, m) ← ended
  (m.maskUnread (.val p) [0, 1, 2, 3]).loadU (.int 32) (.val p) 4) (.int 32 .poison)

/-! ## Only a leaf the bytes decide is refused -/

/-- `{ i8, i32 }`: three padding bytes after the `i8`. -/
def S : Ty := .struct false [.int 8, .int 32]

-- Unspecified padding is no leaf: the struct loads as stored.
#guard isOk (do
  let (e, m) ← ended
  let (p, m) ← m.alloca 8 4 false 0
  let m ← m.store S (.val p) (.agg [i8 1, i32 2]) 4
  let m ← m.memcpy (.val { p with off := 1 }) (.val e) 3
  m.loadU S (.val p) 4) (.agg [i8 1, i32 2])
-- An unspecified byte in the `i32` field is refused.
#guard isErr (do
  let (e, m) ← ended
  let (p, m) ← m.alloca 8 4 false 0
  let m ← m.store S (.val p) (.agg [i8 1, i32 2]) 4
  let m ← m.memcpy (.val { p with off := 5 }) (.val e) 1
  m.loadU S (.val p) 4) Mem.unspecRead
-- A poison bit in the leaf makes it poison whatever the unspecified bits: no refusal.
#guard isOk (do
  let (e, m) ← ended
  let (p, m) ← m.alloca 4 4 false 0
  let m ← m.memcpy (.val { p with off := 1 }) (.val e) 3
  m.loadU (.int 32) (.val p) 4) (.int 32 .poison)
-- A nonzero excess bit in a defined top byte makes an `i12` poison whatever its other bits.
#guard isOk (do
  let (e, m) ← ended
  let (p, m) ← m.alloca 2 2 false 0
  let m ← m.store (.int 16) (.val p) (.int 16 (.val 0xF000)) 2
  let m ← m.memcpy (.val p) (.val e) 1
  m.loadU (.int 12) (.val p) 2) (.int 12 .poison)

/-! ## The decided UB comes first -/

-- Misaligned, out of bounds, dead: UB, not the refusal.
#guard isUB (do let (p, m) ← ended; m.loadU (.int 32) (.val { p with off := 1 }) 4)
#guard isUB (do let (p, m) ← ended; m.loadU (.int 64) (.val { p with off := 20 }) 8)
-- After the object's lifetime ends its bytes read as poison (`Mem.bytesOf`): no refusal.
#guard isOk (do
  let (p, m) ← ended
  let m ← m.lifetime false (.val p)
  m.loadU (.int 32) (.val p) 4) (.int 32 .poison)
#guard isUB (do
  let (p, m) ← m0.malloc .malloc 24 16 true 0
  let m ← m.store (.byte 192) (.val p) (.byte (unspecs 24)) 1
  let m ← m.free .malloc (.val p)
  m.loadU (.int 32) (.val p) 4)

/-! ## Read-modify-write and C strings -/

/-- An update that writes `x` (an `atomicrmw xchg`). -/
def xchg (x : Val) : Mem.RmwUpd := fun _ v => .ok (v, some x)
/-- An update that writes nothing (a `cmpxchg` that fails). -/
def noWrite : Mem.RmwUpd := fun _ v => .ok (v, none)

#guard isErr (do let (p, m) ← ended; m.rmw (.int 32) (.val p) 4 (xchg (i32 1))) Mem.unspecRead
#guard isErr (do let (p, m) ← ended; m.rmw (.int 32) (.val p) 4 noWrite) Mem.unspecRead

/-- A constant global whose bytes are an `unnamed_addr` constant's pointer: its address bits are
not given. -/
def constOfUnnamed : Except Outcome (Ptr × Mem) := do
  let (g, m) ← m0.allocGlobal 8 8 true 0 (unnamed := true)
  let (c, m) ← m.allocGlobal 8 8 true 0
  let m ← m.initGlobal c.blk .ptr (.ptr (.val g))
  pure (c, m)

-- A read-modify-write that writes to it is UB (a store to a constant), before the refusal; one
-- that only reads is refused.
#guard isUB (do let (c, m) ← constOfUnnamed; m.rmw (.int 64) (.val c) 8 (xchg (i64 0)))
#guard isErr (do let (c, m) ← constOfUnnamed; m.rmw (.int 64) (.val c) 8 noWrite) Mem.addrRead

-- A C string reaching an unspecified byte before its NUL is refused there; one ending before is
-- read.
#guard isErr (do
  let (p, m) ← ended
  let m ← m.store (.int 8) (.val p) (i8 0x61) 1
  m.readCStr (.val p)) Mem.unspecRead
#guard (do
  let (p, m) ← ended
  let m ← m.store (.int 16) (.val p) (.int 16 (.val 0x0061)) 1
  m.readCStr (.val p)) matches .ok [0x61]

/-! ## Address bits the model does not give -/

-- An `unnamed_addr` constant's pointer read as an integer is refused; as a pointer, read.
#guard isErr (do
  let (g, m) ← m0.allocGlobal 8 8 true 0 (unnamed := true)
  let (p, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val g)) 8
  m.loadU (.int 64) (.val p) 8) Mem.addrRead
#guard (do
  let (g, m) ← m0.allocGlobal 8 8 true 0 (unnamed := true)
  let (p, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val g)) 8
  let v ← m.loadU .ptr (.val p) 8
  pure (v == Val.ptr (.val g))) matches .ok true
-- A label address's bits read as an integer are refused.
#guard isErr (do
  let (l, m) ← m0.allocFunc 0 (label := true)
  let (p, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val l)) 8
  m.loadU (.int 64) (.val p) 8) Mem.addrRead
-- Two pointers' fragments read as one pointer give the address of their bits, without provenance
-- (`loadBytesBy`, as `bitcast` from a byte type).
#guard (do
  let (p, m) ← m0.alloca 8 8 false 0
  let (q, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val p)) 8
  let m ← m.store .ptr (.val q) (.ptr (.val q)) 8
  let m ← m.memcpy (.val { p with off := 4 }) (.val q) 4
  m.loadU .ptr (.val p) 8) matches .ok (.ptr (.noprov ..))
-- A pointer leaf of an aggregate of such fragments is refused (`Fixed.loadHidesAddr` reads every
-- leaf, `Ty.leaves`): an array of pointers, a structure's pointer field.
#guard isErr (do
  let (p, m) ← m0.alloca 16 8 false 0
  let (q, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val p)) 8
  let m ← m.store .ptr (.val q) (.ptr (.val q)) 8
  let m ← m.memcpy (.val { p with off := 4 }) (.val q) 4
  m.loadU (.arr 2 .ptr) (.val p) 8) Mem.addrRead
#guard isErr (do
  let (p, m) ← m0.alloca 16 8 false 0
  let (q, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val { p with off := 8 }) (.ptr (.val p)) 8
  let m ← m.store .ptr (.val q) (.ptr (.val q)) 8
  let m ← m.memcpy (.val { p with off := 12 }) (.val q) 4
  m.loadU (.struct false [.int 64, .ptr]) (.val p) 8) Mem.addrRead
#guard isErr (do
  let (p, m) ← m0.alloca 16 16 false 0
  let (q, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val p)) 8
  let m ← m.store .ptr (.val q) (.ptr (.val q)) 8
  let m ← m.memcpy (.val { p with off := 4 }) (.val q) 4
  m.loadU (.vec 2 .ptr) (.val p) 16) Mem.addrRead
-- Data bytes beside a pointer's fragments in an array's pointer leaf: refused too.
#guard isErr (do
  let (p, m) ← m0.alloca 16 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val p)) 8
  let m ← m.store (.int 32) (.val p) (.int 32 (.val 7)) 4
  m.loadU (.arr 2 .ptr) (.val p) 8) Mem.addrRead
-- One pointer's eight fragments in order in each leaf: read, with their provenance.
#guard (do
  let (p, m) ← m0.alloca 16 8 false 0
  let (q, m) ← m.alloca 8 8 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val q)) 8
  let m ← m.store .ptr (.val { p with off := 8 }) (.ptr (.val p)) 8
  let v ← m.loadU (.arr 2 .ptr) (.val p) 8
  pure (v == Val.agg [.ptr (.val q), .ptr (.val p)])) matches .ok true
-- A vector of sub-byte lanes holding such a fragment is refused even beside a poison byte, which
-- poisons only its own lanes; an `i16` there is poison, not refused.
#guard isErr (do
  let (g, m) ← m0.allocGlobal 8 8 true 0 (unnamed := true)
  let (p, m) ← m.alloca 8 8 false 0
  let (q, m) ← m.alloca 2 2 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val g)) 8
  let m ← m.memcpy (.val { q with off := 1 }) (.val { p with off := 1 }) 1
  m.loadU (.vec 16 (.int 1)) (.val q) 2) Mem.addrRead
#guard isOk (do
  let (g, m) ← m0.allocGlobal 8 8 true 0 (unnamed := true)
  let (p, m) ← m.alloca 8 8 false 0
  let (q, m) ← m.alloca 2 2 false 0
  let m ← m.store .ptr (.val p) (.ptr (.val g)) 8
  let m ← m.memcpy (.val { q with off := 1 }) (.val { p with off := 1 }) 1
  m.loadU (.int 16) (.val q) 2) (.int 16 .poison)

/-! ## The predicate on bytes -/

#guard Bytes.unspecHit S ([.bits 1 0, .unspec, .unspec, .unspec] ++ Bytes.ofRaw 4 2 0) = false
#guard Bytes.unspecHit S ([.bits 1 0, .unspec, .unspec, .unspec, .unspec] ++ Bytes.ofRaw 3 0 0) = true
#guard Bytes.unspecHit (.int 32) (Byte.poison :: unspecs 3) = false
#guard Bytes.unspecHit (.byte 32) (Byte.poison :: unspecs 3) = true

end LLVM2Lean.Tests.IR.Memory.Unspec
