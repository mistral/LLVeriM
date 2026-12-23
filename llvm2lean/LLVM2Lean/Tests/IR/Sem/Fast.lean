import LLVM2Lean.IR.Sem.Access
import LLVM2Lean.IR.Sem.Harness

/-!
# Tests of the requests in place (`memAccessFast`, `IR/Sem/Access.lean`)

Compiled code runs `memAccessFast` wherever it runs `memAccess` (`memAccess_eq_fast`, `@[csimp]`):
each write that may fail runs as its checks on the state's memory, then its write on the memory
taken out of the state. These tests run each request through compiled `memAccess` and compare the
outcome and the memory after it with the memory operation it names, run directly (`Mem.storeVia`,
`Mem.alloca`, …, which no `@[csimp]` replaces): on success the operation's memory, on an outcome
the memory before the request, as `memWrite` and `liftMem` keep it. The memories compared are
data (`sameMem`): the block records, the frames, the counters, the copies and every block's bytes.
-/

namespace LLVM2Lean.Tests.IR.Sem.Fast

open LLVM2Lean FVM LLVM2Lean.IR

/-- Two memories hold the same data: block records, frames, stack counters, mark, copies, and the
bytes of every block. -/
def sameMem (m m' : Mem) : Bool :=
  decide (m.blocks.toList = m'.blocks.toList) && decide (m.frames = m'.frames) &&
    m.used == m'.used && m.peak == m'.peak && m.mark == m'.mark && decide (m.copies = m'.copies) &&
    decide ((List.range m.blocks.size).map (fun b =>
        m.readBytes b 0 (((m.meta? b).map (·.size)).getD 0)) =
      (List.range m'.blocks.size).map fun b =>
        m'.readBytes b 0 (((m'.meta? b).map (·.size)).getD 0))

/-- The same answer, or the same outcome. -/
def sameRes {β : Type} [DecidableEq β] : Except Outcome β → Except Outcome β → Bool
  | .ok a, .ok b => decide (a = b)
  | .error e, .error e' => decide (e = e')
  | _, _ => false

/-- Request `r` through compiled `memAccess` (so `memAccessFast`) from memory `m`: its answer or
outcome, and the memory after it. -/
def viaReq {β : Type} (r : CReq β) (m : Mem) : Except Outcome β × Mem :=
  match (memAccess (H := Mem) r : M β).run Orc.zero { mem := m } with
  | .ret _ (x, s) => (x, s.mem)
  | .div _ => (.error (.unsupported "diverged"), Mem.empty)

/-- The memory operation `f` run directly from `m`: its answer or outcome, and the memory after it
(the memory before on an outcome). -/
def viaOp {β : Type} (f : Mem → Except Outcome (β × Mem)) (m : Mem) : Except Outcome β × Mem :=
  match f m with
  | .ok (b, m') => (.ok b, m')
  | .error e => (.error e, m)

/-- An operation that returns only a memory, as `viaOp` takes it. -/
def unit (f : Mem → Except Outcome Mem) (m : Mem) : Except Outcome (Unit × Mem) :=
  (f m).map ((), ·)

/-- An update that cannot fail, as `viaOp` takes it. -/
def total (f : Mem → Mem) (m : Mem) : Except Outcome (Unit × Mem) := .ok ((), f m)

/-- Request `r` and operation `f` agree from `m`: same answer or outcome, same memory after. -/
def agree {β : Type} [DecidableEq β] (r : CReq β) (f : Mem → Except Outcome (β × Mem)) (m : Mem) :
    Bool :=
  let (x, m₁) := viaReq r m
  let (y, m₂) := viaOp f m
  sameRes x y && sameMem m₁ m₂

/-- Request `r` ends in UB from `m`, and leaves `m` as it was. -/
def ubKeeps {β : Type} (r : CReq β) (m : Mem) : Bool :=
  match viaReq r m with
  | (.error (.ub _), m') => sameMem m' m
  | _ => false

/-- Request `r` answers `unsupported` from `m`, and leaves `m` as it was. -/
def unsuppKeeps {β : Type} (r : CReq β) (m : Mem) : Bool :=
  match viaReq r m with
  | (.error (.unsupported _), m') => sameMem m' m
  | _ => false

def i32 (n : Nat) : Val := .int 32 (.val (BitVec.ofNat 32 n))

/-- The fixture: a function frame holding a 16-byte `alloca` (block 1) and a dead one (block 2),
a 32-byte heap block holding `5` (block 3), a freed heap block (block 4), a constant (block 5),
a function (block 6), and a second frame holding an 8-byte `alloca` (block 7). Built with the
memory operations themselves. -/
def m1 : Mem := Id.run do
  let m := Mem.empty.pushFrame
  let some (_, m) := (m.alloca 16 8 false 0).toOption | return Mem.empty
  let some (_, m) := (m.alloca 8 8 true 0).toOption | return Mem.empty
  let some (q, m) := (m.malloc .malloc 32 16 true 0).toOption | return Mem.empty
  let some m := (m.store (.int 32) (.val q) (i32 5) 4).toOption | return Mem.empty
  let some (r, m) := (m.malloc .malloc 8 16 true 0).toOption | return Mem.empty
  let some m := (m.free .malloc (.val r)).toOption | return Mem.empty
  let some (_, m) := (m.allocGlobal 4 4 true 0).toOption | return Mem.empty
  let some (_, m) := (m.allocFunc 0).toOption | return Mem.empty
  let m := m.pushFrame
  let some (_, m) := (m.alloca 8 8 false 0).toOption | return Mem.empty
  return m

def p (b : BlockId) (o : Nat := 0) : PPtr := .val ⟨b, BitVec.ofNat 64 o, []⟩

-- The fixture is what it says.
#guard m1.blocks.size == 8 && m1.frames.length == 2
#guard (m1.liveOf 2, m1.liveOf 4) == (.dead, .freed)
-- The comparison sees a difference: another memory, another size, another outcome.
#guard sameMem m1 m1 && !sameMem m1 Mem.empty
#guard !agree (.malloc .malloc 40 16 true 0) (·.malloc .malloc 41 16 true 0) m1
#guard !agree (.free .malloc (p 3)) (unit (·.free .malloc (p 4))) m1

/-! ## Stores and lifetimes -/

#guard agree (.store {} (.int 32) (p 7) (i32 9) 4 none) (unit (·.storeVia {} (.int 32) (p 7) (i32 9) 4)) m1
#guard agree (.store ⟨1, []⟩ (.int 32) (p 3 4) (i32 9) 4 none)
  (unit (·.storeVia ⟨1, []⟩ (.int 32) (p 3 4) (i32 9) 4)) m1
-- A store into a freed, a dead, a read-only block, out of bounds, misaligned, through poison.
#guard ubKeeps (.store {} (.int 32) (p 4) (i32 9) 4 none) m1
#guard ubKeeps (.store {} (.int 32) (p 2) (i32 9) 4 none) m1
#guard ubKeeps (.store {} (.int 32) (p 5) (i32 9) 4 none) m1
#guard ubKeeps (.store {} (.int 32) (p 7 6) (i32 9) 4 none) m1
#guard ubKeeps (.store {} (.int 32) (p 3 2) (i32 9) 4 none) m1
#guard ubKeeps (.store {} (.int 32) .poison (i32 9) 4 none) m1
#guard agree (.store {} (.int 32) (p 3) (.int 8 (.val 0)) 4 none)
  (unit (·.storeVia {} (.int 32) (p 3) (.int 8 (.val 0)) 4)) m1

-- `lifetime`: on the innermost frame's `alloca` only (block 7), start and end; poison is a no-op.
#guard agree (.lifetime true (p 7)) (unit (·.lifetime true (p 7))) m1
#guard agree (.lifetime false (p 7)) (unit (·.lifetime false (p 7))) m1
#guard agree (.lifetime true .poison) (unit (·.lifetime true .poison)) m1
#guard ubKeeps (.lifetime true (p 1)) m1
#guard ubKeeps (.lifetime false (.noprov 8)) m1
-- A dead block outside the innermost frame (block 2; under `Module.wf`, an `alloca` an
-- `llvm.stackrestore` popped): an end leaves the memory as it is, a start is `unsupported`.
#guard agree (.lifetime false (p 2)) (unit (·.lifetime false (p 2))) m1
#guard sameMem ((m1.lifetime false (p 2)).toOption.getD Mem.empty) m1
#guard unsuppKeeps (.lifetime true (p 2)) m1
#guard agree (.lifetime true (p 7)) (unit (·.lifetime true (p 7)))
  ((m1.storeVia {} (.int 32) (p 7) (i32 3) 4).toOption.getD Mem.empty)

/-! ## Ends -/

#guard agree (.free .malloc (p 3)) (unit (·.free .malloc (p 3))) m1
#guard agree (.free .malloc (p 0)) (unit (·.free .malloc (p 0))) m1
#guard agree (.free .malloc (.noprov 0)) (unit (·.free .malloc (.noprov 0))) m1
-- A double free, a free of another family's, of a stack block, at an offset, of poison.
#guard ubKeeps (.free .malloc (p 4)) m1
#guard ubKeeps (.free .new (p 3)) m1
#guard ubKeeps (.free .malloc (p 1)) m1
#guard ubKeeps (.free .malloc (p 3 4)) m1
#guard ubKeeps (.free .malloc .poison) m1
#guard agree .popFrame (unit Mem.popFrame) m1
#guard agree .popFrame (unit Mem.popFrame) Mem.empty
#guard agree (.freeCopy (.ptr (p 3))) (total (·.freeCopy (.ptr (p 3)))) m1

/-! ## Allocations -/

#guard agree (.alloca 24 8 false 0) (·.alloca 24 8 false 0) m1
#guard agree (.alloca 24 8 true 0) (·.alloca 24 8 true 0) m1
#guard agree (.alloca 24 8 false 12345) (·.alloca 24 8 false 12345) m1
#guard agree (.alloca 24 0 false 0) (·.alloca 24 0 false 0) m1
#guard agree (.alloca 24 8 false 0) (·.alloca 24 8 false 0) Mem.empty
#guard ubKeeps (.alloca (2 ^ 63) 8 false 0) m1
#guard agree (.malloc .malloc 40 16 true 0) (·.malloc .malloc 40 16 true 0) m1
#guard agree (.malloc .new 40 16 true 4096) (·.malloc .new 40 16 true 4096) m1
#guard agree (.malloc .malloc 40 16 false 0) (·.malloc .malloc 40 16 false 0) m1
#guard agree (.malloc .malloc (2 ^ 63) 16 true 0) (·.malloc .malloc (2 ^ 63) 16 true 0) m1
#guard agree (.calloc 4 10 true 0) (·.calloc 4 10 true 0) m1
#guard agree (.calloc (2 ^ 32) (2 ^ 32) true 0) (·.calloc (2 ^ 32) (2 ^ 32) true 0) m1
#guard agree (.calloc 4 10 false 0) (·.calloc 4 10 false 0) m1
-- In a memory without blocks the new block's id is the null one: `calloc` writes nothing.
#guard agree (.calloc 4 10 true 0) (·.calloc 4 10 true 0) { Mem.empty with blocks := #[] }
#guard agree (.allocCopy 4 4 [.ofBits 1, .ofBits 2, .ofBits 3, .ofBits 4] 0)
  (·.allocCopy 4 4 [.ofBits 1, .ofBits 2, .ofBits 3, .ofBits 4] 0) m1
#guard agree (.allocGlobal 8 8 false 0 false 0 .all) (·.allocGlobal 8 8 false 0 false 0 .all) m1
#guard agree (.allocGlobal 8 8 true 0 true 1 .all) (·.allocGlobal 8 8 true 0 true 1 .all) m1
#guard agree (.allocFunc 0 true false) (·.allocFunc 0 true false) m1
#guard agree (.allocFunc 0 false true) (·.allocFunc 0 false true) m1

/-! ## Updates that cannot fail -/

#guard agree (.maskCopied (p 7) (p 3) [0, 2]) (total (·.maskCopied (p 7) (p 3) [0, 2])) m1
#guard agree (.storeBack (p 3) 4 [1]) (total (·.maskUnread (p 3) [1])) m1
#guard agree (.poisonAt 3 32 [0, 1, 40]) (total fun mm => [0, 1, 40].foldl (fun mm y =>
  if y < 32 then mm.writeBytes 3 y [Byte.poison] else mm) mm) m1
#guard agree (.poisonRun 3 1 2) (total (·.writeBytes 3 1 (Byte.poisons 2))) m1
#guard agree (.poisonArg none (.ptr (p 3))) (total (·.poisonArg none (.ptr (p 3)))) m1
#guard agree (.poisonArg (some 2) (.ptr (p 3 1))) (total (·.poisonArg (some 2) (.ptr (p 3 1)))) m1
#guard agree (.setHidden 1 true) (total (·.setHidden 1 true)) m1
#guard agree (.setFrameHidden true) (total (·.setFrameHidden true)) m1
#guard agree (.setNoModRef [1] true) (total (·.setNoModRef [1] true)) m1
#guard agree (.setRegion 3 .all) (total (·.setRegion 3 .all)) m1
#guard agree (.expose 3) (total (·.escape 3)) m1

/-! ## The stack's saves and `realloc` -/

/-- `m1` with a token saved in the innermost frame (block 8), then a 16-byte `alloca` after it
(block 9). -/
def m2 : Mem := Id.run do
  let some (_, m) := (m1.stacksave 0).toOption | return Mem.empty
  let some (_, m) := (m.alloca 16 8 false 0).toOption | return Mem.empty
  return m

#guard m2.blocks.size == 10

#guard agree (.stacksave 0) (·.stacksave 0) m1
#guard agree (.stacksave 4096) (·.stacksave 4096) m2
#guard agree (.stacksave 0) (·.stacksave 0) Mem.empty
#guard agree (.stackrestore (p 8)) (unit (·.stackrestore (p 8))) m2
-- A block that is not a token, a token of no frame, poison: `unsupported` (LangRef has no rule).
#guard unsuppKeeps (.stackrestore (p 7)) m2
#guard unsuppKeeps (.stackrestore (p 8)) m1
#guard unsuppKeeps (.stackrestore .poison) m2
#guard agree (.stackrestore (p 8)) (unit (·.stackrestore (p 8))) Mem.empty

/-- The address of block `b` in `m1`. -/
def addr1 (b : BlockId) : Nat := ((m1.meta? b).map (·.addr.toNat)).getD 0

-- A move to a fresh block (bump placement, an address above every block, and the old block's own
-- address, which is free once it is freed), a null pointer as `malloc`, the null result.
#guard agree (.realloc (p 3) 64 true 0) (·.realloc (p 3) 64 true 0) m1
#guard agree (.realloc (p 3) 8 true 0) (·.realloc (p 3) 8 true 0) m1
#guard agree (.realloc (p 3) 64 true 4096) (·.realloc (p 3) 64 true 4096) m1
#guard agree (.realloc (p 3) 16 true (addr1 3)) (·.realloc (p 3) 16 true (addr1 3)) m1
#guard agree (.realloc (p 3) 16 true (addr1 1)) (·.realloc (p 3) 16 true (addr1 1)) m1
#guard agree (.realloc (p 0) 16 true 0) (·.realloc (p 0) 16 true 0) m1
#guard agree (.realloc (.noprov 0) 16 false 0) (·.realloc (.noprov 0) 16 false 0) m1
#guard agree (.realloc (p 3) 64 false 0) (·.realloc (p 3) 64 false 0) m1
#guard agree (.realloc (p 3) (2 ^ 63) true 0) (·.realloc (p 3) (2 ^ 63) true 0) m1
-- Size 0 (`unsupported`, implementation-defined), a freed block, a stack block, an offset, poison.
#guard unsuppKeeps (.realloc (p 3) 0 true 0) m1
#guard ubKeeps (.realloc (p 4) 16 true 0) m1
#guard ubKeeps (.realloc (p 1) 16 true 0) m1
#guard ubKeeps (.realloc (p 3 4) 16 true 0) m1
#guard ubKeeps (.realloc .poison 16 true 0) m1

/-! ## A run of requests

The fast forms read the memory before they update it, so a run of them is a run of the operations:
a load after a store, a store into a block after its `malloc`, a load after a `free`. -/

/-- `malloc` 8 bytes, store `v`, load it back, free the block, then load again (UB). -/
def mallocRun (v : Nat) : M (Val × Val) := do
  let q ← memAccess (.malloc .malloc 8 16 true 0)
  memAccess (.store {} (.int 32) (.val q) (i32 v) 4 none)
  let x ← memAccess (.load {} (.int 32) (.val q) 4 [] none)
  let c ← memAccess (.calloc 2 4 true 0)
  let y ← memAccess (.load {} (.int 32) (.val c) 4 [] none)
  memAccess (.free .malloc (.val q))
  return (x, y)

#guard Harness.value? (mallocRun 11) == some (i32 11, i32 0)

/-- `malloc` 4 bytes, store `v`, `realloc` to 64 bytes, load from the new block; then load
through the old pointer (UB: the old block is freed). -/
def reallocRun (v : Nat) (old : Bool) : M Val := do
  let q ← memAccess (.malloc .malloc 4 16 true 0)
  memAccess (.store {} (.int 32) (.val q) (i32 v) 4 none)
  let r ← memAccess (.realloc (.val q) 64 true 0)
  memAccess (.load {} (.int 32) (.val (if old then q else r)) 4 [] none)

#guard Harness.value? (reallocRun 23 false) == some (i32 23)
#guard Harness.isUB (reallocRun 23 true)

/-- A token saved, an `alloca` after it, the stack restored: the `alloca` is dead (a stack end is
not a free), so the load through the old pointer reads poison. -/
def restoreRun : M Val := do
  let t ← memAccess (.stacksave 0)
  let a ← memAccess (.alloca 4 4 false 0)
  memAccess (.store {} (.int 32) (.val a) (i32 1) 4 none)
  memAccess (.stackrestore (.val t))
  memAccess (.load {} (.int 32) (.val a) 4 [] none)

#guard Harness.value? restoreRun == some (.int 32 .poison)
#guard Harness.isUB (do
  let q ← memAccess (H := Mem) (.malloc .malloc 8 16 true 0)
  memAccess (.free .malloc (.val q))
  memAccess (.load {} (.int 32) (.val q) 4 [] none))

end LLVM2Lean.Tests.IR.Sem.Fast
