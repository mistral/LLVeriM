import LLVM2Lean.IR.Memory.Model.Laws

/-!
# Executable tests for the operations past `load` and `store` of the LLVM instance

Each test runs a short sequence of operations through `MemInst.run` from a memory with one
function frame and reads the generic view (`cellOf`, `infoOf`, `globOf`): what the bulk
intrinsics write, what `stackrestore` ends, the flags, the poison writes (a cell that holds no
byte), the compositions' created cells, and the guards of `allocCopy` and `freeCopy`.
-/

namespace LLVM2Lean.Tests.IR.Memory.Model.Ops
open FVM

open LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.Memory

/-- A memory with one function frame, as inside `main`. -/
def m0 : Mem := Mem.empty.pushFrame

/-- The memory a run ends with, if it ends normally. -/
def memOf {α : Type} : Except Outcome (α × Mem) → Option Mem
  | .ok (_, m) => some m
  | .error _ => none

/-- `p = alloca [8 x i8]` holding `01 02 03 04` at its start. -/
def stored : Except Outcome (Ptr × Mem) := do
  let (p, m) ← MemInst.run (Op.alloca 8 8 false 0) m0
  let ((), m) ← MemInst.run (Op.store {} (.int 32) (.val p) (.int 32 (.val 0x04030201)) 4) m
  return (p, m)

/-! ## `memset`, `memmove` -/

def setAll : Except Outcome (Unit × Mem) := do
  let (p, m) ← stored
  MemInst.run (Op.memset (.val p) (.val 7) 8) m

#guard ((memOf setAll).map fun m => cellOf m (1, 0)) == some (some (some (.ofBits 7)))
#guard ((memOf setAll).map fun m => cellOf m (1, 7)) == some (some (some (.ofBits 7)))
-- A poison byte is written as poison bytes (`setByte`).
#guard ((memOf (do
    let (p, m) ← stored
    MemInst.run (Op.memset (.val p) .poison 2) m)).map fun m => cellOf m (1, 1))
  == some (some (some Byte.poison))

/-- `memmove(p + 1, p, 4)`: overlapping ranges, the source read before the write. -/
def shift : Except Outcome (Unit × Mem) := do
  let (p, m) ← stored
  MemInst.run (Op.memmove (.val { p with off := 1 }) (.val p) 4) m

#guard ((memOf shift).map fun m => cellOf m (1, 1)) == some (some (some (.ofBits 1)))
#guard ((memOf shift).map fun m => cellOf m (1, 4)) == some (some (some (.ofBits 4)))
-- `memcpy` with the same overlap is UB.
#guard (do
    let (p, m) ← stored
    MemInst.run (Op.memcpy (.val { p with off := 1 }) (.val p) 4) m) matches .error (.ub _)

/-! ## `stacksave`, `stackrestore` -/

/-- `t = stacksave`, `q = alloca i32`, `stackrestore t`. -/
def saveRestore : Except Outcome (Unit × Mem) := do
  let (t, m) ← MemInst.run (Op.stacksave 0) m0
  let (_, m) ← MemInst.run (Op.alloca 4 4 false 0) m
  MemInst.run (Op.stackrestore (.val t)) m

-- The alloca after the token is ended (dead, not freed); the token stays, and has no cell.
#guard ((memOf saveRestore).map fun m => infoOf m 2) == some (some .dead)
#guard ((memOf saveRestore).map fun m => infoOf m 1) == some (some .alive)
#guard ((memOf saveRestore).map fun m => cellOf m (1, 0)) == some none
-- A token of no frame is `unsupported` (LangRef has no rule for it).
#guard MemInst.run (Op.stackrestore (.val ⟨5, 0, []⟩)) m0 matches .error (.unsupported _)

/-! ## Flags: global only -/

#guard ((memOf (do
    let (p, m) ← stored
    MemInst.run (Op.escape p.blk) m)).map fun m => (globOf m).blocks[1]?.map (·.escaped))
  == some (some true)
#guard ((memOf (do
    let (p, m) ← stored
    MemInst.run (Op.setHidden p.blk true) m)).map fun m => ((globOf m).blocks[1]?.map (·.hidden),
      cellOf m (1, 0)))
  == some (some true, some (some (.ofBits 1)))

/-! ## Poison writes: the cells stay, their bytes go -/

#guard ((memOf (do
    let (_, m) ← stored
    MemInst.run (Op.poisonRange 1 1 2) m)).map fun m => (cellOf m (1, 0), cellOf m (1, 1),
      cellOf m (1, 3)))
  == some (some (some (.ofBits 1)), some none, some (some (.ofBits 4)))
#guard ((memOf (do
    let (_, m) ← stored
    MemInst.run (Op.poisonFrom 1 2) m)).map fun m => (cellOf m (1, 1), cellOf m (1, 2)))
  == some (some (some (.ofBits 2)), some none)
-- `dead_on_return(2)` through `p + 1`.
#guard ((memOf (do
    let (p, m) ← stored
    MemInst.run (Op.poisonArg (some 2) (.ptr (.val { p with off := 1 }))) m)).map fun m =>
      (cellOf m (1, 0), cellOf m (1, 2), cellOf m (1, 3)))
  == some (some (some (.ofBits 1)), some none, some (some (.ofBits 4)))
-- A freed block is left alone: its bytes stay.
#guard ((memOf (do
    let (p, m) ← MemInst.run (Op.malloc .malloc 4 16 true 0) m0
    let ((), m) ← MemInst.run (Op.store {} (.int 8) (.val p) (.int 8 (.val 9)) 1) m
    let ((), m) ← MemInst.run (Op.free .malloc (.val p)) m
    MemInst.run (Op.poisonArg none (.ptr (.val p))) m)).map fun m => cellOf m (1, 0))
  == some (some (some (.ofBits 9)))

/-! ## The compositions: created cells fixed by the arguments and the cells read -/

#guard ((memOf (MemInst.run (Op.calloc 2 4 true 0) m0)).map fun m => (cellOf m (1, 7),
    cellOf m (1, 8), infoOf m 1))
  == some (some (some (.ofBits 0)), none, some .alive)
-- `calloc` declined: null, nothing changes.
#guard MemInst.run (Op.calloc 2 4 false 0) m0 matches .ok (⟨0, 0, []⟩, _)

/-- `p = malloc(4)` holding `01 02 03 04`, then `realloc(p, 8)`. -/
def grow (succeed : Bool) : Except Outcome (Ptr × Mem) := do
  let (p, m) ← MemInst.run (Op.malloc .malloc 4 16 true 0) m0
  let ((), m) ← MemInst.run (Op.store {} (.int 32) (.val p) (.int 32 (.val 0x04030201)) 4) m
  MemInst.run (Op.realloc (.val p) 8 succeed 0) m

#guard ((memOf (grow true)).map fun m => (infoOf m 1, infoOf m 2, cellOf m (2, 3),
    cellOf m (2, 4)))
  == some (some .freed, some .alive, some (some (.ofBits 4)), some none)
-- A null answer leaves the old block alive.
#guard ((memOf (grow false)).map fun m => (infoOf m 1, infoOf m 2))
  == some (some .alive, none)

-- `allocCopy`: the copy holds its bytes; more bytes than the block is `illFormed`.
#guard ((memOf (MemInst.run (Op.allocCopy 4 4 [.ofBits 5, .ofBits 6] 0) m0)).map fun m =>
    (cellOf m (1, 1), cellOf m (1, 2)))
  == some (some (some (.ofBits 6)), some none)
#guard MemInst.run (Op.allocCopy 1 1 [.ofBits 5, .ofBits 6] 0) m0 matches .error (.illFormed _)

-- `freeCopy` ends a copy (dead, not freed); a block not marked as a copy is `illFormed` (the
-- guard): an `alloca`, which a frame owns, and a heap block, which no frame owns.
#guard ((memOf (do
    let (p, m) ← MemInst.run (Op.allocCopy 4 4 [] 0) m0
    MemInst.run (Op.freeCopy (.ptr (.val p))) m)).map fun m => infoOf m 1)
  == some (some .dead)
#guard (do
    let (p, m) ← MemInst.run (Op.alloca 4 4 false 0) m0
    MemInst.run (Op.freeCopy (.ptr (.val p))) m) matches .error (.illFormed _)
#guard (do
    let (p, m) ← MemInst.run (Op.malloc .malloc 4 4 true 0) m0
    MemInst.run (Op.freeCopy (.ptr (.val p))) m) matches .error (.illFormed _)

/-! ## Observers -/

#guard (do
    let (p, m) ← stored
    MemInst.run (Op.byvalBytes (.val p) 2 1) m) matches .ok ([.bits 1 0, .bits 2 0], _)
#guard (do
    let (p, m) ← stored
    MemInst.run (Op.check { p with off := 6 } 4 1 .read) m) matches .error (.ub _)

/-! ## Module initialisation: flags at allocation, initialisers over whole blocks -/

-- A label address of an `unnamed_addr` function: both flags are static, in the global part.
#guard ((memOf (MemInst.run (Op.alloc 0 1 .func .alive 0 true true) Mem.empty)).map fun m =>
    (globOf m).blocks[1]?.map fun k => (k.unnamed, k.label))
  == some (some (true, true))
-- `@g = global i16 0x0201` in a 4-byte block: the value, then zeros to the end of the block.
#guard ((memOf (do
    let (p, m) ← MemInst.run (Op.alloc 4 4 .global .alive 0) Mem.empty
    MemInst.run (Op.initGlobal p.blk (.int 16) (.int 16 (.val 0x0201))) m)).map fun m =>
      (cellOf m (1, 1), cellOf m (1, 3)))
  == some (some (some (.ofBits 2)), some (some (.ofBits 0)))
-- A constant's block is initialised too (read-only only for the program's stores).
#guard ((memOf (do
    let (p, m) ← MemInst.run (Op.alloc 1 1 .const .alive 0) Mem.empty
    MemInst.run (Op.initGlobal p.blk (.int 8) (.int 8 (.val 5))) m)).map fun m => cellOf m (1, 0))
  == some (some (some (.ofBits 5)))
-- An initialiser larger than its block is `illFormed`.
#guard (do
    let (p, m) ← MemInst.run (Op.alloc 1 1 .global .alive 0) Mem.empty
    MemInst.run (Op.initGlobal p.blk (.int 16) (.int 16 (.val 1))) m) matches .error (.illFormed _)

example (m : Mem) (size align c : Nat) (ro u : Bool) :
    m.allocGlobal size align ro c u =
      MemModel.run (μ := Mem) (Op.alloc size align (if ro then .const else .global) .alive c u false)
        m := rfl

/-! ## The handler is `Mem.*`; every operation keeps `Mem.Wf` -/

example (m : Mem) (d : PPtr) (v : PVal 8) (n : Nat) :
    MemModel.run (μ := Mem) (Op.memset d v n) m = unitAns (m.memset d v n) := rfl

example (m : Mem) (p : PPtr) (n c : Nat) (s : Bool) :
    MemModel.run (μ := Mem) (Op.realloc p n s c) m = m.realloc p n s c := rfl

example (m m' : Mem) (tok : PPtr) (hw : m.Wf)
    (h : MemModel.run (μ := Mem) (Op.stackrestore tok) m = .ok ((), m')) : m'.Wf :=
  LawfulMemModel.wf_run _ m m' () hw h

/-! ## `readGlob`, `cStr` -/

-- `readGlob` answers the global part and changes nothing: the block count after one `alloca`.
#guard (do
    let (_, m) ← stored
    let (g, m') ← MemInst.run Op.readGlob m
    return (g.blocks.size, m'.blocks.size)) matches .ok (2, 2)

/-- `p = alloca [8 x i8]` holding the C string `"hi"`. -/
def hi : Except Outcome (Ptr × Mem) := do
  let (p, m) ← MemInst.run (Op.alloca 8 8 false 0) m0
  let ((), m) ← MemInst.run (Op.store {} (.int 32) (.val p) (.int 32 (.val 0x00006968)) 4) m
  return (p, m)

-- `cStr` reads up to the NUL, at most `max` bytes, and changes nothing.
#guard (do
    let (p, m) ← hi
    let (bs, _) ← MemInst.run (Op.cStr (.val p) none) m
    return bs).toOption == some [0x68, 0x69]
#guard (do
    let (p, m) ← hi
    let (bs, _) ← MemInst.run (Op.cStr (.val p) (some 1)) m
    return bs).toOption == some [0x68]
-- Past the bytes written: a poison byte (never written, in a live block: `uninit`) is UB.
#guard (do
    let (p, m) ← hi
    MemInst.run (Op.cStr (.val { p with off := 4 }) none) m) matches .error (.ub _)

/-- Block `p`: 4 bytes `"AAAA"`, no NUL; block `q`, allocated right after it: 4 zero bytes. -/
def twoBlocks : Except Outcome (Ptr × Ptr × Mem) := do
  let (p, m) ← MemInst.run (Op.alloca 4 4 false 0) m0
  let ((), m) ← MemInst.run (Op.store {} (.int 32) (.val p) (.int 32 (.val 0x41414141)) 4) m
  let (q, m) ← MemInst.run (Op.alloca 4 4 false 0) m
  let ((), m) ← MemInst.run (Op.store {} (.int 32) (.val q) (.int 32 (.val 0)) 4) m
  return (p, q, m)

-- `q` is the next block, at a higher address.
#guard (match twoBlocks with
  | .ok (p, q, m) => q.blk == p.blk + 1 &&
      ((m.addrOf p).map (·.toNat + 4)).getD 0 ≤ ((m.addrOf q).map BitVec.toNat).getD 0
  | .error _ => false)
-- **An unterminated string is UB at its block's end**: the read never runs into the next block,
-- whose first byte is a NUL; also from an offset inside the block, and under a `max` past the end.
#guard (match twoBlocks with
  | .ok (p, _, m) => (MemInst.run (Op.cStr (.val p) none) m matches .error (.ub _))
  | .error _ => false)
#guard (match twoBlocks with
  | .ok (p, _, m) => (MemInst.run (Op.cStr (.val { p with off := 2 }) none) m matches .error (.ub _))
  | .error _ => false)
#guard (match twoBlocks with
  | .ok (p, _, m) => (MemInst.run (Op.cStr (.val p) (some 10)) m matches .error (.ub _))
  | .error _ => false)
-- A `max` that stops within the block reads the bytes, with no NUL needed.
#guard (match twoBlocks with
  | .ok (p, _, m) => (MemInst.run (Op.cStr (.val p) (some 4)) m).toOption.map (·.1) ==
      some [0x41, 0x41, 0x41, 0x41]
  | .error _ => false)
end LLVM2Lean.Tests.IR.Memory.Model.Ops
