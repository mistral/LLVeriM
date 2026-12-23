import LLVM2Lean.IR.Memory.Model.Laws
import LLVM2Lean.IR.Memory.Model.Settled
import LLVM2Lean.IR.Sem.Atomic

/-!
# Executable tests for the LLVM instance of the generic memory layer

The handler `MemInst.run` is LLVM2Lean's `Mem.*` functions, and the observers read what the
instance's choices say they read (docs: what LLVM2Lean takes from FVM, "The memory as an instance of
the generic layer"): a cell exists inside an allocated block (also a dead or freed one) and holds
`none` until written; a block's record is its lifecycle state; the global part keeps the static
fields and only alive-or-not of the lifecycle. Each test runs a short sequence of operations through
`MemInst.run` from a memory with one function frame. The `example`s at the end find the three law
classes by instance search.
-/

namespace LLVM2Lean.Tests.IR.Memory.Model.Instance
open FVM

open LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.Memory

/-- A memory with one function frame, as inside `main`. -/
def m0 : Mem := Mem.empty.pushFrame

/-- The memory a run ends with, if it ends normally. -/
def memOf {α : Type} : Except Outcome (α × Mem) → Option Mem
  | .ok (_, m) => some m
  | .error _ => none

/-- `p = alloca i32` (dead at the start when `dead`), then `store i32 0x04030201, p` unless the
block starts dead. -/
def allocaStore (dead : Bool) : Except Outcome (Unit × Mem) := do
  let (p, m) ← MemInst.run (Op.alloca 4 4 dead 0) m0
  if dead then return ((), m)
  MemInst.run (Op.store {} (.int 32) (.val p) (.int 32 (.val 0x04030201)) 4) m

/-- `p = malloc(8)`, then `free(p)`. -/
def mallocFree : Except Outcome (Unit × Mem) := do
  let (p, m) ← MemInst.run (Op.malloc .malloc 8 8 true 0) m0
  MemInst.run (Op.free .malloc (.val p)) m

-- The stored bytes are cells of block 1; the block's fifth byte is no cell.
#guard ((memOf (allocaStore false)).map fun m => cellOf m (1, 0)) == some (some (some (.ofBits 1)))
#guard ((memOf (allocaStore false)).map fun m => cellOf m (1, 3)) == some (some (some (.ofBits 4)))
#guard ((memOf (allocaStore false)).map fun m => cellOf m (1, 4)) == some none
-- An unwritten cell of an allocated block exists and holds no byte.
#guard ((memOf (allocaStore true)).map fun m => cellOf m (1, 0)) == some (some none)
-- The record is the lifecycle state; the global part reduces `dead` to not alive.
#guard ((memOf (allocaStore false)).map fun m => infoOf m 1) == some (some .alive)
#guard ((memOf (allocaStore true)).map fun m => infoOf m 1) == some (some .dead)
#guard ((memOf (allocaStore true)).map fun m => (globOf m).blocks[1]?.map (·.live))
  == some (some .freed)
#guard ((memOf (allocaStore true)).map fun m => (globOf m).blocks[1]?.map (·.size))
  == some (some 4)
-- `free` changes the record only: the freed block's cells stay.
#guard ((memOf mallocFree).map fun m => infoOf m 1) == some (some .freed)
#guard ((memOf mallocFree).map fun m => (cellOf m (1, 7)).isSome) == some true
#guard ((memOf mallocFree).map fun m => cellOf m (1, 8)) == some none
-- Missing blocks have no record and no cells.
#guard infoOf m0 1 == none
#guard cellOf m0 (1, 0) == none
-- A load reads the stored value back through the handler.
#guard (do
    let (p, m) ← MemInst.run (Op.alloca 4 4 false 0) m0
    let ((), m) ← MemInst.run (Op.store {} (.int 32) (.val p) (.int 32 (.val 7)) 4) m
    MemInst.run (Op.load {} (.int 32) (.val p) 4) m
  ) matches .ok (.int 32 (.val 7), _)
-- A double free is UB, classified `ub`; `oom` and `stackOverflow` are allowed exhaustion.
#guard (do
    let ((), m) ← mallocFree
    MemInst.run (Op.free .malloc (.val ⟨1, 0, []⟩)) m
  ) matches .error (.ub _)
#guard MemInst.kind (.ub "double free") == .ub
#guard MemInst.kind .oom == .exhausted && MemInst.kind .stackOverflow == .exhausted
#guard MemInst.kind .trap == .trap && MemInst.kind (.exit 0) == .trap
-- An `alloca` outside a function frame is `illFormed`, classified `unsupported` like a construct
-- outside the model (no claim, never reported as UB), which no safety claim allows either.
#guard MemInst.run (Op.alloca 8 8 false 0) Mem.empty matches .error (.illFormed _)
#guard (match MemInst.run (Op.alloca 8 8 false 0) Mem.empty with
    | .error e => MemInst.kind e == .unsupported
    | .ok _ => false)
#guard !(MemInst.kind (.illFormed "alloca outside a function")).allowed
#guard MemInst.kind (.unsupported "printf: more than INT_MAX bytes") == .unsupported
#guard !(MemInst.kind (.unsupported "printf: more than INT_MAX bytes")).allowed
-- The instance's classifier is the outcome's own, and the safety claims' bad outcomes are those of
-- a kind no claim allows.
example (o : Outcome) : MemInst.kind o = o.kind := rfl
example (o : Outcome) : o.isBad = !(MemInst.kind o).allowed := Outcome.isBad_eq o

/-! ## Footprints -/

/-- A store through a pointer with provenance writes the accessed cells that exist, reads the
block's record, and reads no cell. -/
example (m : Mem) (t : Ty) (q : Ptr) (v : Val) (a : Nat) (l : BlockId × Nat) :
    (MemModel.fp (μ := Mem) (Op.store {} t (.val q) v a) m).wcells l ↔
      cellsIn q.blk q.off.toNat t.storeSize l ∧ (globOf m).inBlock l := Iff.rfl

example (m : Mem) (t : Ty) (q : Ptr) (v : Val) (a : Nat) (l : BlockId × Nat) :
    ¬ (MemModel.fp (μ := Mem) (Op.store {} t (.val q) v a) m).reads l := id

example (m : Mem) (t : Ty) (q : Ptr) (v : Val) (a : Nat) (b : BlockId) :
    (MemModel.fp (μ := Mem) (Op.store {} t (.val q) v a) m).rrecs b ↔
      b = q.blk ∧ (globOf m).hasBlock b :=
  Iff.rfl

/-- A store through a pointer without provenance touches nothing: the access is UB before it reads
anything. -/
example (m : Mem) (t : Ty) (x : BitVec 64) (v : Val) (a : Nat) :
    MemModel.fp (μ := Mem) (Op.store {} t (.noprov x) v a) m = Footprint.empty := rfl

/-- A read-modify-write (`cmpxchg`, `atomicrmw`, docs: memory access and addressing operations,
"cmpxchg and atomicrmw") reads and writes the accessed cells and reads the block's record, whatever
its update. -/
example (m : Mem) (t : Ty) (q : Ptr) (a : Nat) (f : Mem.RmwUpd)
    (l : BlockId × Nat) :
    ((MemModel.fp (μ := Mem) (Op.rmw t (.val q) a f) m).reads l ↔
      cellsIn q.blk q.off.toNat t.storeSize l ∧ (globOf m).inBlock l) ∧
    ((MemModel.fp (μ := Mem) (Op.rmw t (.val q) a f) m).wcells l ↔
      (MemModel.fp (μ := Mem) (Op.store {} t (.val q) .unit a) m).wcells l) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- An `alloca` reads and writes no existing cell or record. -/
example (m : Mem) (size align c : Nat) (d : Bool) :
    MemModel.fp (μ := Mem) (Op.alloca size align d c) m = Footprint.empty := rfl

/-! ## The handler is `Mem.*`, and the law classes are found -/

example (m : Mem) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    MemModel.run (μ := Mem) (Op.store {} t p v a) m = unitAns (m.store t p v a) := rfl

example (m : Mem) (size align c : Nat) (kind : Kind) (live : Live) :
    MemModel.run (μ := Mem) (Op.alloc size align kind live c) m = m.alloc size align kind live c :=
  rfl

example : MemModel.init (μ := Mem) = Mem.empty := rfl

example : LawfulMemModel Mem := inferInstance
example : ReadDetMemModel Mem := inferInstance
example : CoherentMemModel Mem := inferInstance

/-- The handler runs a read-modify-write as `Mem.rmw`. -/
example (m : Mem) (t : Ty) (p : PPtr) (a : Nat) (f : Mem.RmwUpd) :
    MemModel.run (μ := Mem) (Op.rmw t p a f) m = m.rmw t p a f := rfl

/-- **The three law classes on a read-modify-write**: an `atomicrmw add` keeps `Mem.Wf`, leaves the
cells outside its write footprint unchanged, and two memories that agree on its read footprint
answer alike (`readDet`). -/
example (m m' : Mem) (q : Ptr) (r : Val) (hw : m.Wf)
    (h : MemModel.run (μ := Mem) (Op.rmw (.int 32) (.val q) 4
      (rmwIntUpd .add (.int 32) (.int 32 (.val 1)))) m = .ok (r, m')) : m'.Wf :=
  LawfulMemModel.wf_run _ m m' r hw h

example (m m' : Mem) (q : Ptr) (r : Val) (hw : m.HWf) (l : BlockId × Nat)
    (h : MemModel.run (μ := Mem) (Op.rmw (.int 32) (.val q) 4
      (cmpxchgUpd (.int 32) (.int 32 (.val 0)) (.int 32 (.val 1)) false)) m = .ok (r, m'))
    (hl : ¬ (MemModel.fp (μ := Mem) (Op.rmw (.int 32) (.val q) 4
      (cmpxchgUpd (.int 32) (.int 32 (.val 0)) (.int 32 (.val 1)) false)) m).wcells l)
    (hs : (cellOf m l).isSome) : cellOf m' l = cellOf m l :=
  step_unchanged _ m m' r l hw h hl hs

example (m₁ m₂ : Mem) (q : Ptr) (hw₁ : m₁.HWf) (hw₂ : m₂.HWf) (hg : globOf m₁ = globOf m₂)
    (f : Mem.RmwUpd)
    (hr : ∀ l, (MemModel.fp (μ := Mem) (Op.rmw (.int 32) (.val q) 4 f) m₁).reads l →
      cellOf m₁ l = cellOf m₂ l)
    (hrr : ∀ b, (MemModel.fp (μ := Mem) (Op.rmw (.int 32) (.val q) 4 f) m₁).rrecs b →
      infoOf m₁ b = infoOf m₂ b) :
    MemModel.OutcomeAgree (μ := Mem) (MemModel.fp (μ := Mem) (Op.rmw (.int 32) (.val q) 4 f) m₁) m₁ m₂
      (m₁.rmw (.int 32) (.val q) 4 f) (m₂.rmw (.int 32) (.val q) 4 f) :=
  (step_readDet _ m₁ m₂ hw₁ hw₂ hg hr hrr).2

/-- Every operation keeps `Mem.Wf`, through the generic law `wf_run`. -/
example {β : Type} (o : Op β) (m m' : Mem) (v : β) (hw : m.Wf)
    (h : MemModel.run (μ := Mem) o m = .ok (v, m')) : m'.Wf :=
  LawfulMemModel.wf_run o m m' v hw h

/-! ## Settled reads (`Model.Settled`) -/

/-- An `alloca` of 8 bytes, then its `lifetime.end`. -/
def allocaThenEnd : Except Outcome (Ptr × Mem × Mem) := do
  let (p, m₁) ← MemInst.run (Op.alloca 8 8 false 0) m0
  let ((), m₂) ← MemInst.run (Op.lifetime false (.val p)) m₁
  return (p, m₁, m₂)

-- The block's size is the same read before and after: a settled read.
#guard (match allocaThenEnd with
  | .ok (p, m₁, m₂) => statRd (·.size) p.blk (globOf m₁) == some 8 &&
      statRd (·.size) p.blk (globOf m₂) == some 8
  | .error _ => false)
-- Its liveness is not: alive, then not (`not_settled_live`).
#guard (match allocaThenEnd with
  | .ok (p, m₁, m₂) => ((globOf m₁).blocks[p.blk]?.map (·.live)) == some .alive &&
      ((globOf m₂).blocks[p.blk]?.map (·.live)) == some .freed
  | .error _ => false)

/-- **A settled read survives a run of operations**: the block's size, read once, is read again
after any successful operations (`settled_steps`). -/
example {m m' : Mem} (hw : m.Wf) (hs : Steps m m') {b : BlockId} {n : Nat}
    (h : statRd (·.size) b (globOf m) = some n) : statRd (·.size) b (globOf m') = some n :=
  settled_steps (settled_size b) hs hw h

end LLVM2Lean.Tests.IR.Memory.Model.Instance
