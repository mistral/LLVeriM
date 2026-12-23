import LLVM2Lean.IR.Spec.MemModel.ToOp
import LLVM2Lean.IR.Memory.Model.Laws
import LLVM2Lean.IR.Spec.MemModel.Global

/-!
# The semantics' memory steps through the lens

Uses of `MemModel.Ops` and `MemModel.ToOp`: a property of the semantics' `memset` request derived
from the generic law `wf_run` through the one map (`access_toOp`); the same step on a concrete
state, both ways (`#guard`); the `freeCopy` guard, the copy mark, carried from a copy's creation
over another operation to its free (`run_allocCopy_copyAt`, `glob_rel`, `run_freeCopy_of_grel`);
`ptrtoint`'s exposure as `escape` (`expose_eq`; through the heap, `exposeR_eq`), which moves the
global part within the rely; the accesses the one map leaves out: `allocaStep`'s charge on the
thread's stack then the request `alloca`, each the operation (`stackWrite_charge`,
`memWrite_charge_eq`; `access_toOp`), and `pushFrameB` up to the error state
(`memWrite_pushFrameB_run`, `errAt`); the record check `checkR` as the operations `fixedOf` and
`liveOf`; the `byval` copy's equation under a binder, `memWrite_freeCopy_of_grel`; a read of the
block count as the operation `readGlob` (`getMem_bind_glob`, `count_glob`); the C-string read as
`cStr` (`access_toOp`).
-/

namespace LLVM2Lean.Tests.IR.Logic.MemModel.Ops

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.SemM FVM.Memory MemModel
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- **The semantics' `memset` keeps `Mem.Wf`**, from the instance's law through the lens. -/
example {w : Who} (o : Orc) (s s' : St) (d : PPtr) (v : PVal 8) (n : Nat) (hw : s.mem.Wf)
    (h : (LHeap.access (H := Mem) w (.memset d v n)).run o s = .ret [] (.ok (), s')) : s'.mem.Wf := by
  rw [access_toOp (r := .memset d v n) rfl, run_memOp] at h
  cases hr : MemModel.run (μ := Mem) (Op.memset d v n) s.mem with
  | error e =>
    rw [show stL.get s = s.mem from rfl, hr] at h
    cases h
  | ok r =>
    obtain ⟨u, m'⟩ := r
    rw [show stL.get s = s.mem from rfl, hr] at h
    cases h
    exact LawfulMemModel.wf_run _ _ _ _ hw hr

/-- A state with one frame and one alloca of 8 bytes (block 1). -/
def st0 : St :=
  { mem := match MemInst.run (Op.alloca 8 8 false 0) Mem.empty.pushFrame with
      | .ok (_, m) => m
      | .error _ => Mem.empty }

/-- The first cells of block 1 after a program, from `st0` at the zero oracle. -/
def cellsAfter (x : M Unit) : Option (List (Option (Option Byte))) :=
  match (x.run Orc.zero st0 : T Event (Except Outcome Unit × St)) with
  | .ret _ (.ok (), s) => some ((List.range 3).map fun o => cellOf s.mem (1, o))
  | _ => none

-- `memset(p, 9, 2)` by the semantics' request and through the lens.
#guard cellsAfter (LHeap.access Who.main (.memset (.val ⟨1, 0, []⟩) (.val 9) 2)) ==
  cellsAfter (memOp stL id (Op.memset (.val ⟨1, 0, []⟩) (.val 9) 2))
#guard cellsAfter (memOp stL id (Op.memset (.val ⟨1, 0, []⟩) (.val 9) 2)) ==
  some [some (some (.ofBits 9)), some (some (.ofBits 9)), some none]

/-- **A `byval` copy's free passes its guard**: made marked (`run_allocCopy_copyAt`), carried over
a store by the rely (`glob_rel`, `GRel.static`: the mark is static), freed
(`run_freeCopy_of_grel`). -/
example (m m₁ m₂ : Mem) (hw : m.Wf) (p q : Ptr) (t : Ty) (v : Val) (a : Nat) (u : Unit)
    (h₁ : MemModel.run (μ := Mem) (Op.allocCopy 4 4 [] 0) m = .ok (p, m₁))
    (h₂ : MemModel.run (μ := Mem) (Op.store {} t (.val q) v a) m₁ = .ok (u, m₂)) :
    MemModel.run (μ := Mem) (Op.freeCopy (.ptr (.val p))) m₂ =
      .ok ((), m₂.freeCopy (.ptr (.val p))) :=
  run_freeCopy_of_grel (run_allocCopy_copyAt h₁)
    (LawfulMemModel.glob_rel _ _ _ _ (LawfulMemModel.wf_run _ _ _ _ hw h₁) h₂)

/-- The copy is also unowned when made (`allocCopy_unowned`), which the mark implies under
`Mem.Wf` at every later state (`Mem.Wf.not_owned_of_copy`). -/
example (m m₁ : Mem) (hw : m.Wf) (p : Ptr)
    (h₁ : MemModel.run (μ := Mem) (Op.allocCopy 4 4 [] 0) m = .ok (p, m₁)) :
    p.blk ∉ m₁.owned :=
  (LawfulMemModel.wf_run _ _ _ _ hw h₁).not_owned_of_copy (run_allocCopy_copyAt h₁)

/-- **`ptrtoint`'s exposure moves the global part within the rely**: it is `noteHeld` then the
instance's `escape` (`expose_eq`). -/
example (q : Ptr) (s : St) (hw : s.mem.Wf) :
    MemInst.GRel (globOf s.mem) (globOf (s.expose q).mem) := by
  have h : MemModel.run (μ := Mem) (Op.escape q.blk) s.mem = .ok ((), (s.expose q).mem) := rfl
  exact LawfulMemModel.glob_rel _ _ _ _ hw h

example (q : Ptr) : (modify (·.expose q) : M Unit) =
    (do modify fun s : St => s.noteHeld s.mem.meta? [q]; memOp stL id (Op.escape q.blk)) :=
  expose_eq q

/-! ## The accesses the one map leaves out -/

/-- The outcome of a run (`true`: success) and the state's block and frame counts. -/
def summ {α : Type} (r : T Event (Except Outcome α × St)) : Option (Bool × Nat × Nat) :=
  match r with
  | .ret _ (res, s) => some (res matches .ok _, s.mem.blocks.size, s.mem.frames.length)
  | .div _ => none

/-- A budget of 0: every stack charge overflows. -/
def cfg0 : SemCfg := { budget := some 0 }
/-- A budget of 0 with x86 costs: a frame push costs the return address. -/
def cfg1 : SemCfg := { budget := some 0, cost := FrameCost.x86 (fun _ => 0) (fun _ => 0) }
/-- A state with one frame and only the null block. -/
def s1 : St := { mem := Mem.empty.pushFrame }

/-- The charge then the placement, as `allocaStep` runs them: the charge on the thread's stack
(`stackWrite`, `Stack.charge`), then the request `alloca` through the heap. -/
def allocaReal (cfg : SemCfg) : M Ptr := do
  (stackWrite (Stack.charge cfg.budget (cfg.cost.alloca false 8)) : M Unit)
  (LHeap.access (H := Mem) Who.main (.alloca 8 8 false 0) : M Ptr)

/-- The same two steps as operations (`stackWrite_charge`, `memWrite_charge_eq`; the request
`alloca`, `access_toOp`). -/
def allocaSeq (cfg : SemCfg) : M Ptr := do
  (memOp stL id (Op.charge cfg.budget (cfg.cost.alloca false 8)) : M Unit)
  (memOp stL id (Op.alloca 8 8 false 0) : M Ptr)

-- On the overflow both keep the state before the charge (1 block); without a budget both place
-- the block (2 blocks).
#guard summ ((allocaReal cfg0).run Orc.zero s1) == some (false, 1, 1)
#guard summ ((allocaSeq cfg0).run Orc.zero s1) == summ ((allocaReal cfg0).run Orc.zero s1)
#guard summ ((allocaReal {}).run Orc.zero s1) == some (true, 2, 1)
#guard summ ((allocaSeq {}).run Orc.zero s1) == summ ((allocaReal {}).run Orc.zero s1)

/-- `pushFrame` then `charge`, as `pushFrameB` runs them. -/
def pushSeq : M Unit := do
  (memOp stL id Op.pushFrame : M Unit)
  (memOp stL id (Op.charge cfg1.budget (cfg1.cost.push 0)) : M Unit)

-- `memWrite_pushFrameB_run`: 1 frame for the real step, 2 for the two operations; `errAt` agrees.
#guard summ ((memWrite (·.pushFrameB cfg1 0) : M Unit).run Orc.zero s1) == some (false, 1, 1)
#guard summ (pushSeq.run Orc.zero s1) == some (false, 1, 2)
#guard summ (errAt s1 (pushSeq.run Orc.zero s1)) ==
  summ ((memWrite (·.pushFrameB cfg1 0) : M Unit).run Orc.zero s1)

/-- Whether a program succeeds from `st0` (block 1, 8 bytes) at the zero oracle. -/
def okRun (x : M Unit) : Option Bool :=
  match (x.run Orc.zero st0 : T Event (Except Outcome Unit × St)) with
  | .ret _ (r, _) => some (r matches .ok _)
  | .div _ => none

/-- The record check `checkR` as the instance's two record reads, then `Mem.checkRec`: the form
the interpreter's caps and `abiCheck`'s checks take through the one map. -/
def checkOps (p : Ptr) (n : Nat) (acc : Mem.Access) : M Unit := do
  let k ← (memOp stL id (Op.fixedOf p.blk) : M (Option Fixed))
  let l ← (memOp stL id (Op.liveOf p.blk) : M Mem.Liveness)
  discard <| (LLVM2Lean.IR.liftExcept (Mem.checkRec k l p n 1 acc) : M _)

-- In bounds and out of bounds, for a read and a write, the same answer.
#guard [4, 9].all fun n => [Mem.Access.read, .write].all fun acc =>
  okRun (discard <| checkR ⟨1, 0, []⟩ n 1 acc) == okRun (checkOps ⟨1, 0, []⟩ n acc)
#guard okRun (discard <| checkR ⟨1, 0, []⟩ 9 1 .write) == some false

/-- **A `byval` argument's copy of the bytes it reads is `memOp`, under a binder** (after `h`,
the check pass's mask): `toOp`'s guard is discharged by the read (`byval_copy_read_eq`). -/
example (x : M Unit) (h : Mem → Mem) (src : PPtr) (n a al : Nat) (k : Ptr → M Unit) :
    (x >>= fun _ => do
      let bs ← memRead fun mm => (h mm).byvalBytes src n a
      let c ← chooseInt
      let q ← liftMem (·.allocCopy n al bs c)
      k q) =
    (x >>= fun _ => do
      let bs ← memRead fun mm => (h mm).byvalBytes src n a
      let c ← chooseInt
      let q ← (memOp stL id (Op.allocCopy n al bs c) : M Ptr)
      k q) := by
  rw [byval_copy_read_eq]

/-- **`freeCopy` through the lens**: a copy made marked (`run_allocCopy_copyAt`), a store, then the
semantics' `freeCopy` is `memOp` (`memWrite_freeCopy_of_grel`). -/
example (orc : Orc) (m m₁ : Mem) (s : St) (hw : m.Wf) (p q : Ptr) (t : Ty) (v : Val) (a : Nat)
    (u : Unit) (h₁ : MemModel.run (μ := Mem) (Op.allocCopy 4 4 [] 0) m = .ok (p, m₁))
    (h₂ : MemModel.run (μ := Mem) (Op.store {} t (.val q) v a) m₁ = .ok (u, s.mem)) :
    (memWrite fun mm => .ok (mm.freeCopy (.ptr (.val p)))).run orc s =
      (memOp stL id (Op.freeCopy (.ptr (.val p))) : M Unit).run orc s :=
  memWrite_freeCopy_of_grel orc s (run_allocCopy_copyAt h₁)
    (LawfulMemModel.glob_rel _ _ _ _ (LawfulMemModel.wf_run _ _ _ _ hw h₁) h₂)

/-- **A read of the block count is the operation `readGlob`**: the block count, which the rely does
not settle, read through the handler. An activation's mark (`pushAct`, `IR/Sem/Frame.lean`) is the
request `actMark` instead, the operation `Op.actMark` by the one map (`access_toOp`). -/
example : (getMem >>= fun m => pure m.blocks.size : M Nat) =
    (memOp stL id Op.readGlob >>= fun g => pure g.blocks.size) := by
  simp only [count_glob]
  exact getMem_bind_glob fun g => pure g.blocks.size

/-- **The built-ins' C-string read is the operation `cStr`**, under a binder. -/
example {w : Who} (p : PPtr) (k : List UInt8 → M Unit) :
    (LHeap.access (H := Mem) w (.readCStr p none []) >>= k) = (memOp stL id (Op.cStr p none) >>= k) := by
  rw [access_toOp rfl]

end LLVM2Lean.Tests.IR.Logic.MemModel.Ops
