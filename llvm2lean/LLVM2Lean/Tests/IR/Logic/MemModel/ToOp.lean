import LLVM2Lean.IR.Spec.MemModel.ToOp
import LLVM2Lean.IR.Memory.Model.Laws

/-!
# The one map from requests to the memory instance's operations

`CReq.toOp` on each kind of request (`#guard`): an operation for the content and record requests
the instance runs, none for the access policy's requests, the masked reads, `fence`, `freeCopy`,
`pushFrame`, `setRegion` and an `allocCopy` larger than its block. The one theorem
(`access_toOp`) on a load, a record read, a group's allocation with its region and the exposure;
a request and its operation through the lens run alike on a concrete state; the new operations
(`fixedOf`, `liveOf`, `actMark`) are observers, which keep `Mem.Wf` and leave the memory as it was.
-/

namespace LLVM2Lean.Tests.IR.Logic.MemModel.ToOp

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.SemM FVM.Memory MemModel
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- Whether a request is an operation of the instance. -/
def mapped {β : Type} (r : CReq β) : Bool := r.toOp.isSome

/-- A pointer to offset 0 of block 1. -/
def q1 : PPtr := .val ⟨1, 0, []⟩

-- Content requests: operations, but a read with masked offsets and a fence.
#guard mapped (.load {} (.int 32) q1 4 [] none)
#guard !mapped (.load {} (.int 32) q1 4 [0] none)
#guard mapped (.copy True q1 q1 4) && mapped (.copy False q1 q1 4)
#guard mapped (.memset q1 (.val 0) 4) && mapped (.lifetime true q1)
#guard mapped (.readCStr q1 none []) && !mapped (.readCStr q1 none [0])
#guard mapped (.byvalBytes q1 4 4 []) && !mapped (.byvalBytes q1 4 4 [0])
#guard mapped (.calloc 1 4 true 0) && mapped (.realloc q1 4 true 0)
#guard mapped (.allocCopy 4 4 [] 0) && !mapped (.allocCopy 0 4 [Byte.poison] 0)
#guard !mapped (.fence ⟨.seqCst, .system⟩)
-- The access policy's requests: none.
#guard !mapped (.maskCopied q1 q1 []) && !mapped (.storeBack q1 1 [0])
#guard !mapped (.poisonAt 1 8 [0]) && !mapped (.poisonRun 1 0 4)
#guard !mapped (.poisonArg none .unit) && !mapped (.poisonParam {} false none)
-- Record requests: operations, but `freeCopy`, `pushFrame` and `setRegion`.
#guard mapped (.fixedOf 1) && mapped (.liveOf 1) && mapped (.actMark false) && mapped (.expose 1)
#guard mapped (.alloca 8 8 false 0) && mapped (.malloc .malloc 8 8 true 0)
#guard mapped (.allocGlobal 8 8 false 0 false 3 (.group 0)) && mapped (.allocFunc 0 false true)
#guard mapped (.free .malloc q1) && mapped .popFrame
#guard mapped (.stacksave 0) && mapped (.stackrestore q1)
#guard mapped (.setHidden 1 true) && mapped (.setFrameHidden true) && mapped (.setNoModRef [1] true)
#guard !mapped (.freeCopy .unit) && !mapped (.pushFrame {} 0) && !mapped (.setRegion 1 .all)

/-! ## The one theorem -/

/-- A load with no masked offset is the instance's load through the lens. -/
example {w : Who} (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) (ao : Option Atomic) :
    (LHeap.access (H := Mem) w (.load sp t p a [] ao) : M Val) = memOp stL id (Op.load sp t p a) :=
  access_toOp rfl

/-- A record read is the instance's record read. -/
example {w : Who} (b : BlockId) :
    (LHeap.access (H := Mem) w (.fixedOf b) : M (Option Fixed)) = memOp stL id (Op.fixedOf b) :=
  access_toOp rfl

/-- A group's block of a GPU launch (`allocShared`): `Op.alloc` with its region. -/
example {w : Who} (size align g c : Nat) :
    (LHeap.access (H := Mem) w (.allocGlobal size align false c false 3 (.group g)) : M Ptr) =
      memOp stL id (Op.alloc size align .global .alive c false false 3 (.group g)) :=
  access_toOp rfl

/-- `ptrtoint`'s exposure: the held pointers, then the instance's `escape`. -/
example (q : Ptr) :
    (exposeR q : M Unit) =
      (do modify fun s : St => s.noteHeld (HeapReg.recsOf s.mem) [q]; memOp stL id (Op.escape q.blk)) :=
  exposeR_eq q

/-! ## Run alike on a concrete state -/

/-- A state with one frame and one alloca of 8 bytes (block 1). -/
def st0 : St :=
  { mem := match MemInst.run (Op.alloca 8 8 false 0) Mem.empty.pushFrame with
      | .ok (_, m) => m
      | .error _ => Mem.empty }

/-- A program's answer (`none` on an error) and the block count after it, from `st0`. -/
def outcome {α : Type} (x : M α) : Option (Option α × Nat) :=
  match (x.run Orc.zero st0 : T Event (Except Outcome α × St)) with
  | .ret _ (r, s) => some ((match r with | .ok v => some v | .error _ => none), s.mem.blocks.size)
  | .div _ => none

#guard outcome (LHeap.access Who.main (.fixedOf 1)) == outcome (memOp stL id (Op.fixedOf 1))
#guard outcome (LHeap.access Who.main (.liveOf 1)) == outcome (memOp stL id (Op.liveOf 1))
#guard outcome (LHeap.access Who.main (.liveOf 1)) == some (some ⟨.alive, false, false, false⟩, 2)
#guard outcome (LHeap.access Who.main (.actMark false)) == outcome (memOp stL id Op.actMark)
#guard outcome (LHeap.access Who.main (.actMark false)) == some (some 2, 2)
#guard (outcome (LHeap.access Who.main (.malloc .malloc 8 8 true 0))).map (·.2) ==
  (outcome (memOp stL id (Op.malloc .malloc 8 8 true 0))).map (·.2)

/-! ## The record reads and the mark are observers -/

example (m m' : Mem) (hw : m.Wf) (b : BlockId) (v : Mem.Liveness)
    (h : MemModel.run (μ := Mem) (Op.liveOf b) m = .ok (v, m')) : m'.Wf ∧ m' = m :=
  ⟨LawfulMemModel.wf_run _ _ _ _ hw h, by cases h; rfl⟩

example (m m' : Mem) (hw : m.Wf) (n : Nat) (h : MemModel.run (μ := Mem) Op.actMark m = .ok (n, m')) :
    MemInst.GRel (globOf m) (globOf m') :=
  LawfulMemModel.glob_rel _ _ _ _ hw h

/-! ## Through the heap -/

/-- A store request over the heap is the heap's plain store through the heap lens; a `popFrame`
request is the threaded family through the heap and stack lenses. -/
example {w : Who} (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    (LHeap.access (H := Mem) w (.store sp t p v a none) : M Unit) =
      memOp heapL id (HOp.store sp t p v a) :=
  access_toOp_plain rfl rfl rfl

example {w : Who} : (LHeap.access (H := Mem) w .popFrame : M Unit) =
    memOpT heapL stackL id fun k => HOp.popFrame k :=
  access_toOp_thr rfl fun _ => rfl

end LLVM2Lean.Tests.IR.Logic.MemModel.ToOp
