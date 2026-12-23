import LLVM2Lean.IR.Gpu.Globals

/-!
# Tests for `LLVM2Lean.IR.Gpu.Region`: the regions of a launch's memory

A memory with a shared block of group 0, one of group 1, a block of thread 5 and a global of
region `all`; the region check (`Mem.regionCheck`) for threads of each group, then the launch's
heap (`Regioned Mem`) on loads (through the shared space and the generic one), stores, copies and
`memset`s of those blocks, `Regioned.access_run_unscoped` applied to a load of a sequential
run's memory, another thread's `alloca`, and a dead `alloca` outside the thread's frames (a load
from it `unsupported` in a launch, a store UB).
-/

namespace LLVM2Lean.Tests.IR.Gpu.Region

open LLVM2Lean FVM LLVM2Lean.IR
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main

/-- Block 1: 16 bytes of group 0's shared memory; block 2: group 1's; block 3: thread 5's;
block 4: a global of region `all` (space 1). -/
def mem : Mem :=
  match (do
    let (_, m) ← Mem.empty.allocGlobal 16 4 false 0 false 3
    let (_, m) ← m.allocGlobal 16 4 false 0 false 3
    let (_, m) ← m.allocGlobal 16 4 false 0 false 0
    let (_, m) ← m.allocGlobal 16 4 false 0 false 1
    return ((m.setRegion 1 (.group 0)).setRegion 2 (.group 1)).setRegion 3 (.thread 5)
      : Except Outcome Mem) with
  | .ok m => m
  | .error _ => Mem.empty

#guard [1, 2, 3, 4].map mem.regionAt == [.group 0, .group 1, .thread 5, .all]
#guard !mem.unscoped

/-- Thread 5 of group 0 and thread 20 of group 1 (groups of 16 threads). -/
def w5 : Place := { group := 0, thread := 5 }
def w20 : Place := { group := 1, thread := 20 }

/-- The check passes. -/
def passes (r : Except Outcome Unit) : Bool := r matches .ok ()
/-- The check is UB. -/
def isUB (r : Except Outcome Unit) : Bool := r matches .error (.ub _)

#guard passes (mem.regionCheck (some w5) 1) && isUB (mem.regionCheck (some w5) 2)
#guard isUB (mem.regionCheck (some w20) 1) && passes (mem.regionCheck (some w20) 2)
#guard passes (mem.regionCheck (some w5) 3) && isUB (mem.regionCheck (some w20) 3)
#guard [w5, w20].all fun w => passes (mem.regionCheck (some w) 4)
-- Outside a launch only region `all` admits.
#guard isUB (mem.regionCheck none 1) && passes (mem.regionCheck none 4)
-- A block that does not exist: no region; `check` makes the access UB.
#guard passes (mem.regionCheck (some w5) 99)

/-! ## The launch's heap -/

/-- The context of a thread at place `w` of a launch of 16-thread groups: its group's index in
the grid's `x` and its index in the group's `x`. -/
def ctxAt (w : Place) : GpuCtx :=
  { tid := { x := w.thread % 16 }, ntid := { x := 16, y := 1, z := 1 },
    ctaid := { x := w.group }, nctaid := { x := 64, y := 1, z := 1 } }

-- The context's place is the place it was made from (for the two threads above).
#guard (ctxAt w5).place == w5 && (ctxAt w20).place == w20

/-- A state of the launch's heap: `mem`. -/
def st : StG (Regioned Mem) := { mem := mem }

/-- A content request on the launch's heap, by the thread at place `w`: its value, UB, or anything
else. -/
def req {β : Type} [ToString β] (w : Place) (r : CReq β) : String :=
  match ((LHeap.access (H := Regioned Mem) (Who.launched .root (ctxAt w)) r).run Orc.zero st) with
  | .ret _ (.ok v, _) => s!"ok {v}"
  | .ret _ (.error (.ub _), _) => "ub"
  | _ => "other"

instance : ToString Val := ⟨fun v => if v matches .int _ _ then "int" else "val"⟩

def p (b : BlockId) : PPtr := .val ⟨b, 0, []⟩
def ld (sp : AccSpace) (b : BlockId) : CReq Val := .load sp (.int 32) (p b) 4 [] none
def st7 (b : BlockId) : CReq Unit := .store {} (.int 32) (p b) (.int 32 (.val 7)) 4 none

-- A load of the thread's own group's shared memory, through space 3 and the generic space.
#guard req w5 (ld { via := 3 } 1) == "ok int" && req w5 (ld {} 1) == "ok int"
-- Of another group's, through either: UB.
#guard req w5 (ld { via := 3 } 2) == "ub" && req w5 (ld {} 2) == "ub"
#guard req w20 (ld {} 1) == "ub" && req w20 (ld { via := 3 } 2) == "ok int"
-- Another thread's block: UB; a block of region `all`: as without regions.
#guard req w20 (ld {} 3) == "ub" && req w5 (ld {} 3) == "ok int" && req w20 (ld {} 4) == "ok int"
-- A store, a copy and a `memset` into another group's block: UB.
#guard req w5 (st7 1) == "ok ()" && req w5 (st7 2) == "ub"
#guard req w5 (.copy False (p 1) (p 2) 4) == "ub" && req w5 (.copy False (p 4) (p 1) 4) == "ok ()"
#guard req w20 (.memset (p 1) (.val 0) 16) == "ub" &&
  req w20 (.memset (p 2) (.val 0) 16) == "ok ()"
-- A copy of no bytes is no access: no region is read.
#guard req w5 (.copy False (p 2) (p 2) 0) == "ok ()"
-- The launch's heap is not a whole-memory heap: the environment's steps are `unsupported` there.
#guard (LHeap.wholeL (H := Regioned Mem)).isNone && (LHeap.wholeL (H := Mem)).isSome

/-! ## Nothing changes outside a launch -/

/-- **`Regioned.access_run_unscoped` on a load of a sequential run's memory**: over memory whose
blocks are all of region `all` (every memory before a launch gives a group or a thread a block), a
load through the shared space on the launch's heap is the load on the inner heap, for a thread
whose load does not reach another thread's `alloca` and that runs in no activation with an exact
`noalias` shadow (a load frees no block). -/
example {w : Who} (s : StG Mem) (h : s.mem.unscoped = true) (o : Orc) (q : PPtr)
    (hn : s.exactNoalias = false) (hq : ∀ b ∈ q.blk?, s.mem.foreignStack b = false) :
    (LHeap.access (H := Regioned Mem) w (.load { via := 3 } (.int 32) q 4 [] none)).run o s =
      (LHeap.access (H := Mem) w (.load { via := 3 } (.int 32) q 4 [] none)).run o s :=
  Regioned.access_run_unscoped _ o s h (.inr ⟨rfl, rfl, hn, hq⟩)

/-- And for a thread outside a launch, any request. -/
example {w : Who} {β : Type} (s : StG Mem) (h : s.mem.unscoped = true) (hg : w.place = none) (o : Orc)
    (r : CReq β) :
    (LHeap.access (H := Regioned Mem) w r).run o s = (LHeap.access (H := Mem) w r).run o s :=
  Regioned.access_run_unscoped r o s h (.inl hg)

/-! ## Another thread's stack -/

/-- A frame with an `alloca` (block 1), and the same heap as another thread sees it: no frame. -/
def own : Mem := match Mem.empty.pushFrame.alloca 8 8 false 0 with
  | .ok (_, m) => m
  | .error _ => Mem.empty
def other : Mem := { own with frames := [] }

#guard !own.foreignStack 1 && other.foreignStack 1 && own.unscoped
-- In a launch, the owner's access passes and another thread's is UB; outside a launch nothing is
-- checked (a pool of `pthread`s shares its stacks).
#guard passes (own.regionCheck (some w5) 1) && isUB (other.regionCheck (some w5) 1)
#guard passes (other.regionCheck none 1)
#guard match ((LHeap.access (H := Regioned Mem) (Who.launched .root (ctxAt w5)) (ld {} 1)).run
    Orc.zero ({ mem := other } : StG (Regioned Mem))) with
  | .ret _ (.error (.ub _), _) => true
  | _ => false

/-! ## A dead `alloca` outside the thread's frames -/

/-- `own` with its frame popped, then a global (block 2, region `all`): block 1 is dead (a stack
end is not a free) and no frame owns it; the same memory is what another thread sees of an
`alloca` its owner popped. -/
def popped : Mem :=
  match (do
    let m ← own.popFrame
    let (_, m) ← m.allocGlobal 16 4 false 0 false 0
    return m : Except Outcome Mem) with
  | .ok m => m
  | .error _ => Mem.empty

#guard popped.liveOf 1 == .dead && popped.foreignStack 1 && popped.endedStack 1 &&
  !other.endedStack 1 && !own.endedStack 1 && popped.liveOf 2 == .alive && popped.unscoped
-- The region check lets it pass, in a launch or not.
#guard passes (popped.regionCheck (some w5) 1) && passes (popped.regionCheck none 1)

/-- A content request on the launch's heap over `popped`, by the thread at place `w5`, or outside
a launch (`none`): its value, UB, `unsupported`, or anything else. -/
def onPopped {β : Type} [ToString β] (w : Option Place) (r : CReq β) : String :=
  let who := match w with
    | some w => Who.launched .root (ctxAt w)
    | none => Who.main
  match ((LHeap.access (H := Regioned Mem) who r).run Orc.zero
      ({ mem := popped } : StG (Regioned Mem))) with
  | .ret _ (.ok v, _) => s!"ok {v}"
  | .ret _ (.error (.ub _), _) => "ub"
  | .ret _ (.error (.unsupported _), _) => "unsupported"
  | _ => "other"

-- In a launch, a load from it is `unsupported`: the thread's own popped `alloca` reads poison,
-- another thread's is UB, and the memory does not tell which. A store is UB either way (a stack
-- object outside its lifetime), and so is an out-of-bounds load, decided before the
-- `unsupported`; so is a copy into it, while a copy out of it is `unsupported`.
#guard onPopped (some w5) (ld {} 1) == "unsupported" && onPopped (some w5) (st7 1) == "ub"
#guard onPopped (some w5) (.load {} (.int 32) (.val ⟨1, 8, []⟩) 4 [] none) == "ub"
#guard onPopped (some w5) (.copy False (p 1) (p 2) 4) == "ub" &&
  onPopped (some w5) (.copy False (p 2) (p 1) 4) == "unsupported"
-- Outside a launch, a load from it reads poison, a copy out of it copies poison, a store is UB.
#guard onPopped none (ld {} 1) == "ok int" && onPopped none (st7 1) == "ub" &&
  onPopped none (.copy False (p 2) (p 1) 4) == "ok ()"

/-- The other group's block, in the kernel: the check fails with UB for any memory where block
`b` is of group 1's region and the thread is of group 0. -/
example (m : Mem) (b : BlockId) (k : BlockMeta) (hk : m.meta? b = some k)
    (hr : k.region = .group 1) : ∃ msg, m.regionCheck (some w5) b = .error (.ub msg) :=
  Mem.regionCheck_otherGroup hk hr (by decide)

end LLVM2Lean.Tests.IR.Gpu.Region
