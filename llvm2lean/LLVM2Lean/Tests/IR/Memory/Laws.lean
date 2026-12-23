import LLVM2Lean.IR.Memory.Budget

/-!
# Tests for `LLVM2Lean.IR.Memory.Laws`, `Wf` and `Budget`

The laws used on instances, a small program run on the empty memory with a frame, budget checks,
and the performance check (20,000 store/load pairs).
-/

namespace LLVM2Lean.Tests.IR.Memory.Laws
open FVM
open LLVM2Lean.IR

/-! ## The laws, on instances -/

-- Load after store at `i32`, any pointer, any alignment.
example (m m' : Mem) (p : PPtr) (x : BitVec 32) (h : m.store (.int 32) p (.int 32 (.val x)) 4 = .ok m') :
    m'.load (.int 32) p 4 = .ok (.int 32 (.val x)) :=
  Mem.load_store_same h

-- A store to one block does not change a load of another.
example (m m' : Mem) (p q : Ptr) (v : Val) (h : m.store .ptr (.val p) v 8 = .ok m')
    (hb : p.blk ≠ q.blk) : m'.load (.int 64) (.val q) 8 = m.load (.int 64) (.val q) 8 :=
  Mem.load_store_other_blk h hb

-- Two `i32` stores 4 bytes apart in one block do not interfere.
example (m m' : Mem) (b : BlockId) (v : Val) (h : m.store (.int 32) (.val ⟨b, 0, []⟩) v 4 = .ok m') :
    m'.load (.int 32) (.val ⟨b, 4, []⟩) 4 = m.load (.int 32) (.val ⟨b, 4, []⟩) 4 :=
  Mem.load_store_disjoint h (Or.inr (Or.inl (by simp)))

-- `alloca` gives a block distinct from any block accessible before.
example (m m' : Mem) (p q : Ptr) (k : BlockMeta) (c : Nat) (h : m.alloca 4 4 false c = .ok (p, m'))
    (hq : m.check q 4 4 .read = .ok k) : q.blk ≠ p.blk :=
  Mem.ne_of_check_of_alloca h hq

-- Use after free and double free.
example (m m' : Mem) (p : Ptr) (h : m.free .malloc (.val p) = .ok m') (hp : p ≠ Ptr.null) :
    ∃ why, m'.load (.int 8) (.val p) 1 = .error (.ub why) :=
  Mem.free_then_load_ub h hp rfl rfl
example (m m' : Mem) (p : Ptr) (h : m.free .malloc (.val p) = .ok m') (hp : p ≠ Ptr.null) :
    ∃ why, m'.free .new (.val p) = .error (.ub why) :=
  Mem.free_twice_ub h hp

-- `popFrame` ends exactly the frame's blocks: those that exist become dead, not freed.
example (m m' : Mem) (h : m.popFrame = .ok m') :
    ∃ fr frs, m.frames = fr :: frs ∧ m'.frames = frs ∧
      ∀ b, m'.liveOf b = if b ∈ fr.blks ∧ (m.meta? b).isSome then .dead else m.liveOf b := by
  obtain ⟨fr, frs, h1, h2, h3, -⟩ := Mem.popFrame_eq_ok h
  exact ⟨fr, frs, h1, h2, h3⟩

-- After `lifetime.end`, a store is UB.
example (m m' : Mem) (p : Ptr) (h : m.lifetime false (.val p) = .ok m') :
    ∃ why, m'.store (.int 8) (.val p) (.int 8 (.val 0)) 1 = .error (.ub why) :=
  Mem.store_lifetime_end h rfl rfl rfl

-- Overlapping `memcpy` is UB.
example (m : Mem) (b : BlockId) :
    ∃ why, m.memcpy (.val ⟨b, 2, []⟩) (.val ⟨b, 0, []⟩) 4 = .error (.ub why) :=
  Mem.memcpy_overlap_ub (by decide) rfl (by simp) (by simp) (by simp)

/-! ## A program run on the empty memory with a frame

`p = alloca i32; q = alloca i32; store 1, p; store 2, q; load p` returns 1 on
`Mem.empty.pushFrame` (`#guard`). -/

def prog (m : Mem) : Except Outcome Val := do
  let (p, m) ← m.alloca 4 4 false 0
  let (q, m) ← m.alloca 4 4 false 0
  let m ← m.store (.int 32) (.val p) (.int 32 (.val 1)) 4
  let m ← m.store (.int 32) (.val q) (.int 32 (.val 2)) 4
  m.load (.int 32) (.val p) 4

#guard (prog Mem.empty.pushFrame).toOption = some (.int 32 (.val 1))

/-! ## Well-formedness -/

example : Mem.empty.Wf := Mem.Wf.empty
example (m m' : Mem) (hw : m.Wf) (h : m.popFrame = .ok m') : m'.Wf := hw.popFrame h
example (m m' : Mem) (p : Ptr) (c : Nat) (hw : m.Wf) (h : m.alloca 8 8 false c = .ok (p, m')) :
    m'.Wf :=
  hw.alloca h

/-! ## Stack budget -/

/-- A two-level call chain: `main` allocates 16 bytes, calls `f`, which allocates 200. -/
def chain : MProg Unit :=
  .step (.pushFrame 0) fun _ =>
  .step (.alloca true 16 8 false 0) fun _ =>
  .step (.pushFrame 1) fun _ =>
  .step (.alloca true 200 8 false 0) fun _ =>
  .step .popFrame fun _ =>
  .step .popFrame fun _ => .ret ()

def runChain (B : Option Nat) : Except Outcome (Unit × Mem) :=
  chain.run { budget := B, cost := FrameCost.ir } Mem.empty

#guard match runChain none with | .ok (_, m) => m.peak == 216 && m.used == 0 | _ => false
#guard match runChain (some 216) with | .ok (_, m) => m.peak == 216 | _ => false
#guard runChain (some 215) matches .error .stackOverflow
-- With x86 backend costs (`.su` frames 24 and 120, which contain the static allocas, plus the
-- 8-byte return address): 32 + 128.
#guard match chain.run
    { budget := none, cost := FrameCost.x86 (fun f => if f = 0 then 24 else 120) (fun _ => 0) }
    Mem.empty with
  | .ok (_, m) => m.peak == 32 + 128
  | _ => false

example (b : Nat) (h : runChain (some b) ≠ .error .stackOverflow) : runChain (some b) = runChain none :=
  budget_sound b _ chain _ h

example : runChain none ≠ .error .stackOverflow := unbounded_no_overflow _ chain _

/-! ## Performance: 20,000 store/load pairs

A prototype with `ExtHashMap` contents measured 68 ms for 20,000 single-byte stores and loads.
Here: 20,000 `i32` stores then loads through the full checked operations, into one 80,000-byte
block. -/

def perf (n : Nat) : Except Outcome Nat := do
  let (p, m) ← Mem.empty.pushFrame.alloca (4 * n) 4 false 0
  let mut m := m
  for i in [0:n] do
    m ← m.store (.int 32) (.val ⟨p.blk, BitVec.ofNat 64 (4 * i), []⟩) (.int 32 (.val (BitVec.ofNat 32 i))) 4
  let mut acc := 0
  for i in [0:n] do
    match ← m.load (.int 32) (.val ⟨p.blk, BitVec.ofNat 64 (4 * i), []⟩) 4 with
    | .int _ (.val x) => acc := acc + x.toNat
    | _ => pure ()
  return acc

#guard (perf 20000).toOption = some (20000 * 19999 / 2)

/-- Times the 20,000-pair run (`lake env lean --run`, or `#eval timeIt`). -/
def timePerf : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := perf 20000
  IO.println s!"perf: {repr (r.toOption)} in {(← IO.monoMsNow) - t0} ms"

end LLVM2Lean.Tests.IR.Memory.Laws
