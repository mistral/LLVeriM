import LLVM2Lean.IR.Concurrency.Label
import LLVM2Lean.IR.Memory.Model.Laws
import FVM.Libraries.Concurrency.Model.Litmus

/-!
# Tests of the labels of LLVM's accesses (`IR/Concurrency/Label.lean`)

The modes' classification, the ordering's and the one the models read (`ModeClass`, through
`AccMode.across`) at the system and the `singlethread` scopes and at `unordered`, with the library's
verdicts on store buffering fenced at each scope and on read-read coherence with `unordered`;
locations (overlap and mixed size); and the labels of accesses run on a concrete memory through
the memory instance (`MemInst.run`): a plain and an atomic `store`, a `load`, an `atomicrmw`, a
`cmpxchg` that succeeds and one that fails, a `fence`. The label theorems (`Inst.labelAt_store`,
`Inst.labelAt_atomicrmw`, `Inst.labelAt_cmpxchg_ok`, `Inst.labelAt_cmpxchg_fail`) are applied to
the same runs, and `Inst.labelAt_store`, `Inst.labelAt_load` also at a non-default access space.
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Label

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-! ## Modes -/

#guard (AccMode.na).atomic == false
#guard [AtomicOrd.unordered, .monotonic, .acquire, .release, .acqRel, .seqCst].map
    (fun o => let m := AccMode.atom o .system; (m.atomic, m.mono, m.acq, m.rel, m.sc)) ==
  [(true, false, false, false, false), (true, true, false, false, false),
   (true, true, true, false, false), (true, true, false, true, false),
   (true, true, true, true, false), (true, true, true, true, true)]
#guard (AccMode.ofAtomic none) == .na
#guard (AccMode.ofAtomic (some ⟨.acquire, .singleThread⟩)) == .atom .acquire .singleThread

-- `nosync`'s classification (`Atomic.maySync`): stronger than `monotonic`, beyond the thread.
#guard !(Atomic.maySync ⟨.monotonic, .system⟩)
#guard (Atomic.maySync ⟨.acquire, .system⟩)
#guard !(Atomic.maySync ⟨.seqCst, .singleThread⟩)

/-! ## What the models read: the mode as another thread sees it -/

def ords : List AtomicOrd := [.unordered, .monotonic, .acquire, .release, .acqRel, .seqCst]

/-- The four tests the models read, `(atomic, acq, rel, sc)`. -/
def cls (m : AccMode) : Bool × Bool × Bool × Bool :=
  (Concurrency.ModeClass.atomic m, Concurrency.ModeClass.acq m, Concurrency.ModeClass.rel m,
    Concurrency.ModeClass.sc m)

-- At the system scope, the ordering's classification; `unordered` is atomic.
#guard ords.map (fun o => cls (.atom o .system)) ==
  [(true, false, false, false), (true, false, false, false), (true, true, false, false),
   (true, false, true, false), (true, true, true, false), (true, true, true, true)]
-- At `syncscope("singlethread")`, a plain access at every ordering, `seq_cst` included.
#guard ords.all fun o => cls (.atom o .singleThread) == cls .na
#guard cls .na == (false, false, false, false)
-- The ordering's own classification is unchanged by the scope (the label keeps both).
#guard ords.all fun o => (AccMode.atom o .singleThread).sc == (AccMode.atom o .system).sc
-- A target scope (answered `unsupported` by the front end) is classified as `singlethread`.
#guard cls (.atom .seqCst (.target "agent")) == cls .na
#guard ords.all fun o => (AccMode.atom o .singleThread).across.across == .na

/-! ### The library's verdicts through this classification

Store buffering with `monotonic` accesses, each thread fenced by `fence f` between its write and
its read; both reads read the initial `0`. With `seq_cst` fences at the system scope the models
forbid it. With `syncscope("singlethread")` fences LangRef allows it (the fences synchronise only
within their thread, `LangRef c46feed:4294-4298`) and x86-64 shows it (`llc` compiles such a fence
to a compiler barrier, no `mfence`), and so do the models now. -/
section Models

open FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels Graph

abbrev LA := Lab AccMode Nat Nat Empty

def mono : AccMode := .atom .monotonic .system
def relS : AccMode := .atom .release .system
def scST : AccMode := .atom .seqCst .singleThread
def scSys : AccMode := .atom .seqCst .system
def unord : AccMode := .atom .unordered .system

/-- store buffering with `monotonic` accesses, each thread fenced by `f` -/
def sbWith (f : AccMode) : List (List LA) :=
  [[.wr relS 0 0, .wr relS 1 0, .spawn 1, .spawn 2],
   [.wr mono 0 1, .fence f, .rd mono 1 0],
   [.wr mono 1 1, .fence f, .rd mono 0 0]]

abbrev rc11 : Cat AccMode Nat Nat Empty := RC11.cat20
abbrev coh : Cat AccMode Nat Nat Empty := Coh.cat20

#guard FVM.Concurrency.Check.verdict (sbWith scSys) .forbidden rc11 [] == some false
#guard FVM.Concurrency.Check.verdict (sbWith scST) .forbidden rc11 [] == some true
#guard FVM.Concurrency.Check.verdict (sbWith scST) .forbidden coh [] == some true

/-- **Store buffering fenced at `syncscope("singlethread")` is allowed under RC11**, as LangRef
allows it: the models see the fences as no synchronisation. -/
theorem sb_singleThread_allowed : FVM.Concurrency.Check.Allowed .forbidden rc11 (sbWith scST) [] :=
  FVM.Concurrency.Check.allowed_of_verdict (by decide +kernel)

/-- With system-scope `seq_cst` fences it is forbidden. -/
theorem sb_system_forbidden : ¬ FVM.Concurrency.Check.Allowed .forbidden rc11 (sbWith scSys) [] :=
  FVM.Concurrency.Check.not_allowed_of_verdict (by decide +kernel)

/-- Read-read coherence with `unordered` accesses: thread 1 writes `x := 1`, thread 2 reads `1`
then `0`. LangRef allows it ("These coherence rules do not hold for `unordered` atomics",
`LangRef c46feed:4247-4248`); the models, which read `unordered` as atomic, forbid it. This is why
an LLVM binding answers `unsupported` for `unordered` with more than one thread. -/
def corrU : List (List LA) :=
  [[.wr relS 0 0, .spawn 1, .spawn 2],
   [.wr unord 0 1],
   [.rd unord 0 1, .rd unord 0 0]]

#guard FVM.Concurrency.Check.verdict corrU .forbidden rc11 [] == some false
#guard FVM.Concurrency.Check.verdict corrU .forbidden coh [] == some false

end Models

/-! ## Locations -/

#guard (AccLoc.of (⟨3, 8, []⟩ : Ptr) (.int 32)) == { blk := 3, off := 8, size := 4 }
#guard ({ blk := 3, off := 8, size := 4 } : AccLoc).overlaps { blk := 3, off := 10, size := 4 }
#guard !({ blk := 3, off := 8, size := 4 } : AccLoc).overlaps { blk := 3, off := 12, size := 4 }
#guard !({ blk := 3, off := 8, size := 4 } : AccLoc).overlaps { blk := 4, off := 8, size := 4 }
-- Mixed size: an `i16` inside an `i32`; the same bytes are not mixed.
#guard ({ blk := 3, off := 8, size := 4 } : AccLoc).mixed { blk := 3, off := 10, size := 2 }
#guard !({ blk := 3, off := 8, size := 4 } : AccLoc).mixed { blk := 3, off := 8, size := 4 }
#guard !({ blk := 3, off := 8, size := 4 } : AccLoc).mixed { blk := 3, off := 12, size := 2 }

/-! ## Labels of executed accesses -/

abbrev L := ILab Unit

def m0 : Mem := Mem.empty.pushFrame

/-- `p = alloca i32` holding `5`. -/
def five : Except Outcome (Ptr × Mem) := do
  let (p, m) ← MemInst.run (Op.alloca 4 4 false 0) m0
  let ((), m) ← MemInst.run (Op.store {} (.int 32) (.val p) (.int 32 (.val 5)) 4) m
  return (p, m)

def bytes (x : BitVec 32) : List Byte := encode (.int 32) (.int 32 (.val x))

/-- The label of `i` run at `p` on `m`, with the result `r` and memory `m'` of its run. -/
def labelOf (i : Inst) (r : Except Outcome (Val × Mem)) (p : Ptr) (m : Mem) : Option L :=
  match r with
  | .ok (v, m') => i.labelAt? p m m' v
  | .error _ => none

def opd0 : Opd := .loc 0

-- A plain and an atomic store: writes, modes `na` and `release`.
#guard (do
    let (p, m) ← five
    let st := Inst.store (.int 32) (.const (.int 32 7)) opd0 4 false
    let ((), m') ← MemInst.run (Op.store {} (.int 32) (.val p) (.int 32 (.val 7)) 4) m
    return st.labelAt? (O := Unit) p m m' .unit).toOption ==
  some (some (.wr .na { blk := 1, off := 0, size := 4 } (bytes 7)))
#guard (do
    let (p, m) ← five
    let st := Inst.store (.int 32) (.const (.int 32 7)) opd0 4 false (some ⟨.release, .system⟩)
    let ((), m') ← MemInst.run (Op.store {} (.int 32) (.val p) (.int 32 (.val 7)) 4) m
    return st.labelAt? (O := Unit) p m m' .unit).toOption ==
  some (some (.wr (.atom .release .system) { blk := 1, off := 0, size := 4 } (bytes 7)))
-- An atomic load: a read of the stored bytes.
#guard (do
    let (p, m) ← five
    let ld := Inst.load (.int 32) opd0 4 false {} (some ⟨.acquire, .singleThread⟩)
    let (v, m') ← MemInst.run (Op.load {} (.int 32) (.val p) 4) m
    return ld.labelAt? (O := Unit) p m m' v).toOption ==
  some (some (.rd (.atom .acquire .singleThread) { blk := 1, off := 0, size := 4 } (bytes 5)))
-- `atomicrmw add 3`: an update from `5` to `8`, the result `5`.
#guard (do
    let (p, m) ← five
    let i := Inst.atomicrmw .add (.int 32) opd0 (.const (.int 32 3)) 4 false ⟨.acqRel, .system⟩
    let r : Except Outcome (Val × Mem) :=
      MemInst.run (Op.rmw (.int 32) (.val p) 4 (rmwIntUpd .add (.int 32) (.int 32 (.val 3)))) m
    return (labelOf i r p m, r.toOption.map Prod.fst)).toOption ==
  some (some (.upd (.atom .acqRel .system) { blk := 1, off := 0, size := 4 } (bytes 5) (bytes 8)),
    some (.int 32 (.val 5)))
-- `cmpxchg 5 → 9` succeeds: an update at the success ordering.
#guard (do
    let (p, m) ← five
    let i := Inst.cmpxchg (.int 32) opd0 (.const (.int 32 5)) (.const (.int 32 9)) 4 false false
      .seqCst .acquire .system
    let r : Except Outcome (Val × Mem) := MemInst.run (Op.rmw (.int 32) (.val p) 4
      (cmpxchgUpd (.int 32) (.int 32 (.val 5)) (.int 32 (.val 9)) false)) m
    return labelOf i r p m).toOption ==
  some (some (.upd (.atom .seqCst .system) { blk := 1, off := 0, size := 4 } (bytes 5) (bytes 9)))
-- `cmpxchg 6 → 9` fails: a read at the failure ordering, memory unchanged.
#guard (do
    let (p, m) ← five
    let i := Inst.cmpxchg (.int 32) opd0 (.const (.int 32 6)) (.const (.int 32 9)) 4 false false
      .seqCst .acquire .system
    let r : Except Outcome (Val × Mem) := MemInst.run (Op.rmw (.int 32) (.val p) 4
      (cmpxchgUpd (.int 32) (.int 32 (.val 6)) (.int 32 (.val 9)) false)) m
    return (labelOf i r p m,
      (r.toOption.map fun x : Val × Mem => cellOf x.2 (1, 0)) == some (cellOf m (1, 0)))).toOption ==
  some (some (.rd (.atom .acquire .system) { blk := 1, off := 0, size := 4 } (bytes 5)), true)
-- A spurious failure of a `weak` `cmpxchg` (the oracle's answer, drawn before the operation).
#guard (do
    let (p, m) ← five
    let i := Inst.cmpxchg (.int 32) opd0 (.const (.int 32 5)) (.const (.int 32 9)) 4 true false
      .seqCst .monotonic .system
    let r : Except Outcome (Val × Mem) := MemInst.run (Op.rmw (.int 32) (.val p) 4
      (cmpxchgUpd (.int 32) (.int 32 (.val 5)) (.int 32 (.val 9)) true)) m
    return labelOf i r p m).toOption ==
  some (some (.rd (.atom .monotonic .system) { blk := 1, off := 0, size := 4 } (bytes 5)))
-- A fence: no location.
#guard ((Inst.fence ⟨.seqCst, .system⟩).labelAt? (O := Unit) ⟨0, 0, []⟩ m0 m0 .unit) ==
  some (.fence (.atom .seqCst .system))
-- A plain instruction has no label.
#guard ((Inst.freeze (.int 32) opd0).labelAt? (O := Unit) ⟨0, 0, []⟩ m0 m0 .unit) == none

/-! ## The label theorems on these runs -/

/-- `Inst.labelAt_store` on the run of a store: its label, without computing it. -/
example (p : Ptr) (m m' : Mem)
    (h : m.store (.int 32) (.val p) (.int 32 (.val 7)) 4 = .ok m') :
    (Inst.store (.int 32) (.const (.int 32 7)) opd0 4 false (some ⟨.release, .system⟩)).labelAt?
      (O := Unit) p m m' .unit =
      some (.wr (.atom .release .system) (.of p (.int 32)) (bytes 7)) :=
  Inst.labelAt_store h

/-- The same through `ptr addrspace(3)` with a `!noalias.addrspace` range: the store `Inst.exec`
runs is `Mem.storeVia` at the access space, and its label is the same write. -/
example (p : Ptr) (m m' : Mem)
    (h : m.storeVia ⟨3, [(5, 6)]⟩ (.int 32) (.val p) (.int 32 (.val 7)) 4 = .ok m') :
    (Inst.store (.int 32) (.const (.int 32 7)) opd0 4 false none ⟨3, [(5, 6)]⟩).labelAt?
      (O := Unit) p m m' .unit = some (.wr .na (.of p (.int 32)) (bytes 7)) :=
  Inst.labelAt_store h

/-- `Inst.labelAt_load` through `ptr addrspace(3)`: a read of the bytes at the location. -/
example (p : Ptr) (m : Mem) (r : Val) :
    (Inst.load (.int 32) opd0 4 false {} (some ⟨.acquire, .system⟩) ⟨3, []⟩).labelAt? (O := Unit)
      p m m r = some (.rd (.atom .acquire .system) (.of p (.int 32)) (m.readBytes p.blk p.off.toNat 4)) :=
  Inst.labelAt_load r

/-- `Inst.labelAt_atomicrmw` on the run of an `atomicrmw add`: an update whose written bytes are
those of the value the update computed from the value read. -/
example (p : Ptr) (m m' : Mem) (r : Val)
    (h : m.rmw (.int 32) (.val p) 4 (rmwIntUpd .add (.int 32) (.int 32 (.val 3))) = .ok (r, m')) :
    ∃ v w, m.load (.int 32) (.val p) 4 = .ok v ∧
      rmwIntUpd .add (.int 32) (.int 32 (.val 3)) m.fixedOf v = .ok (r, w) ∧
      (Inst.atomicrmw .add (.int 32) opd0 (.const (.int 32 3)) 4 false ⟨.acqRel, .system⟩).labelAt?
        (O := Unit) p m m' r = some (.upd (.atom .acqRel .system) (.of p (.int 32))
          (m.readBytes p.blk p.off.toNat 4)
          (match w with
            | some x => encode (.int 32) x
            | none => m.readBytes p.blk p.off.toNat 4)) :=
  Inst.labelAt_atomicrmw h

/-- `Inst.labelAt_cmpxchg_fail` on the run of a `cmpxchg 6 → 9` (strong or weak, at any spurious
answer) whose flag is not set: the memory is unchanged and the label is a read at the failure
ordering `acquire`. -/
example (p : Ptr) (m m' : Mem) (r : Val) (sp : Bool)
    (h : m.rmw (.int 32) (.val p) 4
      (cmpxchgUpd (.int 32) (.int 32 (.val 6)) (.int 32 (.val 9)) sp) = .ok (r, m'))
    (hf : cmpxchgOk r = false) :
    m' = m ∧ (Inst.cmpxchg (.int 32) opd0 (.const (.int 32 6)) (.const (.int 32 9)) 4 sp false
      .seqCst .acquire .system).labelAt? (O := Unit) p m m' r =
      some (.rd (.atom .acquire .system) (.of p (.int 32)) (m.readBytes p.blk p.off.toNat 4)) :=
  Inst.labelAt_cmpxchg_fail h hf

/-- `Inst.labelAt_cmpxchg_ok`: when the flag is set, the run stored `9` and the label is an update
at the success ordering, from the bytes read to those of `9`. -/
example (p : Ptr) (m m' : Mem) (r : Val)
    (h : m.rmw (.int 32) (.val p) 4
      (cmpxchgUpd (.int 32) (.int 32 (.val 5)) (.int 32 (.val 9)) false) = .ok (r, m'))
    (hs : cmpxchgOk r = true) :
    m.store (.int 32) (.val p) (.int 32 (.val 9)) 4 = .ok m' ∧
      (Inst.cmpxchg (.int 32) opd0 (.const (.int 32 5)) (.const (.int 32 9)) 4 false false
        .seqCst .acquire .system).labelAt? (O := Unit) p m m' r =
      some (.upd (.atom .seqCst .system) (.of p (.int 32)) (m.readBytes p.blk p.off.toNat 4)
        (bytes 9)) :=
  Inst.labelAt_cmpxchg_ok h hs

-- Both theorems' premises hold on the concrete runs above: the flag of the failing run is `false`
-- and its memory is the one before; the succeeding run's flag is `true`.
#guard (do
    let (p, m) ← five
    let (r, m') ← MemInst.run (Op.rmw (.int 32) (.val p) 4
      (cmpxchgUpd (.int 32) (.int 32 (.val 6)) (.int 32 (.val 9)) false)) m
    return (cmpxchgOk r, cellOf m' (1, 0) == cellOf m (1, 0))).toOption == some (false, true)
#guard (do
    let (p, m) ← five
    let (r, _) ← MemInst.run (Op.rmw (.int 32) (.val p) 4
      (cmpxchgUpd (.int 32) (.int 32 (.val 5)) (.int 32 (.val 9)) false)) m
    return cmpxchgOk r).toOption == some true

end LLVM2Lean.Tests.IR.Concurrency.Label
