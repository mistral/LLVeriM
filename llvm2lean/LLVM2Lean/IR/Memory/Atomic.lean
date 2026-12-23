import LLVM2Lean.IR.Memory.Mem

/-!
# A read-modify-write as one memory operation

(docs: memory access and addressing operations, "cmpxchg and atomicrmw")

`cmpxchg` and `atomicrmw` read a location and may write it back in one indivisible step: on one
thread this is a `load` then a `store` at the same pointer, type and alignment, and a concurrent
binding must see one event (an update), not two. `Mem.rmw` is that one operation; the update is a
function `f` from the value read to the instruction's result and the value to write, `none` for no
write (a failed `cmpxchg`, LangRef: "if the values are equal, '`<new>`' is written to the
location", `LangRef c46feed:12699-12702`).

The update also reads the block records (`fixedOf`): `cmpxchg` compares pointers by address as
`icmp` does, through the records of the blocks they point into (their address, `unnamed` and
`label` flags; `IR/Sem/Atomic.lean`, `cmpxchgEq`). It reads them through the fixed fields alone,
a reader shaped like the record request `fixedOf`, which a heap that decodes them
from the block id answers with no `Mem`. The fixed fields are global (`MemInst.globOf`), as the
pointee records an integer load consults are, so the operation's footprint is the access's and
read determinism needs no more (docs: memory access and addressing operations, "cmpxchg and
atomicrmw").

The access is checked as a read before the read, and as a write only when `f` asks for a write
(the `store`): a failed `cmpxchg` "is equivalent to an atomic load" (`LangRef c46feed:12711-12713`),
so it is defined on read-only memory, while one that writes is UB there as a `store` is. On a
stack object outside its lifetime the bytes read are poison (`LangRef c46feed:3830-3832`): an
`atomicrmw` then stores and is UB, and a `cmpxchg` compares poison, which is `unsupported`
(`cmpxchgEq`). On a block a `tail` call hides (`Mem.rmwHidden`) the operation is UB when it
writes (a store to a torn-down frame) and `unsupported` when it only reads (`Mem.hiddenRead`), UB
where LLVM reads the hiding call as not accessing the block (`Mem.tailAllocaMsg`).
LLVM's backends write in every case (x86's `lock cmpxchg`; on arm64 the store-exclusive faults on a
read-only page); the semantics follows LangRef's text. The operation's footprint (`fpG`,
`IR/Memory/Model/Instance.lean`) has the write's cells, since the update may write; a binding's
race judgement reads the access's label instead, a read at the failure ordering
(`IR/Concurrency/Label.lean`). The value written is `f`'s, so a `store` of it may still fail (a
value of the wrong type is `illFormed`, as for `store`).
-/

namespace LLVM2Lean.IR.Mem
open FVM

open LLVM2Lean.IR

/-- The type of a read-modify-write's update: from the block records, read through a reader of the
fixed fields (`Mem.fixedOf`, the reader of the record request `fixedOf`), and the value read, the result and the value to
write, if any. -/
abbrev RmwUpd := (BlockId → Option Fixed) → Val → Except Outcome (Val × Option Val)

/-- **A read-modify-write on a block a `tail` call hides**: the read as if the block were visible
(`setHidden … false`: its other rules, freed, bounds, alignment, are decided UB), then the update;
UB when the update writes (a store to a torn-down frame, decided by the `tail` markers' reading as
for any store, `Mem.hiddenRead`'s docstring) and, when it only reads, `unsupported` (`hiddenRead`)
or, where LLVM reads the hiding call as not accessing the block, UB (`noModRefAt`, `tailAllocaMsg`).
It never succeeds. -/
def rmwHidden (m : Mem) (t : Ty) (p : PPtr) (q : Ptr) (a : Nat) (f : RmwUpd) :
    Except Outcome (Val × Mem) := do
  let old ← (m.setHidden q.blk false).load t p a
  let (_, w) ← f m.fixedOf old
  match w with
  | some _ => ub "store to a caller's stack during a tail call"
  | none => if m.noModRefAt q.blk then ub tailAllocaMsg else .error hiddenRead

theorem rmwHidden_ne_ok {m : Mem} {t : Ty} {p : PPtr} {q : Ptr} {a : Nat}
    {f : RmwUpd} {x : Val × Mem} : rmwHidden m t p q a f ≠ .ok x := by
  intro h
  unfold rmwHidden at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  split at h; · cases h
  rename_i r _
  obtain ⟨_, w⟩ := r
  cases w with
  | some _ => cases h
  | none => dsimp only at h; split at h <;> cases h

theorem map_rmwHidden {m : Mem} {t : Ty} {p : PPtr} {q : Ptr} {a : Nat} {f : RmwUpd}
    (g : Val × Mem → Val × Mem) : (rmwHidden m t p q a f).map g = rmwHidden m t p q a f := by
  cases h : rmwHidden m t p q a f with
  | error e => rfl
  | ok x => exact absurd h rmwHidden_ne_ok

/-- **A read-modify-write** of type `t` at `p`, alignment `a`: on a block a `tail` call hides,
`rmwHidden`; otherwise the read check, the `load`, the update `f` on the block records and the
value read, the `store` of the value `f` asks for, if any, which checks the write, and last the
load's refusal (`loadU`: an unspecified byte or address bits the model does not give at a leaf,
`Fixed.loadRefusal`), after every check whose UB the standard decides. The result is `f`'s first
component. -/
def rmw (m : Mem) (t : Ty) (p : PPtr) (a : Nat) (f : RmwUpd) : Except Outcome (Val × Mem) := do
  let q ← deref p t.storeSize a
  if m.hiddenAt q.blk then rmwHidden m t p q a f
  else do
    let _ ← m.check q t.storeSize a .read
    let old ← m.load t p a
    let (r, w) ← f m.fixedOf old
    match w with
    | some v =>
      let m' ← m.store t p v a
      let _ ← m.loadU t p a
      return (r, m')
    | none =>
      let _ ← m.loadU t p a
      return (r, m)

/-- **A read-modify-write is a `load` and, when the update asks, a `store`**: the value read is the
`load`'s, the update's answer is the result, and the memory is unchanged or the `store`'s. The laws
of the operation (`IR/Memory/Model/Laws.lean`) and the facts kept by every step reduce to those of
`load` and `store` through it. -/
theorem rmw_cases {m m' : Mem} {t : Ty} {p : PPtr} {a : Nat} {f : RmwUpd} {r : Val}
    (h : m.rmw t p a f = .ok (r, m')) :
    ∃ v w, m.load t p a = .ok v ∧ f m.fixedOf v = .ok (r, w) ∧
      (w = none ∧ m' = m ∨ ∃ x, w = some x ∧ m.store t p x a = .ok m') := by
  unfold rmw at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  split at h
  · exact absurd h rmwHidden_ne_ok
  split at h; · cases h
  split at h; · cases h
  rename_i v hv
  split at h; · cases h
  rename_i rw hrw
  obtain ⟨r', w⟩ := rw
  refine ⟨v, w, hv, ?_⟩
  cases w with
  | none =>
    dsimp only at h
    split at h; · cases h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hrw, Or.inl ⟨rfl, rfl⟩⟩
  | some x =>
    dsimp only at h
    split at h; · cases h
    rename_i m'' hs
    split at h; · cases h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hrw, Or.inr ⟨x, rfl, hs⟩⟩

/-- **A read-modify-write that succeeds read bytes needing no refusal**: `loadU` succeeds where it
does (`rmw`'s last step), with `load`'s value (`load_of_loadU`). -/
theorem rmw_loadU {m m' : Mem} {t : Ty} {p : PPtr} {a : Nat} {f : RmwUpd} {r : Val}
    (h : m.rmw t p a f = .ok (r, m')) : ∃ v, m.loadU t p a = .ok v := by
  unfold rmw at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  split at h
  · exact absurd h rmwHidden_ne_ok
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i rw _
  obtain ⟨r', w⟩ := rw
  cases w with
  | none =>
    dsimp only at h
    split at h; · cases h
    rename_i v' hv'
    exact ⟨v', hv'⟩
  | some x =>
    dsimp only at h
    split at h; · cases h
    split at h; · cases h
    rename_i v' hv'
    exact ⟨v', hv'⟩

/-- The memory after a read-modify-write is the one before or a `store`'s. -/
theorem rmw_mem {m m' : Mem} {t : Ty} {p : PPtr} {a : Nat} {f : RmwUpd} {r : Val}
    (h : m.rmw t p a f = .ok (r, m')) : m' = m ∨ ∃ x, m.store t p x a = .ok m' := by
  obtain ⟨_, _, _, _, ⟨-, rfl⟩ | ⟨x, -, hs⟩⟩ := rmw_cases h
  · exact Or.inl rfl
  · exact Or.inr ⟨x, hs⟩

end LLVM2Lean.IR.Mem
