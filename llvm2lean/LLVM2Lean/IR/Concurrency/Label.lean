import LLVM2Lean.IR.Concurrency.AccMode
import LLVM2Lean.IR.Sem.Atomic

/-!
# The labels of LLVM's accesses (docs: memory model and atomic orderings, "Accesses as labels")

The label of an executed access (`Inst.label?`): the generic labels of the graph layer at LLVM's
modes, locations and values (`ILab`, `IR/Concurrency/AccMode.lean`) that an instruction makes. On
one thread an ordering changes nothing the access reads or writes (it does as the plain one); the
label, `nosync` (`nosyncLate`) and progress (`Atomic.countsAs`) read it. LLVM's
bindings to the library's models, which read the labels per byte, are `IR/Concurrency/Bind/`
(docs: memory model and atomic orderings, "Accesses as labels").

* A read-modify-write is one label: an update (`upd`) when it writes, a read (`rd`) when it does
  not (a failed `cmpxchg`, "equivalent to an atomic load with an ordering parameter determined the
  second ordering parameter", `LangRef c46feed:12711-12713`; it leaves memory unchanged,
  `Inst.labelAt_cmpxchg_fail`). A `fence` is a fence label; plain instructions have none.
* **Races are judged on labels**, not on the memory operation's footprint. The two differ for a
  failed `cmpxchg`: its footprint (`fpG` of `Op.rmw`, `IR/Memory/Model/Instance.lean`) has the
  write's cells, because the update may write, while the operation checks the write only when it
  writes (`Mem.rmw`, `checkCasWrite`): a failed `cmpxchg` is LangRef's atomic load, defined on
  read-only memory, though the code LLVM emits writes in every case (x86's `lock cmpxchg`; on
  arm64 the store-exclusive faults on a read-only page; docs: readings of LangRef, "Failed cmpxchg
  and cmpxchg on poison"). Its label is a read at the failure ordering, LangRef's, and that is what
  a binding's race judgement reads.

The location of an access (`AccLoc.of q t`: the block, offset and store size of an access of type
`t` through `q`) is FVM's (`FVM.Memory.Binding.AccLoc.of`), over LLVM's pointers and types as the byte
binding's access pointers (`FVM.Memory.Binding.AccessPointer`, the instance below), and exported into
`IR`, where the dot notation `.of q t` finds it.
-/

/-- **LLVM's pointers as the byte binding's access pointers** (`FVM.Memory.Binding.AccessPointer`,
`FVM/Libraries/Memory/Binding/Bytes/Lab.lean`): a pointer's block, its offset as a natural number,
and a type's store size, so that FVM's `AccLoc.of q t` is LLVM's location of an access of type `t`
through `q`, in the byte binding's location type (LLVM's `AccLoc`, `IR/Concurrency/AccMode.lean`). -/
instance : FVM.Memory.Binding.AccessPointer LLVM2Lean.IR.Ptr LLVM2Lean.IR.Ty LLVM2Lean.IR.BlockId where
  blk q := q.blk
  off q := q.off.toNat
  size t := t.storeSize

/-- An LLVM pointer's block, as an access pointer's, is its own. -/
@[simp] theorem LLVM2Lean.IR.Ptr.accessPointer_blk (q : LLVM2Lean.IR.Ptr) :
    FVM.Memory.Binding.AccessPointer.blk q = q.blk := rfl

/-- An LLVM pointer's offset, as an access pointer's, is its offset as a natural number. -/
@[simp] theorem LLVM2Lean.IR.Ptr.accessPointer_off (q : LLVM2Lean.IR.Ptr) :
    FVM.Memory.Binding.AccessPointer.off q = q.off.toNat := rfl

/-- The bytes an access of an LLVM type touches, as an access pointer's, are its store size. -/
@[simp] theorem LLVM2Lean.IR.Ty.accessPointer_size (t : LLVM2Lean.IR.Ty) :
    FVM.Memory.Binding.AccessPointer.size LLVM2Lean.IR.Ptr t = t.storeSize := rfl

namespace LLVM2Lean.IR

open LLVM2Lean FVM

export FVM.Memory.Binding (AccLoc.of)

/-- A `cmpxchg` result's success flag (`{ value read, i1 }`). -/
def cmpxchgOk : Val → Bool
  | .agg [_, .int 1 (.val b)] => b == 1
  | _ => false

/-- **The label of an executed access**: instruction `i` through the pointer `q`, with the bytes
`rb` read before it (the memory's, `Mem.readBytes`), the bytes `wb` it wrote, and its result `r`
(a `cmpxchg` writes when its success flag is set). `none` for an instruction that is not an
access or a fence. The mode is the instruction's ordering, or `na`; a `cmpxchg` takes its success
ordering when it writes and its failure ordering when it does not. -/
def Inst.label? {O : Type} (i : Inst) (q : Ptr) (rb wb : List Byte) (r : Val) : Option (ILab O) :=
  match i with
  | .load t _ _ _ _ ao _ => some (.rd (.ofAtomic ao) (.of q t) rb)
  | .store t _ _ _ _ ao _ => some (.wr (.ofAtomic ao) (.of q t) wb)
  | .cmpxchg t _ _ _ _ _ _ s f sc _ =>
    some (if cmpxchgOk r then .upd (.atom s sc) (.of q t) rb wb else .rd (.atom f sc) (.of q t) rb)
  | .atomicrmw _ t _ _ _ _ a _ => some (.upd (.atom a.ord a.scope) (.of q t) rb wb)
  | .fence a => some (.fence (.atom a.ord a.scope))
  | _ => none

/-- The type a memory access accesses; `none` for the other instructions. -/
def Inst.accTy? : Inst → Option Ty
  | .load t .. | .store t .. | .cmpxchg t .. | .atomicrmw _ t .. => some t
  | _ => none

/-- The label of an access executed on memory `m` (before) and `m'` (after): `Inst.label?` with
the bytes of its location in each. -/
def Inst.labelAt? {O : Type} (i : Inst) (q : Ptr) (m m' : Mem) (r : Val) : Option (ILab O) :=
  let n := (i.accTy?.getD .void).storeSize
  i.label? q (m.readBytes q.blk q.off.toNat n) (m'.readBytes q.blk q.off.toNat n) r

/-! ## The labels of executed accesses -/

section
variable {O : Type} {m m' : Mem} {q : Ptr} {t : Ty} {al : Nat} {vol : Bool}

/-- **A `store` that succeeded** is labelled a write of the stored value's bytes at its location,
with its mode, through any access space `sp` (the store `Inst.exec` runs, `Mem.storeVia`, is the
space check then the core store, `storeVia_ok`). At the default space `sp = {}` the hypothesis is
the core store's (`storeVia_generic`). -/
theorem Inst.labelAt_store {vo po : Opd} {ao : Option Atomic} {sp : AccSpace} {v : Val}
    (h : m.storeVia sp t (.val q) v al = .ok m') :
    (Inst.store t vo po al vol ao sp).labelAt? (O := O) q m m' .unit =
      some (.wr (.ofAtomic ao) (.of q t) (encode t v)) := by
  obtain ⟨q', k, hq, -, -, -, rfl⟩ := Mem.store_eq_ok (Mem.storeVia_ok h)
  cases hq
  simp only [Inst.labelAt?, Inst.label?, Inst.accTy?, Option.getD_some]
  rw [← length_encode t v, Mem.readBytes_writeBytes_same]

/-- **A `load`** is labelled a read of the bytes at its location, with its mode, through any access
space `sp`. The label reads the memory, not the load: a load that the space check makes UB
(`Mem.loadVia`) has no run, and one that succeeds read those bytes (`Mem.loadVia_ok`). -/
theorem Inst.labelAt_load {po : Opd} {md : ValMd} {ao : Option Atomic} {sp : AccSpace} (r : Val) :
    (Inst.load t po al vol md ao sp).labelAt? (O := O) q m m r =
      some (.rd (.ofAtomic ao) (.of q t) (m.readBytes q.blk q.off.toNat t.storeSize)) := rfl

/-- **An `atomicrmw` that succeeded** is labelled an update: the bytes read before, the bytes of the
written value after, its ordering and scope, through any access space `sp` (`f` is the update
`Inst.exec` runs, `rmwVia sp`). -/
theorem Inst.labelAt_atomicrmw {op : RmwOp} {po vo : Opd} {a : Atomic} {sp : AccSpace}
    {f : Mem.RmwUpd} {r : Val}
    (h : m.rmw t (.val q) al f = .ok (r, m')) :
    ∃ v w, m.load t (.val q) al = .ok v ∧ f m.fixedOf v = .ok (r, w) ∧
      (Inst.atomicrmw op t po vo al vol a sp).labelAt? (O := O) q m m' r =
        some (.upd (.atom a.ord a.scope) (.of q t) (m.readBytes q.blk q.off.toNat t.storeSize)
          (match w with
            | some x => encode t x
            | none => m.readBytes q.blk q.off.toNat t.storeSize)) := by
  obtain ⟨v, w, hv, hw, ⟨rfl, rfl⟩ | ⟨x, rfl, hs⟩⟩ := Mem.rmw_cases h
  · exact ⟨v, none, hv, hw, rfl⟩
  · refine ⟨v, some x, hv, hw, ?_⟩
    obtain ⟨q', k, hq, -, -, -, rfl⟩ := Mem.store_eq_ok hs
    cases hq
    simp only [Inst.labelAt?, Inst.label?, Inst.accTy?, Option.getD_some]
    rw [← length_encode t x, Mem.readBytes_writeBytes_same, length_encode]

/-- **A `cmpxchg`** is labelled an update with its success ordering when its result says it
succeeded, a read with its failure ordering otherwise, through any access space `sp`. -/
theorem Inst.labelAt_cmpxchg {pc pn po : Opd} {weak : Bool} {s f : AtomicOrd} {sc : SyncScope}
    {sp : AccSpace} {r : Val} :
    (Inst.cmpxchg t po pc pn al weak vol s f sc sp).labelAt? (O := O) q m m' r =
      some (if cmpxchgOk r then
        .upd (.atom s sc) (.of q t) (m.readBytes q.blk q.off.toNat t.storeSize)
          (m'.readBytes q.blk q.off.toNat t.storeSize)
        else .rd (.atom f sc) (.of q t) (m.readBytes q.blk q.off.toNat t.storeSize)) := rfl

/-- **A `cmpxchg`'s update writes exactly when its result says it succeeded**: the result is the
value read and a flag, and the value written is `new` when the flag is set, nothing otherwise,
whatever the block records `rs` it compares pointers through (`Mem.rmw` passes `Mem.fixedOf`). -/
theorem cmpxchgUpd_eq_ok {c n old r : Val} {sp : Bool} {rs : Recs} {w : Option Val}
    (h : cmpxchgUpd t c n sp rs old = .ok (r, w)) :
    (cmpxchgOk r = true ∧ w = some n) ∨ (cmpxchgOk r = false ∧ w = none) := by
  unfold cmpxchgUpd at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i b _
    cases h
    cases b <;> cases sp <;> simp [cmpxchgOk]

/-- **A failed `cmpxchg` leaves memory unchanged**, and is labelled a read at its failure ordering
of the bytes it read: the memory operation `Mem.rmw` with the update `cmpxchgUpd` (as `Inst.exec`
runs it, at any alignment `a` and spurious-failure answer `sp`), when its result's flag is not set.
-/
theorem Inst.labelAt_cmpxchg_fail {pc pn po : Opd} {weak : Bool} {s f : AtomicOrd}
    {sc : SyncScope} {c n r : Val} {sp : Bool} {a : Nat}
    (h : m.rmw t (.val q) a (cmpxchgUpd t c n sp) = .ok (r, m')) (hf : cmpxchgOk r = false) :
    m' = m ∧ (Inst.cmpxchg t po pc pn al weak vol s f sc).labelAt? (O := O) q m m' r =
      some (.rd (.atom f sc) (.of q t) (m.readBytes q.blk q.off.toNat t.storeSize)) := by
  obtain ⟨v, w, -, hw, hm⟩ := Mem.rmw_cases h
  have hwn : w = none := by
    rcases cmpxchgUpd_eq_ok hw with ⟨h1, -⟩ | ⟨-, h2⟩
    · rw [hf] at h1; cases h1
    · exact h2
  have hm' : m' = m := by
    rcases hm with ⟨-, hm⟩ | ⟨x, hx, -⟩
    · exact hm
    · rw [hwn] at hx; cases hx
  subst hm'
  exact ⟨rfl, by rw [Inst.labelAt_cmpxchg, hf]; rfl⟩

/-- **A `cmpxchg` that succeeded** stored `new`, and is labelled an update at its success ordering:
the bytes read before, the bytes of `new` after. -/
theorem Inst.labelAt_cmpxchg_ok {pc pn po : Opd} {weak : Bool} {s f : AtomicOrd}
    {sc : SyncScope} {c n r : Val} {sp : Bool} {a : Nat}
    (h : m.rmw t (.val q) a (cmpxchgUpd t c n sp) = .ok (r, m')) (hs : cmpxchgOk r = true) :
    m.store t (.val q) n a = .ok m' ∧
      (Inst.cmpxchg t po pc pn al weak vol s f sc).labelAt? (O := O) q m m' r =
        some (.upd (.atom s sc) (.of q t) (m.readBytes q.blk q.off.toNat t.storeSize)
          (encode t n)) := by
  obtain ⟨v, w, -, hw, hm⟩ := Mem.rmw_cases h
  have hwn : w = some n := by
    rcases cmpxchgUpd_eq_ok hw with ⟨-, h1⟩ | ⟨h2, -⟩
    · exact h1
    · rw [hs] at h2; cases h2
  have hst : m.store t (.val q) n a = .ok m' := by
    rcases hm with ⟨h0, -⟩ | ⟨x, hx, hst⟩
    · rw [hwn] at h0; cases h0
    · rw [hwn] at hx; cases hx; exact hst
  refine ⟨hst, ?_⟩
  obtain ⟨q', k, hq, -, -, -, rfl⟩ := Mem.store_eq_ok hst
  cases hq
  rw [Inst.labelAt_cmpxchg, hs]
  simp only [↓reduceIte]
  rw [← length_encode t n, Mem.readBytes_writeBytes_same, length_encode]

/-- **A `fence`** is labelled a fence with its ordering and scope. -/
theorem Inst.labelAt_fence (a : Atomic) (r : Val) :
    (Inst.fence a).labelAt? (O := O) q m m' r = some (.fence (.atom a.ord a.scope)) := rfl

end

end LLVM2Lean.IR
