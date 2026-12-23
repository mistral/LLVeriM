import LLVM2Lean.IR.Concurrency.Bind.RuleRun
import LLVM2Lean.IR.Concurrency.ThreadReg
import LLVM2Lean.IR.Gpu.Region

/-!
# Provenance through integers on every heap

(`HeapReg.recsAll`, `HeapReg.actsAll`; docs: pointers, "Resolving a pointer made from an integer")

A pointer without provenance resolves at its use (`PPtr.resolveR`) by reading the state: its
contributor's block record (`HeapReg.recsOf`) and the live activations (`HeapReg.liveActs`). Where
the state does not see every thread, a `free` or a parameter shadow of another thread could make
the access's readings differ while the state answers alive and unshadowed, so the use must stay
`unsupported`. These statements fail if the guard is taken away:

* the guessing heap's thread part holds the running thread's own actions (`GThread.rd`): another
  thread's `free` is read from the log, not from the records. In a module that spawns, no pointer
  resolves there (`gmem_spawns_resolveR`); in a module that does not, the guard reads through to the
  thread part, whose records are then every action of the run (`gmem_single_recFor`);
* the poisoning heap without the registry, in a module that spawns, holds no other thread's
  activation (`pmem_spawns_shadows`); under the registry (`RPMem`) it does, and its records are the
  shared heap's (`rpmem_recFor`, `rpmem_shadows`);
* the interpreter's heap for a threaded module (`RMem`, the whole memory under the registry) reads
  the whole memory's records and every live activation (`rmem_recFor`, `rmem_shadows`);
* a launch's heap keeps no registry of the other threads' activations (`regioned_shadows`).
-/

namespace LLVM2Lean.Tests.IR.Sem.ProvHeaps

open LLVM2Lean FVM LLVM2Lean.IR

/-- **On the guessing heap, in a module that spawns, no pointer resolves at its use**: the pointer
and the alignment come back unchanged, so the access stays `unsupported`, whatever the thread part
says of the block (another thread's `free` is in the log only). -/
theorem gmem_spawns_resolveR [Who] {pick : Pick} (p : PPtr) (n al : Nat) (c : Bool) (o : Orc)
    (s : StG (GMem pick)) (hs : s.mem.spawns = true) :
    (p.resolveR n al c : MG (GMem pick) (PPtr × Nat)).run o s = .ret [] (.ok (p, al), s) := by
  have hr : ∀ b, s.recFor b = none := fun b => by
    show (if (!s.mem.spawns || false) = true then _ else none) = none
    simp [hs]
  have hb : ∀ a, s.blocksAt a = none := fun a => by
    show (if (!s.mem.spawns || false) = true then _ else none) = none
    simp [hs]
  have hx : p.unexposedIn s n al c = false := by
    cases p <;> simp [PPtr.unexposedIn, StG.unexposedAt, hb]
  rw [PPtr.resolveR_run p n al c o s hx]
  congr
  cases p with
  | val q => rfl
  | poison => rfl
  | noprov a r sl =>
    unfold PPtr.resolveIn
    simp only [hr, resolveOff, StG.exposedRes, hb, Option.bind_none]
    split <;> (try split) <;> (try split)
    all_goals (first | rfl | (cases r <;> rfl))

/-- The control: in a module that does not spawn, the guessing heap's records are its thread
part's (`GThread.rd`), which then hold every action of the run. -/
theorem gmem_single_recFor {pick : Pick} (s : StG (GMem pick)) (hs : s.mem.spawns = false)
    (b : BlockId) : s.recFor b = s.mem.mem.rd b := by
  show (if (!s.mem.spawns || false) = true then _ else none) = _
  simp [hs]; rfl

/-- **The poisoning heap without the registry sees no other thread's activation** in a module
that spawns: every block may carry a parameter shadow. -/
theorem pmem_spawns_shadows (s : StG PMem) (hs : s.mem.spawns = true) (b : BlockId) :
    s.shadowsBlk b = true := by
  show (!(!s.mem.spawns || false) || _) = true
  simp [hs]

/-- **Under the registry, the poisoning heap's records are its shared heap's** (every thread's
`free`), and its live activations every thread's while no ended call of another thread is pending
under happens-before. -/
theorem rpmem_recFor (s : StG RPMem) (b : BlockId) : s.recFor b = s.mem.base.mem.mem.meta? b := by
  show (if (!s.mem.base.spawns || true) = true then _ else none) = _
  simp; rfl

theorem rpmem_shadows (s : StG RPMem) (h : s.mem.reg.hb = false) (b : BlockId) :
    s.shadowsBlk b = (HeapReg.liveActs s.mem s.acts).any fun a => a.params.any (·.blk == b) := by
  show (!(!s.mem.reg.hb || s.mem.reg.gone.isEmpty) || _) = _
  simp [h]

/-- **The interpreter's heap for a threaded module** (`RMem`): the whole memory's records, and
every live activation, its own and the registry's, while no ended call is pending. -/
theorem rmem_recFor (s : StG RMem) (b : BlockId) : s.recFor b = s.mem.base.meta? b := rfl

theorem rmem_shadows (s : StG RMem) (h : s.mem.reg.hb = false) (b : BlockId) :
    s.shadowsBlk b = (s.acts ++ s.mem.reg.others s.mem.self).any
      fun a => a.params.any (·.blk == b) := by
  show (!(!s.mem.reg.hb || s.mem.reg.gone.isEmpty) || _) = _
  simp [h]

/-- **A launch's heap keeps no registry**: every block may carry another thread's parameter shadow,
so nothing resolves in a launched thread. -/
theorem regioned_shadows (s : StG (Regioned Mem)) (b : BlockId) : s.shadowsBlk b = true := rfl

/-- The whole memory, run alone: its records and the running thread's activations. -/
theorem mem_recFor (s : St) (b : BlockId) : s.recFor b = s.mem.meta? b := rfl

end LLVM2Lean.Tests.IR.Sem.ProvHeaps
