import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport
import FVM.Libraries.Memory.WeakModels.Tso

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Tso`

Modes, threads and litmus shapes of `FVM.Tests.Memory.WeakModels.RvwmoSupport`, with `fence rw,rw`
as x86's `mfence`.

* **Verdicts on the classic shapes**: store buffering allowed (`SB`), also when each thread first
  reads its own store (`SB+rfi-pos`, store forwarding), and forbidden with `mfence` between store
  and load (`SB+fence.rw.rws`) or with each store an update (`sbU`, x86's `xchg`, RISC-V's
  `amoswap`); message passing (`MP`), load buffering (`LB`), independent reads of independent
  writes (`IRIW`) and `2+2W` forbidden with no fence, dependency or annotation. RVWMO allows `MP`,
  `IRIW` and `sbU`. Load buffering whose second write is in a thread spawned after the read
  (`lbSpawn`) is forbidden too: the new rules order accesses through spawns; RVWMO allows it.
* **The inclusion** (`Tso.cons_rvwmo`): the SB graph TSO accepts RVWMO accepts.
* **No `po ∪ rf` cycle** (`Tso.acyclic_porf`) on the SB graph, reads-from within a thread in
  program order (`Tso.po_of_rf_int`) on the SB+rfi-pos graph, and the hypothesis on program order
  needed: two threads that spawn each other are TSO-consistent and form a cycle of program order
  (`spawnG_cycle`); a cycle of spawns alone, with no access on it, breaks no axiom.

**The verdicts are herd7's** (herdtools7 7.58, the version the litmus suite pins), each checked
here in Lean. The cat files, by SHA-256: `riscv-tso.cat` `5e240749336406f9…`,
`riscv-tso-defs.cat` `3d9a09c3394b879e…`, `x86tso.cat` `c3858187ba502010…`, `riscv.cat`
`7a579ee7cf4c33d3…`.

| shape | `riscv-tso.cat` | `x86tso.cat` | `riscv.cat` |
|---|---|---|---|
| `SB` | Sometimes | Sometimes | Sometimes |
| `SB+rfi-pos` | Sometimes | Sometimes | |
| `SB+fence.rw.rws` (x86: `SB+mfences`) | Never | Never | |
| `sbU` (`SB+amoswaps`, x86: `SB+xchgs`) | Never | Never | Sometimes |
| `MP` | Never | Never | |
| `LB` | Never | Never | |
| `IRIW` | Never | Never | Sometimes |
| `2+2W` | Never | Never | |

The RISC-V shapes are `litmus-tests-riscv`'s at `08728ed` (`SB`, `MP`, `LB`, `2+2W`, `SB+rfi-pos`,
`SB+fence.rw.rws`), `IRIW`, `SB+amoswaps` and the x86 shapes are written by hand. `lbSpawn` and
`spawnG` have spawns, which herd7's tests have no form for: their verdicts are checked in Lean
only.
-/

open FVM.Concurrency.Check (holds_of_check verdict)

namespace FVM.Tests.Memory.WeakModels.Tso

open FVM.Concurrency FVM.Concurrency.Graph FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check
open FVM.Tests.Memory.WeakModels.Rvwmo

/-- TSO at these labels -/
abbrev tso : Cat RvMd Nat Nat Empty := FVM.Memory.WeakModels.Tso.cat

/-- `IRIW`: two writers, two readers that see the writes in opposite orders: Never under TSO -/
def iriw : KThr := [rinit 4, [.wr .plain 0 1], [.wr .plain 1 1],
  [.rd .plain 0 1, .rd .plain 1 0], [.rd .plain 1 1, .rd .plain 0 0]]

/-- `SB`, each store an update without annotation (`SB+amoswaps`, x86's `SB+xchgs`): Never under
TSO -/
def sbU : KThr := [rinit 2, [.upd (.amo false false) 0 0 1, .rd .plain 1 0],
  [.upd (.amo false false) 1 0 1, .rd .plain 0 0]]

/-- `LB` whose second write is in a thread spawned after the read: Never under TSO -/
def lbSpawn : KThr := [[.wr .plain 0 0, .wr .plain 1 0, .spawn 1, .spawn 2],
  [.rd .plain 0 1, .spawn 3], [.rd .plain 1 1, .wr .plain 0 1], [.wr .plain 1 1]]

/-- `SB+rfi-pos`: each thread reads its own store, then misses the other's: Sometimes -/
def sbRfi : KThr := [rinit 2, [.wr .plain 0 1, .rd .plain 0 1, .rd .plain 1 0],
  [.wr .plain 1 1, .rd .plain 1 1, .rd .plain 0 0]]

/-! ## Verdicts -/

example : verdict (annot sb) .forbidden tso [] = some true := by decide +kernel
example : verdict (annot sbRfi) .forbidden tso [] = some true := by decide +kernel
example : verdict (annot sbF) .forbidden tso [] = some false := by decide +kernel
example : verdict (annot mp) .forbidden tso [] = some false := by decide +kernel
example : verdict (annot lb) .forbidden tso [] = some false := by decide +kernel
example : verdict (annot iriw) .forbidden tso [] = some false := by decide +kernel
example : verdict (annot w22) .forbidden tso w22co = some false := by decide +kernel
example : verdict (annot iriw) .forbidden rv [] = some true := by decide +kernel
example : verdict (annot sbU) .forbidden tso [] = some false := by decide +kernel
example : verdict (annot sbU) .forbidden rv [] = some true := by decide +kernel
example : verdict (annot lbSpawn) .forbidden tso [] = some false := by decide +kernel
example : verdict (annot lbSpawn) .forbidden rv [] = some true := by decide +kernel

/-! ## The inclusion in RVWMO -/

def sbTRf : List (Eid × Eid) := [(⟨1, 1⟩, ⟨0, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)]
def sbTCo : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩)]
/-- store buffering, both loads reading the initial values -/
abbrev sbTG : Graph RvMd Nat Nat Empty := mkG (annot sb) sbTRf sbTCo

theorem sbTG_wf : sbTG.Wf := wfB_iff.mp (by decide +kernel)
theorem sbTG_tso : tso.cons .forbidden sbTG := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **The SB graph TSO accepts RVWMO accepts.** -/
example : rv.cons .forbidden sbTG := FVM.Memory.WeakModels.Tso.cons_rvwmo sbTG_tso

theorem sbTG_po : Acyclic sbTG.po := by
  have h : (Ax.acyclic RE.po : Ax RvMd Nat Nat Empty).holds sbTG :=
    holds_of_check (by decide +kernel) (by decide +kernel)
  simpa only [Ax.holds, RE.den_po] using h

/-- **The SB graph has no `po ∪ rf` cycle.** -/
example : Acyclic sbTG.porfStep := FVM.Memory.WeakModels.Tso.acyclic_porf sbTG_wf sbTG_tso sbTG_po

def sbRfiRf : List (Eid × Eid) :=
  [(⟨1, 1⟩, ⟨1, 0⟩), (⟨1, 2⟩, ⟨0, 1⟩), (⟨2, 1⟩, ⟨2, 0⟩), (⟨2, 2⟩, ⟨0, 0⟩)]
/-- `SB+rfi-pos`, each thread reading its own store, then the other location's initial value -/
abbrev sbRfiG : Graph RvMd Nat Nat Empty := mkG (annot sbRfi) sbRfiRf sbTCo

theorem sbRfiG_wf : sbRfiG.Wf := wfB_iff.mp (by decide +kernel)
theorem sbRfiG_tso : tso.cons .forbidden sbRfiG :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **Thread `1` reads its own store, which program order puts first.** -/
example : sbRfiG.po ⟨1, 0⟩ ⟨1, 1⟩ :=
  FVM.Memory.WeakModels.Tso.po_of_rf_int sbRfiG_wf
    (sbRfiG_tso.2.2 (.acyclic FVM.Memory.WeakModels.Rvwmo.coh)
      (by simp [tso, FVM.Memory.WeakModels.Tso.cat]))
    rfl rfl

/-! ## No `po ∪ rf` cycle, given program order acyclic -/

example {G : Graph RvMd Nat Nat Empty} (hG : G.Wf) (hc : tso.cons .forbidden G)
    (hpo : Acyclic G.po) : Acyclic G.porfStep :=
  FVM.Memory.WeakModels.Tso.acyclic_porf hG hc hpo

/-- two threads that spawn each other -/
abbrev spawnG : Graph RvMd Nat Nat Empty := mkG [[.spawn 1], [.spawn 0]] [] []

theorem spawnG_wf : spawnG.Wf := wfB_iff.mp (by decide +kernel)
theorem spawnG_tso : tso.cons .forbidden spawnG :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **The hypothesis on program order is needed**: `spawnG` is TSO-consistent and its program order
has a cycle. -/
theorem spawnG_cycle : ¬ Acyclic spawnG.porfStep := by
  have s01 : spawnG.poStep ⟨0, 0⟩ ⟨1, 0⟩ :=
    Graph.poStep_iff_union.mpr (.inr (.inl ⟨rfl, by decide⟩))
  have s10 : spawnG.poStep ⟨1, 0⟩ ⟨0, 0⟩ :=
    Graph.poStep_iff_union.mpr (.inr (.inl ⟨rfl, by decide⟩))
  exact fun h => h ⟨0, 0⟩ (.tail (.single (.inl s01)) (.inl s10))

end FVM.Tests.Memory.WeakModels.Tso
