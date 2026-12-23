import FVM.Core.Memory.ProgUnknown
import LLVM2Lean.IR.Memory.Model.Instance
import LLVM2Lean.IR.Sem.RunSimp
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# LLVM's semantic state over the generic memory: the lens from `St`

LLVM2Lean's semantic monad is `M = SemM Outcome St Event` (`IR/Sem/State.lean`); its memory is the
field `St.mem`. This module instantiates the generic program logic (`FVM.Core.Memory.Prog`,
docs: what LLVM2Lean takes from FVM, "The semantics' memory steps through the lens") there, over the
instance of `IR/Memory/Model` (docs: what LLVM2Lean takes from FVM, "The semantics' memory steps
through the lens"):

1. **The lens** `stL : Lens St Mem` (`St.mem`, `StG.setMem`; the three lens laws), the oracle
   counters outside the memory (`stL_setTicks`, for `LTriple.decode`), and a non-memory frame:
   the activations (`memIndep_acts`). The error injection is `id`: the memory's errors are
   LLVM2Lean's `Outcome`s.
2. **LLVM2Lean's memory adapters are `memOp`**: `liftMem` of the instance's handler is `memOp`,
   run for run, for every operation (`liftMem_run_eq`); in particular `memWrite (·.store …)` and
   `memRead (·.loadU …)`, what `Inst.exec`'s `store`/`load` requests are at `Mem` (`memAccess_store`,
   `memAccess_load`; `memWrite_store_eq`, `memRead_load_eq`, from `run_memWrite`/`run_memRead` of
   `IR/Sem/RunSimp.lean`).
3. **The budgeted frame push is two handler steps**: `pushFrameB` is `pushFrame` then `charge`
   (`pushFrameB_eq`). An `alloca` needs no such lemma: `allocaStep` charges the thread's stack
   (`stackWrite`; at `Mem` the instance's `charge`, `stackWrite_charge`, `memWrite_charge_eq`) and
   then issues the request `alloca`, an operation by the one map (`access_toOp`, `MemModel.ToOp`).

What LLVM2Lean's real instruction step adds around these adapters (the effect checks of
`checkInstEffect`: activations, roots, `initializes` poison writes) is described in
`LLVM2Lean/Tests/IR/Logic/MemModel/Lens.lean` (`store_then_load`, "The integration gap") and in the
manual (docs: what LLVM2Lean takes from FVM, "The semantics' memory steps through the lens"; what
LLVM2Lean takes from FVM, "The access policy"). An access instruction's step is exactly `memOp`
where its effect check passes the access unchanged: on the fast path `StG.accessFree`, or under
`StG.untaggedFree` for a pointer without roots (`accessVerdict_untagged`).
-/

namespace LLVM2Lean.IR.MemInst

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory MemModel MProp

/-! ## The lens -/

/-- **The lens from LLVM2Lean's semantic state to its memory.** -/
def stL : Lens St Mem where
  get := StG.mem
  set m s := s.setMem m
  get_set _ _ := rfl
  set_get s := by cases s; rfl
  set_set _ _ _ := rfl

/-- The oracle counters lie outside the memory (what `LTriple.decode` needs). -/
theorem stL_setTicks (s : St) (t : Ticks) : stL.get (HasTicks.setTicks s t) = stL.get s := rfl

/-- **The activations are a non-memory frame**: replacing the memory keeps them. -/
theorem memIndep_acts (A : List Act) :
    MemIndep stL (fun _ s _ => s.acts = A : Assn St Event) :=
  fun _ _ _ _ h => h

/-! ## LLVM2Lean's memory adapters are `memOp` -/

/-- `Inst.exec`'s store through the access's address space `sp` (`memWrite`, `IR/Sem/Inst.lean`,
`Mem.storeVia`) is the generic memory operation through the lens, run for run, at every space. -/
theorem memWrite_store_eq (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) (o : Orc)
    (s : St) :
    (memWrite (·.storeVia sp t p v a)).run o s =
      (memOp stL id (Op.store sp t p v a) : M Unit).run o s := by
  rw [run_memWrite, run_memOp]
  have hrun : MemModel.run (μ := Mem) (Op.store sp t p v a) (stL.get s) =
      unitAns (s.mem.storeVia sp t p v a) := rfl
  rw [hrun]
  cases s.mem.storeVia sp t p v a <;> rfl

/-- `Inst.exec`'s load through the access's address space `sp` with no unread bytes (`memRead`,
`IR/Sem/Inst.lean`, `ur = []`, `Mem.loadViaU`) is the generic memory operation through the lens, at
every space. -/
theorem memRead_load_eq (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) (o : Orc) (s : St) :
    (memRead (·.loadViaU sp t p a)).run o s =
      (memOp stL id (Op.load sp t p a) : M Val).run o s := by
  rw [run_memRead, run_memOp]
  have hrun : MemModel.run (μ := Mem) (Op.load sp t p a) (stL.get s) =
      withMem s.mem (s.mem.loadViaU sp t p a) := rfl
  rw [hrun]
  have hs : stL.set s.mem s = s := stL.set_get s
  cases s.mem.loadViaU sp t p a with
  | ok w => show T.ret [] (Except.ok w, s) = T.ret [] (Except.ok w, stL.set s.mem s); rw [hs]
  | error e => rfl

/-- `Inst.exec`'s store is the generic memory operation, as programs (`memWrite_store_eq`), so it
rewrites under binders. -/
theorem memWrite_store (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    (memWrite (·.storeVia sp t p v a) : M Unit) = memOp stL id (Op.store sp t p v a) :=
  SemM.ext (memWrite_store_eq sp t p v a)

/-- `Inst.exec`'s load with no unread bytes is the generic memory operation, as programs
(`memRead_load_eq`). -/
theorem memRead_load (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    (memRead (·.loadViaU sp t p a) : M Val) = memOp stL id (Op.load sp t p a) :=
  SemM.ext (memRead_load_eq sp t p a)

/-- The store through space 0 without `!noalias.addrspace` (`Mem.storeVia_generic`). -/
theorem memWrite_store_generic (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    (memWrite (·.store t p v a) : M Unit) = memOp stL id (Op.store {} t p v a) :=
  memWrite_store {} t p v a

/-- The load through space 0 without `!noalias.addrspace` (`Mem.loadViaU_generic`). -/
theorem memRead_load_generic (t : Ty) (p : PPtr) (a : Nat) :
    (memRead (·.loadU t p a) : M Val) = memOp stL id (Op.load {} t p a) :=
  memRead_load {} t p a

/-! ## Reading the state -/

section Get

open Lean.Order Std.WP

/-- `get` leaves the memory as it was. -/
theorem memPres_get : MemPres stL (get : M St) := by
  intro o s l r s' h
  have h' : (get : M St).run o s = .ret [] (.ok s, s) := rfl
  rw [h'] at h
  cases h
  rfl

/-- **A plain triple for `get`**: it returns the state, which keeps any fact `Φ`; with
`memPres_get` and `LTriple.ofPres`, the local triple of a branch on the state
(`checkInstEffect`'s on `StG.accessFree`). -/
theorem triple_get (Φ : St → Prop) (EΦ : Outcome → St → List Event → Prop) (D : DivPost Event) :
    Triple (get : M St) (fun _ s _ => Φ s) (fun v _ s _ => v = s ∧ Φ s) (EΦ, D) := by
  rw [triple_iff]
  intro o s h hc
  rw [wp_eq]
  have h' : (get : M St).run o s = .ret [] (.ok s, s) := rfl
  rw [h']
  exact ⟨rfl, hc⟩

end Get

/-- **The general representation lemma**: LLVM2Lean's `liftMem` (`IR/Sem/State.lean`) of the
instance's handler is `memOp`, run for run, for every operation (`run_liftMem`,
`IR/Sem/RunSimp.lean`). -/
theorem liftMem_run_eq {β : Type} (o : Op β) (orc : Orc) (s : St) :
    (liftMem (MemModel.run (μ := Mem) o)).run orc s = (memOp stL id o : M β).run orc s := by
  rw [run_liftMem, run_memOp, show stL.get s = s.mem from rfl]
  cases MemModel.run (μ := Mem) o s.mem with
  | ok p => obtain ⟨a, m⟩ := p; rfl
  | error e => rfl

/-- **`pushFrameB` is `pushFrame` then `charge`** (`IR/Memory/Budget.lean`). -/
theorem pushFrameB_eq (cfg : SemCfg) (m : Mem) (f : Nat) :
    (m.pushFrameB cfg f).map ((), ·) =
      match MemModel.run (μ := Mem) Op.pushFrame m with
      | .ok (_, m') => MemModel.run (μ := Mem) (Op.charge cfg.budget (cfg.cost.push f)) m'
      | .error e => .error e := by
  show (m.pushFrame.charge cfg.budget (cfg.cost.push f)).map ((), ·) =
    unitAns (m.pushFrame.charge cfg.budget (cfg.cost.push f))
  cases m.pushFrame.charge cfg.budget (cfg.cost.push f) <;> rfl

end LLVM2Lean.IR.MemInst
