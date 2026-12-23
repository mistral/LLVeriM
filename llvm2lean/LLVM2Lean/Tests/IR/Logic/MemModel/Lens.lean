import FVM.Core.Memory.Prog
import LLVM2Lean.IR.Memory.Model.Sep
import LLVM2Lean.IR.Spec.MemModel.Lens
import FVM.Core.Choice.Partial
import FVM.Core.Trace.Step

/-!
# A store then a load on LLVM's semantic state, through the generic program logic

`store_then_load`: a store then a load on `SemM Outcome St Event`, through `memOp` (the form of
`Inst.exec`'s `memWrite`/`memRead`, `memWrite_store_eq`, `memRead_load_eq`), proved from the
`LocalG`s of `store` and `load` (`store_localG`, `load_localG`) by `LTriple.memOpF`,
`LTriple.bind` and `LTriple.frame`, without unfolding `run`: the loaded value is the stored one,
any framed resource is kept, and the activations `s.acts` are unchanged
(docs: what LLVM2Lean takes from FVM, "The semantics' memory steps through the lens").
-/

namespace LLVM2Lean.Tests.IR.Logic.MemModel.Lens

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.MemInst FVM.SemM FVM.Memory MemModel MProp

/-- **A store then a load, as an LLVM program over `St`** (through `memOp`, the form of
`Inst.exec`'s `memWrite`/`memRead`, `memWrite_store_eq`, `memRead_load_eq`). From the access
guard on `glob` (`AccessOK`, which holds of the state's memory; global, not `GRel`-stable, kept by
a whole call, `IR/CallKept`), the activations `A`, the stored cells in full and the block's record
(`alive`) at any permission, and any framed resource `Fr`: the load returns the stored value `v`,
the cells hold its bytes, `Fr` is kept and the activations are still `A`. Built from
`store_localG` and `load_localG` by `LTriple.memOpF` (the activations pass through
`memIndep_acts`), `LTriple.bind` and `LTriple.frame`; `run` is never unfolded.

**The integration gap** (what LLVM2Lean's real step does on top, read in `IR/Sem/Step.lean`,
`IR/Sem/State.lean`, `IR/Sem/Inst.lean`; the consequences inferred). A wrapper handler
around the memory handler, run before each access, must:
* read the pointer's roots and the activations (`St.acts`, `St.tagged`, `St.envHeld` through
  `StG.rootSets`): language state, not memory;
* read the accessed block's whole `BlockMeta` (`accessCheck`: `kind` for `argmem`/`inaccessiblemem`,
  existence): in the generic view, the record (token) and `glob`;
* raise UB (`memory(...)`, `readonly`, `noalias`, `inrange`, `captures`): an extra error source that
  the memory's `LocalG` does not see, so the precondition must also exclude it (a fact on `St`);
* **write `St.acts`** (shadows, `Act.noteWrite`): so the fact `s.acts = A` carried here does not
  survive the real step unless no activation tracks writes or restricts memory (`StG.accessFree`,
  `StG.untaggedFree`); the non-memory frame needs the wrapper's own rule;
* for a load, mask the unmarked `initializes` bytes and the bytes read before an activation's own
  write (`Mem.maskUnread`): a load's answer then depends on language state;
* after a load, `ValMd.apply` reads the pointer's address and the block's alignment (`glob`) and
  may raise UB (`!noundef`).
So `stepI`'s store is `wrapper ; memOp`, where the wrapper reads `St` and the memory's records,
writes `St.acts` (and, for loads, memory), and adds errors. The step is exactly `memOp` where the
check passes the access unchanged: on the `StG.accessFree` fast path, or under `StG.untaggedFree`
for a pointer without roots (`accessVerdict_untagged`). -/
theorem store_then_load (t : Ty) (r : Ptr) (v : Val) (a : Nat) (ht : t.storable = true)
    (hv : t.admits v = true) (hrf : v.resFree = true)
    (hR : ∀ fx, Fixed.loadRefusal fx t (encode t v) = none) (q : Perm) (f : BlockId × Nat → Option Byte) (A : List Act)
    (Fr : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (memOp stL id (Op.store {} t (.val r) v a) >>= fun _ =>
        memOp stL id (Op.load {} t (.val r) a) : M Val)
      (fun _ s _ => Fr ∗ fun res =>
        (AccessOK (globOf s.mem) r t.storeSize a .write ∧ s.acts = A) ∧
          blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full f r.blk q .alive res)
      (fun w _ s _ => Fr ∗ fun res => (w = v ∧ s.acts = A) ∧
          blockPt (cellsIn r.blk r.off.toNat t.storeSize) Perm.full
            (fun l => (encode t v)[l.2 - r.off.toNat]?) r.blk q .alive res)
      (fun e s hi => Fr ∗ QE e s hi) D := by
  have hS := LTriple.memOpF (L := stL) (ι := id) (QE := QE) (D := D)
    (store_localG t r v a ht hv q f)
    (φ := fun g => AccessOK g r t.storeSize a .write)
    (ψ := fun _ g' => AccessOK g' r t.storeSize a .write)
    (memIndep_acts A) (fun _ h => h) (fun _ _ _ h hg' => by rw [hg']; exact h)
    (fun _ h => h.elim)
  have hL := LTriple.memOpF (L := stL) (ι := id) (QE := QE) (D := D)
    (load_localG t r a ht Perm.full q (fun l => (encode t v)[l.2 - r.off.toNat]?) .alive
      (by decide))
    (φ := fun g => AccessOK g r t.storeSize a .write) (ψ := fun w _ => w = v)
    (memIndep_acts A) (fun _ h => ⟨h.toRead, LoadOK.of_encode (hR _)⟩)
    (fun w g g' _ hg' => by rw [hg'.2, loadAns_encode g t r v ht hv hrf])
    (fun _ h => h.elim)
  exact (LTriple.bind hS fun _ => hL).frame Fr

end LLVM2Lean.Tests.IR.Logic.MemModel.Lens
