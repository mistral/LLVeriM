import FVM.Core.Memory.Lowering
import FVM.Tests.Core.Memory.Toy

/-!
# Tests for `FVM.Core.Memory.Lowering`

The toy memory (`FVM/Tests/Core/Memory/Toy.lean`) split into itself and a trivial thread part
(`Unit`), with every request plain: a plain request's lowered run is the toy's run, and the
transfer gives the memory over the shared part the toy's three type classes, from the toy's laws
at its own invariant. A product state split into its two components checks `MemSplit`'s lenses,
their disjointness and `Lens.comp`.
-/

namespace FVM.Tests.Core.Memory.Lowering

open FVM.Memory FVM.Tests.Core.Memory.Toy

/-- A product state, split into its components. -/
def prodSplit (η τ : Type) : MemSplit (η × τ) η τ :=
  ⟨Prod.mk, Prod.fst, Prod.snd, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

example : (prodSplit Nat Bool).threadL.set false (3, true) = (3, false) := rfl
example : (prodSplit Nat Bool).sharedL.set 5 (3, true) = (5, true) := rfl
example : LensDisjoint (prodSplit Nat Bool).sharedL (prodSplit Nat Bool).threadL :=
  (prodSplit Nat Bool).disjoint

/-- The second component of the first component: a lens through a lens. -/
example : ((prodSplit (Nat × Bool) Nat).sharedL.comp (prodSplit Nat Bool).threadL).get
    ((1, true), 2) = true := rfl

/-- The toy memory split into itself and a trivial thread part. -/
def unitSplit : MemSplit TM TM Unit :=
  ⟨fun h _ => h, id, fun _ => (), fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Every toy request plain, at the trivial thread part; the shared invariant is the toy's. -/
def toyLowering : Lowering TM TM Unit (Nat × Nat) (Nat × Nat) TOp TOp where
  split := unitSplit
  nil := ()
  low o := .plain () o
  gsh := id
  SWf := MemModel.Wf
  GRelS := MemModel.GRel (μ := TM)

theorem toyFits : toyLowering.Fits where
  cell_join _ _ _ := rfl
  info_join _ _ _ := rfl
  gsh_join _ _ _ := rfl
  glob_join _ _ _ h := h
  thread_glob _ _ _ := rfl
  swf_join _ _ _ h := h
  swf_of_wf _ h := h
  grel _ _ h := h
  grelS_refl := LawfulMemModel.grel_refl
  grelS_trans := LawfulMemModel.grel_trans
  wf_low o h m v hw hr := toyLowering.wf_low_nil (fun _ h => h) (fun _ h => h) o rfl h m v hw hr

theorem toyFrame : FrameLawsAt (μ := TM) MemModel.Wf :=
  ⟨LawfulMemModel.unchanged, LawfulMemModel.unchangedRec, LawfulMemModel.glob_rel⟩

theorem toyReadDet : ReadDetAt (μ := TM) MemModel.Wf := ⟨ReadDetMemModel.readDet⟩

theorem toyCoherent : CoherentAt (μ := TM) MemModel.Wf :=
  ⟨CoherentMemModel.create_covered, CoherentMemModel.cell_live⟩

/-- The transfer gives the three classes of the memory over the shared part. -/
example := toyLowering.lawful toyFits toyFrame
example := toyLowering.readDet toyFits toyFrame toyReadDet
example := toyLowering.coherent toyFits toyCoherent

/-- A plain request's lowered run is the base run, the thread part dropped. -/
example {β : Type} (o : TOp β) (m : TM) :
    (Low.plain () o).run unitSplit m = MemModel.run o m := by
  unfold Low.run
  dsimp only [Low.plain, unitSplit]
  cases MemModel.run o m with
  | ok r => rfl
  | error e => rfl

end FVM.Tests.Core.Memory.Lowering
