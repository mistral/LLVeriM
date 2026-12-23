import Equiv.Whole.StartLinkCallEnterActive

/-!
# A2 of `stepSim_stmt .call`: `enterActive` under the renaming, proved

This file proves
`rr_enterActive : EnterActive_stmt` (StartLinkCallEnterActive.lean).

* Under `NorecOK` the `norecurse` walk is `pure ()` (`forIn_norecOK`, Spec/Call.lean), so
  `enterActive` only pushes `g` on `active` (`enterActive_run`).
* Unlinked side: `NorecOK.of_module` (no `norecurse` function in `m`, `activeOK m sU`).
* Linked side (`norecOK_linked`): `sL.active.reverse = startFn :: sU.active.reverse`
  (`StRen.active`). `startFn ≠ g`, so `dropWhile` drops `startFn` and continues as on the unlinked
  side. Each function on that walk is a function of `m`, and `Ext.f` puts it in `lm` at the same
  index.
* `StRen` after `setActive (g :: ·)` on both sides (`StRen.pushActive`): only `active` changes.

The statement gives both runs exactly, so the proof is the two run
equations and `StRen.pushActive`.

No new premise; the premises are `EnterActive_stmt`'s own.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkCallEnterActiveProof
open Equiv.Whole.StartLinkCallEnterActive
set_option autoImplicit false

/-- Under `NorecOK`, `enterActive` only records the activation. -/
theorem enterActive_run [Who] {m : Module} {f : FnId} (o : Orc) (s : St) (hn : NorecOK m f s) :
    (enterActive m f : M Unit).run o s = .ret [] (.ok (), s.setActive (f :: s.active)) := by
  unfold enterActive
  rw [SemM.run_bind_ok (run_get o s), T.prepend_nil]
  rw [forIn_norecOK _ hn, pure_bind]
  rfl

/-- **The linked walk**: the linked active list is the unlinked one with `startFn` at the bottom,
`startFn ≠ g`, and `lm` extends `m`, so `NorecOK` moves from `m` at `sU` to `lm` at `sL`. -/
theorem norecOK_linked {m lm : Module} {g startFn : FnId} {sU sL : St}
    (hext : StartLinkWf.Ext m lm) (hg : g ≠ startFn)
    (hact : sL.active = sU.active ++ [startFn]) (hn : NorecOK m g sU) : NorecOK lm g sL := by
  intro x hx
  have hrev : sL.active.reverse = startFn :: sU.active.reverse := by
    rw [hact, List.reverse_append]; rfl
  have hne : (startFn != g) = true := by
    simp only [bne_iff_ne, ne_eq]; exact fun h => hg h.symm
  rw [hrev, List.dropWhile_cons] at hx
  simp only [hne, ↓reduceIte] at hx
  obtain ⟨fn, hfn, hnr⟩ := hn x hx
  exact ⟨fn, hext.f x fn hfn, hnr⟩

/-- `StRen` after pushing `g` on `active` on both sides. -/
theorem StRen.pushActive {c : Cut} {k : Off} {δ : Nat} {startFn : FnId}
    {Z : List (BlockId × Nat)} {sU sL : St} (g : FnId) (h : StRen c k δ Z startFn sU sL) :
    StRen c k δ Z startFn (sU.setActive (g :: sU.active)) (sL.setActive (g :: sL.active)) := by
  refine ⟨h.mem, h.zArgv, h.tickI, h.tickE, h.globals, h.funcs, h.decls, h.blocks, h.named,
    h.named_extra, h.optL, h.errnoU, h.errnoL, ?_, h.acts, h.mark_ge, h.eh, h.atexit, h.nextAct,
    h.tagged, h.envHeld, h.envKept, h.deferWhy, h.spawned, h.os⟩
  show g :: sL.active = (g :: sU.active) ++ [startFn]
  rw [h.active]; rfl

/-- **`enterActive` under the renaming** (`EnterActive_stmt`). -/
theorem rr_enterActive : EnterActive_stmt := by
  intro c k δ startFn oU oL Z m lm g sU sL hext hnr hg ha hs
  letI : Who := Who.main
  have hnU : NorecOK m g sU := NorecOK.of_module hnr ha
  have hnL : NorecOK lm g sL := norecOK_linked hext hg hs.active hnU
  exact ⟨⟨enterActive_run oU sU hnU, enterActive_run oL sL hnL⟩, StRen.pushActive g hs⟩

end Equiv.Whole.StartLinkCallEnterActiveProof
