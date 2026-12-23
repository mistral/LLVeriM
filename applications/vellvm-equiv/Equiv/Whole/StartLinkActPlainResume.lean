import Equiv.Whole.StartLinkActPlainDefs
import Equiv.Whole.ArgvStrAccessFreeEnter

/-!
# `StartActPlain_stmt`: the two resumption pieces

The `nofree` walk (`StartLinkActPlain`) reads two named pieces at a resumption with a result
(`StartLinkActPlainDefs`):

* `fnResumeNF : FnResumeNF_stmt`: a defined function's frame with `k = .inst` takes a result and
  keeps the flags `NF s = s.acts.map (·.nofree)`. On `.ret v` with `k = .inst`, `fnResume` runs
  `releaseCopies`, the `func?` read, `hideFrame` (tail frames), `callResult` and returns the next
  frame. Each of these fixes `StG.nonHeap`, so it keeps `acts` (`Fixes afProj`). `PF` is not
  needed.
* `envResumeNF : EnvResumeNF_stmt`: an environment frame takes a result and keeps the flags.
  The start frame (`exit = some .main`) only sets `atexit.exiting`. Another exit frame returns.
  A callback's result (`exit = none`) rewrites the activations once, by `Act.setCbLate {}`, which
  changes only the head's `cbLate` (`NF_setCbLate`). `noteHeld` and `memWrite` keep `acts`.

Both are proved as `Fixes NF` of the resumption. No premise; no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkActPlain

open Equiv.Ops
open Equiv.Whole.StartLinkActPlainNF (NF NF_setCbLate)
open Equiv.Whole.ArgvStrEq (fixes_releaseCopies fixes_hideFrame fixes_callResult)

/-- A run that keeps the activations (`afProj`) keeps their flags. -/
theorem fixesNF_of_afProj {α : Type} {x : M α} (h : Fixes afProj x) : Fixes NF x :=
  Fixes.of_run fun _ _ _ _ _ hr => by
    have := h.run hr
    simp only [afProj, Prod.mk.injEq] at this
    simp only [NF, this.2.1]

theorem fixesNF_nh {α : Type} {x : M α} (h : Fixes StG.nonHeap x) : Fixes NF x :=
  fixesNF_of_afProj (Fixes.afProj_of_nonHeap h)

section
variable [Who]

/-- **`fnResume` with a result, at a frame with `k = .inst`, keeps the flags.** -/
theorem fixesNF_fnResume (m : Module) (fr : FnFrame) (v : Val) (hk : fr.k = .inst) :
    Fixes NF (IR.fnResume (H := Mem) m fr (.ret v) : M (CallFrame ⊕ Ret)) := by
  simp only [IR.fnResume, hk, Module.func?]
  refine Fixes.bind (fixesNF_nh (fixes_releaseCopies _)) fun _ => ?_
  refine Fixes.bind ?_ fun fn => ?_
  · split
    · exact Fixes.pure' _
    · simp only [throwIllFormed]; exact Fixes.throw' _
  split
  · exact Fixes.bind (fixesNF_nh (fixes_hideFrame _ _ _)) fun _ =>
      Fixes.bind (fixesNF_nh (fixes_callResult _ _ _ _ _)) fun _ => Fixes.pure' _
  · exact Fixes.bind (fixesNF_nh (fixes_callResult _ _ _ _ _)) fun _ => Fixes.pure' _

omit [Who] in
/-- **`EnvFrame.resume` with a result keeps the flags.** -/
theorem fixesNF_envResume (e : EnvFrame) (v : Val) :
    Fixes NF (EnvFrame.resume (H := Mem) e (.ret v) : M (CallFrame ⊕ Ret)) := by
  simp only [EnvFrame.resume]
  split
  · exact Fixes.bind (Fixes.modify' fun _ => rfl) fun _ => Fixes.pure' _
  · exact Fixes.pure' _
  · simp only [wholeMem_mem]
    refine Fixes.bind Fixes.get' fun _ => ?_
    refine Fixes.bind (fixesNF_of_afProj (by af_fixes)) fun _ => ?_
    refine Fixes.bind (Fixes.modify' fun s => NF_setCbLate _ s.acts) fun _ => ?_
    refine Fixes.bind (fixesNF_of_afProj (by af_fixes)) fun _ => ?_
    refine Fixes.bind (fixesNF_of_afProj (by af_fixes)) fun _ => ?_
    exact Fixes.pure' _

end

/-- **(e) `FnResumeNF_stmt`**: a function frame with `k = .inst` takes a result and keeps the
flags. -/
theorem fnResumeNF : FnResumeNF_stmt := by
  intro _p _m lm _ _ _ fr v o s l y s' hk _hPF hr
  letI : Who := Who.main
  exact (fixesNF_fnResume lm fr v hk).run hr

/-- **(f) `EnvResumeNF_stmt`**: an environment frame takes a result and keeps the flags. -/
theorem envResumeNF : EnvResumeNF_stmt := by
  intro e v o s l y s' hr
  letI : Who := Who.main
  exact (fixesNF_envResume e v).run hr

end Equiv.Whole.StartLinkActPlain
