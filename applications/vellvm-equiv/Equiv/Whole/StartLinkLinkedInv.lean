import Equiv.Whole.StartLinkRel
import Equiv.Whole.StartLinkInit
import Equiv.Whole.StartLinkWfProof
import Equiv.Whole.ArgvStrShape
import Equiv.Whole.ArgvStrAvoidResumeShape

/-!
# The linked run's reach invariant

**Status: (d) `linkExt` is proved (no `sorry`). (a)-(c) are definitions and statements
only: nothing here proves them and nothing here assumes them, except `linkedReachInv_of_pieces`,
which only bundles them.**

`blocks_step_stmt` (facts (2) and (3) of place_step's (B); its module is removed,
address-free MemRen) is proved per linked step by the unlinked run's size kit
(`ArgvStrLowNewRest`, `ArgvStrLowNewEnv`,
`UBFreeF4ConverseWalkInstr.SzWalk.SzK`). That kit reads four facts at the configuration, and the
existing proofs of those facts are tied to the unlinked `"todo"` run (`wf_reach6`,
`shapeMS_reach` with `DeclsBuiltin m`, `stackF4_of_reach` with `ShapeCtx`). This file states them
for **the linked run** `ReachL lm (Start.startFn lm) (pure [])`, under `place_step_stmt`'s
premises:

* (a) `LinkedWf`: the memory is well formed (`Mem.Wf`), the precondition of every `SzK`/`ViewK`
  step lemma;
* (b) `LinkedShape`: `ArgvStrEq.ShapeMS lm` (a suspended environment frame is in exit processing,
  a running one is exiting or has its declaration, a returned result is `.ret v`). Note that
  `shapeMS_reach` assumes `DeclsBuiltin lm`, which is **false** for a linked module (the start
  built-ins' declarations are `.start op`, not `malloc`/`free`/`puts`/`putchar`); its proof
  needs a variant with "every declaration is a built-in";
* (c) `LinkedStack`: `ArgvStrEq.StackF4` (every suspended function frame is `FrameF4`, so
  `fnResume`'s copies are empty and its view is kept), the start function's own frame included;
* (d) `linkExt`: static, the shape of `Start.link` (Start.lean:389-411), proved here from
  `link_spec` (the `Start.link` match), `StartLinkWf.linkWith_eq` and `StartLinkWf.LExt.ext`, no
  induction. `lm` extends `m` (`StartLinkWf.Ext`: `m`'s globals, declarations and definitions keep
  their indices), the start function is `Start.startFn lm = m.funcs.size`, it is
  `Start.startFunc` of `m`'s `main` (`Start.mainOf?`), and `lm.decls` is `m.decls` followed by the
  start built-ins' declarations (`Start.startDecl`). The CorrP-based arm lemmas then apply to the
  frames of `m`'s functions, and the start function's own arms are read off `startFunc`.
  `linkExt_of_F4` gives it under `place_step_stmt`'s premises.

`StartLinkExtra.ExtraBound` is a separate linked-run invariant. It is not a conjunct here;
`linkedReachInv_stmt` has the same binders as `place_step_stmt`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLink (withStart startOf)

namespace Equiv.Whole.StartLinkRel
set_option autoImplicit false

/-! ## The pieces (a)-(c) -/

/-- (a) The memory of a linked configuration is well formed. -/
def LinkedWf (xL : MCfg) : Prop := xL.2.mem.Wf

/-- (b) The shape of a linked configuration's machine state (`ArgvStrEq.ShapeMS` at `lm`). -/
def LinkedShape (lm : Module) (xL : MCfg) : Prop := Equiv.Whole.ArgvStrEq.ShapeMS lm xL.1

/-- (c) Every suspended function frame of a linked configuration has the F4 call fields
(`ArgvStrEq.StackF4`). -/
def LinkedStack (xL : MCfg) : Prop := Equiv.Whole.ArgvStrEq.StackF4 xL.1

/-- **The linked run's reach invariant**: (a)-(c) at the configuration. (d) is static and proved
(`linkExt`), so it is not a field. -/
def LinkedReachInv (lm : Module) (xL : MCfg) : Prop :=
  LinkedWf xL ∧ LinkedShape lm xL ∧ LinkedStack xL

/-! ## (d) The shape of a successful link (proved) -/

/-- What a successful `Start.link` is (Start.lean:399-411): `linkWith` of `m`'s `main` and its
start function. A sharper `StartLinkInit.link_eq`. -/
theorem link_spec {m lm : Module} {sc : Bool} (h : Start.link m sc = .ok lm) :
    ∃ (f : FnId) (main start : Func), Start.mainOf? m = some (f, main) ∧
      Start.startFunc m.decls.size f main (Start.startOps m main) (Start.envGlobals m sc) =
        some start ∧
      lm = Start.linkWith m main start sc := by
  unfold Start.link at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i f main hmain
      split at h
      · cases h
      · rename_i start hs
        split at h
        · cases h; exact ⟨f, main, start, hmain, hs, rfl⟩
        · cases h

/-- **(d) `linkExt`**: a successful link of a module of the F4..F6 shape (`StartLinkWf.Shape`)
extends it (`StartLinkWf.Ext`) by the start function, at `Start.startFn lm = m.funcs.size`, and by
the start built-ins' declarations. -/
theorem linkExt {m lm : Module} {sc : Bool} (h : Start.link m sc = .ok lm)
    (hS : Equiv.Whole.StartLinkWf.Shape m) :
    ∃ (f : FnId) (main start : Func), Start.mainOf? m = some (f, main) ∧
      Start.startFunc m.decls.size f main (Start.startOps m main) (Start.envGlobals m sc) =
        some start ∧
      Equiv.Whole.StartLinkWf.Ext m lm ∧ Start.startFn lm = m.funcs.size ∧
      lm.funcs[Start.startFn lm]? = some start ∧
      lm.decls = m.decls ++ ((Start.startOps m main).map Start.startDecl).toArray := by
  obtain ⟨f, main, start, hm, hs, rfl⟩ := link_spec h
  refine ⟨f, main, start, hm, hs, ?_, ?_, ?_, ?_⟩
  · rw [Equiv.Whole.StartLinkWf.linkWith_eq hS]; exact Equiv.Whole.StartLinkWf.LExt.ext
  · simp [Start.startFn, Start.linkWith]
  · simp [Start.startFn, Start.linkWith]
  · simp [Start.linkWith]

/-- `linkExt` under `place_step_stmt`'s premises (`InF4`, `CorrP`, the link): `Shape m` from
`StartLinkWf.shape_of_F6fr` (StartLinkWfProof). -/
theorem linkExt_of_F4 {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (h : Start.link m = .ok lm) :
    ∃ (f : FnId) (main start : Func), Start.mainOf? m = some (f, main) ∧
      Start.startFunc m.decls.size f main (Start.startOps m main) (Start.envGlobals m) =
        some start ∧
      Equiv.Whole.StartLinkWf.Ext m lm ∧ Start.startFn lm = m.funcs.size ∧
      lm.funcs[Start.startFn lm]? = some start ∧
      lm.decls = m.decls ++ ((Start.startOps m main).map Start.startDecl).toArray :=
  linkExt h (Equiv.Whole.StartLinkWf.shape_of_F6fr hp.inF5.inF6.inF6fr hc.1)

/-! ## The statements (a)-(c) -/

/-- (a) at every reachable linked configuration (`place_step_stmt`'s premises). A `Prop`;
nothing assumes it. -/
def linkedWf_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m → Start.link m = .ok lm →
    ∀ xL : MCfg,
      ReachL lm (Start.startFn lm) (pure []) (withStart (startOf m lm file) o) xL →
      LinkedWf xL

/-- (b) at every reachable linked configuration. A `Prop`; nothing assumes it. -/
def linkedShape_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m → Start.link m = .ok lm →
    ∀ xL : MCfg,
      ReachL lm (Start.startFn lm) (pure []) (withStart (startOf m lm file) o) xL →
      LinkedShape lm xL

/-- (c) at every reachable linked configuration. A `Prop`; nothing assumes it. -/
def linkedStack_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m → Start.link m = .ok lm →
    ∀ xL : MCfg,
      ReachL lm (Start.startFn lm) (pure []) (withStart (startOf m lm file) o) xL →
      LinkedStack xL

/-- **The linked run's reach invariant at every reachable linked configuration**, under
`place_step_stmt`'s premises (the same binders, in the same order). `blocks_step_of_inv`
(StartLinkPlaceBlocks) assumes it. A `Prop`; nothing assumes it here. -/
def linkedReachInv_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.CorrP p m → Start.link m = .ok lm →
    ∀ xL : MCfg,
      ReachL lm (Start.startFn lm) (pure []) (withStart (startOf m lm file) o) xL →
      LinkedReachInv lm xL

/-- The three pieces give the invariant (bookkeeping only). -/
theorem linkedReachInv_of_pieces (hW : linkedWf_stmt) (hS : linkedShape_stmt)
    (hK : linkedStack_stmt) : linkedReachInv_stmt :=
  fun p m lm file o h1 h2 h3 xL hx =>
    ⟨hW p m lm file o h1 h2 h3 xL hx, hS p m lm file o h1 h2 h3 xL hx,
      hK p m lm file o h1 h2 h3 xL hx⟩

end Equiv.Whole.StartLinkRel
