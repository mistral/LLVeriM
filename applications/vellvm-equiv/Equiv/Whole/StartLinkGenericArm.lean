import Equiv.Whole.StartLinkRelCtlArms

/-!
# The generic `fnStep` arm of `load`/`store` under the renaming (shared by QLoad and QStore)

With address-free `MemRen`, the `load` arm and the `store` arm both run `fnStep`'s
plain-instruction branch (Step.lean:1178-1183, `StartLinkRelCtlStep.instBody`). This module proves
the part they share:

* `rrAt_fnStep_inst`: `fnStep` at a non-call, non-`alloca` instruction is the frame update around
  `instBody` (`StartLinkRelCtlArms.fnStep_inst`), so a pinned `RRAt` of the two bodies (unlinked
  frame, renamed frame) gives `RRAt … (SR c)` of the two `fnStep`s, the form `stepSim_of_RRAt`
  consumes. `stepSim_of_body` composes the two: from `Rel` and the pinned bodies at `xU.2`/`xL.2`
  to `MemCase`'s three clauses.
* The fast path (`checkInstEffect`, Step.lean:1017-1046): on an `accessFree` state the plain
  `load`/`store` (`instL4`: not volatile, not atomic, `sp = {}`) checks nothing and passes no
  unread bytes, so `instBody` runs as `Inst.exec … []` (`instBody_load_run`, `instBody_store_run`),
  and `RRAt.instBody_load`/`RRAt.instBody_store` move a pinned `RRAt` from the `exec` bodies to the
  `instBody`s. `accessFree` on both sides is `StepMemProps.accessFree_pair`.

No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkGenericArm
open Equiv.Whole.StartLinkRelCtlStep (instBody VR)
open Equiv.Whole.StartLinkRelCtlArms (SR fnStep_inst)
set_option autoImplicit false

section
variable [Who]

/-! ## The fast path -/

/-- **A plain `load`'s body on an `accessFree` state** is `Inst.exec` with no unread bytes. -/
theorem instBody_load_run (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) (ρ : Env) (t : Ty)
    (p : Opd) (al : Nat) (md : ValMd) (sp : AccSpace) (o : Orc) (s : St)
    (hs : s.accessFree = true) :
    (instBody cfg m fn l ρ (.load t p al false md none sp)).run o s =
      (Inst.exec ρ (.load t p al false md none sp) [] cfg.fp
        (Inst.i2pSlice fn l (.load t p al false md none sp)) m.target : M Val).run o s := by
  simp only [instBody, checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?,
    pure_bind, bind_assoc]
  rw [SemM.run_bind_ok (run_get o s), T.prepend_nil]
  simp [hs]

/-- **A plain `store`'s body on an `accessFree` state** is `Inst.exec` with no unread bytes. -/
theorem instBody_store_run (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) (ρ : Env) (t : Ty)
    (v p : Opd) (al : Nat) (sp : AccSpace) (o : Orc) (s : St) (hs : s.accessFree = true) :
    (instBody cfg m fn l ρ (.store t v p al false none sp)).run o s =
      (Inst.exec ρ (.store t v p al false none sp) [] cfg.fp
        (Inst.i2pSlice fn l (.store t v p al false none sp)) m.target : M Val).run o s := by
  simp only [instBody, checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?,
    pure_bind, bind_assoc]
  rw [SemM.run_bind_ok (run_get o s), T.prepend_nil]
  simp [hs]

variable {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- **The `load` arm's fast path, pinned**: a pinned `RRAt` of the two `Inst.exec … []` bodies is
one of the two `instBody`s, at `accessFree` states. -/
theorem RRAt.instBody_load {mU mL : Module} {fn : Func} {l : Label} {ρU ρL : Env} {t : Ty}
    {p : Opd} {al : Nat} {md : ValMd} {sp : AccSpace} {Z : List (BlockId × Nat)} {sU sL : St}
    (hU : sU.accessFree = true) (hL : sL.accessFree = true)
    (h : RRAt I c k δ startFn oU oL (VR c)
      (Inst.exec ρU (.load t p al false md none sp) [] ({} : SemCfg).fp
        (Inst.i2pSlice fn l (.load t p al false md none sp)) mU.target : M Val)
      (Inst.exec ρL (.load t p al false md none sp) [] ({} : SemCfg).fp
        (Inst.i2pSlice fn l (.load t p al false md none sp)) mL.target : M Val) Z sU sL) :
    RRAt I c k δ startFn oU oL (VR c) (instBody {} mU fn l ρU (.load t p al false md none sp))
      (instBody {} mL fn l ρL (.load t p al false md none sp)) Z sU sL :=
  h.congr (instBody_load_run _ _ _ _ _ _ _ _ _ _ _ _ hU)
    (instBody_load_run _ _ _ _ _ _ _ _ _ _ _ _ hL)

/-- **The `store` arm's fast path, pinned** (as `RRAt.instBody_load`). -/
theorem RRAt.instBody_store {mU mL : Module} {fn : Func} {l : Label} {ρU ρL : Env} {t : Ty}
    {v p : Opd} {al : Nat} {sp : AccSpace} {Z : List (BlockId × Nat)} {sU sL : St}
    (hU : sU.accessFree = true) (hL : sL.accessFree = true)
    (h : RRAt I c k δ startFn oU oL (VR c)
      (Inst.exec ρU (.store t v p al false none sp) [] ({} : SemCfg).fp
        (Inst.i2pSlice fn l (.store t v p al false none sp)) mU.target : M Val)
      (Inst.exec ρL (.store t v p al false none sp) [] ({} : SemCfg).fp
        (Inst.i2pSlice fn l (.store t v p al false none sp)) mL.target : M Val) Z sU sL) :
    RRAt I c k δ startFn oU oL (VR c) (instBody {} mU fn l ρU (.store t v p al false none sp))
      (instBody {} mL fn l ρL (.store t v p al false none sp)) Z sU sL :=
  h.congr (instBody_store_run _ _ _ _ _ _ _ _ _ _ _ _ hU)
    (instBody_store_run _ _ _ _ _ _ _ _ _ _ _ _ hL)

/-! ## The frame step -/

omit [Who] in
/-- `RRAt` of a `map` (as `RR.map`, pinned). -/
theorem RRAt.map {α β γ ε : Type} {Rv : α → β → Prop} {Rw : γ → ε → Prop} {x : M α} {y : M β}
    {f : α → γ} {g : β → ε} {Z : List (BlockId × Nat)} {sU sL : St}
    (hx : RRAt I c k δ startFn oU oL Rv x y Z sU sL) (hfg : ∀ a b, Rv a b → Rw (f a) (g b)) :
    RRAt I c k δ startFn oU oL Rw (f <$> x) (g <$> y) Z sU sL := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact hx.bind fun a b _ _ _ h hs hI => RRAt.pure (hfg a b h) hs hI

/-- **`fnStep` at a `load`/`store` (any non-call, non-`alloca` instruction) under the renaming,
pinned**: the two frame steps are related by `SR c` when their `instBody`s are by `VR c`. -/
theorem rrAt_fnStep_inst {m lm : Module} (hext : StartLinkWf.Ext m lm) {fr : FnFrame} {fn : Func}
    {b : Block} {i : Inst} (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hcall : ∀ cc, i ≠ .call cc)
    (hal : ∀ t cw count al sd, i ≠ .alloca t cw count al sd) {Z : List (BlockId × Nat)}
    {sU sL : St}
    (hbody : RRAt I c k δ startFn oU oL (VR c) (instBody {} m fn fr.blk fr.env i)
      (instBody {} lm fn fr.blk (fr.env.map (renVal c.ren)) i) Z sU sL) :
    RRAt I c k δ startFn oU oL (SR c) (fnStep {} m fr : M StepRes)
      (fnStep {} lm (renFnFrame c.ren fr)) Z sU sL := by
  have hfL : lm.funcs[(renFnFrame c.ren fr).fn]? = some fn := hext.f _ _ hf
  rw [fnStep_inst hf hb hi hcall hal, fnStep_inst (fr := renFnFrame c.ren fr) hfL hb hi hcall hal]
  refine RRAt.map hbody fun v v' hv => ?_
  simp only [VR] at hv; subst hv
  simp [SR, renCallFrame, renFnFrame, Array.map_push]

end
/-- **A `load`/`store` arm from its pinned body** (the shape `MemCase`'s conclusion has): at
`Rel`-related configurations whose unlinked one runs the function frame `fr` at a non-call,
non-`alloca` instruction `i`, a pinned `RRAt` of the two `instBody`s at the two
states gives the three clauses of `StepSim`. -/
theorem stepSim_of_body {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}
    {m lm : Module} (hext : StartLinkWf.Ext m lm) {Z : List (BlockId × Nat)}
    {sf fr : FnFrame} {st : List CallFrame} {fn : Func} {b : Block} {i : Inst} {xU xL : MCfg}
    (hR : Rel c k δ Z startFn sf xU xL) (hx : xU.1 = .exec (.fn fr) st)
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hcall : ∀ cc, i ≠ .call cc)
    (hal : ∀ t cw count al sd, i ≠ .alloca t cw count al sd)
    (hbody : letI : Who := Who.main
      RRAt I c k δ startFn oU oL (VR c) (instBody {} m fn fr.blk fr.env i)
        (instBody {} lm fn fr.blk (fr.env.map (renVal c.ren)) i) Z xU.2 xL.2) :
    (∀ l yU, machineT {} m oU xU = .ret l (.inl yU) →
      ∃ Z' yL, machineT {} lm oL xL = .ret l (.inl yL) ∧ Rel c k δ Z' startFn sf yU yL) ∧
    (∀ l r, machineT {} m oU xU = .ret l (.inr r) →
      ∃ r', machineT {} lm oL xL = .ret l (.inr r') ∧ r'.1 = r.1.map (renRet c.ren)) ∧
    (∀ d, machineT {} m oU xU = .div d → machineT {} lm oL xL = .div d) := by
  letI : Who := Who.main
  obtain ⟨xUc, sU⟩ := xU
  obtain ⟨xLc, sL⟩ := xL
  obtain ⟨-, hcfg⟩ := hR
  change xUc = _ at hx
  subst hx
  cases xLc with
  | exec frL stL =>
    obtain ⟨rfl, hstk⟩ := hcfg
    exact Equiv.Whole.StartLinkRelCtlArms.stepSim_of_RRAt hstk
      (rrAt_fnStep_inst hext hf hb hi hcall hal hbody)
  | call _ _ => exact hcfg.elim
  | ret _ _ => exact hcfg.elim

end Equiv.Whole.StartLinkGenericArm
