import Equiv.Whole.StartLinkRelCtlStep
import Equiv.Whole.StartLinkOrc
import Equiv.Whole.StartLinkPrologue
/-!
# StartLink R, ctl arm: the per-instruction arms

The `.ctl` arm of `stepSim_stmt` (StartLinkRel.lean) works on the unlinked run of `main` at
`o` (address-free form; formerly `orcPrime`). Its operand steps (`rr_opdEval_np`, `rr_instBody_gep`,
StartLinkRelCtlStep.lean:396/505) need every value in the unlinked registers to carry
provenance at the top (`TopNP`, StartLinkRelCtlStep.lean:372). F4 has no `inttoptr`, so a
`.noprov` pointer never arises. The reach lemma would come from `InvOwn4`
(`invOwn4_stmt`, UBFreeOracleIndepARoute.lean:159, still open), so here it is a **named
internal premise**, `TopNPReachU_stmt`. It is on the assembly's modulo list and is not
proved in this file.
-/
open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLinkRelCtlStep (TopNP)
namespace Equiv.Whole.StartLinkRelCtlArms
set_option autoImplicit false

/-- The unlinked oracle of the step simulation (as `StartLinkStepMem.oU`): `o` itself in the
address-free form. -/
abbrev oU (_m _lm : Module) (_file : String) (o : Orc) : Orc := o

/-- No value at the top of a reached frame is a pointer without provenance. For a function
frame this covers every register of its environment. For an environment frame it covers
every argument. -/
def FrameNP : CallFrame → Prop
  | .fn fr => ∀ (l : Nat) (v : Val), fr.env[l]? = some v → TopNP v
  | .env e => ∀ v ∈ e.args, TopNP v

/-- **`TopNPReachU_stmt`** (named internal premise; the ctl arm's
`hnp`): at every configuration that `main`'s unlinked run at `o` reaches, the running
frame is `FrameNP`. There is no `inttoptr` and no `.noprov` source. `InvOwn4` owns the run
(`invOwn4_stmt`, UBFreeOracleIndepARoute.lean:159, open). -/
def TopNPReachU_stmt (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc) : Prop :=
  ∀ (xU : MCfg) (cf : CallFrame) (st : List CallFrame),
    ReachL m f args (oU m lm file o) xU → xU.1 = .exec cf st → FrameNP cf

/-- The ctl arm's register form of `TopNPReachU_stmt`. -/
theorem topNP_env {m lm : Module} {file : String} {f : FnId} {args : M (List Val)} {o : Orc}
    (h : TopNPReachU_stmt m lm file f args o) {xU : MCfg} {fr : FnFrame} {st : List CallFrame}
    (hr : ReachL m f args (oU m lm file o) xU) (hx : xU.1 = .exec (.fn fr) st) :
    ∀ (l : Nat) (v : Val), fr.env[l]? = some v → TopNP v :=
  h xU _ st hr hx

/-- The env-arm form (no `.noprov` argument at a reached `free`). -/
theorem topNP_args {m lm : Module} {file : String} {f : FnId} {args : M (List Val)} {o : Orc}
    (h : TopNPReachU_stmt m lm file f args o) {xU : MCfg} {e : EnvFrame} {st : List CallFrame}
    (hr : ReachL m f args (oU m lm file o) xU) (hx : xU.1 = .exec (.env e) st) :
    ∀ v ∈ e.args, TopNP v :=
  h xU _ st hr hx

/-! ## The machine step of a function frame under the renaming -/

section
open StartLinkRelCtlStep

/-- Two step results related under the renaming: a frame renamed, a result renamed, or a call
(`CallRel`) with the suspended frame renamed. -/
def SR (c : Cut) : StepRes → StepRes → Prop
  | .inl cf, .inl cf' => cf' = renCallFrame c.ren cf
  | .inr (.inl r), .inr (.inl r') => r' = renRet c.ren r
  | .inr (.inr (tgt, cf)), .inr (.inr (tgt', cf')) =>
    CallRel c.ren tgt tgt' ∧ cf' = renCallFrame c.ren cf
  | _, _ => False

theorem machineT_fn (m : Module) (o : Orc) (fr : FnFrame) (st : List CallFrame) (s : St) :
    machineT {} m o (.exec (.fn fr) st, s) =
      (letI : Who := Who.main
       route <$> ((execK st <$> (fnStep {} m fr : M StepRes)).run o s)) := rfl

theorem T_map_div {E α β : Type} (f : α → β) (d : Str E) : f <$> (T.div d : T E α) = T.div d :=
  rfl

/-- **The step simulation at a function frame from `RRAt` of `fnStep`**: a related step result
gives `StepSim`'s three conclusions (the stack moves along `StackRel`). -/
theorem stepSim_of_RRAt {m lm : Module} {oU oL : Orc} {I : SInv} {c : Cut} {k : Off} {δ : Nat}
    {Z : List (BlockId × Nat)} {startFn : FnId} {sf fr : FnFrame}
    {st stL : List CallFrame} {sU sL : St}
    (hst : StackRel c.ren sf st stL)
    (h : letI : Who := Who.main
      RRAt I c k δ startFn oU oL (SR c) (fnStep {} m fr : M StepRes)
        (fnStep {} lm (renFnFrame c.ren fr)) Z sU sL) :
    (∀ l yU, machineT {} m oU (.exec (.fn fr) st, sU) = .ret l (.inl yU) →
      ∃ Z' yL, machineT {} lm oL (.exec (.fn (renFnFrame c.ren fr)) stL, sL) =
        .ret l (.inl yL) ∧ Rel c k δ Z' startFn sf yU yL) ∧
    (∀ l r, machineT {} m oU (.exec (.fn fr) st, sU) = .ret l (.inr r) →
      ∃ r', machineT {} lm oL (.exec (.fn (renFnFrame c.ren fr)) stL, sL) = .ret l (.inr r') ∧
        r'.1 = r.1.map (renRet c.ren)) ∧
    (∀ d, machineT {} m oU (.exec (.fn fr) st, sU) = .div d →
      machineT {} lm oL (.exec (.fn (renFnFrame c.ren fr)) stL, sL) = .div d) := by
  letI : Who := Who.main
  obtain ⟨hR, hD⟩ := h
  obtain ⟨pre, rfl, rfl⟩ := hst
  refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
  · rw [machineT_fn, SemM.run_map] at hy
    cases hrun : (fnStep {} m fr : M StepRes).run oU sU with
    | div d => rw [hrun] at hy; cases hy
    | ret l0 p =>
      obtain ⟨r, t⟩ := p
      rw [hrun, T.map_ret, T.map_ret] at hy
      obtain ⟨Z', r', t', hL, hrel, hs, _⟩ := hR l0 r t hrun
      refine ⟨Z', ?_⟩
      rw [machineT_fn, SemM.run_map, hL, T.map_ret, T.map_ret]
      cases r with
      | error e => cases hy
      | ok a =>
        cases r' with
        | error e => exact hrel.elim
        | ok b =>
          simp only [ExRel] at hrel
          rcases a with cf | r | ⟨tgt, cf⟩ <;> rcases b with cf' | r' | ⟨tgt', cf'⟩ <;>
            simp only [SR] at hrel <;> (try exact hrel.elim) <;> cases hy
          · subst hrel
            exact ⟨_, rfl, ⟨hs, rfl, pre, rfl, rfl⟩⟩
          · subst hrel
            exact ⟨_, rfl, ⟨hs, rfl, pre, rfl, rfl⟩⟩
          · obtain ⟨hc, rfl⟩ := hrel
            exact ⟨_, rfl, ⟨hs, hc, cf :: pre, rfl, rfl⟩⟩
  · rw [machineT_fn, SemM.run_map] at hy
    cases hrun : (fnStep {} m fr : M StepRes).run oU sU with
    | div d => rw [hrun] at hy; cases hy
    | ret l0 p =>
      obtain ⟨r0, t⟩ := p
      rw [hrun, T.map_ret, T.map_ret] at hy
      obtain ⟨Z', r', t', hL, hrel, hs, _⟩ := hR l0 r0 t hrun
      rw [machineT_fn, SemM.run_map, hL, T.map_ret, T.map_ret]
      cases r0 with
      | ok a => rcases a with cf | r | ⟨tgt, cf⟩ <;> cases hy
      | error e =>
        cases r' with
        | ok b => exact hrel.elim
        | error e' =>
          simp only [ExRel] at hrel
          subst hrel
          cases hy
          exact ⟨_, rfl, rfl⟩
  · rw [machineT_fn, SemM.run_map] at hy
    cases hrun : (fnStep {} m fr : M StepRes).run oU sU with
    | ret l0 p => rw [hrun, T.map_ret, T.map_ret] at hy; cases hy
    | div d0 =>
      rw [hrun] at hy
      cases hy
      rw [machineT_fn, SemM.run_map, hD _ hrun]
      rfl

end

/-! ## The `.ctl` instruction and terminator arms -/

open Equiv.Whole.StartLinkRelCtlStep (TopNP instBody VR rr_instBody rr_instBody_gep rr_takeJump rr_asCond opdL4_of_opdL)
section
variable [Who] {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

theorem fnStep_inst {cfg : SemCfg} {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {i : Inst}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hc : ∀ c, i ≠ .call c)
    (ha : ∀ t cw count al sd, i ≠ .alloca t cw count al sd) :
    (fnStep cfg m fr : M StepRes) =
      (fun v => .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })) <$>
        instBody cfg m fn fr.blk fr.env i := by
  cases i with
  | call c => exact absurd rfl (hc c)
  | alloca t cw count al sd => exact absurd rfl (ha t cw count al sd)
  | _ => simp [fnStep, func?_of hf, block?_of hb, hi, instBody]

/-- **`fnStep` at a non-call, non-memory instruction under the renaming.** -/
theorem rr_fnStep_inst {m lm : Module} (hext : StartLinkWf.Ext m lm) {fr : FnFrame} {fn : Func}
    {b : Block} {i : Inst} (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hc : instCls i = .ctl)
    (hbody : RR I c k δ startFn oU oL (VR c) (instBody {} m fn fr.blk fr.env i)
      (instBody {} lm fn fr.blk (fr.env.map (renVal c.ren)) i)) :
    RR I c k δ startFn oU oL (SR c) (fnStep {} m fr : M StepRes)
      (fnStep {} lm (renFnFrame c.ren fr)) := by
  have hcall : ∀ cc, i ≠ .call cc := by
    intro cc h; subst h; revert hc; simp only [instCls]; split <;> simp
  have hal : ∀ t cw count al sd, i ≠ .alloca t cw count al sd := by
    intro t cw count al sd h; subst h; simp [instCls] at hc
  have hfL : lm.funcs[(renFnFrame c.ren fr).fn]? = some fn := hext.f _ _ hf
  rw [fnStep_inst hf hb hi hcall hal, fnStep_inst (fr := renFnFrame c.ren fr) hfL hb hi hcall hal]
  refine RR.map hbody fun v v' hv => ?_
  simp only [VR] at hv; subst hv
  simp [SR, renCallFrame, renFnFrame, Array.map_push]

theorem fnStep_term {cfg : SemCfg} {m : Module} {fr : FnFrame} {fn : Func} {b : Block}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) :
    (fnStep cfg m fr : M StepRes) = (match b.term with
    | .br j => do return .inl (← takeJump fn fr fr.env [] [] j)
    | .condBr cc t e => do
      let cv ← (← cc.eval fr.env).asCond 1 "br on poison"
      return .inl (← takeJump fn fr fr.env [] [] (if cv == 1#1 then t else e))
    | .switch w cc dflt cases => do
      let cv ← (← cc.eval fr.env).asCond w "switch on poison"
      let j := ((cases.find? (·.1 == cv)).map (·.2)).getD dflt
      return .inl (← takeJump fn fr fr.env [] [] j)
    | .unreachable => ub "unreachable"
    | _ => fnStep cfg m fr) := by
  cases h : b.term <;> simp [fnStep, func?_of hf, block?_of hb, hi, h]

/-- The jumps of an F4 terminator, with their operands (`opdG` the globals premise). -/
def termJumps : Term → List Jump
  | .br j => [j]
  | .condBr _ t e => [t, e]
  | .switch _ _ d cs => d :: cs.map (·.2)
  | _ => []

theorem rr_jumpRes (fn : Func) (fr : FnFrame) (j : Jump)
    (hj : ∀ o ∈ j.args, Equiv.Corr.opdL4 o = true ∧ opdG c.g o = true) :
    RR I c k δ startFn oU oL (SR c)
      (do return (.inl (← takeJump fn fr fr.env [] [] j) : StepRes) : M StepRes)
      (do return .inl (← takeJump fn (renFnFrame c.ren fr) (renFnFrame c.ren fr).env [] [] j)) :=
  RR.bind (rr_takeJump fn fr rfl j hj) fun x y hxy => RR.pure (by subst hxy; simp [SR])

/-- **`fnStep` at a jump terminator under the renaming** (`br`, `condBr`, `switch`,
`unreachable`; Step.lean:1185-1194). -/
theorem rr_fnStep_jump {m lm : Module} (hext : StartLinkWf.Ext m lm) {fr : FnFrame} {fn : Func}
    {b : Block} (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) (h4 : Equiv.Corr.termL4 b.term = true)
    (hj : ∀ (t : Term), t = b.term → (∀ cc, t ≠ .ret cc) →
      ∀ j ∈ termJumps t, ∀ o ∈ j.args, opdG c.g o = true)
    (hnr : ∀ cc, b.term ≠ .ret cc) :
    RR I c k δ startFn oU oL (SR c) (fnStep {} m fr : M StepRes)
      (fnStep {} lm (renFnFrame c.ren fr)) := by
  have hfL : lm.funcs[(renFnFrame c.ren fr).fn]? = some fn := hext.f _ _ hf
  have hρ : (renFnFrame c.ren fr).env = fr.env.map (renVal c.ren) := rfl
  have hG := hj b.term rfl hnr
  rw [fnStep_term hf hb hi, fnStep_term (fr := renFnFrame c.ren fr) hfL hb hi]
  have TJ : ∀ j ∈ termJumps b.term, Equiv.Corr.jumpL4 j = true →
      RR I c k δ startFn oU oL (SR c)
        (do return (.inl (← takeJump fn fr fr.env [] [] j) : StepRes) : M StepRes)
        (do return .inl (← takeJump fn (renFnFrame c.ren fr) (renFnFrame c.ren fr).env [] [] j)) :=
    fun j hjm h4j => rr_jumpRes fn fr j fun o ho => ⟨List.all_eq_true.mp h4j o ho, hG j hjm o ho⟩
  cases hterm : b.term with
  | br j =>
    rw [hterm] at h4 TJ
    exact TJ j (by simp [termJumps]) h4
  | condBr cc t e =>
    rw [hterm] at h4 TJ
    simp only [Equiv.Corr.termL4, Bool.and_eq_true] at h4
    obtain ⟨⟨hcc, ht⟩, he⟩ := h4
    obtain ⟨hc4, hcG⟩ := opdL4_of_opdL cc hcc
    refine RR.bind (Equiv.Whole.StartLinkRel.rr_opdEval hρ cc hc4 (hcG c.g)) fun v v' hv => ?_
    subst hv
    refine RR.bind (rr_asCond 1 _ v) fun x y hxy => ?_
    subst hxy
    split
    · exact TJ t (by simp [termJumps]) ht
    · exact TJ e (by simp [termJumps]) he
  | switch w cc d cs =>
    rw [hterm] at h4 TJ
    simp only [Equiv.Corr.termL4, Bool.and_eq_true, List.all_eq_true] at h4
    obtain ⟨⟨hcc, hd⟩, hcs⟩ := h4
    obtain ⟨hc4, hcG⟩ := opdL4_of_opdL cc hcc
    refine RR.bind (Equiv.Whole.StartLinkRel.rr_opdEval hρ cc hc4 (hcG c.g)) fun v v' hv => ?_
    subst hv
    refine RR.bind (rr_asCond w _ v) fun x y hxy => ?_
    subst hxy
    cases hfd : cs.find? (·.1 == y) with
    | none => simp only [Option.map_none, Option.getD_none]; exact TJ d (by simp [termJumps]) hd
    | some p =>
      simp only [Option.map_some, Option.getD_some]
      have hp := List.mem_of_find?_eq_some hfd
      exact TJ p.2 (by simp only [termJumps, List.mem_cons, List.mem_map]; exact .inr ⟨p, hp, rfl⟩)
        (hcs p hp)
  | unreachable => exact RR.throw _
  | ret o => exact absurd hterm (hnr o)
  | _ => rw [hterm] at h4; simp [Equiv.Corr.termL4] at h4

end

/-! ## The `ret` terminator arm

A plain F4 function (no parameter or return attribute, not variadic) leaves by `applyPoison {}` of
the value (`polP`, kept by the renaming: `polP_ren`), then the frame pop (`MemRen.popFrame_ren`)
and the activation pop (`StRen.popAct`). The pops need the unlinked state to have a memory frame,
an active function and an activation (`RetOk`); the instance supplies it at a reached function
frame. -/

section
variable {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- `RRAt.bind` with a different side invariant after the first computation. -/
theorem RRAt.bindI {I1 I2 : SInv} {α β γ ε : Type} {Rv : α → β → Prop} {Rw : γ → ε → Prop}
    {x : M α} {y : M β} {f : α → M γ} {g : β → M ε} {Z : List (BlockId × Nat)}
    {sU sL : St}
    (hx : RRAt I1 c k δ startFn oU oL Rv x y Z sU sL)
    (hf : ∀ a b Z' t t', Rv a b → StRen c k δ Z' startFn t t' → I1 Z' t t' →
      RRAt I2 c k δ startFn oU oL Rw (f a) (g b) Z' t t')
    (herr : ∀ Z' t t', StRen c k δ Z' startFn t t' → I1 Z' t t' → I2 Z' t t') :
    RRAt I2 c k δ startFn oU oL Rw (x >>= f) (y >>= g) Z sU sL := by
  constructor
  · intro l r t h
    cases hxr : x.run oU sU with
    | div d => rw [SemM.run_bind_div hxr] at h; cases h
    | ret l1 p =>
      obtain ⟨r1, t1⟩ := p
      obtain ⟨Z1, r1', t1', hy, hR, hs1, hI1⟩ := hx.1 l1 r1 t1 hxr
      cases r1 with
      | error e =>
        cases r1' with
        | ok _ => exact hR.elim
        | error e' =>
          rw [SemM.run_bind_error hxr] at h; cases h
          exact ⟨Z1, _, _, SemM.run_bind_error hy, hR, hs1, herr _ _ _ hs1 hI1⟩
      | ok a =>
        cases r1' with
        | error _ => exact hR.elim
        | ok b =>
          rw [SemM.run_bind_ok hxr] at h
          obtain ⟨l2, h2, rfl⟩ := T.prepend_eq_ret h
          obtain ⟨Z2, r2, t2, hg, hR2, hs2, hI2⟩ := (hf a b Z1 t1 t1' hR hs1 hI1).1 l2 r t h2
          exact ⟨Z2, r2, t2, by rw [SemM.run_bind_ok hy, hg]; rfl, hR2, hs2, hI2⟩
  · intro d h
    cases hxr : x.run oU sU with
    | div d0 =>
      rw [SemM.run_bind_div hxr] at h; cases h
      exact SemM.run_bind_div (hx.2 _ hxr)
    | ret l1 p =>
      obtain ⟨r1, t1⟩ := p
      obtain ⟨Z1, r1', t1', hy, hR, hs1, hI1⟩ := hx.1 l1 r1 t1 hxr
      cases r1 with
      | error e => rw [SemM.run_bind_error hxr] at h; cases h
      | ok a =>
        cases r1' with
        | error _ => exact hR.elim
        | ok b =>
          rw [SemM.run_bind_ok hxr] at h
          obtain ⟨d', h2, rfl⟩ := T_prepend_eq_div h
          rw [SemM.run_bind_ok hy, (hf a b Z1 t1 t1' hR hs1 hI1).2 d' h2]; rfl

/-- Two quiet runs (no event, state kept) with related results. -/
theorem RRAt.of_run {α β : Type} {Rv : α → β → Prop} {x : M α} {y : M β} {a : α} {b : β}
    {Z : List (BlockId × Nat)} {sU sL : St}
    (hx : x.run oU sU = .ret [] (.ok a, sU)) (hy : y.run oL sL = .ret [] (.ok b, sL))
    (h : Rv a b) (hs : StRen c k δ Z startFn sU sL) (hI : I Z sU sL) :
    RRAt I c k δ startFn oU oL Rv x y Z sU sL := by
  refine ⟨fun l r t hr => ?_, fun d hd => ?_⟩
  · rw [hx] at hr; cases hr
    exact ⟨Z, _, _, hy, h, hs, hI⟩
  · rw [hx] at hd; cases hd

/-- `StRen` after popping one activation (`popFrame`'s `modify`) on both sides. -/
theorem StRen.popAct {Z : List (BlockId × Nat)} {sU sL : St}
    (h : StRen c k δ Z startFn sU sL) (ha : sU.active ≠ []) (hb : sU.acts ≠ []) :
    StRen c k δ Z startFn ((sU.setActive sU.active.tail).setActs sU.acts.tail)
      ((sL.setActive sL.active.tail).setActs sL.acts.tail) := by
  obtain ⟨sa, hsa⟩ := h.acts
  refine ⟨h.mem, h.zArgv, h.tickI, h.tickE, h.globals, h.funcs, h.decls, h.blocks, h.named, h.named_extra,
    h.optL, h.errnoU, h.errnoL, ?_, ?_, ?_, h.eh, h.atexit, h.nextAct, h.tagged, h.envHeld,
    h.envKept, h.deferWhy, h.spawned, h.os⟩
  · show sL.active.tail = sU.active.tail ++ [startFn]
    rw [h.active]; cases hU : sU.active with
    | nil => exact absurd hU ha
    | cons _ _ => rfl
  · refine ⟨sa, ?_⟩
    show sL.acts.tail = sU.acts.tail.map (renAct c.ren) ++ [sa]
    rw [hsa]; cases hU : sU.acts with
    | nil => exact absurd hU hb
    | cons _ _ => rfl
  · intro a ha'
    exact h.mark_ge a (List.mem_of_mem_tail ha')
end


section
open Equiv.Whole.StartLinkPrologue (leafP polP)
variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

theorem addr?_isSome_ren (h : MemRen ren δ extra Z mU mL) (p : PPtr) :
    ((renPPtr ren p).addr? mL).isSome = (p.addr? mU).isSome := by
  cases p with
  | val q =>
    simp only [renPPtr, PPtr.addr?_val, Mem.addrOf, renPtr]
    rcases h.meta_rel q.blk with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, _⟩ <;> simp [h1, h2]
  | noprov a r s st => rfl
  | poison => rfl

theorem leafP_ren (h : MemRen ren δ extra Z mU mL) (v : Val) :
    leafP mL (renVal ren v) = renVal ren (leafP mU v) := by
  cases v with
  | ptr p =>
    simp only [renVal_ptr, leafP, addr?_isSome_ren h p]
    split <;> simp [renPPtr]
  | int => simp [leafP]
  | byte => simp [leafP]
  | vec => simp [leafP]
  | agg => simp [leafP]
  | unit => simp [leafP]

theorem polP_ren (h : MemRen ren δ extra Z mU mL) (v : Val) :
    polP mL (renVal ren v) = renVal ren (polP mU v) := by
  cases v with
  | vec vs => simp [polP, List.map_map, Function.comp_def, leafP_ren h]
  | ptr p => simpa [polP] using leafP_ren h (.ptr p)
  | int => simp [polP, leafP]
  | byte => simp [polP, leafP]
  | agg => simp [polP, leafP]
  | unit => simp [polP, leafP]
end

section
variable [Who] {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- `popFrame`'s activation pop. -/
def popActs (s : St) : St := (s.setActive s.active.tail).setActs s.acts.tail

/-- **`leave` with a value from a plain F4 function**: no parameter or return attribute, not
variadic; the outer claim is never raised (`Func.outerWhy?_isSome`). -/
theorem leave_plain {fn : Func} {ρ : Env} {v : Val} (hva : fn.ty.varargs = false)
    (hpa : fn.paramAttrs.all (· == {}) = true) (hra : fn.retAttrs = {}) :
    (leave fn ρ (.ret v) : M StepRes) =
      if fn.attrs.noreturn then ub "return from a noreturn function"
      else (memWrite Mem.popFrame >>= fun _ => modify popActs >>= fun _ =>
        pure (.inr (.inl (.ret v)))) := by
  have hw : (fn.outerWhy? ρ v).isSome = false := by
    rw [Func.outerWhy?_isSome, Equiv.Sim.L.retViol_plain _ _ hpa, hra]; rfl
  rw [leave_eq, leaveU_ret_eq fn ρ v hva]
  split
  · simp [ub]
  · simp only [Equiv.Sim.L.exitParams_plain _ _ hpa, Equiv.Sim.L.capRestr_plain _ hpa, hw,
      Bool.false_and, Bool.false_eq_true, ite_false, pure_bind, popFrame_mem, bind_assoc]
    rfl

/-- The side condition of a `ret` under the renaming: the unlinked state has a memory frame, an
active function and an activation to pop. -/
def RetOk : SInv := fun _ sU _ => sU.mem.frames ≠ [] ∧ sU.active ≠ [] ∧ sU.acts ≠ []

omit [Who] in
/-- **The frame pop and the result under the renaming.** -/
theorem rrAt_popRet {Z : List (BlockId × Nat)} {sU sL : St} (r : Ret)
    (hs : StRen c k δ Z startFn sU sL) (hok : RetOk Z sU sL) :
    RRAt SInv.top c k δ startFn oU oL (SR c)
      (memWrite Mem.popFrame >>= fun _ => modify popActs >>= fun _ =>
        (pure (.inr (.inl r)) : M StepRes))
      (memWrite Mem.popFrame >>= fun _ => modify popActs >>= fun _ =>
        pure (.inr (.inl (renRet c.ren r)))) Z sU sL := by
  obtain ⟨hfr, ha, hb⟩ := hok
  have hp := hs.mem.popFrame_ren hfr
  refine ⟨fun l res t hx => ?_, fun d hx => ?_⟩
  · rw [SemM.run_bind, run_memWrite] at hx
    rw [SemM.run_bind, run_memWrite]
    cases hU : sU.mem.popFrame with
    | error e =>
      rw [hU] at hx hp
      cases hL : sL.mem.popFrame with
      | ok _ => rw [hL] at hp; exact hp.elim
      | error e' =>
        rw [hL] at hp
        simp only [T.ret_bind, T.prepend_nil] at hx ⊢
        cases hx
        exact ⟨Z, _, _, rfl, hp, hs, trivial⟩
    | ok mU =>
      rw [hU] at hx hp
      cases hL : sL.mem.popFrame with
      | error _ => rw [hL] at hp; exact hp.elim
      | ok mL =>
        rw [hL] at hp
        simp only [T.ret_bind, T.prepend_nil, SemM.run_bind, run_modify, SemM.run_pure] at hx ⊢
        cases hx
        refine ⟨Z, _, _, rfl, rfl, ?_, trivial⟩
        exact StRen.popAct (hs.setMem hp fun _ h => h) (by simpa using ha) (by simpa using hb)
  · rw [SemM.run_bind, run_memWrite] at hx
    split at hx
    · simp only [T.ret_bind, T.prepend_nil, SemM.run_bind, run_modify, SemM.run_pure] at hx
      cases hx
    · simp at hx
end


section
variable [Who] {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}
open Equiv.Whole.StartLinkPrologue (polP checkAttrs_empty run_applyPoison_empty)

theorem fnStep_ret {cfg : SemCfg} {m : Module} {fr : FnFrame} {fn : Func} {b : Block}
    {oo : Option Opd} (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) (ht : b.term = .ret oo) :
    (fnStep cfg m fr : M StepRes) = (match oo with
    | none => leave fn fr.env (.ret .unit)
    | some o => do
      let v ← checkAttrs s!"return value of @{fn.name}" fn.retAttrs (← o.eval fr.env)
      leave fn fr.env (.ret v)) := by
  cases oo <;> simp [fnStep, func?_of hf, block?_of hb, hi, ht]

/-- **`leave` of related values from a plain function under the renaming**, at a state with a
frame and an activation to pop (`RetOk`). -/
theorem rrAt_leave_plain {fn : Func} {ρ ρ' : Env} {v : Val} (hva : fn.ty.varargs = false)
    (hpa : fn.paramAttrs.all (· == {}) = true) (hra : fn.retAttrs = {})
    {Z : List (BlockId × Nat)} {sU sL : St}
    (hs : StRen c k δ Z startFn sU sL) (hok : RetOk Z sU sL) :
    RRAt SInv.top c k δ startFn oU oL (SR c) (leave fn ρ (.ret v) : M StepRes)
      (leave fn ρ' (.ret (renVal c.ren v))) Z sU sL := by
  rw [leave_plain hva hpa hra, leave_plain hva hpa hra]
  split
  · exact RRAt.throw _ hs trivial
  · exact rrAt_popRet (.ret v) hs hok

/-- **`fnStep` at a `ret` terminator under the renaming** (Step.lean:1195-1200), at a state with a
frame and an activation to pop (`RetOk`). The returned value passes `applyPoison {}` (`polP`) on
both sides, which the renaming keeps (`polP_ren`). -/
theorem rrAt_fnStep_ret {m lm : Module} (hext : StartLinkWf.Ext m lm) {fr : FnFrame} {fn : Func}
    {b : Block} {oo : Option Opd} (hf : m.funcs[fr.fn]? = some fn)
    (hb : fn.blocks[fr.blk]? = some b) (hi : b.insts[fr.pc]? = none) (ht : b.term = .ret oo)
    (h4 : Equiv.Corr.termL4 b.term = true) (hG : ∀ o, oo = some o → opdG c.g o = true)
    (hva : fn.ty.varargs = false) (hpa : fn.paramAttrs.all (· == {}) = true)
    (hra : fn.retAttrs = {}) {Z : List (BlockId × Nat)} {sU sL : St}
    (hs : StRen c k δ Z startFn sU sL) (hok : RetOk Z sU sL) :
    RRAt SInv.top c k δ startFn oU oL (SR c) (fnStep {} m fr : M StepRes)
      (fnStep {} lm (renFnFrame c.ren fr)) Z sU sL := by
  have hfL : lm.funcs[(renFnFrame c.ren fr).fn]? = some fn := hext.f _ _ hf
  have hρ : (renFnFrame c.ren fr).env = fr.env.map (renVal c.ren) := rfl
  rw [fnStep_ret hf hb hi ht, fnStep_ret (fr := renFnFrame c.ren fr) hfL hb hi ht]
  cases oo with
  | none =>
    have := rrAt_leave_plain (c := c) (oU := oU) (oL := oL) (ρ := fr.env)
      (ρ' := (renFnFrame c.ren fr).env) (v := .unit) hva hpa hra hs hok
    simpa using this
  | some o =>
    rw [ht] at h4
    simp only [Equiv.Corr.termL4] at h4
    simp only [hra, checkAttrs_empty]
    refine RRAt.bindI (I1 := RetOk)
      (Equiv.Whole.StartLinkRel.rr_opdEval hρ o h4 (hG o rfl) Z sU sL hs hok)
      (fun v v' Z1 t t' hv hs1 hok1 => ?_) (fun _ _ _ _ _ => trivial)
    subst hv
    refine RRAt.bindI (I1 := RetOk) (Rv := fun a a' => a' = renVal c.ren a)
      (RRAt.of_run (run_applyPoison_empty t v) (run_applyPoison_empty t' _)
        (polP_ren hs1.mem v) hs1 hok1)
      (fun a a' Z2 t2 t2' ha hs2 hok2 => ?_) (fun _ _ _ _ _ => trivial)
    subst ha
    exact rrAt_leave_plain hva hpa hra hs2 hok2
end


end Equiv.Whole.StartLinkRelCtlArms
