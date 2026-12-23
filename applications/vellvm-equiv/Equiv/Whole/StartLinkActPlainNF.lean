import Equiv.Whole.StartLinkActPlainNFCall
import Equiv.Whole.StartLinkActPlainArms

/-!
# `StartActPlain_stmt`'s depth half: a function step and the `nofree` flags

For `StartLinkActPlain`.
`nf_fnStep_lm`: at the linked module `lm` of an F4 program, a function step that returns, from a
state with `PF`, keeps the `nofree` flags of the live activations (`NF`), except a return
(`.inr (.inl _)`), which drops the innermost one (`NFStep`).

The arms follow `pfArms_lm`'s `pfFnStep_of_block` over `BlockFree`, with `KeepsPNF v` (`PF` and
the flags at `v`, `StartLinkActPlainNFKit`) in place of `KeepsPF`:

* `call`: `keepsPNF_fnStep_call` (`StartLinkActPlainNFCall`); it returns a frame
  (`.inl`) or a suspension (`.inr (.inr _)`), never a return (`rets_notRet_call`).
* `alloca`, the generic instructions and the jumps keep the activations (`Fixes afProj`, and
  `checkInstEffect`/`checkCasWrite` do nothing on the fast path) and return a frame.
* `ret`: `leave` (`nfOk_leave`). `vaExit`, `exitParams` (under `PF` the head has no parameter
  shadow, so `finalizeInit` writes nothing) and the checks keep the activations; `popFrame` drops
  the head (`StartLinkActsUPieces.popFrame_ok`), so the flags become their tail.

The premises are `pfArms_lm`'s (`InF4`, `CorrP`, the link). No `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkActPlainNF

open Equiv.Ops
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.PlainActs (keepsPF_takeJump)
open Equiv.Whole.StartLinkAFL
open Equiv.Whole.StartLinkActPlainArms (pf_throw_bindL)

/-! ## Runs that return a value -/

/-- **Every run of `x` from a state with `P` that returns `a` ends in a state with `Q a`.** -/
def OkTo {α : Type} (P : St → Prop) (Q : α → St → Prop) (x : M α) : Prop :=
  ∀ o s l a s', P s → x.run o s = .ret l (.ok a, s') → Q a s'

theorem OkTo.bind {α β : Type} {P : St → Prop} {Q : α → St → Prop} {R : β → St → Prop}
    {x : M α} {f : α → M β} (hx : OkTo P Q x) (hf : ∀ a, OkTo (Q a) R (f a)) :
    OkTo P R (x >>= f) := by
  intro o s l b s' hP h
  rw [SemM.run_bind] at h
  cases hr : x.run o s with
  | div d => rw [hr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hr] at h
    cases r₁ with
    | error e =>
      simp only [T.ret_bind, T.pure_eq, T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at h
      cases h.2.1
    | ok a =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hf a o s₁ l₂ b s' (hx o s l₁ a s₁ hP hr) h₂

theorem OkTo.pure' {α : Type} {P : St → Prop} {Q : α → St → Prop} {a : α}
    (h : ∀ s, P s → Q a s) : OkTo P Q (pure a : M α) := by
  intro o s l b s' hP hr
  cases hr
  exact h s hP

theorem OkTo.throw' {α : Type} {P : St → Prop} {Q : α → St → Prop} (e : Outcome) :
    OkTo P Q (throw e : M α) := by
  intro o s l b s' _ hr
  cases hr

theorem OkTo.of_keeps {α : Type} {v : List Bool} {x : M α} (h : KeepsPNF v x) :
    OkTo (fun s => PNF v s = true) (fun _ s => PNF v s = true) x :=
  fun o s l a s' hP hr => h o s l (.ok a) s' hP hr

/-- A step that keeps `PNF w`, then the rest. -/
theorem OkTo.bind_keeps {α β : Type} {w : List Bool} {Q : β → St → Prop} {x : M α}
    {f : α → M β} (hx : KeepsPNF w x) (hf : ∀ a, OkTo (fun s => PNF w s = true) Q (f a)) :
    OkTo (fun s => PNF w s = true) Q (x >>= f) :=
  OkTo.bind (OkTo.of_keeps hx) hf

/-! ## `leave` -/

section Leave
variable [Who]

/-- **`popFrame` drops the innermost flag.** -/
theorem okTo_popFrame (v : List Bool) :
    OkTo (fun s => PNF v s = true) (fun _ s => PNF v.tail s = true) (popFrame : M Unit) := by
  intro o s l u s' hP hr
  obtain ⟨hp, hn⟩ := (PNF_iff v s).1 hP
  have h1 := keepsPF_popFrame o s l (.ok u) s' hp hr
  have h2 := (Equiv.Whole.StartLinkActsUPieces.popFrame_ok hr).1
  refine (PNF_iff _ _).2 ⟨h1, ?_⟩
  rw [← hn]
  simp only [NF, h2, List.map_tail]

theorem keepsPNF_finalizeInit {v : List Bool} (i : Nat) (x : Option Val) :
    KeepsPNF v (finalizeInit i x : M Unit) := by
  unfold finalizeInit
  refine FixesFrom.get_bind fun s hs => ?_
  cases ha : s.acts.head? with
  | none => exact FixesFrom.of_fixes (Fixes.pure' _)
  | some a =>
    have hp := plainB_of_PF (PF_of_PNF hs) (List.mem_of_head? ha)
    simp only [plainB, Bool.and_eq_true, List.isEmpty_iff] at hp
    simp only [hp.1.1, List.find?_nil]
    exact FixesFrom.of_fixes (Fixes.pure' _)

theorem keepsPNF_poisonRecorded {v : List Bool} (i : Nat) (a : ParamAttrs) (unwind : Bool)
    (x : Option Val) : KeepsPNF v (poisonRecorded i a unwind x : M Unit) := by
  unfold poisonRecorded poisonArg
  refine KeepsPNF.of_afProj ?_
  refine Fixes.bind (Fixes.afProj_of_nonHeap Fixes.get') fun _ => ?_
  split
  · exact Fixes.afProj_of_nonHeap (fixes_unsupported _)
  · refine Fixes.bind (Fixes.forIn_list fun _ _ => ?_) fun _ => Fixes.pure' _
    dsimp only
    af_fixes

/-- `pnf_steps` with the exit's writers. -/
local macro "pnf_leave" : tactic => `(tactic| repeat' (first
    | exact keepsPNF_poisonRecorded _ _ _ _
    | exact keepsPNF_finalizeInit _ _
    | with_reducible exact keepsPNF_checkEffect
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | with_reducible refine KeepsPNF.map ?_
    | (dsimp only; done)
    | (dsimp only)
    | split
    | (refine KeepsPNF.of_afProj ?_; af_fixes; done)))

theorem keepsPNF_exitParams {v : List Bool} (fin unwind : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), KeepsPNF v (exitParams fin unwind arg ps i : M Unit)
  | [], _ => FixesFrom.of_fixes (Fixes.pure' _)
  | a :: as, i => by
    have ih := keepsPNF_exitParams (v := v) fin unwind arg as (i + 1)
    unfold exitParams poisonParam
    pnf_leave
    all_goals exact ih

omit [Who] in
theorem keepsPNF_vaExit {v : List Bool} (fn : Func) : KeepsPNF v (vaExit fn : M Unit) := by
  unfold vaExit; pnf_steps

/-- **`leave` returns its result and drops the innermost flag.** -/
theorem nfOk_leave (v : List Bool) (fn : Func) (ρ : Env) (r : Ret) :
    OkTo (fun s => PNF v s = true) (fun a s => a = .inr (.inl r) ∧ PNF v.tail s = true)
      (leave fn ρ r : M StepRes) := by
  unfold leave
  refine OkTo.bind_keeps (keepsPNF_vaExit fn) fun _ => ?_
  have hend : ∀ (y : M Unit), KeepsPNF v.tail y →
      OkTo (fun s => PNF v.tail s = true)
        (fun a s => a = .inr (.inl r) ∧ PNF v.tail s = true)
        (y >>= fun _ => (pure (.inr (.inl r)) : M StepRes)) :=
    fun y hy => OkTo.bind_keeps hy fun _ => OkTo.pure' fun _ h => ⟨rfl, h⟩
  have hpop : ∀ (y : M Unit), KeepsPNF v.tail y →
      OkTo (fun s => PNF v s = true) (fun a s => a = .inr (.inl r) ∧ PNF v.tail s = true)
        ((popFrame : M Unit) >>= fun _ => y >>= fun _ => (pure (.inr (.inl r)) : M StepRes)) :=
    fun y hy => OkTo.bind (okTo_popFrame v) fun _ => hend y hy
  have hpop0 : OkTo (fun s => PNF v s = true)
      (fun a s => a = .inr (.inl r) ∧ PNF v.tail s = true)
      ((popFrame : M Unit) >>= fun _ => (pure (.inr (.inl r)) : M StepRes)) :=
    OkTo.bind (okTo_popFrame v) fun _ => OkTo.pure' fun _ h => ⟨rfl, h⟩
  cases r with
  | unwind e =>
    dsimp only
    have hbody : OkTo (fun s => PNF v s = true)
        (fun a s => a = .inr (.inl (Ret.unwind e)) ∧ PNF v.tail s = true)
        (do exitParams true true (fun x => ρ[x]?) fn.paramAttrs 0
            popFrame
            pure (Sum.inr (Sum.inl (Ret.unwind e))) : M StepRes) :=
      OkTo.bind_keeps (keepsPNF_exitParams _ _ _ _ _) fun _ => hpop0
    split
    · exact OkTo.bind (OkTo.throw' _) fun _ => hbody
    · exact hbody
  | ret w =>
    dsimp only
    have hcap : KeepsPNF v (if (capRestr fn.paramAttrs && w.argRooted) = true then (do
        let d ← get
        if d.retCaptured w = true then ub retCapturedWhy else pure ()) else pure () : M Unit) := by
      pnf_steps
    have hout : KeepsPNF v.tail (if (fn.outerWhy? ρ w).isSome = true then (do
        let d ← get
        if d.active.isEmpty = true then unsupported ((fn.outerWhy? ρ w).getD "") else pure ())
        else pure () : M Unit) := by
      pnf_steps
    have hbody := OkTo.bind_keeps (keepsPNF_exitParams (v := v) true false (fun x => ρ[x]?)
      fn.paramAttrs 0) fun _ => OkTo.bind_keeps hcap fun _ => hpop _ hout
    split
    · exact OkTo.bind (OkTo.throw' _) fun _ => hbody
    · exact hbody

end Leave

/-! ## The arms -/

/-- A step result that is not a return. -/
def NotRet : StepRes → Prop
  | .inr (.inl _) => False
  | _ => True

/-- **What `nf_fnStep_lm` asks of a step**, from `PNF v`. -/
def NFOk (v : List Bool) (x : M StepRes) : Prop :=
  ∀ o s l a s', PNF v s = true → x.run o s = .ret l (.ok a, s') → NFStep a v (NF s')

/-- A step that keeps the flags and never returns. -/
theorem nfOk_of_keeps {v : List Bool} {x : M StepRes} (hk : KeepsPNF v x) (hr : Rets NotRet x) :
    NFOk v x := by
  intro o s l a s' hP h
  have h1 := NF_of_PNF (hk o s l (.ok a) s' hP h)
  have h2 := hr o s l a s' h
  rcases a with a | a | a
  · exact h1
  · exact h2.elim
  · exact h1

theorem nfOk_of_okTo {v : List Bool} {x : M StepRes}
    (h : OkTo (fun s => PNF v s = true) (fun a s => NFStep a v (NF s)) x) : NFOk v x := h

theorem nfOk_leave' (v : List Bool) (fn : Func) (ρ : Env) (r : Ret) :
    (letI : Who := Who.main;
      OkTo (fun s => PNF v s = true) (fun a s => NFStep a v (NF s)) (leave fn ρ r : M StepRes)) := by
  letI : Who := Who.main
  intro o s l a s' hP h
  obtain ⟨rfl, h2⟩ := nfOk_leave v fn ρ r o s l a s' hP h
  exact NF_of_PNF h2

section Arms
variable [Who]

theorem keepsPNF_checkInstEffect {v : List Bool} (ρ : Env) (i : Inst) :
    KeepsPNF v (checkInstEffect ρ i : M (List Nat × Option InitPz)) := by
  unfold checkInstEffect
  split <;> (try simp only [syncCheck, pure_bind]) <;> first
    | exact FixesFrom.of_fixes (Fixes.pure' _)
    | (refine FixesFrom.get_bind fun s hs => ?_
       simp only [accessFree_of_PF (PF_of_PNF hs), ↓reduceIte]
       exact FixesFrom.of_fixes (Fixes.pure' _))

theorem keepsPNF_checkCasWrite {v : List Bool} (ρ : Env) (i : Inst) (w : Val) :
    KeepsPNF v (checkCasWrite ρ i w : M Unit) := by
  cases i <;> try exact FixesFrom.of_fixes (Fixes.pure' _)
  simp only [checkCasWrite]
  split
  · refine FixesFrom.get_bind fun s hs => ?_
    simp only [accessFree_of_PF (PF_of_PNF hs), ↓reduceIte]
    exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.of_fixes (Fixes.pure' _)

theorem keepsPNF_takeJump {v : List Bool} (fn : Func) (fr : FnFrame) (ρ : Env) (j : Jump)
    (hj : JumpPlain j) : KeepsPNF v (takeJump fn fr ρ [] [] j : M CallFrame) := by
  unfold takeJump
  refine FixesFrom.bind ?_ fun _ => ?_
  · unfold Func.block?; split
    · exact FixesFrom.of_fixes (Fixes.pure' _)
    · exact FixesFrom.of_fixes (Fixes.throwThe' _)
  refine FixesFrom.bind (FixesFrom.of_fixes (fixes_of_memFree (MemFree.opdEvalList _ hj)))
    fun _ => ?_
  exact FixesFrom.of_fixes (Fixes.pure' _)

end Arms

/-- **The call arm never returns** (it binds a value or suspends). -/
theorem rets_notRet_call {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {c : Call}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) :
    (letI : Who := Who.main; Rets NotRet (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  letI : Who := Who.main
  simp only [fnStep, Module.func?, hfn, pure_bind, Func.block?, hb, hi]
  refine Rets.bind fun r => ?_
  cases r with
  | inr v => exact Rets.pure trivial
  | inl t =>
    dsimp only
    split
    · exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure trivial
    · exact Rets.bind fun _ => Rets.pure trivial

/-- **The terminator arm** under `TermPlain`. -/
theorem nfOk_fnStep_term {m : Module} {fr : FnFrame} {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) (hT : TermPlain b.term) (v : List Bool) :
    (letI : Who := Who.main; NFOk v (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  letI : Who := Who.main
  simp only [IR.fnStep, Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  generalize b.term = t at hT ⊢
  have hjump : ∀ (j : Jump), JumpPlain j →
      NFOk v (takeJump fn fr fr.env [] [] j >>= fun x => (pure (.inl x) : M StepRes)) :=
    fun j hj => nfOk_of_keeps
      (FixesFrom.bind (keepsPNF_takeJump _ _ _ j hj) fun _ => FixesFrom.of_fixes (Fixes.pure' _))
      (Rets.bind fun _ => Rets.pure trivial)
  cases t with
  | br j => exact hjump j hT
  | condBr c t e =>
    refine nfOk_of_okTo (OkTo.bind_keeps
      (FixesFrom.of_fixes (fixes_of_memFree (MemFree.opdEval _ hT.1))) fun _ => ?_)
    refine OkTo.bind_keeps (KeepsPNF.of_afProj (fixes_asCond _ _ _)) fun cv => ?_
    refine hjump _ ?_
    split
    · exact hT.2.1
    · exact hT.2.2
  | switch w c d cs =>
    refine nfOk_of_okTo (OkTo.bind_keeps
      (FixesFrom.of_fixes (fixes_of_memFree (MemFree.opdEval _ hT.1))) fun _ => ?_)
    refine OkTo.bind_keeps (KeepsPNF.of_afProj (fixes_asCond _ _ _)) fun cv => ?_
    exact hjump _ (jumpPlain_switch hT.2.1 hT.2.2)
  | ret o =>
    cases o with
    | none => exact nfOk_leave' v _ _ _
    | some o =>
      refine nfOk_of_okTo (OkTo.bind_keeps
        (FixesFrom.of_fixes (fixes_of_memFree (MemFree.opdEval _ hT))) fun _ => ?_)
      exact OkTo.bind_keeps (keepsPNF_nh (fixes_checkAttrs _ _ _)) fun _ => nfOk_leave' v _ _ _
  | unreachable => exact nfOk_of_keeps (keepsPNF_nh (fixes_ub _)) (Rets.throw _)
  | _ => exact hT.elim

/-- A missing function or block: `fnStep` throws before touching the state. -/
theorem nfOk_throw_bind {β : Type} (v : List Bool) (e : Outcome) (g : β → M StepRes) :
    NFOk v ((throwThe Outcome e : M β) >>= g) := by
  intro o s l a s' _ hr
  cases hr

/-- **`fnStep` at any module**, given the block's facts (the twin of `pfFnStep_of_block`). -/
theorem nfOk_fnStep_of_block {m0 m : Module} {fr : FnFrame}
    (hB : ∀ fn b, m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → BlockFree m0 b)
    (v : List Bool) :
    (letI : Who := Who.main; NFOk v (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  letI : Who := Who.main
  cases hfn : m.funcs[fr.fn]? with
  | none =>
    unfold fnStep Module.func?
    rw [hfn]
    exact nfOk_throw_bind _ _ _
  | some fn =>
    cases hb : fn.blocks[fr.blk]? with
    | none =>
      unfold fnStep Module.func?
      rw [hfn]
      simp only [pure_bind, Func.block?, hb]
      exact nfOk_throw_bind _ _ _
    | some b =>
      have hF := hB fn b hfn hb
      cases hi : b.insts[fr.pc]? with
      | none => exact nfOk_fnStep_term hfn hb hi hF.term v
      | some i =>
        by_cases hcall : ∃ c, i = .call c
        · obtain ⟨c, rfl⟩ := hcall
          exact nfOk_of_keeps (keepsPNF_fnStep_call hfn hb hi (hF.call _ _ hi).1 v)
            (rets_notRet_call hfn hb hi)
        · by_cases hal : ∃ t cw count al sd, i = .alloca t cw count al sd
          · obtain ⟨t, cw, count, al, sd, rfl⟩ := hal
            have hP := hF.alloca _ _ _ _ _ _ hi
            rw [fnStep_alloca_free hfn hb hi]
            refine nfOk_of_keeps (FixesFrom.bind ?_ fun _ => FixesFrom.of_fixes (Fixes.pure' _))
              (Rets.bind fun _ => Rets.pure trivial)
            unfold IR.allocaStep
            refine FixesFrom.bind (FixesFrom.of_fixes (fixes_of_memFree (MemFree.opdEval _ hP)))
              fun _ => KeepsPNF.of_afProj ?_
            af_fixes
            all_goals unfold PVal.getDefined
            all_goals af_fixes
          · have hcall' : ∀ c, i ≠ .call c := fun c h => hcall ⟨c, h⟩
            have hal' : ∀ t cw count al sd, i ≠ .alloca t cw count al sd :=
              fun t cw count al sd h => hal ⟨t, cw, count, al, sd, h⟩
            obtain ⟨⟨sc, id, ins, md, hI⟩, hcs⟩ := hF.inst _ _ hi hcall' hal'
            rw [fnStep_inst_free hfn hb hi hcall' hal']
            refine nfOk_of_keeps (FixesFrom.bind (keepsPNF_checkInstEffect _ _) fun x => ?_)
              (Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ =>
                Rets.bind fun _ => Rets.pure trivial)
            obtain ⟨ur, pz⟩ := x
            refine FixesFrom.bind (KeepsPNF.of_afProj
                (fixes_exec_of_instRel hI hcall' hal' hcs _ _ _ _ _))
              fun w => FixesFrom.bind (keepsPNF_checkCasWrite _ _ _) fun _ => ?_
            refine FixesFrom.bind (KeepsPNF.of_afProj ?_) fun _ =>
              FixesFrom.bind (KeepsPNF.of_afProj ?_) fun _ => FixesFrom.of_fixes (Fixes.pure' _)
            · unfold poisonInits; af_fixes
            · unfold nosyncLate; af_fixes

/-! ## At the linked module -/

/-- **A function step at the linked module keeps the `nofree` flags**, except a return, which
drops the innermost one. -/
theorem nf_fnStep_lm {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) (fr : FnFrame) :
    ∀ o s l a s', Equiv.Ops.PF s = true →
      (letI : Who := Who.main; (IR.fnStep (H := Mem) {} lm fr : M StepRes)).run o s =
        .ret l (.ok a, s') → NFStep a (NF s) (NF s') := by
  have hp6 : Equiv.Fragment.InF6 p := hp.inF5.inF6
  have hShape := Equiv.Whole.StartLinkWf.shape_of_F6fr hp.inF5.inF6.inF6fr hc.1
  obtain ⟨f, main, start, -, hs, rfl⟩ := StartLinkRel.link_spec hl
  rw [hShape.envGlobals] at hs
  obtain ⟨-, -, -, hsb⟩ := startFunc_free hs
  have hfuncs : ∀ (g : Nat) (fn : Func), (Start.linkWith m main start false).funcs[g]? = some fn →
      (m.funcs[g]? = some fn) ∨ fn = start := by
    intro g fn hg
    simp only [Start.linkWith, Array.getElem?_push] at hg
    split at hg
    · cases hg; exact .inr rfl
    · exact .inl hg
  intro o s l a s' hPF hr
  refine nfOk_fnStep_of_block (m0 := m) (fun fn b hfn hb => ?_) (NF s) o s l a s'
    ((PNF_iff _ _).2 ⟨hPF, rfl⟩) hr
  rcases hfuncs _ _ hfn with h | rfl
  · exact blockFree_of_ctx hp6 hc h hb
  · obtain ⟨hT, hI⟩ := hsb _ _ hb
    exact blockFree_start hT hI

end Equiv.Whole.StartLinkActPlainNF
