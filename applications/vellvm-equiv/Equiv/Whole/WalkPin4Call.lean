import Equiv.Whole.WalkPin4Sim

/-!
# The pinned walk at a call: the machine run from the block-step equation

The call analogue of `WalkPin4Sim.instsRunL_of_run`. `CodeOk4`'s block-step conjunct at a call `[.call c]`
(at every `DeclCallOk` callee, terminator and rest) determines the call's machine run, so the pinned
library leaf (`LibOkExactLockGlue.PinWalkLib4`, `RelF4WalkLibPin.InstsRunCall`) needs no
per-callee pinned simulation:

* `run_bind_inv`: a run of `x >>= f` that returns normally splits into a normal run of `x` and one of `f`.
* `call_run_inv`: a walk run past `.call c` that ends in a jump either inlines the call (`beginCall`
  gives `.inr v`) or leaves the frame (`beginCall` gives a target). In the second case the tail hide,
  `retAttrs`, the callee's run (returning `.ret w`: an unwinding callee makes `resumeI` return `.inr`
  or fail, `resumeI_unwind_not_inl`) and `resumeI` (to `.inl v`: `.inr r` stops the block with a
  return, `blockStep_pure_not_jump`) all run normally. These are `run_instsB_callInline`'s and
  `run_instsB_call`'s premises.
* `instsRunL_call_of_run`: the probe `br lb []` at `call := Module.call {} m` (`declCallOk_self`)
  fixes the state and the constructor (`callInline` / `callOut`). The probes `br lb [%k]`
  (`RelF4.env_read_of_instsB_nil`) then give `ρ' = ρ.push v`.

**Status:** no `sorry`.
-/

namespace Equiv.Whole.WalkPin4Call

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.LibOkExactF4Stmt (tailB hideIf)
open Equiv.Whole.WalkPin4
open Equiv.Whole.LibOkExactReach (run_instsB_callInline run_instsB_call)

set_option autoImplicit false

section Extract
local instance whoMain : Who := Who.main

/-- A normal run of a bind splits into normal runs of both parts. -/
theorem run_bind_inv {α β : Type} {x : M α} {f : α → M β} {o : Orc} {s s' : St} {l : List Event} {a : β}
    (h : (x >>= f).run o s = .ret l (.ok a, s')) :
    ∃ (b : α) (s1 : St) (l1 l2 : List Event), x.run o s = .ret l1 (.ok b, s1) ∧
      (f b).run o s1 = .ret l2 (.ok a, s') ∧ l = l1 ++ l2 := by
  rw [SemM.run_bind] at h
  cases hx : x.run o s with
  | div d => rw [hx] at h; cases h
  | ret l1 p =>
    obtain ⟨r, s1⟩ := p
    cases r with
    | error e => rw [hx] at h; simp at h
    | ok b =>
      rw [hx, T.ret_bind] at h
      dsimp only at h
      cases hf : (f b).run o s1 with
      | div d => rw [hf] at h; cases h
      | ret l2 p2 =>
        rw [hf] at h
        simp only [T.prepend_ret, T.ret.injEq] at h
        exact ⟨b, s1, l1, l2, rfl, by rw [hf, h.2], h.1.symm⟩

/-- `resumeI` at an unwinding callee never continues the block (`.inl`). -/
theorem resumeI_unwind_not_inl (fn : Func) (ρ : Env) (c : Call) (cra : ParamAttrs) (vs : List Val)
    (late : CalleeLate) (tl : Bool) (n : Nat) (e : Val) {o : Orc} {s s' : St} {l : List Event} {v : Val} :
    (resumeI fn ρ c cra vs late tl n (.unwind e)).run o s ≠ .ret l (.ok (.inl v), s') := by
  intro h
  simp only [resumeI] at h
  repeat' (first
    | (obtain ⟨_, _, _, _, _, h, _⟩ := run_bind_inv h)
    | (split at h))
  all_goals (simp at h)

/-- A block that returns does not jump. -/
theorem blockStep_pure_not_jump {r : Ret} {o : Orc} {s s' : St} {l : List Event} {j : Label × Env} :
    (blockStep (pure r : BMl Ret)).run o s ≠ .ret l (.ok (.inl j), s') := by
  intro h; simp at h

/-- **A walk run past a call that ends in a jump** is an inline call or an outgoing call whose
hide, return attributes, callee (returning a value) and `resumeI` (continuing the block) run
normally: the premises of `run_instsB_callInline` / `run_instsB_call`. -/
theorem call_run_inv {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}
    {lb : Label} {t : Term} {ρ : Env} {c : Call} {rest : List Inst} {o : Orc} {s s'' : St}
    {l : List Event} {j : Label × Env}
    (h : (blockStep (instsB cfg m call f fn lb t ρ (.call c :: rest))).run o s
      = .ret l (.ok (.inl j), s'')) :
    (∃ (v : Val) (s1 : St) (l1 l2 : List Event),
      (beginCall cfg m fn ρ c : M _).run o s = .ret l1 (.ok (.inr v), s1) ∧
      (blockStep (instsB cfg m call f fn lb t (ρ.push v) rest)).run o s1 = .ret l2 (.ok (.inl j), s'') ∧
      l = l1 ++ l2) ∨
    (∃ (tgt : CallTarget) (cra : ParamAttrs) (w v : Val) (s1 s1' s2 s3 s4 : St)
        (l1 lh l2 l3 l4 l5 : List Event),
      (beginCall cfg m fn ρ c : M _).run o s = .ret l1 (.ok (.inl tgt), s1) ∧
      (hideIf fn ρ (tailB c.tail)).run o s1 = .ret lh (.ok (), s1') ∧
      (tgt.retAttrs m : M ParamAttrs).run o s1' = .ret l2 (.ok cra, s2) ∧
      (call tgt).run o s2 = .ret l3 (.ok (.ret w), s3) ∧
      (resumeI fn ρ c cra tgt.args (CalleeLate.of m tgt.args c.retAttrs.noalias tgt.code) (tailB c.tail)
        (c.copyCharge cfg) (.ret w) : M (Val ⊕ Ret)).run o s3 = .ret l4 (.ok (.inl v), s4) ∧
      (blockStep (instsB cfg m call f fn lb t (ρ.push v) rest)).run o s4 = .ret l5 (.ok (.inl j), s'') ∧
      l = l1 ++ (lh ++ (l2 ++ (l3 ++ (l4 ++ l5))))) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  simp only [instsB, stepI, blockStep_lift_bind] at h
  obtain ⟨b0, s1, l1, l2, hbc, h, hl⟩ := run_bind_inv h
  rcases b0 with ⟨code, vs, tys, site⟩ | v
  · refine .inr ?_
    dsimp only at h
    cases htl : tailB tk
    · have htl' : (tk == .tail || tk == .musttail) = false := htl
      simp only [htl', Bool.false_eq_true, ↓reduceIte, blockStep_lift_bind] at h
      have hh := Equiv.Whole.LibOkExactF4Stmt.hideIf_false fn ρ o s1
      obtain ⟨cra, s2, l3, lr1, hra, h1, e1⟩ := run_bind_inv h
      obtain ⟨r, s3, l4, lr2, hcall, h2, e2⟩ := run_bind_inv h1
      obtain ⟨rr, s4, l5, l6, hres, h3, e3⟩ := run_bind_inv h2
      rcases rr with v | r'
      · cases r with
        | unwind e => exact absurd hres (resumeI_unwind_not_inl _ _ _ _ _ _ _ _ _)
        | ret w =>
          exact ⟨⟨code, vs, tys, site⟩, cra, w, v, s1, s1, s2, s3, s4, l1, [], l3, l4, l5, l6,
            hbc, hh, hra, hcall, hres, h3, by simp [hl, e1, e2, e3]⟩
      · exact absurd h3 blockStep_pure_not_jump
    · have htl' : (tk == .tail || tk == .musttail) = true := htl
      simp only [htl', ↓reduceIte, blockStep_lift_bind] at h
      obtain ⟨u, s1', lh, lr, hh, h, e0⟩ := run_bind_inv h
      obtain ⟨cra, s2, l3, lr1, hra, h1, e1⟩ := run_bind_inv h
      obtain ⟨r, s3, l4, lr2, hcall, h2, e2⟩ := run_bind_inv h1
      obtain ⟨rr, s4, l5, l6, hres, h3, e3⟩ := run_bind_inv h2
      rcases rr with v | r'
      · cases r with
        | unwind e => exact absurd hres (resumeI_unwind_not_inl _ _ _ _ _ _ _ _ _)
        | ret w =>
          exact ⟨⟨code, vs, tys, site⟩, cra, w, v, s1, s1', s2, s3, s4, l1, lh, l3, l4, l5, l6,
            hbc, by simpa [hideIf] using hh, hra, hcall, hres, h3, by simp [hl, e0, e1, e2, e3]⟩
      · exact absurd h3 blockStep_pure_not_jump
  · exact .inl ⟨v, s1, l1, l2, hbc, h, hl⟩

open Equiv.Whole.WalkPin4Sim (probe_br) in
/-- **The run conjunct pins a call's machine run.** `CodeOk4`'s block-step equation at `[.call c]`
(every `DeclCallOk` callee, terminator and rest) gives `InstsRunL … [.call c] ρ' s'`: `callInline` or
`callOut`, with `ρ' = ρ.push v`. The statement is `RelF4WalkLibPin.InstsRunCall`. -/
theorem instsRunL_call_of_run {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc} {b : Block}
    {ρ ρ' : Env} {s s' : St} {c : Call} (hb : fn.blocks[lb]? = some b)
    (h : haveI : Who := Who.main; ∀ (call : CallTarget → M Ret), Equiv.Sim.CodeSim4.DeclCallOk m o call →
      ∀ (t : Term) (rest : List Inst),
      (blockStep (instsB {} m call f fn lb t ρ ([.call c] ++ rest))).run o s =
        (blockStep (instsB {} m call f fn lb t ρ' rest)).run o s') :
    InstsRunL m fn lb o ρ s [.call c] ρ' s' := by
  have hD := Equiv.Sim.CodeSim4.declCallOk_self m o
  have e0 := h _ hD (.br ⟨lb, []⟩) []
  rw [probe_br hb, List.singleton_append] at e0
  -- `ρ'` is `ρ.push v` once the runs from `ρ.push v` and `ρ'` agree at every terminator
  have hρ : ∀ {v : Val}, (∀ t, (blockStep (instsB {} m (Module.call {} m) f fn lb t (ρ.push v) [])).run o s' =
      (blockStep (instsB {} m (Module.call {} m) f fn lb t ρ' [])).run o s') → ρ' = ρ.push v := by
    intro v heq
    apply Array.ext_getElem?
    intro k
    cases h1 : ρ'[k]? with
    | some w => exact (Equiv.Whole.RelF4.env_read_of_instsB_nil _ hb heq h1).symm
    | none =>
      cases h2 : (ρ.push v)[k]? with
      | none => rfl
      | some w =>
        have := Equiv.Whole.RelF4.env_read_of_instsB_nil _ hb (fun t => (heq t).symm) h2
        rw [h1] at this; cases this
  rcases call_run_inv e0 with ⟨v, s1, l1, l2, hbc, hr, hl⟩ |
      ⟨tgt, cra, w, v, s1, s1', s2, s3, s4, l1, lh, l2, l3, l4, l5, hbc, hh, hra, hcall, hres, hr, hl⟩
  · rw [probe_br hb] at hr
    simp only [T.ret.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, -, rfl⟩ := hr
    have hρ' : ρ' = ρ.push v := hρ fun t => by
      have := h _ hD t []
      rw [List.singleton_append, run_instsB_callInline hbc] at this
      have hl1 : l1 = [] := (List.append_eq_nil_iff.1 hl.symm).1
      rw [hl1, T.prepend_nil] at this
      exact this
    subst hρ'
    exact .callInline hbc .nil
  · rw [probe_br hb] at hr
    simp only [T.ret.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, -, rfl⟩ := hr
    have hρ' : ρ' = ρ.push v := hρ fun t => by
      have := h _ hD t []
      rw [List.singleton_append, run_instsB_call hbc hh hra hcall hres] at this
      simp only [List.nil_eq, List.append_eq_nil_iff] at hl
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hl
      simpa using this
    subst hρ'
    exact .callOut hbc hh hra hcall hres .nil

end Extract

end Equiv.Whole.WalkPin4Call
