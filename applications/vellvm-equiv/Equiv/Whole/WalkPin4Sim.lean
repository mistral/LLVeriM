import Equiv.Whole.WalkPin4
import Equiv.Whole.RelF4Walk

/-!
# The pinned walk at the store, load and op arms

`WalkPin4.CodeSim4AP` asks for `CodeSim4A` together with the stretch's machine run (`InstsRunL`).
For one non-call, non-`alloca` instruction the run is already determined by `CodeOk4A`'s block-step
conjunct, so the pinned arms follow from `RelF4.instr_sim4A` without re-proving them:

* `instsRunL_of_run`: `CodeOk4A`'s block-step equation at `[iL]` (every callee, terminator and rest)
  gives `instRun`'s run from `ρ`, `s` to `s'` with `ρ' = ρ.push v`. The probe terminator
  `br lb []` fixes the state and rules out a diverging or failing run; the probes `br lb [%k]`
  (`RelF4.env_read_of_instsB_nil`, both directions) fix every level of `ρ'`.
* `codeSim4AP_of_single`: a one-instruction `CodeSim4A` at `{}` is a `CodeSim4AP` (the excused
  alternative's prefix is empty, so its stretch is `InstsRunL.nil`).
* `instr_sim4AP`: `instr_sim4A` at `{}`, pinned, for every non-call, non-`alloca` F4 instruction:
  `load`, `store` and the `op` family (`gep` and casts included). `alloca` is pinned separately.

**Status:** no `sorry`, std-3.
-/

namespace Equiv.Whole.WalkPin4Sim

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.LibOkExactReach (instRun run_instsB_inst blockStep_stepI_inst)
open Equiv.Whole.WalkPin4

set_option autoImplicit false

section Extract
local instance whoMain : Who := Who.main

/-- The probe terminator's run from `ρ`: a `br` to `lb` with no arguments returns the jump at the
same state. -/
theorem probe_br {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}
    {lb : Label} {b : Block} (hb : fn.blocks[lb]? = some b) (ρ : Env) (o : Orc) (s : St) :
    (blockStep (instsB cfg m call f fn lb (.br ⟨lb, []⟩) ρ [])).run o s
      = .ret [] (.ok (.inl (lb, Env.jump ρ b.inherit [])), s) := by
  simp [instsB, termB, jumpB, blockStep_jump, Func.block?, hb,
    Opd.evalList]

/-- **The run conjunct pins one instruction's machine run.** `CodeOk4A`'s block-step equation at a
non-call, non-`alloca` instruction `iL` (at every callee, terminator and rest) gives `instRun`'s run
from `ρ`, `s` to `s'`, and `ρ'` is `ρ` with its value pushed: `InstsRunL` of `[iL]`. -/
theorem instsRunL_of_run {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc} {b : Block}
    {ρ ρ' : Env} {s s' : St} {iL : Inst}
    (hc : ∀ c, iL ≠ .call c) (ha : ∀ t cw count align sd, iL ≠ .alloca t cw count align sd)
    (hb : fn.blocks[lb]? = some b)
    (h : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB {} m call f fn lb t ρ ([iL] ++ rest))).run o s =
        (blockStep (instsB {} m call f fn lb t ρ' rest)).run o s') :
    InstsRunL m fn lb o ρ s [iL] ρ' s' := by
  have e0 := h (fun _ => ub "") (.br ⟨lb, []⟩) []
  rw [probe_br hb] at e0
  simp only [List.cons_append, List.nil_append, instsB] at e0
  rw [blockStep_stepI_inst hc ha, SemM.run_bind] at e0
  cases hr : (instRun {} m fn lb ρ iL).run o s with
  | div d => rw [hr] at e0; cases e0
  | ret l p =>
    obtain ⟨r, s1⟩ := p
    cases r with
    | error e => rw [hr] at e0; simp at e0
    | ok v =>
      rw [hr, T.ret_bind] at e0
      have hp := probe_br (cfg := {}) (m := m) (call := fun _ => ub "") (f := f) hb (ρ.push v) o s1
      simp only [instsB] at hp
      dsimp only at e0
      rw [hp] at e0
      simp only [T.prepend_ret, T.ret.injEq, Prod.mk.injEq] at e0
      obtain ⟨hl, -, rfl⟩ := e0
      have hl' : l = [] := by simpa using hl
      subst hl'
      have heq : ∀ t, (blockStep (instsB {} m (fun _ => ub "") f fn lb t (ρ.push v) [])).run o s1 =
          (blockStep (instsB {} m (fun _ => ub "") f fn lb t ρ' [])).run o s1 := by
        intro t
        have := h (fun _ => ub "") t []
        rw [show [iL] ++ ([] : List Inst) = iL :: [] from rfl, run_instsB_inst hc ha hr] at this
        simpa using this
      have hρ : ρ' = ρ.push v := by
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
      subst hρ
      exact InstsRunL.single_inst hc ha hr

attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **A one-instruction `CodeSim4A` is pinned** at a non-call, non-`alloca` instruction: the ok
alternative's run conjunct gives `InstsRunL` (`instsRunL_of_run`); the excused alternative's prefix is
empty (`pre = [vi]`), so its stretch is `[]` at the input state (`InstsRunL.nil`). -/
theorem codeSim4AP_of_single {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc} {b : Block}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : Equiv.Bridge.MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {ex : Option Vellvm.Syntax.LLVMAst.local_id} {l : Vellvm.Semantics.Handlers.Local.local_env}
    {ρ : Env} {σ : Equiv.Bridge.VState} {s : St}
    {vi : (Vellvm.Syntax.LLVMAst.instr_id × Vellvm.Syntax.LLVMAst.instr Vellvm.Syntax.DynamicTypes.dtyp)
      × Equiv.Corr.VMd} {i : Inst}
    (hc : ∀ c, i ≠ .call c) (ha : ∀ t cw count align sd, i ≠ .alloca t cw count align sd)
    (hb : fn.blocks[lb]? = some b)
    (h : Equiv.Sim.InstrF4Mem.CodeSim4A {} m f fn lb o genv μ sc Γ ex l ρ σ s [vi] [i]) :
    CodeSim4AP m f fn lb o genv μ sc Γ ex l ρ σ s [vi] [i] := by
  rcases h with ⟨μ', l', ρ', σ', s', hO⟩ | hU |
      ⟨pre1, post, vi', isp1, isp2, μ1, l1, ρ1, σ1, s1, h1, h2, h3, h4, h5, h6⟩
  · exact .inl ⟨μ', l', ρ', σ', s', hO, instsRunL_of_run hc ha hb hO.2.2.2.2.2.2.2.2.2.2.1⟩
  · exact .inr (.inl hU)
  · have hp : pre1 = [] := by
      cases pre1 with
      | nil => rfl
      | cons x xs => simp at h1
    subst hp
    have hi : isp1 = [] := List.eq_nil_of_length_eq_zero (by simpa using h3)
    subst hi
    obtain ⟨-, -, hρ, -, hs⟩ := h5 rfl
    subst hρ hs
    exact .inr (.inr ⟨[], post, vi', [], isp2, μ1, l1, ρ1, σ1, s1, h1, h2, h3, ⟨h4, .nil⟩, h5, h6⟩)

/-- **`instr_sim4A`, pinned, at the store, load and op arms** (gep and casts included): the walk's
one-instruction simulation at configuration `{}` with the instruction's machine run (`InstsRunL`).
`alloca` (pinned separately) and calls are excluded. -/
theorem instr_sim4AP {μ : Equiv.Bridge.MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} {σ : Equiv.Bridge.VState} {s : St}
    {id : Vellvm.Syntax.LLVMAst.instr_id}
    {ins : Vellvm.Syntax.LLVMAst.instr Vellvm.Syntax.DynamicTypes.dtyp}
    {md : Equiv.Corr.VMd} {i : Inst} (f : FnId) (fn : Func) (lb : Label) (o : Orc) {b : Block}
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {names libs : List Vellvm.Syntax.LLVMAst.function_id} {gl : List Vellvm.Syntax.LLVMAst.global_id}
    {ha : Bool} (hblk : fn.blocks[lb]? = some b)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ) (hI : Equiv.Corr.InstRel m sc id ins md i)
    (hnc : ∀ dt fv args anns obs, ins ≠ .INSTR_Call (dt, fv) args anns obs)
    (hna : ∀ dt anns, ins ≠ .INSTR_Alloca dt anns)
    (hF : Equiv.Corr.instrOkD4 false names libs gl ha (id, ins) = true)
    (hN : ((sc ++ [Equiv.Corr.slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option Vellvm.Syntax.LLVMAst.local_id}
    (hL : Equiv.Sim.LocalsLive4.LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y ins = false)
    (hG : Equiv.Sim.LocalsLive4.GlobalsLive4 μ m genv s)
    (hgo : ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Sim.InstrF4Mem.GlobalOpd m y.2)
    (hP : ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Corr.opdPtrOkD y = true)
    (hM : Equiv.Sim.InstrF3.MemF3 μ σ s.mem) (hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ s ex l)
    (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim4AP m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [i] := by
  have hS := Equiv.Whole.RelF4.instr_sim4A {} f fn lb o genv rfl hE hI hnc hF hN hw hL hxa hG hgo hP
    hM hNF hA hVf hfr
  have hci : (∀ c, i ≠ .call c) ∧ (∀ t cw count align sd, i ≠ .alloca t cw count align sd) := by
    cases hI with
    | call _ => exact absurd rfl (hnc _ _ _ _ _)
    | alloca => exact absurd rfl (hna _ _)
    | load => exact ⟨fun c h => Inst.noConfusion h, fun t cw co al sd h => Inst.noConfusion h⟩
    | store => exact ⟨fun c h => Inst.noConfusion h, fun t cw co al sd h => Inst.noConfusion h⟩
    | op hER =>
      refine ⟨fun c h => ?_, fun t cw co al sd h => ?_⟩ <;> (subst h; cases hER)
  exact codeSim4AP_of_single hci.1 hci.2 hblk hS

end Extract

end Equiv.Whole.WalkPin4Sim
