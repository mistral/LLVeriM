import Equiv.Whole.ArgvStrAvoid

/-!
# The L-side half of the `argv` lock: the cases

Proofs of `ArgvStrAvoid`'s case Props. A continuing `machineT` step is one frame operation of
`sem {} m` (`machineT_inl`, `run_map_ok`).
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)

/-! ## A continuing machine step is one frame operation -/

/-- `route` continues only from a returned `.inl`. -/
theorem route_inl {S R ε σ : Type} {r : Except ε (S ⊕ R)} {s' : σ} {x' : S × σ}
    (h : FVM.route (r, s') = .inl x') : r = .ok (.inl x'.1) ∧ s' = x'.2 := by
  rcases r with e | (a | b)
  · simp [FVM.route] at h
  · simp only [FVM.route, Sum.inl.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  · simp [FVM.route] at h

/-- **A continuing `machineT` step** is a returned run of `mstep (sem {} m)`. -/
theorem machineT_inl {m : Module} {o : Orc} {x x' : MCfg} {l : List Event}
    (h : machineT {} m o x = .ret l (.inl x')) :
    (haveI : Who := Who.main;
      (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))).run o x.2 =
      .ret l (.ok (.inl x'.1), x'.2) := by
  unfold machineT SemM.cstep at h
  generalize (haveI : Who := Who.main;
    (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))).run o x.2 = r at h ⊢
  cases r with
  | div d => cases h
  | ret l0 p =>
    obtain ⟨r, s'⟩ := p
    rw [T.map_ret] at h
    injection h with hl hr
    obtain ⟨rfl, rfl⟩ := route_inl hr
    subst hl; rfl

/-- The run of a mapped computation that returned `.ok b`. -/
theorem run_map_ok {α β : Type} {g : α → β} {x : M α} {o : Orc} {s s' : St} {l : List Event}
    {b : β} (h : (g <$> x).run o s = .ret l (.ok b, s')) :
    ∃ a, x.run o s = .ret l (.ok a, s') ∧ g a = b := by
  rw [SemM.run_map] at h
  generalize x.run o s = r at h ⊢
  cases r with
  | div d => cases h
  | ret l0 p =>
    obtain ⟨r, s0⟩ := p
    rw [T.map_ret] at h
    cases r with
    | error e => simp [Except.map] at h
    | ok a =>
      simp [Except.map] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨a, rfl, rfl⟩

/-! ## Returning to an environment frame -/

/-- **`EnvResumeCase`** (proved): F8 gives a returned value and an environment frame in exit
processing, so `EnvFrame.resume` keeps the memory and the address table, and moves the result into
the frame's `exit` (F1's `envArgs`, from F1's `ret`). -/
theorem envResumeCase : EnvResumeCase := by
  intro m f o sb hc x hx hI ⟨r, e, st, hx1⟩ l x' hm
  obtain ⟨p, fn, l1, s1, _, _, _, hctx⟩ := hc
  obtain ⟨-, hSh, -⟩ := hctx x hx
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h
  subst hx1
  obtain ⟨y, h1, h2⟩ := run_map_ok h
  obtain ⟨v, rfl⟩ := hSh.noUnwind r (.env e) st rfl
  have hex := hSh.noCallback v e st rfl
  have hR : ValOff (argvBlks sb) v := hI.regs.ret _ _ rfl
  -- the frame list after the step: `e'` on top of `st`
  have key : ∀ (e' : EnvFrame), e'.args = e.args →
      (∀ w, e'.exit = some (.ret w) → ValOff (argvBlks sb) w) → s'.mem = s.mem → s'.addrs = s.addrs →
      c' = .exec (.env e') st → StrAvAt m sb (c', s') := by
    intro e' hargs hexit hmem haddr hc'
    subst hc'
    refine ⟨hmem ▸ hI.bound, ⟨?_, ?_, ?_, ?_, ?_⟩, hmem ▸ hI.mem, haddr ▸ hI.addrs, hmem ▸ hI.stack⟩
    · intro fr hfr' k w hw
      simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at hfr'
      exact hI.regs.env fr (List.mem_cons_of_mem _ hfr') k w hw
    · intro fr hfr' w hw
      simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at hfr'
      exact hI.regs.callArgs fr (List.mem_cons_of_mem _ hfr') w hw
    · intro e'' he''
      simp only [cfgFrames, List.mem_cons] at he''
      rcases he'' with he'' | he''
      · cases he''
        exact ⟨fun w hw => (hI.regs.envArgs e (List.mem_cons_self ..)).1 w (hargs ▸ hw), hexit⟩
      · exact hI.regs.envArgs e'' (List.mem_cons_of_mem _ he'')
    · intro c0 st0 h0; cases h0
    · intro r0 st0 h0; cases h0
  simp only [sem] at h1
  unfold EnvFrame.resume at h1
  cases hx : e.exit with
  | none => exact absurd hx hex
  | some ex =>
    simp only [hx] at h1
    cases ex with
    | main =>
      obtain ⟨l2, a, s2, l3, h3, h4⟩ := LLVM2Lean.IR.run_bind_ok_inv h1
      rw [run_modify] at h3; cases h3
      rw [SemM.run_pure] at h4; cases h4
      simp only [FVM.retK_inl, Sum.inl.injEq] at h2
      refine key { e with exit := some (.ret v) } rfl (fun w hw => ?_) rfl rfl h2.symm
      simp at hw; subst hw; exact hR
    | ret w0 =>
      rw [SemM.run_pure] at h1; cases h1
      simp only [FVM.retK_inl, Sum.inl.injEq] at h2
      exact key e rfl (fun w hw => (hI.regs.envArgs e (List.mem_cons_self ..)).2 w hw) rfl rfl h2.symm
    | status c0 =>
      rw [SemM.run_pure] at h1; cases h1
      simp only [FVM.retK_inl, Sum.inl.injEq] at h2
      exact key e rfl (fun w hw => (hI.regs.envArgs e (List.mem_cons_self ..)).2 w hw) rfl rfl h2.symm

end Equiv.Whole.ArgvStrEq
