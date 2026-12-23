import Equiv.Whole.UBFreeOracleIndepACompose
import Equiv.Whole.UBFreeOracleIndepABase

/-!
# Oracle independence (A): `runMA_of_parts_stmt`, proved

`runMA_of_parts` is stated in `UBFreeOracleIndepACompose`.
`runMA_of_parts : runMA_of_parts_stmt`: `invOwn4_stmt` and the
one-step simulation `StepSimAStmt` give `RunMAStmt`.

The proof is `iter_sim`, a fixpoint induction (`iter_induct_kont`) on the machine loop
`rootRun m c = iter (stepA m) (.call c rootStack)` at the `LibOk` oracle `o`, the shape of (B)'s
`RSI.iter`. Both sides stay reached: `ReachL.start` from `RunMAStmt`'s two set-up runs,
`ReachL.step` after each continuing step. `InvOwn4` holds on both sides by `invOwn4_stmt` at `o` and
at `Orc.zero` (`libOk_zero`). At each step `StepSimAStmt` gives one of three ends:
* `oom` at `o`: the run at `o` ends in `oom` (`route` maps only `.error` to an error end);
* `oom` at `Orc.zero`: so does the zero run (`run_iter_error`);
* the same events and `StepRelA`-related ends: the same next machine state with renamed states,
  which continues the induction, or `ResRelU Eq`-related results, which end both runs.

`ubfreeL_of_zero_of_parts` composes it with step (d)'s `ubfreeL_of_zero_of`, so (A) is
`invOwn4_stmt` (`UBFreeOracleIndepAReach`/`UBFreeOracleIndepAReachClose`) and `StepSimAStmt` (the
`UBFreeOracleIndepAStep*` modules).

Rule 6: `stepSimPremises_local` reaches `StepSimAStmt`'s premises
together (both sides reached, the same machine state, `StRen`, `InvOwn4` on both sides) at the start
of `fn_call_ptr_local.ll`, an `alloca` program outside (B), at every `LibOk` oracle;
`stepSimPremises_local_two` does so at the non-zero `LibOk` oracle `orcTwo` (integer answers `2`, so
a moving layout), which also covers `RunMAStmt`'s set-up chain at a non-zero `LibOk` oracle. The
`LibOk o` premise of `RunMAStmt` is needed: D-0047's
`Equiv.Differences.D0047.not_E1_D0047` is the mutation (at the non-`LibOk` `orcFail`, `malloc`
returns null and the observations differ).

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAComposeProof
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM Lean.Order
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAAssemble Equiv.Whole.UBFreeOracleIndepACompose
set_option autoImplicit false

/-- One frame-machine step of `sem {} m` (at `main`'s identity, as `machineT` and `rootRun`). -/
abbrev stepA (m : Module) :
    MState CallTarget CallFrame Ret → M (MState CallTarget CallFrame Ret ⊕ Ret) :=
  haveI : Who := Who.main
  mstep (sem {} m)

theorem rootRun_eq (m : Module) (c : CallTarget) :
    rootRun m c = FVM.iter (stepA m) (.call c rootStack) := rfl

/-- A returned step run gives the `machineT` step that routes it. -/
theorem machineT_eq {m : Module} {o : Orc} {x : MCfg} {l : List Event}
    {p : Except Outcome (MState CallTarget CallFrame Ret ⊕ Ret) × St}
    (h : (stepA m x.1).run o x.2 = .ret l p) : machineT {} m o x = .ret l (FVM.route p) := by
  unfold machineT SemM.cstep
  rw [h, T.map_ret]

/-- A returned `machineT` step is a returned step run, routed. -/
theorem machineT_ret {m : Module} {o : Orc} {x : MCfg} {l : List Event} {y : MCfg ⊕ MEnd}
    (h : machineT {} m o x = .ret l y) :
    ∃ p, (stepA m x.1).run o x.2 = .ret l p ∧ FVM.route p = y := by
  unfold machineT SemM.cstep at h
  generalize (stepA m x.1).run o x.2 = r at h ⊢
  cases r with
  | div d => cases h
  | ret l0 p =>
    rw [T.map_ret] at h
    injection h with hl hr
    subst hl
    exact ⟨p, rfl, hr⟩

/-- `route` gives an error end only from an error. -/
theorem route_error {S R ε σ : Type} {p : Except ε (S ⊕ R) × σ} {e : ε} {s : σ}
    (h : FVM.route p = .inr (.error e, s)) : p = (.error e, s) := by
  obtain ⟨r, t⟩ := p
  rcases r with e' | (a | b) <;> simp [FVM.route] at h
  obtain ⟨rfl, rfl⟩ := h; rfl

/-- **The lock-step induction**: a halting run of the machine loop at `o`, from a configuration
reached at `o` and one reached at `Orc.zero` with the same machine state and renamed states, ends in
`oom`, or the zero run does, or the zero run ends with the same events and a related result. -/
theorem iter_sim {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hS : ∀ x x' : MCfg, ReachL m f args o x → ReachL m f args Orc.zero x' → x.1 = x'.1 →
      StRen x.2 x'.2 → InvOwn4 x → InvOwn4 x' →
      ∀ (l : List Event) (y : MCfg ⊕ MEnd), machineT {} m o x = .ret l y →
        (∃ s, y = .inr (.error .oom, s)) ∨
          (∃ l' s', machineT {} m Orc.zero x' = .ret l' (.inr (.error .oom, s'))) ∨
          ∃ y', machineT {} m Orc.zero x' = .ret l y' ∧ StepRelA y y')
    (hI : ∀ x, ReachL m f args o x → InvOwn4 x)
    (hI0 : ∀ x, ReachL m f args Orc.zero x → InvOwn4 x) :
    ∀ (a : MState CallTarget CallFrame Ret) (s : St) (l : List Event) (p : Except Outcome Ret × St),
      (FVM.iter (stepA m) a).run o s = .ret l p → ∀ s' : St,
      ReachL m f args o (a, s) → ReachL m f args Orc.zero (a, s') → StRen s s' →
      p.1 = .error .oom ∨
        (∃ l' u', (FVM.iter (stepA m) a).run Orc.zero s' = .ret l' (.error .oom, u')) ∨
        ∃ r' u', (FVM.iter (stepA m) a).run Orc.zero s' = .ret l (r', u') ∧ ResRelU Eq p.1 r' := by
  refine iter_induct_kont (m := M) (stepA m) (fun G => ∀ (a : MState CallTarget CallFrame Ret)
      (s : St) (l : List Event) (p : Except Outcome Ret × St), (G a).run o s = .ret l p →
      ∀ s' : St, ReachL m f args o (a, s) → ReachL m f args Orc.zero (a, s') → StRen s s' →
      p.1 = .error .oom ∨
        (∃ l' u', (FVM.iter (stepA m) a).run Orc.zero s' = .ret l' (.error .oom, u')) ∨
        ∃ r' u', (FVM.iter (stepA m) a).run Orc.zero s' = .ret l (r', u') ∧ ResRelU Eq p.1 r')
      ?_ ?_
  · exact admissible_pi _ fun a => admissible_pi _ fun s => admissible_pi _ fun l =>
      admissible_pi _ fun p => adm_ret_imp a o s l p _
  · intro X ih a s l p hG s' hR hR0 hss
    have hG : (stepA m a >>= kont X).run o s = .ret l p := hG
    obtain ⟨r, t⟩ := p
    cases hxr : (stepA m a).run o s with
    | div d => rw [run_bind_div hxr] at hG; cases hG
    | ret l1 q =>
      obtain ⟨r1, t1⟩ := q
      have hm : machineT {} m o (a, s) = .ret l1 (FVM.route (r1, t1)) := machineT_eq hxr
      rcases hS (a, s) (a, s') hR hR0 rfl hss (hI _ hR) (hI0 _ hR0) l1 _ hm with
        ⟨s2, hy⟩ | ⟨l', s2', hz⟩ | ⟨y', hz, hrel⟩
      · -- `oom` at `o`
        cases route_error hy
        rw [run_bind_error hxr] at hG; cases hG
        exact .inl rfl
      · -- `oom` at `Orc.zero`
        obtain ⟨q, hq, hqr⟩ := machineT_ret hz
        cases route_error hqr
        exact .inr (.inl ⟨l', s2', run_iter_error hq⟩)
      · obtain ⟨⟨r2, t2⟩, hq, rfl⟩ := machineT_ret hz
        have hq : (stepA m a).run Orc.zero s' = .ret l1 (r2, t2) := hq
        rcases r1 with e1 | (a1 | v1) <;> rcases r2 with e2 | (a2 | v2) <;>
          simp only [FVM.route, StepRelA] at hrel
        · -- both error
          rw [run_bind_error hxr] at hG; cases hG
          exact .inr (.inr ⟨_, _, run_iter_error hq, hrel.1⟩)
        · exact hrel.1.elim
        · -- both continue
          obtain ⟨rfl, hst⟩ := hrel
          rw [run_kont_inl hxr] at hG
          obtain ⟨l2, h2, rfl⟩ := T.prepend_eq_ret hG
          have hR' : ReachL m f args o (a1, t1) := ReachL.step hR hm
          have hR0' : ReachL m f args Orc.zero (a1, t2) :=
            ReachL.step hR0 (machineT_eq (x := (a, s')) hq)
          rcases ih a1 t1 l2 (r, t) h2 t2 hR' hR0' hst with h1 | ⟨l'', u'', hg⟩ |
            ⟨r'', u'', hg, hr⟩
          · exact .inl h1
          · exact .inr (.inl ⟨_, _, by rw [run_iter_inl hq, hg]; rfl⟩)
          · exact .inr (.inr ⟨r'', u'', by rw [run_iter_inl hq, hg]; rfl, hr⟩)
        · exact hrel.1.elim
        · -- both return
          rw [run_kont_inr hxr] at hG; cases hG
          exact .inr (.inr ⟨_, _, run_iter_inr hq, hrel.1⟩)

/-- **`runMA_of_parts_stmt`, proved**: `invOwn4_stmt` and `StepSimAStmt` give `RunMAStmt`. -/
theorem runMA_of_parts : runMA_of_parts_stmt := by
  intro hInv hStep p m file hs hw f args hst o ho l c t t' hset hset' htt l₂ r u hrun
  have hI := hInv p m file hs f args hst o ho
  have hI0 := hInv p m file hs f args hst Orc.zero (libOk_zero m file)
  rw [rootRun_eq] at hrun ⊢
  exact iter_sim (hStep p m file hs hw f args hst o ho) hI hI0 _ t l₂ (r, u) hrun t'
    (ReachL.start hset) (ReachL.start hset') htt

/-- **(A), step (d), from the parts**: `ubfreeL_of_zero_stmt` from `invOwn4_stmt` and
`StepSimAStmt`. -/
theorem ubfreeL_of_zero_of_parts (hInv : invOwn4_stmt) (hStep : StepSimAStmt) :
    UBFreeOracleIndep.ubfreeL_of_zero_stmt :=
  ubfreeL_of_zero_of (runMA_of_parts hInv hStep)

/-! ## Rule 6: `StepSimAStmt`'s premises together, at the start of `fn_call_ptr_local.ll`

`x.1 = x'.1 ∧ StRen ∧ InvOwn4 x ∧ InvOwn4 x'` with both
sides reached are satisfiable together, at every `LibOk` oracle `o`, including a non-zero one
(`orcTwo`), on an `alloca` program outside (B) (`premises_local`, `not_noDynAlloc_local`). -/

section Instance
open Equiv.Whole.FnF4PtrLocalExamples Equiv.Whole.FnF4PtrLocalProofExamples

/-- `fn_call_ptr_local.ll`'s set-up returns a call at every oracle. -/
theorem setup_local (o : Orc) : ∃ l c t,
    (Equiv.Whole.mainSetupG localM 2 (pure [] : M (List Val))).run o St.init = .ret l (.ok c, t) := by
  obtain ⟨s1, h⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_inF4 setting_local.1
    setting_local.2.2.1 (Equiv.Corr.lower_F4 _ setting_local.1) o
  refine ⟨[], ⟨.fn 2, [], [], {}⟩, s1, ?_⟩
  unfold Equiv.Whole.mainSetupG
  simp only [bind_pure_comp]
  exact (run_bind_ok h).trans (by simp [run_pure, T.prepend_ret])

/-- **Joint instance of `StepSimAStmt`'s premises** at the start configurations of
`fn_call_ptr_local.ll`: at every `LibOk` oracle `o`, the configuration reached at `o` and the one
reached at `Orc.zero` have the same machine state, renamed states, and both satisfy `InvOwn4`. -/
theorem stepSimPremises_local (o : Orc) (_ho : LibOk localM file o) :
    ∃ x x' : MCfg, ReachL localM 2 (pure []) o x ∧ ReachL localM 2 (pure []) Orc.zero x' ∧
      x.1 = x'.1 ∧ StRen x.2 x'.2 ∧ InvOwn4 x ∧ InvOwn4 x' := by
  obtain ⟨l, c, t, h⟩ := setup_local o
  have hb : InitsBlind localM := initsBlind_of_inF4 setting_local.1 setting_local.2.2.1
  rcases setup_ren hb 2 (RS.pure rfl) o Orc.zero h with h1 | ⟨l', t', h1⟩ | ⟨r', t', h1, hr, ht⟩
  · cases h1
  · obtain ⟨l0, c0, t0, h0⟩ := setup_local Orc.zero
    rw [h0] at h1; cases h1
  · cases r' with
    | error _ => exact hr.elim
    | ok c' =>
      cases hr
      exact ⟨(.call c rootStack, t), (.call c rootStack, t'), ReachL.start h, ReachL.start h1, rfl,
        ht, invOwn4_start _ _ _ setting_local _ _ start_local o _ _ _ h,
        invOwn4_start _ _ _ setting_local _ _ start_local Orc.zero _ _ _ h1⟩

/-- A `LibOk` oracle that is not `Orc.zero`: every internal answer is `2`. -/
def orcTwo : Orc := ⟨fun _ => 2, fun _ => 0⟩

theorem libOk_orcTwo : LibOk localM file orcTwo := ⟨fun _ => by simp [orcTwo], fun _ => rfl⟩

theorem orcTwo_ne_zero : orcTwo ≠ Orc.zero := by
  intro h; have := congrArg (fun o : Orc => o.int 0) h; simp [orcTwo, Orc.zero] at this

/-- The joint instance at the non-zero `LibOk` oracle `orcTwo`. -/
theorem stepSimPremises_local_two :
    ∃ x x' : MCfg, ReachL localM 2 (pure []) orcTwo x ∧ ReachL localM 2 (pure []) Orc.zero x' ∧
      x.1 = x'.1 ∧ StRen x.2 x'.2 ∧ InvOwn4 x ∧ InvOwn4 x' :=
  stepSimPremises_local orcTwo libOk_orcTwo

end Instance

end Equiv.Whole.UBFreeOracleIndepAComposeProof
