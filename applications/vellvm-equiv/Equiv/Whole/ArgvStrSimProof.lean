import Equiv.Whole.ArgvStrSim

/-!
# The L–L simulation on two names: proofs

Item 1 of `ArgvStrSim`'s list: `obsStrEq_of : StepStrSimStmt → EntryStrStmt → ObsStrEqStmt`.
* `runL_eq`: `runL` is `finish <$>` the set-up's run, then `iter (machineT {} m o)` from the call
  above `rootStack` (`SemM.run_iter`).
* `iter_fst_eq`: a `StepStrSim` lock-step, guarded by a step-closed `P` on the `"todo"` side, gives
  equal machine runs once each end is projected to its result (`iter_natural` moves the
  projection onto the exit edge, then `iter_sim` on `P x ∧ MCfgStrEq sb x x'`).
* `obsL_finish_congr`: `ObsL ∘ finish` reads only the events and the result.
* `mainSetupG_init_stuck`: when `initModule` does not succeed, the set-up never reads the
  arguments, so the two names give the same run.

`EntryStrStmt` (from `mainSetupL_strEq`) and `StepStrSimStmt` are still open; this file assumes
neither, it takes them as hypotheses of `obsStrEq_of`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx FileOk mainSetupG runL)
open Equiv (ObsL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6)

/-- `ObsL` after `finish` reads only the events and the result (not the state). -/
theorem obsL_finish_congr {t₁ t₂ : T Event MEnd} (h : Prod.fst <$> t₁ = Prod.fst <$> t₂) :
    ObsL (Exec.finish <$> t₁) = ObsL (Exec.finish <$> t₂) := by
  cases t₁ with
  | ret l₁ p₁ =>
    cases t₂ with
    | ret l₂ p₂ =>
      rw [T.map_ret, T.map_ret] at h
      obtain ⟨rfl, h'⟩ := T.ret.inj h
      obtain ⟨r₁, s₁⟩ := p₁
      obtain ⟨r₂, s₂⟩ := p₂
      change r₁ = r₂ at h'
      subst h'
      rw [T.map_ret, T.map_ret]
      unfold Exec.finish
      split <;> split <;> simp_all [ObsL]
    | div d => rw [T.map_ret] at h; cases h
  | div d₁ =>
    cases t₂ with
    | ret l₂ p₂ => rw [T.map_ret] at h; cases h
    | div d₂ => cases h; rfl

/-- **The lock-step, lifted to the machine's whole run**: from `MCfgStrEq sb` configurations whose
`"todo"` side satisfies a step-closed `P`, the two machine runs at `o` have the same events and the
same result (`iter_sim` after moving the projection onto the exit edge, `iter_natural`). -/
theorem iter_fst_eq {m : Module} {o : Orc} {sb : BlockId} {P : MCfg → Prop}
    (hS : StepStrSim m o sb P)
    (hP : ∀ x l x', P x → machineT {} m o x = .ret l (.inl x') → P x')
    (x x' : MCfg) (hx : P x) (hr : MCfgStrEq sb x x') :
    (fun p : MEnd => p.1) <$> iter (machineT {} m o) x =
      (fun p : MEnd => p.1) <$> iter (machineT {} m o) x' := by
  have hn := iter_natural (m := T Event) (machineT {} m o)
    (fun p : MEnd => (pure p.1 : T Event (Except Outcome Ret)))
  have e1 : ∀ y, (fun p : MEnd => p.1) <$> iter (machineT {} m o) y = _ :=
    fun y => (map_eq_pure_bind _ _).trans (congrFun hn y)
  rw [e1, e1]
  refine iter_sim (fun a b => P a ∧ MCfgStrEq sb a b) _ _ ?_ x x' ⟨hx, hr⟩
  rintro a b ⟨ha, hab⟩
  obtain ⟨hret, hdiv⟩ := hS a b ha hab
  cases hxa : machineT {} m o a with
  | div d =>
    refine ⟨.div d, ?_, ?_⟩
    · rfl
    · rw [hdiv d hxa]; rfl
  | ret l y =>
    obtain ⟨y', hy', hR⟩ := hret l y hxa
    cases y with
    | inl a' =>
      cases y' with
      | inl b' =>
        refine ⟨.ret l (.inl ⟨(a', b'), hP a l a' ha hxa, hR⟩), ?_, ?_⟩
        · simp [T.map_ret]
        · rw [hy']; simp [T.map_ret]
      | inr _ => exact hR.elim
    | inr r =>
      cases y' with
      | inl _ => exact hR.elim
      | inr r' =>
        refine ⟨.ret l (.inr r.1), ?_, ?_⟩
        · simp [T.map_ret]
        · rw [hy']; simp [T.map_ret, show r'.1 = r.1 from hR.1]

/-- When `initModule` does not succeed at `o`, `mainSetupG`'s run does not read the arguments. -/
theorem mainSetupG_init_stuck {m : Module} {f : FnId} (a₁ a₂ : M (List Val)) {o : Orc}
    (ht : ∀ l s, (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init ≠
      .ret l (.ok (), s)) :
    (mainSetupG m f a₁).run o St.init = (mainSetupG m f a₂).run o St.init := by
  unfold mainSetupG
  rw [SemM.run_bind, SemM.run_bind]
  generalize hi : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = t at ht
  cases t with
  | div d => rfl
  | ret l p =>
    obtain ⟨r, s'⟩ := p
    cases r with
    | error e => rfl
    | ok u => exact (ht l s' rfl).elim

/-- **`runL` as the set-up's run, then the machine at fixed oracles** (`SemM.run_iter`). -/
theorem runL_eq (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) :
    runL m f args o = Exec.finish <$> ((mainSetupG m f args).run o St.init >>= fun p =>
      match p with
      | (.ok c, s) => iter (machineT {} m o) (.call c rootStack, s)
      | (.error e, s) => pure (.error e, s)) := by
  unfold runL runSetup
  rw [SemM.run_bind]
  congr 2; funext p; obtain ⟨r, s⟩ := p
  cases r with
  | error e => rfl
  | ok c => exact SemM.run_iter _ o _ s

/-- `Prod.fst <$>` commutes with `prepend`. -/
theorem map_fst_prepend {α β : Type} (l : List Event) (t : T Event (α × β)) :
    Prod.fst <$> T.prepend l t = T.prepend l (Prod.fst <$> t) := by
  cases t with
  | ret l' a => simp only [T.prepend_ret, T.map_ret]
  | div d => rfl

/-- **Step (iii) part 2b(b), item 1: the whole-run equality from the lock-step and the entry.**
When `initModule` succeeds at `oracleOf6`, `EntryStrStmt` gives related start configurations
(the `"todo"` one is `ReachL`'s `start`), and `StepStrSimStmt`, lifted by `iter_fst_eq` along
`ReachL`'s `step`, gives the same events and result. Otherwise both set-ups stop in `initModule`,
before the arguments are read (`mainSetupG_init_stuck`). -/
theorem obsStrEq_of (hS : StepStrSimStmt) (hE : EntryStrStmt) : ObsStrEqStmt := by
  intro p m f fn file hp hc hR hF hmi hf hty
  rw [oracleOf6_file p m file, runL_eq, runL_eq]
  generalize ho : oracleOf6 p m "todo" = o
  by_cases hi : ∃ l s1, (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init =
      .ret l (.ok (), s1)
  · obtain ⟨l, s1, hi⟩ := hi
    subst ho
    obtain ⟨c, sA, sB, hA, hB, hr⟩ := hE p m f fn file hp hc hR hF hmi hf hty l s1 hi
    rw [hA, hB]
    apply obsL_finish_congr
    simp only [T.ret_bind, map_fst_prepend]
    congr 1
    exact (iter_fst_eq (hS p m f fn hp hc hR hmi hf hty l s1 hi)
      (fun x l x' hx h => ReachL.step hx h) _ _ (ReachL.start hA) hr).symm
  · rw [mainSetupG_init_stuck (argcArgsL file) (argcArgsL "todo")
      (fun l s h => hi ⟨l, s, h⟩)]

end Equiv.Whole.ArgvStrEq
