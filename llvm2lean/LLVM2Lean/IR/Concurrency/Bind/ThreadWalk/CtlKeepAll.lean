import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlInit

/-!
# The kinds `CtlKeep.lean` leaves open, closed

`CtlKeep.lean`'s `ctl_kp_of`, `ctl_win_of` and `ctl_addrs_of` leave hypotheses; `CtlInit.lean`
proves the set-up's (`ctl_init_win`), a call instruction's (`ctl_kp_call`) and the fragment's
thread calls but `pthread_exit` (`ctl_kp_thread`). Here the rest:

* a call instruction keeps the windows' counters in any module that spawns (`ctl_callKeep`, the
  form `SlCallKeep` asks);
* the answers keep `CK.KP` (`ctl_kp_answer`): `withLimits` enters an activation (a `0` pushed on
  `fwins`) and exits it (popped), so `fwins` is kept across the pair (`CI.ht_withLimits_kp`); a
  failing `pthread_create`'s store, under `tryCatch`, may fault inside the pair, but its handler
  answers a reason, and the step then ends `unsupported` (`CI.ht_failedStore_kp`);
* `pthread_exit` keeps the address table (`ctl_exitCall_addrs`, a walk of `freeThreadStack`).

Hence the hypothesis-free fragment forms `ctl_win` and `ctl_addrs`.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

set_option linter.unusedSectionVars false

namespace LLVM2Lean.IR.ThreadWalk

/-- **A call instruction keeps the windows' counters** (`SlCallKeep`, for any module that
spawns: `slCallKeep_of pick := ctl_callKeep (by decide)`). -/
theorem ctl_callKeep {pick : Pick} {m : Module} (hsp : m.spawns = true) :
    ∀ (i : Tid) (st₀ : StG (GMem pick)) (fr : FnFrame) (st : List CallFrame) (c : Call),
      InstAt m fr (.call c) →
      StepCtl pick m i (.mach (.exec (.fn fr) st)) st₀ fun _ s₁ =>
        s₁.mem.mem.nwin = st₀.mem.mem.nwin ∧ s₁.mem.mem.fwins = st₀.mem.mem.fwins := by
  intro i st₀ fr st c hi o x l nx s₁ hr
  have e : (s₁.addrs, s₁.mem.mem.nwin, s₁.mem.mem.fwins) =
      (st₀.addrs, st₀.mem.mem.nwin, st₀.mem.mem.fwins) := ctl_kp_call hsp hi o x l nx s₁ hr
  simp only [Prod.mk.injEq] at e
  exact e.2

namespace CI

section AnsWalk
variable {pk : Pick} {w : Who} {α γ : Type}

set_option hygiene false in
local notation "AX" => CK.KP (pick := pk)
set_option hygiene false in
local notation "MX" => MG (GMem pk)

/-- Prove `Fixes CK.KP x` by walking `x`, the state updates' side goals by `rfl`. -/
local macro "axw" : tactic => `(tactic| semwalk (disch := first | rfl | trivial | (intros; rfl)))

theorem kc_threadId (t : Tid) : Fixes AX (threadId? (H := GMem pk) t) := by
  unfold threadId?; axw
theorem kc_joinDone (t : Tid) : Fixes AX (joinDone (H := GMem pk) t) := by
  unfold joinDone; axw
theorem kc_joinedChecks (e : EnvFrame) (dc : Decl) (p : Val) :
    Fixes AX (joinedChecks (H := GMem pk) e dc p) := by
  unfold joinedChecks; axw
theorem kc_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    Fixes AX (builtinResult (H := GMem pk) e dc args v) := by
  unfold builtinResult; axw

/-- The answers' common end: the result checked (`builtinResult`), the return control. -/
local macro "ans_tail" : tactic =>
  `(tactic| ((try simp only [pure_bind]); exact HT.bind (CK.ht_kp (kc_builtinResult _ _ _ _) _) fun _ => HT.pure' fun _ h => h))

/-- The counters between an activation's entry and its exit: a `0` on `fwins`. -/
def KPM (K : Addrs × Nat × List Nat) : Addrs × Nat × List Nat := (K.1, K.2.1, 0 :: K.2.2)

/-- **An activation's entry and exit keep `CK.KP` across the pair** (`withLimits`, its body
keeping `CK.KP`). -/
theorem ht_withLimits_kp (e : EnvFrame) {x : MX α} (hx : Fixes AX x) (K : Addrs × Nat × List Nat) :
    HT (fun s : StG (GMem pk) => CK.KP s = K) (withLimits (H := GMem pk) e x (fun _ => false))
      (fun _ s => CK.KP s = K) := by
  unfold withLimits
  refine HT.bind (Q := fun _ s => CK.KP s = KPM K) ?_ fun mark => ?_
  · intro o s l a s₁ hp hr
    obtain ⟨h1, h2, h3, -⟩ := access_actMark_ht (w := w) e.attrs.nofree s o s l a s₁
      ⟨rfl, rfl, rfl, Nat.le_refl _⟩ hr
    subst hp
    show (s₁.addrs, s₁.mem.mem.nwin, s₁.mem.mem.fwins) =
      (s.addrs, s.mem.mem.nwin, 0 :: s.mem.mem.fwins)
    rw [h1, h2, h3]
  refine HT.bind HT.modify' fun _ => HT.pre (P' := fun s => CK.KP s = KPM K) ?_
    fun s ⟨s0, h, hs⟩ => by subst hs; exact h
  refine HT.bind (CK.ht_kp hx _) fun r => ?_
  refine HT.bind (Q := fun _ s => CK.KP s = K) ?_ fun _ => HT.pure' fun _ h => h
  unfold exitLimits
  refine HT.ite' (fun h => absurd h (by simp)) fun _ => ?_
  refine HT.bind (Q := fun _ s => CK.KP s = K) ?_ fun _ =>
    HT.mono' HT.modify' fun _ s ⟨s0, h, hs⟩ => by subst hs; exact h
  intro o s l a s₁ hp hr
  obtain ⟨h1, h2, h3, -⟩ := access_actExit_ht (w := w) s o s l a s₁
    ⟨rfl, rfl, rfl, Nat.le_refl _⟩ hr
  have e' : (s.addrs, s.mem.mem.nwin, s.mem.mem.fwins) = (K.1, K.2.1, 0 :: K.2.2) := hp
  simp only [Prod.mk.injEq] at e'
  show (s₁.addrs, s₁.mem.mem.nwin, s₁.mem.mem.fwins) = K
  rw [h1, h2, h3, e'.1, e'.2.1, e'.2.2]
  rfl

/-- `tryCatch` of a step that answers `none` only from a state `R`, whose handler never answers
`none`. -/
theorem ht_tryCatch_none' {x : MX (Option γ)} {h : Outcome → MX (Option γ)}
    {P R : StG (GMem pk) → Prop}
    (hx : HT P x (fun r s => r = none → R s))
    (hh : ∀ e, HT (fun _ => True) (h e) (fun r _ => r ≠ none)) :
    HT P (tryCatch x h) (fun r s => r = none → R s) := by
  intro o s l r s₂ hp hr
  rw [SemM.run_tryCatch] at hr
  cases hxr : x.run o s with
  | div d => rw [hxr] at hr; cases hr
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at hr
    cases r₁ with
    | ok a =>
      simp only [T.ret_bind, T.prepend_ret] at hr
      cases hr
      exact hx o s l₁ _ _ hp hxr
    | error e =>
      simp only [T.ret_bind] at hr
      obtain ⟨l₂, h₂, rfl⟩ := T.prepend_eq_ret hr
      intro hn
      exact absurd hn (hh e o s₁ l₂ r s₂ trivial h₂)

/-- **A failing `pthread_create`'s store** keeps `CK.KP` when it answers no reason. -/
theorem ht_failedStore_kp (e : EnvFrame) (dc : Decl) (p : Val) (K : Addrs × Nat × List Nat) :
    HT (fun s : StG (GMem pk) => CK.KP s = K) (failedStore (H := GMem pk) e dc p)
      (fun r s => r = none → CK.KP s = K) := by
  unfold failedStore
  refine HT.bind (CK.ht_kp kc_chooseInt K) fun x => ?_
  split
  · exact HT.pure' fun _ _ h => by cases h
  · refine ht_tryCatch_none' ?_ fun _ => HT.pure' fun _ _ h => by cases h
    exact HT.bind (ht_withLimits_kp _ (kc_storeArg _ _ _ _) K) fun _ => HT.pure' fun _ h _ => h

/-- **The answers' step keeps `CK.KP`** on the runs that end without a fault. -/
theorem ht_answerStep_kp (m : Module) (a : ThreadAnswer) (e : EnvFrame) (st : List CallFrame)
    (K : Addrs × Nat × List Nat) :
    HT (fun s : StG (GMem pk) => CK.KP s = K) (answerStep (H := GMem pk) m a e st)
      (fun _ s => CK.KP s = K) := by
  unfold answerStep
  refine HT.bind (CK.ht_kp (kc_decl? _ _) K) fun dc => ?_
  ht_zeta
  split
  · refine HT.bind (CK.ht_kp (kc_threadId _) K) fun v => ?_
    refine HT.bind (ht_withLimits_kp e (kc_storeArg _ _ _ _) K) fun _ => ?_
    ans_tail
  · refine HT.bind (ht_failedStore_kp e dc _ K) fun why => ?_
    cases why with
    | none =>
      refine HT.pre (P' := fun s => CK.KP s = K) ?_ fun s h => h rfl
      ans_tail
    | some why =>
      simp only [pure_bind]
      refine HT.bind HT.any fun _ => ?_
      exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
  · refine HT.bind (CK.ht_kp (kc_joinDone _) K) fun _ => ?_
    refine HT.bind (CK.ht_kp (kc_joinedChecks _ _ _) K) fun null => ?_
    ht_zeta
    split
    · simp only [pure_bind]
      split
      · ans_tail
      · refine HT.bind (ht_withLimits_kp e (kc_storeArg _ _ _ _) K) fun _ => ?_
        ans_tail
    · exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false
  · exact HT.bind (Q := fun _ _ => False) HT.throw' fun _ => HT.of_false

end AnsWalk

end CI

section Kinds
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)}

/-- **The answers keep the address table and the windows' counters** (`ctl_kp_of`'s `hans`). -/
theorem ctl_kp_answer {a : ThreadAnswer} {e : EnvFrame} {st : List CallFrame}
    (hsp : m.spawns = true) :
    StepCtl pick m i (.answer a e st) st₀ fun _ s₁ => CK.KP s₁ = CK.KP st₀ := by
  refine stepCtl_of_inv hsp (fun s => CK.KP s = CK.KP st₀) (fun _ => rfl) ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.modify' fun _ => ?_
  refine HT.pre (P' := fun s => CK.KP s = CK.KP st₀) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
  dsimp only
  exact CI.ht_answerStep_kp m a e st _

end Kinds

/-! ## `pthread_exit` keeps the address table -/

section FAExit
variable {pick : Pick} [Who]

@[semwalk] theorem fa_checkStackFree (bs : Stack → List BlockId) (note : Bool) :
    Fixes (StG.addrs (H := GMem pick)) (checkStackFree (H := GMem pick) bs note) :=
  fa_of_ops fun _ => CS.checkStackFree_ops _ _

@[semwalk] theorem fa_freeThreadStack :
    Fixes (StG.addrs (H := GMem pick)) (freeThreadStack (H := GMem pick)) := by
  unfold freeThreadStack; fa_walk

theorem fa_threadCall_exit (m : Module) (t : Tid) (dc : Decl) (e : EnvFrame) (st : List CallFrame) :
    Fixes (StG.addrs (H := GMem pick)) (threadCall (H := GMem pick) m t .exit dc e st) := by
  unfold threadCall
  refine Fixes.bind (fa_of_nonHeap (fixes_threadPrelude _ _ _)) fun args => ?_
  rcases args with _ | ⟨v, _ | ⟨v2, rest⟩⟩ <;> dsimp only <;> fa_walk

end FAExit

section Frag
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)}

/-- **`pthread_exit` keeps the address table** (`ctl_addrs_of`'s `hexa`). -/
theorem ctl_exitCall_addrs {e : EnvFrame} {dc : Decl} {st : List CallFrame}
    (hf : threadCallAt? m (.exec (.env e) st) = some (.exit, dc, e, st)) :
    StepCtl pick m i (.mach (.exec (.env e) st)) st₀ fun _ s₁ => s₁.addrs = st₀.addrs := by
  refine stepCtl_fa ?_
  unfold tstep
  split
  · letI : Who := Who.ofTid i
    refine Fixes.bind ?_ fun _ => fa_raiseDeferred _
    unfold tstepT
    refine Fixes.bind (Fixes.modify' fun _ => rfl) fun _ => ?_
    dsimp only
    rw [hf]
    exact fa_threadCall_exit _ _ _ _ _
  · letI : Who := Who.main
    refine Fixes.map ?_
    unfold sstep
    dsimp only
    rw [hf]
    exact Fixes.bind (fa_threadCall_exit _ _ _ _ _) fun _ => fa_oneThreadNext _

/-- **Every step from a well-formed control of the fragment but the set-up keeps the address
table** (`ctl_addrs_of` with every kind proved). -/
theorem ctl_addrs {c : TCtlG (GMem pick)} (hfr : m.SumFrag = true) (hsp : m.spawns = true)
 (hc : CtlWf m c) (hi : ∀ su, c ≠ .init su) :
    StepCtl pick m i c st₀ fun _ s₁ => s₁.addrs = st₀.addrs :=
  ctl_addrs_exit hfr hsp hc hi fun ms dc e st' h hf => by
    subst h
    obtain rfl := ck_threadCallAt?_some hf
    exact ctl_exitCall_addrs hf

/-- **The windows' counters of every step from a well-formed control of the fragment**
(`WinStep`; `ctl_win_of` with every kind proved). -/
theorem ctl_win {c : TCtlG (GMem pick)} (hfr : m.SumFrag = true) (hsp : m.spawns = true)
 (hc : CtlWf m c) : StepCtl pick m i c st₀ (WinStep m c st₀) :=
  ctl_win_ans hfr hsp hc fun _ _ _ h => by subst h; exact ctl_kp_answer hsp

end Frag

end LLVM2Lean.IR.ThreadWalk
