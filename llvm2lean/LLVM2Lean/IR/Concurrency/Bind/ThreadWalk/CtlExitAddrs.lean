import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlStack

/-!
# Exit processing keeps the address table and creates no thread

`ctl_exitFrame_addrs`: the step of the start frame's exit processing (`CtlExit`), when no exit
handler is registered, keeps the address table and ends in no thread creation. The entry
function's own exit (`exit = some .main`) never steps (`ctl_exitMain_none`); a return
(`exit = some (.ret v)`) ends at the return control (`ctl_exitRet`), and its run keeps the table:
`exitStep` with no handler is a `get` then a `pure` (`tstepT_exitRet_addrs`, by hand, as
`CtlAtexit.lean`'s `exitStep_hh`; the generic walk of `exitStep` does not finish).

The move-level corollaries for a thread in exit processing (`ThrExit`): the move makes no thread
(`exit_no_new`) and keeps the mover's table (`exit_addrs_self`).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

set_option linter.unusedSectionVars false

namespace LLVM2Lean.IR.ThreadWalk

section Kinds
variable {pick : Pick} {m : Module} {i : Tid}

/-- **A return's exit processing, with no handler, keeps the address table** (the thread step). -/
theorem tstepT_exitRet_addrs [Who] {e : EnvFrame} {v : Val} {st : List CallFrame} (A : Addrs)
    (he : e.exit = some (.ret v)) :
    HT (fun s : StG (GMem pick) => s.atexit.handlers = [] ∧ s.addrs = A)
      (tstepT (H := GMem pick) {} m i (.mach (.exec (.env e) st))) (fun _ s => s.addrs = A) := by
  have hn : threadCallAt? m (.exec (.env e) st) = none := by simp [threadCallAt?, he]
  unfold tstepT
  refine HT.bind HT.modify' fun _ => HT.pre (P' := fun s : StG (GMem pick) =>
    s.atexit.handlers = [] ∧ s.addrs = A) ?_ fun s ⟨s0, h, hs⟩ => by subst hs; exact h
  dsimp only
  rw [hn]
  dsimp only
  refine HT.bind (machStep_ht (closed_addrs A) ?_) fun x => ?_
  · rw [mstep_exec, map_eq_pure_bind]
    refine HT.bind (Q := fun _ (s : StG (GMem pick)) => s.addrs = A) ?_
      fun _ => HT.pure' fun _ h => h
    show HT _ (envStep (H := GMem pick) {} m e) _
    unfold envStep
    simp only [he]
    unfold exitStep
    refine HT.get_bind fun s hs => ?_
    have h0 : s.atexit.handlers = [] := hs.1
    dsimp only
    rw [h0]
    exact HT.pure' fun _ h => h.1.2
  · rcases x with s' | r
    · exact HT.pure' fun _ h => h
    · exact ht_of_ops (closed_addrs A) fun _ => threadEnd_opsK _ _

end Kinds

/-- **Exit processing keeps the address table and creates no thread** (no exit handler
registered, which the fragment's steps keep: `ctl_atexit_keep`). -/
theorem ctl_exitFrame_addrs {pick : Pick} {m : Module} {i : Tid} {e : EnvFrame}
    {st : List CallFrame} {st₀ : StG (GMem pick)} (hsp : m.spawns = true)
    (he : e.exit = some .main ∨ ∃ v, e.exit = some (.ret v))
    (hat : st₀.atexit.handlers = []) :
    StepCtl pick m i (.mach (.exec (.env e) st)) st₀ fun nx s₁ =>
      s₁.addrs = st₀.addrs ∧ ∀ c₀ s₀ k kd, nx ≠ .spawn c₀ s₀ k kd := by
  rcases he with hx | ⟨v, hx⟩
  · intro o x l nx s₁ hr
    exact (ctl_exitMain_none hsp hx o x l nx s₁ hr).elim
  · intro o x l nx s₁ hr
    refine ⟨?_, fun c₀ s₀ k kd h => ?_⟩
    · have hr' := hr
      rw [pg_step hsp] at hr'
      letI : Who := Who.ofTid i
      exact HT.bind (tstepT_exitRet_addrs st₀.addrs hx)
        (fun a => ht_raiseDeferred (pick := pick) (Q := fun _ s => s.addrs = st₀.addrs) a)
        o ((Pg pick m).L.set x st₀) l nx s₁ ⟨hat, rfl⟩ hr'
    · rw [ctl_exitRet hsp hx hat o x l nx s₁ hr] at h
      cases h

section Move
variable {pick : Pick} {m : Module} {po : POrc}
  {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid} {th : ThrG pick}
  {l : List (Ev Event BAcc)}

/-- **A move of a thread in exit processing**: the answer of a step that keeps the table and
creates no thread. -/
theorem exit_step (hsp : m.spawns = true) (hwf : ThrExit m th)
    (hat : th.st.atexit.handlers = []) (hk : k.get i = some th)
    (hm : MoveOk (Pg pick m) po k i l k') :
    ∃ l₀ nx s₁, k' = k.after (Pg pick m) i th l₀ s₁ nx ∧ s₁.addrs = th.st.addrs ∧
      ∀ c₀ s₀ kk kd, nx ≠ .spawn c₀ s₀ kk kd := by
  unfold ThrExit at hwf
  cases hst : th.status with
  | run c =>
    rw [hst] at hwf
    obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hst hm
    cases c with
    | mach ms =>
      cases ms with
      | exec cf st =>
        cases cf with
        | env e =>
          obtain ⟨h1, h2⟩ := ctl_exitFrame_addrs (st := st) hsp hwf.1 hat (po.thr i) k.mem l₀ nx
            s₁ hr
          exact ⟨l₀, nx, s₁, rfl, h1, h2⟩
        | fn _ => exact hwf.elim
      | call _ _ => exact hwf.elim
      | ret _ _ => exact hwf.elim
    | init _ => exact hwf.elim
    | answer _ _ _ => exact hwf.elim
    | sync _ _ _ => exact hwf.elim
    | wait _ _ => exact hwf.elim
  | blocked w => rw [hst] at hwf; exact hwf.elim
  | done r => rw [hst] at hwf; exact hwf.elim

/-- **A thread in exit processing creates no thread.** -/
theorem exit_no_new (hsp : m.spawns = true) (hwf : ThrExit m th)
    (hat : th.st.atexit.handlers = []) (hk : k.get i = some th)
    (hm : MoveOk (Pg pick m) po k i l k') {t : Tid} (hn : k.get t = none) : k'.get t = none := by
  obtain ⟨l₀, nx, s₁, rfl, -, hns⟩ := exit_step hsp hwf hat hk hm
  cases hu : (k.after (Pg pick m) i th l₀ s₁ nx).get t with
  | none => rfl
  | some u =>
    obtain ⟨c₀, s₀, kk, kd, h, -⟩ := after_get_new hk hn hu
    exact absurd h (hns c₀ s₀ kk kd)

/-- **A thread in exit processing keeps its address table.** -/
theorem exit_addrs_self (hsp : m.spawns = true) (hwf : ThrExit m th)
    (hat : th.st.atexit.handlers = []) (hk : k.get i = some th)
    (hm : MoveOk (Pg pick m) po k i l k') :
    ∀ th', k'.get i = some th' → th'.st.addrs = th.st.addrs := by
  obtain ⟨l₀, nx, s₁, rfl, ha, -⟩ := exit_step hsp hwf hat hk hm
  intro th' h
  rw [cfgAfter_self hk] at h
  cases h
  exact ha

end Move

end LLVM2Lean.IR.ThreadWalk
