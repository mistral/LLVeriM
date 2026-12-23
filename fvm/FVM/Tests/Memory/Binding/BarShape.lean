import FVM.Libraries.Memory.Binding.BarShape

/-!
# Tests of `FVM.Libraries.Memory.Binding.BarShape`: the pool's runs keep their objects apart

* **From the start's configuration** (`stop_barApart_init`, `stopMoves_barApart_init`): a run that
  ends at its first fault keeps its barriers and rendezvous apart when no failed join names one of
  them; the start agrees with the empty log (`Cfg.init_shapeInv`) and has no object
  (`Cfg.init_objsOk`).
* **A program that never requests a barrier's creation** (`stopMoves_noNewBar_init`): from the
  start, its moves before the fault emit arrivals, leaves, drops and rendezvous events as their only
  barrier events.
* **The hypothesis on failed joins is needed** (`logJ`): a barrier's creation, then a failed join
  of the barrier's id (the join finds no thread there, `Cfg.resume`). The failed join names the
  barrier, so the log does not keep its barriers apart (`not_barApart_logJ`), and it is the log
  `NoBarJoin` excludes (`not_noBarJoin_logJ`). A rendezvous is an object as a barrier is
  (`PoolEv.objOk?`): a failed join of a rendezvous's id breaks both (`not_barApart_logJR`,
  `not_noBarJoin_logJR`).
* **The gates on rendezvous events** (`logM`, `logN`, `logQ`): a meeting's arrival and its leave
  are the only rendezvous events `MeetsOnly` allows (`meetsOnly_logM`); a rendezvous's creation is
  not (`not_meetsOnly_logN`) but has no quit (`noQuit_logN`); a quit breaks `NoQuit`
  (`not_noQuit_logQ`); a log with no rendezvous event meets both (`NoRdv.meetsOnly`,
  `NoRdv.noQuit`, `noRdv_logJ`).
-/

open FVM.Memory.Binding

namespace FVM.Tests.Memory.Binding.BarShapeTests

open FVM FVM.Concurrency

variable {σ μ ε E C R M : Type}

/-- A run from the start that ends at its first fault keeps its barriers apart. -/
theorem stop_barApart_init {p : Prog σ μ ε E C R M} {po : POrc} {m : μ} {s₀ : σ} {c₀ : C}
    {L : List (Ev E M)} {i : Tid} {f : Fault ε} (h : PostUB.FaultRun .stop p po (Cfg.init m s₀ c₀) L i f)
    (hj : NoBarJoin L) : BarApart L :=
  h.stop_barApart (Cfg.init_shapeInv m s₀ c₀) (Cfg.init_objsOk m s₀ c₀) hj

/-- The moves of a run from the start that ends at its first fault keep their barriers apart. -/
theorem stopMoves_barApart_init {p : Prog σ μ ε E C R M} {po : POrc} {m : μ} {s₀ : σ} {c₀ : C}
    {ms : List (Tid × List (Ev E M))} (h : StopMoves (ε := ε) p po (Cfg.init m s₀ c₀) ms)
    (hj : NoBarJoin (logOf ms)) : BarApart (logOf ms) :=
  h.barApart (Cfg.init_shapeInv m s₀ c₀) (Cfg.init_objsOk m s₀ c₀) hj

/-- From the start, a program that never requests a barrier's creation emits, before its first
fault, arrivals, leaves, drops and rendezvous events as its only barrier events. -/
theorem stopMoves_noNewBar_init {p : Prog σ μ ε E C R M} {po : POrc} {m : μ} {s₀ : σ} {c₀ : C}
    {ms : List (Tid × List (Ev E M))} (hp : p.NoNewBarReq)
    (h : StopMoves (ε := ε) p po (Cfg.init m s₀ c₀) ms) :
    ∃ ms₀ i l, ms = ms₀ ++ [(i, l)] ∧
      ∀ e ∈ logOf ms₀, e.2.isBarOrRdv = true →
        (∃ c, e.2.barOk? = some c ∧ ∀ c', e.2 ≠ .newBar c') ∨ ∃ r x, e.2 = .rdv r x := by
  obtain ⟨ms₀, i, l, hms, h1, -⟩ := h.noNewBar hp (Cfg.init_noNewBarWait m s₀ c₀)
  exact ⟨ms₀, i, l, hms, h1⟩

/-- The start's thread creates barrier `[0]`, then joins `[0]`, which is no thread: the join
fails. -/
def logJ : List (Ev Unit Unit) := [([], .newBar [0]), ([], .badJoin [0] .absent)]

/-- The failed join is no barrier event and names the barrier. -/
theorem not_barApart_logJ : ¬ BarApart logJ := by
  intro h
  have := (h ([], .newBar [0]) (by simp [logJ]) [0] rfl ([], .badJoin [0] .absent)
    (by simp [logJ])).2 rfl rfl
  simp [PoolEv.names] at this

/-- `logJ` is the log `NoBarJoin` excludes. -/
theorem not_noBarJoin_logJ : ¬ NoBarJoin logJ := fun h =>
  h ([], .newBar [0]) (by simp [logJ]) [0] rfl ([], .badJoin [0] .absent) (by simp [logJ]) .absent
    rfl

/-- `logJ` has no rendezvous event, so its rendezvous events are meetings' and it quits none. -/
theorem noRdv_logJ : NoRdv logJ ∧ MeetsOnly logJ ∧ NoQuit logJ := by
  have h : NoRdv logJ := by
    intro e he r x hx
    simp only [logJ, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> cases hx
  exact ⟨h, h.meetsOnly, h.noQuit⟩

/-- The start's thread creates rendezvous `[0]`, then joins `[0]`, which is no thread: the join
fails. -/
def logJR : List (Ev Unit Unit) := [([], .rdv [0] .new), ([], .badJoin [0] .absent)]

/-- The failed join is no barrier event and names the rendezvous. -/
theorem not_barApart_logJR : ¬ BarApart logJR := by
  intro h
  have := (h ([], .rdv [0] .new) (by simp [logJR]) [0] rfl ([], .badJoin [0] .absent)
    (by simp [logJR])).2 rfl rfl
  simp [PoolEv.names] at this

/-- `logJR` is a log `NoBarJoin` excludes. -/
theorem not_noBarJoin_logJR : ¬ NoBarJoin logJR := fun h =>
  h ([], .rdv [0] .new) (by simp [logJR]) [0] rfl ([], .badJoin [0] .absent) (by simp [logJR])
    .absent rfl

/-- Two threads arrive at meeting `0` of rendezvous `[2]`, a synchronising arrival and one that
synchronises with nothing, and leave it. -/
def logM : List (Ev Unit Unit) :=
  [([0], .rdv [2] (.meet 0 .sync)), ([1], .rdv [2] (.meet 0 .unsync)),
    ([0], .rdv [2] (.gathered 0)), ([1], .rdv [2] (.gathered 0))]

/-- `logM`'s rendezvous events are meetings' arrivals and leaves. -/
theorem meetsOnly_logM : MeetsOnly logM := by
  intro e he r x hx
  simp only [logM, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> cases hx
  · exact .inl ⟨0, .sync, rfl⟩
  · exact .inl ⟨0, .unsync, rfl⟩
  · exact .inr ⟨0, rfl⟩
  · exact .inr ⟨0, rfl⟩

/-- `logM` quits no rendezvous. -/
theorem noQuit_logM : NoQuit logM := meetsOnly_logM.noQuit

/-- The start's thread creates rendezvous `[0]`, then arrives at its meeting `0`. -/
def logN : List (Ev Unit Unit) := [([], .rdv [0] .new), ([], .rdv [0] (.meet 0 .sync))]

/-- A rendezvous's creation is no meeting's arrival or leave. -/
theorem not_meetsOnly_logN : ¬ MeetsOnly logN := by
  intro h
  rcases h ([], .rdv [0] .new) (by simp [logN]) [0] .new rfl with ⟨n, kd, h⟩ | ⟨n, h⟩ <;> cases h

/-- `logN` quits no rendezvous. -/
theorem noQuit_logN : NoQuit logN := by
  intro e he r kd hq
  simp only [logN, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> cases hq

/-- The start's thread creates rendezvous `[0]`, then quits it. -/
def logQ : List (Ev Unit Unit) := [([], .rdv [0] .new), ([], .rdv [0] (.quit .sync))]

/-- A quit breaks `NoQuit`. -/
theorem not_noQuit_logQ : ¬ NoQuit logQ := fun h =>
  h ([], .rdv [0] (.quit .sync)) (by simp [logQ]) [0] .sync rfl

end FVM.Tests.Memory.Binding.BarShapeTests
