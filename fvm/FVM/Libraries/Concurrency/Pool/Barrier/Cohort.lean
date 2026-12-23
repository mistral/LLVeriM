import FVM.Libraries.Concurrency.Pool.Reach
import FVM.Libraries.Concurrency.Pool.Barrier.Moves

/-!
# A cohort at a barrier

Provisional: a module that entered without a language that uses it, so it may change in a minor
release without a deprecated alias.

A _cohort_ is a list of distinct threads, each waiting to arrive at one barrier with one key and
one set of options, its own control to resume at aside: the members of a phase that a language's
threads reach together, such as the threads of a group at the barrier of a loop's iteration. Their
arrivals, in the cohort's order, are moves of the pool (docs: pool, "Barriers in the pool"):

* **An arrival below its phase's count** (`Bar.arrive_open`): at a barrier that has not been
  freed, with no member gone, no count named and no transaction pending, an arrival that names no
  count, changes no pending count, has the key of the phase's arrivals where the barrier is strict,
  and lacks no test it needs, is recorded, and leaves the phase open while the arrivals, its own
  included, stay below the expected number. The pool answers it by `Cfg.barMove_arrive_open`.
* **A cohort enrolls** (`Reach.enroll`): such a cohort, below the count, arrives in its order, by
  moves that do not fault: the pool reaches the configuration where the barrier holds the cohort's
  arrivals after its earlier ones, in order, at the same phase, each member waits for that phase,
  and every other thread, every other barrier, the rendezvous and the memory are as they were.
* **The last arrival closes the phase** (`Bar.arrive_last`): the arrival that brings the phase's
  arrivals to the expected number, and does not forbid closing the phase, closes it: the phase
  goes up by one, with no arrival.
* **A leave before the phase completes waits** (`Cfg.barMove_leave_early`): a wait for a phase
  that has not completed does not move, while the barrier is not strict or the pool not stuck.
-/

namespace FVM.Concurrency

variable {σ μ ε E C R M : Type}

namespace Bar

/-- Key agreement holds for an arrival whose key every arrival of the phase has, where the
barrier is strict: the check finds no other key. -/
private theorem keys_agree {o : Bar} {a : BarArr}
    (hk : o.strict = true → ∀ q ∈ o.arrived, q.2.key = a.key) :
    (o.strict && o.arrived.any (·.2.key != a.key)) = false := by
  cases hs : o.strict
  · rfl
  · simp only [Bool.true_and, List.any_eq_false, bne_iff_ne, ne_eq, Decidable.not_not]
    exact hk hs

/-- **An arrival below its phase's count is recorded and closes nothing.** Provisional: at a
barrier not freed, with no member gone, no count named and no transaction pending, an arrival
that names no count and changes no pending count, has the key of the phase's arrivals where the
barrier is strict, lacks no test it needs, and leaves the phase's arrivals, its own included,
below the expected number (a member gone late counted, `Bar.late`), is answered by its record
alone: no check faults, whatever else it asks, and the phase stays open. -/
theorem arrive_open {o : Bar} {i : Tid} {a : BarArr} (hf : o.freed = false) (hx : o.exited = [])
    (hn : o.need = none) (ht : o.tx = 0)
    (hk : o.strict = true → ∀ q ∈ o.arrived, q.2.key = a.key) (han : a.need = none)
    (hat : a.tx = 0) (har : a.arrives = true) (hu : o.untested a = false)
    (hc : o.arrived.length + 1 < o.expected + o.late) :
    o.arrive i a = .ok (o.record i a) := by
  have hfull : (o.record i a).full = false := by
    simp [full, counted, record, har, hn, han, ht, hat, hx]
    omega
  have hex : o.excess a = false := by
    simp [excess, counted, hn, han, hx]
    omega
  have hto : a.txOut (o.tx + a.tx) = false := by
    rw [ht, hat]; unfold BarArr.txOut; split <;> simp
  rw [arrive_of_pass hu hex hto (by simp [hfull])]
  simp [hf, hx, har, keys_agree hk, han, settle_of_not_full hfull]

/-- **The last arrival closes the phase.** Provisional: at a barrier as for `Bar.arrive_open`, an
arrival as there that brings the phase's arrivals to the expected number exactly (a member gone
late counted), and does not forbid closing its phase (`BarArr.noComplete`), closes it: the phase
goes up by one, with no arrival and no member gone late, and no test has observed the phase before
the new one; the rest of the barrier stays. -/
theorem arrive_last {o : Bar} {i : Tid} {a : BarArr} (hf : o.freed = false) (hx : o.exited = [])
    (hn : o.need = none) (ht : o.tx = 0)
    (hk : o.strict = true → ∀ q ∈ o.arrived, q.2.key = a.key) (han : a.need = none)
    (hat : a.tx = 0) (har : a.arrives = true) (hu : o.untested a = false)
    (hnc : a.noComplete = false) (hc : o.arrived.length + 1 = o.expected + o.late) :
    o.arrive i a =
      .ok { o with phase := o.phase + 1, arrived := [], late := 0, tested := false } := by
  have hfull : (o.record i a).full = true := by
    simp [full, counted, record, har, hn, han, ht, hat, hx]
    omega
  have hex : o.excess a = false := by
    simp [excess, counted, hn, han, hx]
    omega
  have hto : a.txOut (o.tx + a.tx) = false := by
    rw [ht, hat]; unfold BarArr.txOut; split <;> simp
  rw [arrive_of_pass hu hex hto (by simp [hnc])]
  simp only [settle, hfull, ↓reduceIte]
  simp [hf, hx, har, keys_agree hk, han, record, hn, ht, hat]

end Bar

/-- **A leave before its phase completes waits.** Provisional: a wait for phase `n` of a barrier
whose phase has not passed `n` does not move while the barrier is not strict or the pool is not
stuck; the thread still waits. Once the phase has passed `n`, the wait is the leave
(`Cfg.barMove_leave`). -/
theorem Cfg.barMove_leave_early {k : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R} {n : Nat}
    {c : C} {o : Bar} (hb : k.bar? b = some o) (hn : o.phase ≤ n)
    (hs : (o.strict && k.stuck) = false) :
    k.barMove (ε := ε) (M := M) i th (.phase b n c) = none := by
  simp [Cfg.barMove, hb, Nat.not_lt.mpr hn, hs]

/-- **A cohort enrolls.** Provisional: from a configuration whose barrier `b` is not freed, with no
member gone, no count named and no transaction pending, a cohort `cs` of distinct threads, each
waiting to arrive at `b` with key `key` and options `opt` (its own control `c` aside), arrives in
its order by moves that do not fault, while the phase's arrivals, the cohort's included, stay below
the expected number (a member gone late counted). The arrival names no count, changes no pending
count, waits, has the key of the phase's earlier arrivals where the barrier is strict, and lacks
no test it needs. The run emits each member's arrive event at the barrier's phase, in the cohort's
order, and reaches the configuration whose barrier holds the cohort's arrivals after its earlier
ones, in order, at the same phase; each member waits for that phase, to resume at its control;
every other thread and barrier, the rendezvous and the memory are as they were. From an empty
barrier expecting `N`, a cohort of fewer than `N` threads enrolls so. Each move is
`Cfg.barMove_arrive_open`'s; the arrival that completes the phase is `Bar.arrive_last`'s. -/
theorem Reach.enroll {p : Prog σ μ ε E C R M} {po : POrc} {k : Cfg σ μ E C R} {b : Tid} {o : Bar}
    {key : BKey} {opt : ArrOpt} {cs : List Tid} (hb : k.bar? b = some o) (hf : o.freed = false)
    (hx : o.exited = []) (hn : o.need = none) (ht : o.tx = 0)
    (hk : o.strict = true → ∀ q ∈ o.arrived, q.2.key = key) (han : opt.need = none)
    (hat : opt.tx = 0) (har : opt.arrives = true) (hw : opt.wait = true)
    (hu : o.untested (opt.arr key) = false) (hnd : cs.Nodup)
    (hc : o.arrived.length + cs.length < o.expected + o.late)
    (hcs : ∀ t ∈ cs, ∃ th c, k.get t = some th ∧
      th.status = .blocked (.bar (.arrive b key c opt))) :
    ∃ k', Reach p po k (cs.map fun t => (t, .arrive b o.phase opt.kd (opt.arr key))) k' ∧
      k'.bar? b = some { o with arrived := o.arrived ++ cs.map fun t => (t, opt.arr key) } ∧
      (∀ t ∈ cs, ∀ th c, k.get t = some th → th.status = .blocked (.bar (.arrive b key c opt)) →
        k'.get t = some { th with status := .blocked (.bar (.phase b o.phase c)) }) ∧
      (∀ t, t ∉ cs → k'.get t = k.get t) ∧ (∀ b', b' ≠ b → k'.bar? b' = k.bar? b') ∧
      k'.mem = k.mem ∧ k'.rdvs = k.rdvs := by
  induction cs generalizing k o with
  | nil =>
    refine ⟨k, .refl k, by simpa using hb, ?_, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
    intro _ h
    cases h
  | cons t ts ih =>
    obtain ⟨th, c, hg, hst⟩ := hcs t (List.mem_cons_self ..)
    have htts : t ∉ ts := (List.nodup_cons.mp hnd).1
    have hc' : o.arrived.length + 1 < o.expected + o.late := by
      simp only [List.length_cons] at hc; omega
    have hrec :
        o.record t (opt.arr key) = { o with arrived := o.arrived ++ [(t, opt.arr key)] } := by
      rw [Bar.record_of_arrives o t han har]; simp [hat]
    have ha := Bar.arrive_open (i := t) hf hx hn ht hk han hat har hu hc'
    rw [hrec] at ha
    obtain ⟨-, k₁, hm, rfl, hb₁, hg₁, ho₁, -⟩ :=
      Cfg.barMove_arrive_open (ε := ε) (M := M) (c := c) hg hb ha rfl hw
    obtain ⟨k', hr, hb', hmem, hout, hbar, hm', hd'⟩ :=
      ih (k := (k.setBar _).upd t _) (o := { o with arrived := o.arrived ++ [(t, opt.arr key)] })
        hb₁ hf hx hn ht
        (fun hs q hq => by
          rcases List.mem_append.mp hq with hq | hq
          · exact hk hs q hq
          · simp only [List.mem_singleton] at hq; subst hq; rfl)
        hu (List.nodup_cons.mp hnd).2
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hc ⊢; omega)
        (fun t' ht' => by
          obtain ⟨th', c', hg', hs'⟩ := hcs t' (List.mem_cons_of_mem _ ht')
          exact ⟨th', c', by rw [ho₁ t' (fun h => htts (h ▸ ht'))]; exact hg', hs'⟩)
    have hmove : MoveOk p po k t [(t, .arrive b o.phase opt.kd (opt.arr key))]
        ((k.setBar { o with arrived := o.arrived ++ [(t, opt.arr key)] }).upd t
          { th with status := .blocked (.bar (.phase b o.phase c)) }) := by
      simp only [MoveOk, move, hg, hst, Cfg.resume]; exact hm
    refine ⟨k', Reach.trans (Reach.single hmove) hr, by simpa using hb', ?_, ?_, ?_, hm', hd'⟩
    · intro t' ht' th' c' hg' hs'
      rcases List.mem_cons.mp ht' with rfl | ht'
      · rw [hg] at hg'
        cases hg'
        rw [hst] at hs'
        cases hs'
        rw [hout _ htts]; exact hg₁
      · exact hmem t' ht' th' c' (by rw [ho₁ t' (fun h => htts (h ▸ ht'))]; exact hg') hs'
    · intro t' ht'
      simp only [List.mem_cons, not_or] at ht'
      rw [hout t' ht'.2, ho₁ t' ht'.1]
    · intro b' hb''
      rw [hbar b' hb'', Cfg.bar?_upd, Cfg.bar?_setBar, ite_eq_right (by
        rw [show ({ o with arrived := o.arrived ++ [(t, opt.arr key)] } : Bar).id = b from
          (Cfg.bar?_id hb :)]; exact hb'')]

end FVM.Concurrency
