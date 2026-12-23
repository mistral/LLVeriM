import FVM.Libraries.Concurrency.Pool.Barrier.Moves

/-!
# Independent barrier events

Two threads' moves at one barrier touch a common object, so footprints never make them independent
(`Apart`). Their effects do, for the pairs this module names (docs: pool, "Barrier operations
that commute"):

* **The independence** (`PoolEv.BarIndep`), a relation on the events of two barrier moves at one
  barrier: two arrivals of one phase, both counted (`arrives`), that name the same count, change
  the pending count alike, name the same bound on it, and must not complete their phase nor exceed
  what it still expects alike (`PoolEv.arrive`'s last field, the arrival as the barrier read it,
  carries them); an arrival counted in its phase that names no count, leaves the pending count, and
  may complete its phase and exceed what it still expects, then a drop of one phase; two drops of
  one phase; a leave of a phase and an arrival or drop of a later one, either way round; and two
  leaves. A drop's phase is the one the pool logs it at, the first it may count in
  (`Bar.dropPhase`).
* **The diamond** (`Cfg.barMove_indep`): two moves of two threads whose events are independent
  answer in the other order with the same events, and end in configurations equal up to the order
  of the barrier's arrivals and members gone (`Cfg.PermBars`). Of an arrival and another arrival
  or a drop of one phase in a row, the first completes no phase, and the second, naming the same
  count, would complete none if it came first (`BarOp.full_record_of_arrive`). Of two drops logged
  at one phase in a row, both members arrived in the phase or neither did, so neither, counted
  first, completes it (`BarOp.drops_open`).

An arrival and a drop of one phase are not independent when the arrival names a count: while the
phase has none yet, the arrival may complete the phase alone if it comes first, and the drop then
records the next phase; nor are two arrivals that name different counts. A drop and then an
arrival of one phase are not independent, whatever the arrival names: a count named in the phase,
by the arrival or by an earlier arrival, is met by the phase's arrivals alone, which a drop does not
add to, so the arrival, counted first, may complete the phase where the drop did not, and the drop
then records the next phase. The arrival that completes a phase is not independent of a leave of
it, nor of an arrival of the next phase. A drop by a member that arrived in the phase is logged at
the next phase, the first it may count in (`Bar.dropPhase`); it completes no phase, so a leave of
the phase it arrived in still does not wait for it.

The independence reads only the events, so the re-orderings it allows are decided on a log
(`SwapEqBy`, `Pool.Reinterleave`), and a system whose independent moves commute (`SwapSys`,
`Pool.Swap`) closes the runs under them.
-/

namespace FVM.Concurrency

variable {σ μ ε E C R M : Type}

/-- **The barrier and phase of an arrival or a drop event**; none for the other events. -/
def PoolEv.opPhase? : PoolEv E M → Option (Tid × Nat)
  | .arrive b n _ _ | .drop b n _ => some (b, n)
  | _ => none

/-- **The count an arrival event names**, as the barrier reads it; none for an operation on the
pending count alone, a drop or another event. -/
def PoolEv.opNeed : PoolEv E M → Option Nat
  | .arrive _ _ _ a => if a.arrives then a.need else none
  | _ => none

/-- **The change an arrival event makes to its phase's pending count**; none for a drop or another
event. -/
def PoolEv.opTx : PoolEv E M → Int
  | .arrive _ _ _ a => a.tx
  | _ => 0

/-- **Whether an event is an arrival its phase counts**: not an operation on the pending count
alone, a drop or another event. -/
def PoolEv.opArrives : PoolEv E M → Bool
  | .arrive _ _ _ a => a.arrives
  | _ => false

/-- **The arrival an arrival event made**, as the barrier read it; none for a drop or another
event. -/
def PoolEv.opArr? : PoolEv E M → Option BarArr
  | .arrive _ _ _ a => some a
  | _ => none

/-- **Whether an event is a drop.** -/
def PoolEv.opDrop : PoolEv E M → Bool
  | .drop .. => true
  | _ => false

/-- **Two barrier events that commute**: two arrivals of one phase naming the same count, changing
the pending count alike, naming the same bound on it, either both free to complete the phase or
neither, and either both free to exceed what it expects or neither; an arrival naming no count,
leaving the pending count, free to complete the phase and to exceed what it expects, then a drop
of one phase; two drops of one phase; a leave of a phase and an arrival or a drop of a later one,
either way round; two leaves of one barrier. A drop's phase is the one the pool logs it at, the
first it may count in (`Bar.dropPhase`). An operation on the pending count alone commutes here with
leaves only. The conditions on what two arrivals ask are one equation of tuples, the count, the
change of the pending count, whether each is an arrival, the bound, whether it must not complete
and whether it must not exceed. -/
def PoolEv.BarIndep : PoolEv E M → PoolEv E M → Prop
  | .arrive b n _ a, .arrive b' n' _ a' =>
    b' = b ∧ n' = n ∧
      (a'.need, a'.tx, a'.arrives, a.arrives, a'.txBound, a'.noComplete, a'.noExcess) =
      (a.need, a.tx, true, true, a.txBound, a.noComplete, a.noExcess)
  | .arrive b n _ a, .drop b' n' _ =>
    b' = b ∧ n' = n ∧
      (a.need, a.tx, a.arrives, a.noComplete, a.noExcess) = (none, 0, true, false, false)
  | .drop b n _, .drop b' n' _ => b' = b ∧ n' = n
  | .leave b m _, .arrive b' n _ _ => b' = b ∧ m < n
  | .leave b m _, .drop b' n _ => b' = b ∧ m < n
  | .arrive b n _ _, .leave b' m _ => b' = b ∧ m < n
  | .drop b n _, .leave b' m _ => b' = b ∧ m < n
  | .leave b _ _, .leave b' _ _ => b' = b
  | _, _ => False

/-- **A barrier move whose event is an arrival or a drop at phase `n` answers an operation** that
counts in phase `n` at the barrier it found (`BarOp.evPhase`); the operation names the count the
event names, changes the pending count as the event says, and is an arrival when the event is. -/
theorem Cfg.barMove_opPhase {k k₁ : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R}
    {r : BarReq C} {ev : PoolEv E M} {n : Nat}
    (h : k.barMove (ε := ε) i th r = some (.ret [(i, ev)] (.ok (), k₁)))
    (hev : ev.opPhase? = some (b, n)) :
    ∃ x o o₁, r.op? i = some (b, x) ∧ x.need = ev.opNeed ∧ k.bar? b = some o ∧ x.evPhase o = n ∧
      x.apply o = .ok o₁ ∧ k₁.bar? b = some o₁ ∧ x.isDrop = ev.opDrop ∧ x.tx = ev.opTx ∧
      x.arrives = ev.opArrives ∧ x.arr? = ev.opArr? := by
  cases r with
  | new n' s f eo =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨⟨-, rfl⟩, -⟩, -⟩ := h
    simp [PoolEv.opPhase?] at hev
  | arrive b' key c opt =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b' with
    | none => simp [hb] at h
    | some o =>
      cases ho : o.arrive i (opt.arr key) with
      | error w => simp [hb, ho] at h
      | ok o₁ =>
        simp only [hb, ho, Option.some.injEq, T.ret.injEq, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨⟨-, rfl⟩, -⟩, -, rfl⟩ := h
        simp only [PoolEv.opPhase?, Option.some.injEq, Prod.mk.injEq] at hev
        obtain ⟨rfl, rfl⟩ := hev
        exact ⟨_, o, o₁, rfl, rfl, hb, rfl, ho,
          Cfg.bar?_setBar_self hb ((Bar.arrive_id ho).trans (Cfg.bar?_id hb)), rfl, rfl, rfl, rfl⟩
  | phase b' m c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b' with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      by_cases hm : m < o.phase
      · simp only [hm, ↓reduceIte, Option.some.injEq, T.ret.injEq, List.cons.injEq,
          Prod.mk.injEq] at h
        obtain ⟨⟨⟨-, rfl⟩, -⟩, -⟩ := h
        simp [PoolEv.opPhase?] at hev
      · by_cases hs : (o.strict && k.stuck) = true <;> simp [hm, hs] at h
  | drop b' kd c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b' with
    | none => simp [hb] at h
    | some o =>
      cases ho : o.drop i with
      | error w => simp [hb, ho] at h
      | ok o₁ =>
        simp only [hb, ho, Option.some.injEq, T.ret.injEq, List.cons.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨⟨-, rfl⟩, -⟩, -, rfl⟩ := h
        simp only [PoolEv.opPhase?, Option.some.injEq, Prod.mk.injEq] at hev
        obtain ⟨rfl, rfl⟩ := hev
        exact ⟨_, o, o₁, rfl, rfl, hb, rfl, ho,
          Cfg.bar?_setBar_self hb ((Bar.drop_id ho).trans (Cfg.bar?_id hb)), rfl, rfl, rfl, rfl⟩
  | test b' sel f =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b' with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp at h
      simp only [Option.some.injEq, T.ret.injEq, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨⟨-, rfl⟩, -⟩, -⟩ := h
      simp [PoolEv.opPhase?] at hev
  | free b' c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b' with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      split at h
      · simp at h
      simp only [Option.some.injEq, T.ret.injEq, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨⟨-, rfl⟩, -⟩, -⟩ := h
      simp [PoolEv.opPhase?] at hev
  | rdv q =>
    exfalso
    cases q <;> simp only [Cfg.barMove, Cfg.rdvMove] at h <;> (repeat' split at h) <;> simp at h <;>
      obtain ⟨rfl, -⟩ := h <;> simp [PoolEv.opPhase?] at hev

/-- **A barrier move whose event is a leave answers a wait for that phase.** -/
theorem Cfg.barMove_leave_req {k k₁ : Cfg σ μ E C R} {i b : Tid} {th : Thr σ μ E C R}
    {r : BarReq C} {m : Nat} {q : Option Nat}
    (h : k.barMove (ε := ε) (M := M) i th r = some (.ret [(i, .leave b m q)] (.ok (), k₁))) :
    ∃ c, r = .phase b m c := by
  cases r with
  | new n' s f eo => simp [Cfg.barMove] at h
  | arrive b' key c opt =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b' with
    | none => simp [hb] at h
    | some o => cases ho : o.arrive i (opt.arr key) <;> simp [hb, ho] at h
  | phase b' m' c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b' with
    | none => simp [hb] at h
    | some o =>
      simp only [hb] at h
      by_cases hm : m' < o.phase
      · simp only [hm, ↓reduceIte, Option.some.injEq, T.ret.injEq, List.cons.injEq,
          Prod.mk.injEq, PoolEv.leave.injEq] at h
        obtain ⟨⟨⟨-, rfl, rfl, -⟩, -⟩, -⟩ := h
        exact ⟨c, rfl⟩
      · by_cases hs : (o.strict && k.stuck) = true <;> simp [hm, hs] at h
  | drop b' kd c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b' with
    | none => simp [hb] at h
    | some o => cases ho : o.drop i <;> simp [hb, ho] at h
  | test b' sel f =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b' with
    | none => simp [hb] at h
    | some o => simp only [hb] at h; split at h <;> simp at h
  | free b' c =>
    simp only [Cfg.barMove] at h
    cases hb : k.bar? b' with
    | none => simp [hb] at h
    | some o => simp only [hb] at h; split at h <;> simp at h
  | rdv q =>
    exfalso
    cases q <;> simp only [Cfg.barMove, Cfg.rdvMove] at h <;> (repeat' split at h) <;> simp_all

/-! ## The diamond -/

/-- **Two arrivals of two threads that name one count and one bound, change the pending count
alike, and must not complete their phase nor exceed what it expects alike** pass, in the other
order, the checks on the pending count and the completion, when the second, counted first,
completes no phase: each finds, in either order, as many arrivals and the same count. -/
private theorem fits_arrivals {i j : Tid} {a a' : BarArr} {o : Bar} (hij : i ≠ j)
    (hx : (BarOp.arrive i a).Allowed o) (hy : (BarOp.arrive j a').Allowed ((BarOp.arrive i a).record o))
    (hc : ((BarOp.arrive j a').record o).full = false) (ha : a'.arrives = true)
    (ha₀ : a.arrives = true) (hd : a'.need = a.need)
    (hb : a'.txBound = a.txBound) (hn : a'.noComplete = a.noComplete)
    (he : a'.noExcess = a.noExcess) (ht : a'.tx = a.tx) :
    (BarOp.arrive j a').Fits o ∧ (BarOp.arrive i a).Fits ((BarOp.arrive j a').record o) := by
  have hP := BarOp.record_comm (x := .arrive i a) (y := .arrive j a') (.inl hij) hx hy
  obtain ⟨hxt, -⟩ := hx.2.2.2.2.2.1
  obtain ⟨hyt, hyn, hye⟩ := hy.2.2.2.2.2.1
  simp only [BarOp.record, Bar.record_tx] at hyt hyn hye hP hc
  have hye := hye ha
  -- the count either finds: the phase's, or the one both name
  have hor : ∀ x : Option Nat, (x.or a.need).or a.need = x.or a.need := by
    intro x; cases x <;> cases a.need <;> rfl
  refine ⟨⟨by rw [BarArr.txOut_congr hb, ht]; exact hxt, fun _ _ => hc, fun _ => ?_⟩,
    ⟨?_, fun _ h => ?_, fun _ => ?_⟩⟩
  · -- before the other arrival, the phase has one arrival fewer
    simp only [Bar.excess, Bar.record, ha₀, ↓reduceIte, hd, hor] at hye ⊢
    cases hx' : a'.noExcess
    · rfl
    · rw [hx'] at hye
      simp only [Bool.true_and, Bar.counted, List.length_append, List.length_singleton] at hye ⊢
      revert hye
      split <;> simp only [decide_eq_false_iff_not] <;> intro h' <;> omega
  · show a.txOut ((o.record j a').tx + a.tx) = false
    rw [ht] at hyt
    rw [Bar.record_tx, ht, ← BarArr.txOut_congr hb]
    exact hyt
  · show ((o.record j a').record i a).full = false
    rw [hP.full]; exact hyn ha (hn.trans h)
  · -- in the other order, as many arrivals and the same count
    show (o.record j a').excess a = false
    simp only [Bar.excess, Bar.record, ha, ha₀, ↓reduceIte, hd, hor, he] at hye ⊢
    simpa [Bar.counted] using hye

/-- **An arrival free to complete its phase, then a drop**, pass in the other order the checks on
the pending count and the completion: a drop asks neither and leaves the pending count. -/
private theorem fits_arrive_drop {i j : Tid} {a : BarArr} {o : Bar}
    (hx : (BarOp.arrive i a).Allowed o) (hn : a.noComplete = false) (he : a.noExcess = false) :
    (BarOp.drop j).Fits o ∧ (BarOp.arrive i a).Fits ((BarOp.drop j).record o) :=
  ⟨trivial, hx.2.2.2.2.2.1.1, fun _ h => by simp [hn] at h, fun _ => by simp [Bar.excess, he]⟩

/-- An arrival, then another thread's arrival or drop of one phase, whose operations name the same
count, commute. -/
private theorem barMove_indep_ops {k k₁ k₂ : Cfg σ μ E C R} {i j : Tid}
    {thi thj : Thr σ μ E C R} {ri rj : BarReq C} {d e : PoolEv E M} (hij : i ≠ j)
    (hti : thi.id = i) (htj : thj.id = j) {b : Tid} {n : Nat}
    (h₁ : k.barMove (ε := ε) i thi ri = some (.ret [(i, d)] (.ok (), k₁)))
    (h₂ : k₁.barMove (ε := ε) j thj rj = some (.ret [(j, e)] (.ok (), k₂)))
    (hd : d.opPhase? = some (b, n)) (he : e.opPhase? = some (b, n))
    (hk : d.opNeed = e.opNeed) (ha : d.opDrop = false) (ht : d.opTx = e.opTx)
    (hr : d.opArrives = true)
    (hF : ∀ (x y : BarOp) (o : Bar), x.arr? = d.opArr? → y.arr? = e.opArr? → x.tid ≠ y.tid →
      x.Allowed o → y.Allowed (x.record o) → (y.record o).full = false →
      y.Fits o ∧ x.Fits (y.record o)) :
    ∃ k₁' k₂', k.barMove (ε := ε) j thj rj = some (.ret [(j, e)] (.ok (), k₁')) ∧
      k₁'.barMove (ε := ε) i thi ri = some (.ret [(i, d)] (.ok (), k₂')) ∧ k₂.PermBars k₂' := by
  obtain ⟨x, o, o₁, hx, hxd, hb, hph, ho, hb₁, hxa, hxt, hxr, hxq⟩ := Cfg.barMove_opPhase h₁ hd
  obtain ⟨y, o₁', o₂, hy, hye, hb₁', hph₁, hyo, -, -, hyt, -, hyq⟩ := Cfg.barMove_opPhase h₂ he
  rw [hb₁] at hb₁'
  cases hb₁'
  have hxy : x.need = y.need := by rw [hxd, hye, hk]
  have hx₀ : x.evPhase o = o.phase := by
    have hnd : x.isDrop = false := hxa.trans ha
    cases x with
    | arrive => rfl
    | drop => simp [BarOp.isDrop] at hnd
  have h₀₁ : o₁.phase = o.phase := by
    have := BarOp.apply_phase ho
    have := BarOp.phase_le_evPhase y o₁
    omega
  have hf : (x.record o).full = false := by
    obtain ⟨-, rfl⟩ := BarOp.apply_ok_iff.mp ho
    exact Bar.not_full_of_settle (by rw [BarOp.record_phase]; exact h₀₁)
  have hc : (y.record o).full = false :=
    BarOp.full_record_of_arrive (hxr.trans hr) (by rw [hxy]) (by rw [hxt, hyt, ht]) hf
  have hxA := (BarOp.apply_ok_iff.mp ho).1
  have ho₁ : o₁ = x.record o := by
    obtain ⟨-, rfl⟩ := BarOp.apply_ok_iff.mp ho
    exact Bar.settle_of_not_full hf
  have hyA : y.Allowed (x.record o) := ho₁ ▸ (BarOp.apply_ok_iff.mp hyo).1
  have hxy' : x.tid ≠ y.tid := by rw [BarReq.op?_tid hx, BarReq.op?_tid hy]; exact hij
  refine Cfg.barMove_commute hij hti htj hx hy h₁ h₂ (by rw [hb₁, hb]; simp [h₀₁]) ?_ ?_
  · intro o' hb'
    rw [hb] at hb'
    cases hb'
    exact hc
  · intro o' hb'
    rw [hb] at hb'
    cases hb'
    exact hF x y o hxq hyq hxy' hxA hyA hc

/-- A drop, then another thread's drop logged at one phase, commute (`BarOp.drops_open`). -/
private theorem barMove_indep_drops {k k₁ k₂ : Cfg σ μ E C R} {i j : Tid}
    {thi thj : Thr σ μ E C R} {ri rj : BarReq C} {d e : PoolEv E M} (hij : i ≠ j)
    (hti : thi.id = i) (htj : thj.id = j) {b : Tid} {n : Nat}
    (h₁ : k.barMove (ε := ε) i thi ri = some (.ret [(i, d)] (.ok (), k₁)))
    (h₂ : k₁.barMove (ε := ε) j thj rj = some (.ret [(j, e)] (.ok (), k₂)))
    (hd : d.opPhase? = some (b, n)) (he : e.opPhase? = some (b, n))
    (hdd : d.opDrop = true) (hed : e.opDrop = true) :
    ∃ k₁' k₂', k.barMove (ε := ε) j thj rj = some (.ret [(j, e)] (.ok (), k₁')) ∧
      k₁'.barMove (ε := ε) i thi ri = some (.ret [(i, d)] (.ok (), k₂')) ∧ k₂.PermBars k₂' := by
  obtain ⟨x, o, o₁, hx, -, hb, hph, ho, hb₁, hxa, -⟩ := Cfg.barMove_opPhase h₁ hd
  obtain ⟨y, o₁', o₂, hy, -, hb₁', hph₁, -, -, hya, -⟩ := Cfg.barMove_opPhase h₂ he
  rw [hb₁] at hb₁'
  cases hb₁'
  cases x with
  | arrive => simp [BarOp.isDrop, hdd] at hxa
  | drop i' =>
    cases y with
    | arrive => simp [BarOp.isDrop, hed] at hya
    | drop j' =>
      obtain ⟨hp, hc⟩ := BarOp.drops_open ho (hph₁.trans hph.symm)
      refine Cfg.barMove_commute hij hti htj hx hy h₁ h₂ (by rw [hb₁, hb]; simp [hp]) ?_ ?_
      · intro o' hb'
        rw [hb] at hb'
        cases hb'
        exact hc
      · exact fun _ _ => ⟨trivial, trivial⟩

/-- An arrival or a drop, then another thread's leave of an earlier phase, commute. -/
private theorem barMove_indep_op_leave {k k₁ k₂ : Cfg σ μ E C R} {i j : Tid}
    {thi thj : Thr σ μ E C R} {ri rj : BarReq C} {d e : PoolEv E M} (hij : i ≠ j)
    (hti : thi.id = i) (htj : thj.id = j) {b : Tid} {n m : Nat}
    (h₁ : k.barMove (ε := ε) i thi ri = some (.ret [(i, d)] (.ok (), k₁)))
    (h₂ : k₁.barMove (ε := ε) j thj rj = some (.ret [(j, e)] (.ok (), k₂)))
    (hd : d.opPhase? = some (b, n)) {q : Option Nat} (he : e = .leave b m q) (hm : m < n) :
    ∃ k₁' k₂', k.barMove (ε := ε) j thj rj = some (.ret [(j, e)] (.ok (), k₁')) ∧
      k₁'.barMove (ε := ε) i thi ri = some (.ret [(i, d)] (.ok (), k₂')) ∧ k₂.PermBars k₂' := by
  subst he
  obtain ⟨x, o, o₁, hx, -, hb, hph, ho, hb₁, -⟩ := Cfg.barMove_opPhase h₁ hd
  obtain ⟨c, rfl⟩ := Cfg.barMove_leave_req h₂
  obtain ⟨o', hb', hm', -⟩ := Cfg.barMove_leave_ok h₂
  rw [hb₁] at hb'
  cases hb'
  have hlt : m < o.phase := by rcases BarOp.evPhase_apply ho with h | ⟨h, h'⟩ <;> omega
  obtain ⟨k₁', h₁', h₂'⟩ := Cfg.barMove_commute_leave hij.symm htj hti hx h₁ h₂
    (fun o' hb' => by rw [hb] at hb'; cases hb'; exact hlt)
  exact ⟨k₁', k₂, h₁', h₂', .refl _⟩

/-- A leave, then another thread's arrival or drop, commute. -/
private theorem barMove_indep_leave_op {k k₁ k₂ : Cfg σ μ E C R} {i j : Tid}
    {thi thj : Thr σ μ E C R} {ri rj : BarReq C} {d e : PoolEv E M} (hij : i ≠ j)
    (hti : thi.id = i) (htj : thj.id = j) {b : Tid} {n m : Nat}
    (h₁ : k.barMove (ε := ε) i thi ri = some (.ret [(i, d)] (.ok (), k₁)))
    (h₂ : k₁.barMove (ε := ε) j thj rj = some (.ret [(j, e)] (.ok (), k₂)))
    {q : Option Nat} (hd : d = .leave b m q) (he : e.opPhase? = some (b, n)) :
    ∃ k₁' k₂', k.barMove (ε := ε) j thj rj = some (.ret [(j, e)] (.ok (), k₁')) ∧
      k₁'.barMove (ε := ε) i thi ri = some (.ret [(i, d)] (.ok (), k₂')) ∧ k₂.PermBars k₂' := by
  subst hd
  obtain ⟨c, rfl⟩ := Cfg.barMove_leave_req h₁
  obtain ⟨y, -, -, hy, -, -, -, -, -, -⟩ := Cfg.barMove_opPhase h₂ he
  obtain ⟨k₁', h₁', h₂'⟩ := Cfg.barMove_leave_commute hij hti htj hy h₁ h₂
  exact ⟨k₁', k₂, h₁', h₂', .refl _⟩

/-- **Two barrier moves of two threads whose events are independent commute** (`PoolEv.BarIndep`),
in the other order the
pool answers both, with the same events, and ends in a configuration equal up to the order of the
barrier's arrivals and members gone. -/
theorem Cfg.barMove_indep {k k₁ k₂ : Cfg σ μ E C R} {i j : Tid}
    {thi thj : Thr σ μ E C R} {ri rj : BarReq C} {d e : PoolEv E M} (hij : i ≠ j)
    (hti : thi.id = i) (htj : thj.id = j)
    (h₁ : k.barMove (ε := ε) i thi ri = some (.ret [(i, d)] (.ok (), k₁)))
    (h₂ : k₁.barMove (ε := ε) j thj rj = some (.ret [(j, e)] (.ok (), k₂)))
    (hI : d.BarIndep e) :
    ∃ k₁' k₂', k.barMove (ε := ε) j thj rj = some (.ret [(j, e)] (.ok (), k₁')) ∧
      k₁'.barMove (ε := ε) i thi ri = some (.ret [(i, d)] (.ok (), k₂')) ∧ k₂.PermBars k₂' := by
  cases d with
  | arrive b n kd nd =>
    cases e with
    | arrive b' n' kd' nd' =>
      obtain ⟨rfl, rfl, hnd⟩ := hI
      simp only [Prod.mk.injEq] at hnd
      obtain ⟨hnd, htx, har', har, hbd, hnc, hne⟩ := hnd
      refine barMove_indep_ops hij hti htj h₁ h₂ rfl rfl
        (by simp [PoolEv.opNeed, hnd, har, har']) rfl (by simp [PoolEv.opTx, htx]) har ?_
      intro x y o hx hy hxy hxA hyA hc
      cases x with
      | drop => cases hx
      | arrive i' a =>
        cases y with
        | drop => cases hy
        | arrive j' a' =>
          simp only [BarOp.arr?, PoolEv.opArr?, Option.some.injEq] at hx hy
          subst hx hy
          exact fits_arrivals hxy hxA hyA hc har' har hnd hbd hnc hne htx
    | drop b' n' kd' =>
      obtain ⟨rfl, rfl, hnd⟩ := hI
      simp only [Prod.mk.injEq] at hnd
      obtain ⟨hnd, htx, har, hnc, hne⟩ := hnd
      refine barMove_indep_ops hij hti htj h₁ h₂ rfl rfl (by simp [PoolEv.opNeed, hnd, har]) rfl
        (by simp [PoolEv.opTx, htx]) har ?_
      intro x y o hx hy hxy hxA hyA hc
      cases x with
      | drop => cases hx
      | arrive i' a =>
        cases y with
        | arrive => cases hy
        | drop j' =>
          simp only [BarOp.arr?, PoolEv.opArr?, Option.some.injEq] at hx
          subst hx
          exact fits_arrive_drop hxA hnc hne
    | leave b' m q =>
      obtain ⟨rfl, hm⟩ := hI
      exact barMove_indep_op_leave hij hti htj h₁ h₂ rfl rfl hm
    | _ => exact hI.elim
  | drop b n kd =>
    cases e with
    | drop b' n' kd' =>
      obtain ⟨rfl, rfl⟩ := hI
      exact barMove_indep_drops hij hti htj h₁ h₂ rfl rfl rfl rfl
    | leave b' m q =>
      obtain ⟨rfl, hm⟩ := hI
      exact barMove_indep_op_leave hij hti htj h₁ h₂ rfl rfl hm
    | _ => exact hI.elim
  | leave b m q =>
    cases e with
    | arrive b' n kd nd =>
      obtain ⟨rfl, -⟩ := hI
      exact barMove_indep_leave_op hij hti htj h₁ h₂ rfl rfl
    | drop b' n kd =>
      obtain ⟨rfl, -⟩ := hI
      exact barMove_indep_leave_op hij hti htj h₁ h₂ rfl rfl
    | leave b' m' q' =>
      obtain ⟨c, rfl⟩ := Cfg.barMove_leave_req h₁
      obtain ⟨c', rfl⟩ := Cfg.barMove_leave_req h₂
      obtain ⟨k₁', h₁', h₂'⟩ := Cfg.barMove_leaves_commute hij hti htj h₁ h₂
      exact ⟨k₁', k₂, h₁', h₂', .refl _⟩
    | _ => exact hI.elim
  | _ => cases e <;> exact hI.elim

end FVM.Concurrency
