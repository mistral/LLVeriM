import FVM.Libraries.Concurrency.Pool.LetterFirst

/-!
# The readings of a faulting move: UB where every reading reports, no claim where they differ

A judgement after UB (`Pool.LetterFirst`) judges a run with silenced threads by a log in which each
faulting move keeps some of its events. What a language's definition says such a move keeps may be
left open: whether an operation whose behaviour is undefined still wrote what it wrote before its
check failed, and whether a move that is UB whatever its oracle (`UBAlways`) executed at all, its
reads included (docs: pool, "Readings and the exact verdict"). Each answer is a **reading**
(`Reading`): whether a faulting move's writes stay (`wr`), and whether the accesses of a move that
faults with UB whatever its oracle stay (`acc`). Given an instance's two filters, `keep` (a faulting
move's events without its writes) and `drop` (without its accesses), a reading judges each faulting
move of kind `ub` by its events whole, filtered by `keep`, or filtered by `drop`, and a fault of
another kind by its events whole (`Judge.reading`, an instance of `Judge.unexec`). A reading gives
the same two answers for every faulting move: the definition is assumed to have one answer,
unstated, for every faulting operation. A move UB whatever its oracle cannot keep its writes and
drop its reads: a reading that drops its accesses filters it by `drop`.

* **One reading's judgement** is `ReportsJ (Judge.reading r keep drop p po)`. The reading that
  keeps everything is letter-first (`reportsJ_reading_whole_iff`); the one that keeps neither the
  writes nor the accesses is the judgement with each faulting operation unexecuted
  (`reportsJ_reading_unexec_iff`).
* **The exact verdict.** A program has UB when **every reading reports** (`ReportsEvery`: for every
  reading, the run of some oracle reports); **the readings differ** when one reports and not every
  one does (`ReadingsDiffer`), and then no claim is made, the answer a judgement exact to the
  definition gives where the definition leaves the behaviour open; otherwise no reading reports
  (`noneReports_iff`). One of the three holds (`reportsEvery_or_differ_or_none`), and only one
  (`ReportsEvery.not_differ`, `noneReports_iff`).
* **The judge that chooses per move**, `Judge.ubAlways keep drop`, judges each faulting move whole,
  filtered by `keep`, or, when it is UB whatever its oracle, filtered by `drop`, a choice per move,
  an ending fault of another kind included. Its judgement reports at least each reading's
  (`ReportsJ.ubAlways_of_reading`), so its claim that it reports nothing gives the claim that no
  reading does (`not_reportsJ_reading_of_not_ubAlways`, `not_reportsEvery_of_not_ubAlways`): the
  exact verdict's claim of no UB. At an oracle, it reports what no reading reports only through a
  run that mixes the readings, or that filters the events of an ending fault of another kind, which
  every reading keeps whole.
* **When the readings agree** (`reportsEvery_of_fixed`): when no faulting move logs an event the
  filters remove (`FaultsFixed`), every reading is letter-first and so is the judgement of
  `Judge.ubAlways`, so every reading reports exactly when that judgement does, at some oracle, and
  the readings never differ.
* **One run that every reading reports** (`reportsEvery_of_fixedJ`, `reportsEvery_of_reach`,
  `reportsEvery_of_runN_step`): a consistent run whose faulting moves logged nothing the filters
  remove is judged by every reading as letter-first judges it.
-/

namespace FVM.Concurrency

open FVM

variable {σ μ ε E C R M : Type}

/-! ## Readings -/

/-- **A reading of what a faulting move keeps in the judged log**: whether its writes stay (`wr`),
and whether the accesses of a move that faults with UB whatever its oracle stay (`acc`). -/
structure Reading where
  /-- a faulting move's writes stay -/
  wr : Bool
  /-- the accesses of a move that faults with UB whatever its oracle stay -/
  acc : Bool
  deriving DecidableEq, Repr

namespace Reading

/-- **Letter-first's reading**: a faulting move keeps every event. -/
def whole : Reading := ⟨true, true⟩

/-- **The reading with each faulting operation unexecuted**: a faulting move keeps no write, and a
move that faults with UB whatever its oracle keeps no access. -/
def unexec : Reading := ⟨false, false⟩

/-- The four readings. -/
def all : List Reading := [⟨true, true⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨false, false⟩]

theorem mem_all (r : Reading) : r ∈ all := by
  obtain ⟨_ | _, _ | _⟩ := r <;> simp [all]

/-- **The filter reading `r` applies to a faulting move's events**: none when it keeps the writes,
otherwise `keep`. -/
def keepOf (r : Reading) (keep : Ev E M → Bool) : Ev E M → Bool :=
  if r.wr then fun _ => true else keep

/-- **The filter it applies to a move that faults with UB whatever its oracle**: `keepOf` when it
keeps such a move's accesses, otherwise `drop`. -/
def dropOf (r : Reading) (keep drop : Ev E M → Bool) : Ev E M → Bool :=
  if r.acc then r.keepOf keep else drop

/-- Filtering by `keepOf` gives the events whole or filtered by `keep`. -/
theorem filter_keepOf (r : Reading) (keep : Ev E M → Bool) (l : List (Ev E M)) :
    l.filter (r.keepOf keep) = l ∨ l.filter (r.keepOf keep) = l.filter keep := by
  unfold keepOf
  split
  · exact .inl (List.filter_eq_self.mpr fun _ _ => rfl)
  · exact .inr rfl

/-- A list `keep` leaves whole `keepOf` leaves whole. -/
theorem filter_keepOf_of {r : Reading} {keep : Ev E M → Bool} {l : List (Ev E M)}
    (h : l.filter keep = l) : l.filter (r.keepOf keep) = l :=
  (r.filter_keepOf keep l).elim id fun h' => h'.trans h

/-- A list both filters leave whole `dropOf` leaves whole. -/
theorem filter_dropOf_of {r : Reading} {keep drop : Ev E M → Bool} {l : List (Ev E M)}
    (hk : l.filter keep = l) (hd : l.filter drop = l) : l.filter (r.dropOf keep drop) = l := by
  unfold dropOf
  split
  · exact filter_keepOf_of hk
  · exact hd

end Reading

/-- **How reading `r` judges a faulting move** (`Judge.unexec` with the reading's filters): a fault
of kind `ub` has its events filtered by `r.dropOf keep drop` when the move faults with UB whatever
its oracle (`UBAlways`), by `r.keepOf keep` otherwise; a fault of another kind keeps its events
whole. -/
def Judge.reading (r : Reading) (keep drop : Ev E M → Bool) (p : Prog σ μ ε E C R M) (po : POrc) :
    Judge σ μ ε E C R M :=
  Judge.unexec (r.keepOf keep) (r.dropOf keep drop) p po

/-- **Every reading reports undefined behaviour**: for each reading, the run of some oracle with
silenced threads, judged as the reading says (`Judge.reading`), has a fault of kind `ub` and a
consistent log (`ReportsJ`). The exact verdict UB. -/
def ReportsEvery (keep drop : Ev E M → Bool) (Mdl : RunModel (Ev E M)) (p : Prog σ μ ε E C R M)
    (k₀ : Cfg σ μ E C R) : Prop :=
  ∀ r : Reading, ∃ po, ReportsJ (Judge.reading r keep drop p po) Mdl p po k₀

/-- **The readings differ**: some reading reports undefined behaviour, at some oracle, and not
every reading does (`ReportsEvery`). The language's definition leaves the behaviour open: no
claim. -/
def ReadingsDiffer (keep drop : Ev E M → Bool) (Mdl : RunModel (Ev E M)) (p : Prog σ μ ε E C R M)
    (k₀ : Cfg σ μ E C R) : Prop :=
  (∃ r po, ReportsJ (Judge.reading r keep drop p po) Mdl p po k₀) ∧
    ¬ ReportsEvery keep drop Mdl p k₀

/-- **No faulting move logs an event the filters remove**: every event of every faulting move of
`p` at the oracle `po` passes both `keep` and `drop`. -/
def FaultsFixed (keep drop : Ev E M → Bool) (p : Prog σ μ ε E C R M) (po : POrc) : Prop :=
  ∀ k i l' (f : Fault ε) k', MoveFault p po k i l' f k' →
    l'.filter keep = l' ∧ l'.filter drop = l'

section Readings

variable {keep drop : Ev E M → Bool} {p : Prog σ μ ε E C R M} {po : POrc} {k₀ : Cfg σ μ E C R}
  {Mdl : RunModel (Ev E M)}

/-! ## Each reading among the judgements -/

/-- **Each reading's judgement of a faulting move is one the judge that chooses per move admits**
(`Judge.ubAlways`): its events whole, filtered by `keep`, or filtered by `drop` when the move
faults with UB whatever its oracle. -/
theorem Judge.reading.toUbAlways {r : Reading} {k : Cfg σ μ E C R} {i : Tid} {f : Fault ε}
    {l' l'' : List (Ev E M)} (h : Judge.reading r keep drop p po k i f l' l'') :
    Judge.ubAlways keep drop p po k i f l' l'' := by
  have hk : l'' = l'.filter (r.keepOf keep) → Judge.ubAlways keep drop p po k i f l' l'' :=
    fun h => (r.filter_keepOf keep l').elim (fun h' => .inl (h.trans h'))
      fun h' => .inr (.inl (h.trans h'))
  rcases h with ⟨-, hU, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
  · unfold Reading.dropOf at h
    split at h
    · exact hk h
    · exact .inr (.inr ⟨hU, h⟩)
  · exact hk h
  · exact .inl h

/-- **The judge that chooses per move reports at least each reading** (`Judge.ubAlways keep
drop`). -/
theorem ReportsJ.ubAlways_of_reading {r : Reading}
    (h : ReportsJ (Judge.reading r keep drop p po) Mdl p po k₀) :
    ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀ :=
  ReportsJ.mono (fun _ hl => Judge.reading.toUbAlways hl) h

/-- **A run judged as a reading says is one the judge that chooses per move judges.** -/
theorem RunJ.ubAlways_of_reading {r : Reading} {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (h : RunJ (Judge.reading r keep drop p po) p po k₀ L A) :
    RunJ (Judge.ubAlways keep drop p po) p po k₀ L A :=
  RunJ.mono (fun _ hl => Judge.reading.toUbAlways hl) h

/-- **A claim that the judge that chooses per move reports nothing is one that no reading
does.** -/
theorem not_reportsJ_reading_of_not_ubAlways
    (h : ¬ ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀) (r : Reading) :
    ¬ ReportsJ (Judge.reading r keep drop p po) Mdl p po k₀ :=
  fun hr => h (ReportsJ.ubAlways_of_reading hr)

/-- **The reading that keeps everything is letter-first.** -/
theorem reportsJ_reading_whole_iff :
    ReportsJ (Judge.reading .whole keep drop p po) Mdl p po k₀ ↔
      LetterFirst.Reports (ε := ε) Mdl p po k₀ :=
  reportsJ_unexec_iff_letterFirst (fun _ => rfl) (fun _ => rfl)

/-- **The reading that keeps neither the writes nor the accesses is the judgement with each
faulting operation unexecuted.** -/
theorem reportsJ_reading_unexec_iff :
    ReportsJ (Judge.reading .unexec keep drop p po) Mdl p po k₀ ↔
      ReportsJ (Judge.unexec keep drop p po) Mdl p po k₀ :=
  Iff.rfl

/-! ## The exact verdict -/

/-- **No reading reports** exactly when neither every reading reports nor the readings differ. -/
theorem noneReports_iff :
    (∀ r po, ¬ ReportsJ (Judge.reading r keep drop p po) Mdl p po k₀) ↔
      ¬ ReportsEvery keep drop Mdl p k₀ ∧ ¬ ReadingsDiffer keep drop Mdl p k₀ := by
  constructor
  · intro h
    refine ⟨fun he => ?_, fun ⟨⟨r, po, hr⟩, _⟩ => h r po hr⟩
    obtain ⟨po, hr⟩ := he .whole
    exact h _ po hr
  · rintro ⟨he, hd⟩ r po hr
    exact hd ⟨⟨r, po, hr⟩, he⟩

/-- **Every reading reports, the readings differ, or no reading reports**: exactly one of them
(`ReportsEvery.not_differ`, `noneReports_iff`). -/
theorem reportsEvery_or_differ_or_none :
    ReportsEvery keep drop Mdl p k₀ ∨ ReadingsDiffer keep drop Mdl p k₀ ∨
      ∀ r po, ¬ ReportsJ (Judge.reading r keep drop p po) Mdl p po k₀ := by
  by_cases he : ReportsEvery keep drop Mdl p k₀
  · exact .inl he
  · by_cases hs : ∃ r po, ReportsJ (Judge.reading r keep drop p po) Mdl p po k₀
    · exact .inr (.inl ⟨hs, he⟩)
    · exact .inr (.inr fun r po hr => hs ⟨r, po, hr⟩)

/-- When every reading reports, the readings do not differ. -/
theorem ReportsEvery.not_differ (h : ReportsEvery keep drop Mdl p k₀) :
    ¬ ReadingsDiffer keep drop Mdl p k₀ :=
  fun hd => hd.2 h

/-- **When every reading reports, letter-first does**, at some oracle. -/
theorem ReportsEvery.letterFirst (h : ReportsEvery keep drop Mdl p k₀) :
    ∃ po, LetterFirst.Reports (ε := ε) Mdl p po k₀ :=
  let ⟨po, hr⟩ := h .whole; ⟨po, reportsJ_reading_whole_iff.mp hr⟩

/-- **And so does the judgement with each faulting operation unexecuted.** -/
theorem ReportsEvery.unexec (h : ReportsEvery keep drop Mdl p k₀) :
    ∃ po, ReportsJ (Judge.unexec keep drop p po) Mdl p po k₀ :=
  h .unexec

/-- **And so does the judge that chooses per move.** -/
theorem ReportsEvery.toUbAlways (h : ReportsEvery keep drop Mdl p k₀) :
    ∃ po, ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀ :=
  let ⟨po, hr⟩ := h .whole; ⟨po, ReportsJ.ubAlways_of_reading hr⟩

/-- **When the readings differ, the judge that chooses per move reports.** -/
theorem ReadingsDiffer.toUbAlways (h : ReadingsDiffer keep drop Mdl p k₀) :
    ∃ po, ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀ :=
  let ⟨⟨_, po, hr⟩, _⟩ := h; ⟨po, ReportsJ.ubAlways_of_reading hr⟩

/-- **A claim that the judge that chooses per move reports nothing, at any oracle, gives the exact
verdict's claim of no UB**: not every reading reports, and the readings do not differ. -/
theorem not_reportsEvery_of_not_ubAlways
    (h : ∀ po, ¬ ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀) :
    ¬ ReportsEvery keep drop Mdl p k₀ ∧ ¬ ReadingsDiffer keep drop Mdl p k₀ :=
  noneReports_iff.mp fun r po => not_reportsJ_reading_of_not_ubAlways (h po) r

/-! ## When the readings agree -/

/-- **With nothing the filters remove, a reading judges a faulting move by its events whole.** -/
theorem Judge.reading_iff_of_fixed {r : Reading} {k : Cfg σ μ E C R} {i : Tid} {f : Fault ε}
    {l' l'' : List (Ev E M)} (hk : l'.filter keep = l') (hd : l'.filter drop = l') :
    Judge.reading r keep drop p po k i f l' l'' ↔ l'' = l' :=
  Judge.unexec_iff_of ⟨Reading.filter_keepOf_of hk, Reading.filter_dropOf_of hk hd⟩

/-- **When no faulting move logs an event the filters remove, every reading is letter-first.** -/
theorem reportsJ_reading_iff_of_fixed (hfix : FaultsFixed keep drop p po) (r : Reading) :
    ReportsJ (Judge.reading r keep drop p po) Mdl p po k₀ ↔
      LetterFirst.Reports (ε := ε) Mdl p po k₀ :=
  reportsJ_unexec_iff_of_fixed fun k i l' f k' he =>
    have ⟨hk, hd⟩ := hfix k i l' f k' he
    ⟨Reading.filter_keepOf_of hk, Reading.filter_dropOf_of hk hd⟩

/-- **And so is the judge that chooses per move.** -/
theorem reportsJ_ubAlways_iff_of_fixed (hfix : FaultsFixed keep drop p po) :
    ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀ ↔
      LetterFirst.Reports (ε := ε) Mdl p po k₀ := by
  refine ⟨ReportsJ.mono fun he hl => ?_, LetterFirst.Reports.toUbAlways⟩
  obtain ⟨hk, hd⟩ := hfix _ _ _ _ _ he
  rcases hl with h | h | ⟨-, h⟩
  · exact h
  · exact h.trans hk
  · exact h.trans hd

/-- **A run the judge that chooses per move judges is one every reading judges**, when no
faulting move logs an event the filters remove. -/
theorem RunJ.reading_of_fixed (hfix : FaultsFixed keep drop p po) (r : Reading)
    {L : List (Ev E M)} {A : List (Tid × Fault ε)}
    (h : RunJ (Judge.ubAlways keep drop p po) p po k₀ L A) :
    RunJ (Judge.reading r keep drop p po) p po k₀ L A := by
  refine RunJ.mono (fun he hl => ?_) h
  obtain ⟨hk, hd⟩ := hfix _ _ _ _ _ he
  refine (Judge.reading_iff_of_fixed hk hd).mpr ?_
  rcases hl with h | h | ⟨-, h⟩
  · exact h
  · exact h.trans hk
  · exact h.trans hd

/-- **When no faulting move logs an event the filters remove, at any oracle, every reading reports
exactly when the judge that chooses per move does, at some oracle, and the readings never
differ.** -/
theorem reportsEvery_of_fixed (hfix : ∀ po, FaultsFixed keep drop p po) :
    (ReportsEvery keep drop Mdl p k₀ ↔ ∃ po, ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀) ∧
      ¬ ReadingsDiffer keep drop Mdl p k₀ := by
  refine ⟨⟨ReportsEvery.toUbAlways, fun ⟨po, h⟩ r => ⟨po, ?_⟩⟩, fun ⟨⟨r, po, hr⟩, hne⟩ => hne ?_⟩
  · exact (reportsJ_reading_iff_of_fixed (hfix po) r).mpr
      ((reportsJ_ubAlways_iff_of_fixed (hfix po)).mp h)
  · exact fun r' => ⟨po, (reportsJ_reading_iff_of_fixed (hfix po) r').mpr
      ((reportsJ_reading_iff_of_fixed (hfix po) r).mp hr)⟩

/-- **When no faulting move logs an event the filters remove, at any oracle, the judge that chooses
per move reports nothing exactly when no reading does.** -/
theorem not_reportsJ_ubAlways_iff_of_fixed (hfix : ∀ po, FaultsFixed keep drop p po) :
    (∀ po, ¬ ReportsJ (Judge.ubAlways keep drop p po) Mdl p po k₀) ↔
      ∀ r po, ¬ ReportsJ (Judge.reading r keep drop p po) Mdl p po k₀ :=
  ⟨fun h r po => not_reportsJ_reading_of_not_ubAlways (h po) r, fun h po hu =>
    h .whole po ((reportsJ_reading_iff_of_fixed (hfix po) _).mpr
      ((reportsJ_ubAlways_iff_of_fixed (hfix po)).mp hu))⟩

/-! ## One run every reading reports -/

/-- **A run of the pool is a run with silenced threads for every judge**, with none silenced. -/
theorem Reach.toJ {J : Judge σ μ ε E C R M} {k : Cfg σ μ E C R} {l : List (Ev E M)}
    (h : Reach p po k₀ l k) : ReachJ J p po k₀ l k [] := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .step ih (fun _ h => by cases h) hs

/-- **The judge of a faulting move that logged nothing the filters remove**: its events whole, and
neither `keep` nor `drop` removes one of them. -/
def Judge.fixed (keep drop : Ev E M → Bool) : Judge σ μ ε E C R M :=
  fun _ _ _ l' l'' => l'' = l' ∧ l'.filter keep = l' ∧ l'.filter drop = l'

/-- Such a move is judged so by every reading. -/
theorem Judge.fixed.toReading {k : Cfg σ μ E C R} {i : Tid} {f : Fault ε} {l' l'' : List (Ev E M)}
    (h : Judge.fixed keep drop k i f l' l'') (r : Reading) :
    Judge.reading r keep drop p po k i f l' l'' :=
  (Judge.reading_iff_of_fixed h.2.1 h.2.2).mpr h.1

/-- **A consistent run whose faulting moves logged nothing the filters remove reports under every
reading**, at its oracle. -/
theorem reportsEvery_of_fixedJ (h : ReportsJ (Judge.fixed keep drop) Mdl p po k₀) :
    ReportsEvery keep drop Mdl p k₀ :=
  fun r => ⟨po, ReportsJ.mono (fun _ hl => Judge.fixed.toReading hl r) h⟩

/-- **A run of the pool, then a move of kind `ub` that logs nothing the filters remove, whose log
the model accepts, reports under every reading.** -/
theorem reportsEvery_of_reach {k k' : Cfg σ μ E C R} {l₁ l₂ : List (Ev E M)} {i : Tid}
    {f : Fault ε} (hr : Reach p po k₀ l₁ k) (he : MoveFault p po k i l₂ f k')
    (hk : f.kind p.kind p.poolKinds = .ub) (hfix : l₂.all (fun e => keep e && drop e) = true)
    (hm : Mdl (.fin (l₁ ++ l₂))) : ReportsEvery keep drop Mdl p k₀ := by
  have hb : ∀ e ∈ l₂, keep e = true ∧ drop e = true := fun e he' => by
    simpa using List.all_eq_true.mp hfix e he'
  refine reportsEvery_of_fixedJ (po := po) ⟨l₁ ++ l₂, i, f, hk, ⟨[(i, f)], .reach (.fault hk hr.toJ
    (fun _ h => by cases h) he ⟨rfl, ?_, ?_⟩), List.mem_singleton_self _⟩, hm⟩
  · exact List.filter_eq_self.mpr fun e he' => (hb e he').1
  · exact List.filter_eq_self.mpr fun e he' => (hb e he').2

/-- **The faulting move of a scheduler-driven step** (`poolStep`): the picked thread's move. -/
theorem poolStep_moveFault {n : Nat} {k k' : Cfg σ μ E C R} {l : List (Ev E M)} {i : Tid}
    {f : Fault ε} (h : poolStep p po (n, k) = .ret l (.inr (.error (i, f), k'))) :
    MoveFault p po k i l f k' := by
  cases hp : k.pick (po.sched n) with
  | none => simp only [poolStep, hp] at h; cases h
  | some j =>
    cases hm : move p po k j with
    | none =>
      have := move_isSome p po k j
      rw [hm, pick_ready hp] at this
      cases this
    | some x =>
      simp only [poolStep, hp, hm] at h
      cases x with
      | div s => cases h
      | ret l' q =>
        rw [T.map_ret] at h
        obtain ⟨res, k''⟩ := q
        cases res with
        | ok u =>
          simp only [onMove] at h
          split at h <;> simp at h
        | error g =>
          simp only [onMove, T.ret.injEq, Sum.inr.injEq, Except.error.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h
          exact hm

/-- **A scheduler-driven run of `n` steps, then a step that ends at a fault of kind `ub` whose
move logs nothing the filters remove, reports under every reading** when the model accepts its
log. -/
theorem reportsEvery_of_runN_step {n j : Nat} {k k' : Cfg σ μ E C R} {l₁ l₂ : List (Ev E M)}
    {i : Tid} {f : Fault ε} (h : runN p po n (0, k₀) = .ret l₁ (.inl (j, k)))
    (hs : poolStep p po (j, k) = .ret l₂ (.inr (.error (i, f), k')))
    (hk : f.kind p.kind p.poolKinds = .ub) (hfix : l₂.all (fun e => keep e && drop e) = true)
    (hm : Mdl (.fin (l₁ ++ l₂))) : ReportsEvery keep drop Mdl p k₀ :=
  reportsEvery_of_reach (by simpa [StepResultSound] using runN_sound p po k₀ 0 n l₁ _ h)
    (poolStep_moveFault hs) hk hfix hm

end Readings

end FVM.Concurrency
