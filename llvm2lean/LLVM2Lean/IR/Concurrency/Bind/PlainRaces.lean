import LLVM2Lean.IR.Concurrency.Bind.Poison
import LLVM2Lean.IR.Concurrency.Bind.Whole
import LLVM2Lean.IR.Concurrency.Safety
import FVM.Libraries.Memory.Binding.PlainRaces
import FVM.Core.Choice.Partial
import FVM.Libraries.Concurrency.Pool.Replay

/-!
# Theorem B at LLVM's default: the default and its RC11 variant agree on logs with plain races

The default (`llvmDefault obs`: coherence-only over `rs20` under LangRef's race rule, every update
atomic towards the write it reads, no tearing in coherence, `LlvmUpdNoneOk` beside the rule) and
its RC11 variant
(`llvmDefaultRC11 obs`) agree on every log with an acyclic accepted revaluation
(`llvmDefault_wcons_iff_rc11`, `Bind/Poison.lean`). Theorem B
(`FVM/Libraries/Memory/Binding/PlainRaces.lean`) gives one from conditions on the log's graph alone:

* **per log** (`llvmDefault_wcons_iff_rc11_of_plainRaces`): (H1) no `po ∪ rf` cycle, (H2) every
  racing read is a plain load (not atomic, not `seq_cst`, no read-modify-write), (H3) no
  `fence seq_cst` happens before a racing read (`LlvmPlainRaces`, over `Graph.PlainRaces`). With
  every source joint the updates off the racing reads are classified alike whatever races
  (`JointRel.updLocal_any`), so Theorem B's form with no tearing in coherence
  (`RaceValOk.acyclicReval_of_plainRaces_noTearC`) needs no other condition; both bindings ask
  `LlvmUpdNoneOk` of the same graph.
* **per log, from labels only** (`llvmDefault_wcons_iff_rc11_of_noAtomicReads`, P0): no atomic read
  (no atomic load, no read-modify-write) and no `fence seq_cst` in the log. Every condition above
  follows: LLVM's `seq_cst` accesses are atomic (`ScLaws`).
* **per module** (`Module.safeThreadsDefault_iff_rc11`): on a module whose judged logs the default
  accepts all meet (H1)–(H3) (`Module.PlainRaces`, a named hypothesis), the default is
  safe exactly when its RC11 variant is. On a log the default rejects the two agree anyway, as the
  RC11 variant rejects it too (`llvmDefault_wcons_of_rc11`). The judgement reads the model only
  through the whole-run consistency of the logs of the runs it examines
  (`RunJ (Judge.ubAlways notWrite notAccess p po)`); the
  address-reuse, `nofree` and cross-thread checks read the graph and happens-before, which the two
  share. P0 on every accepted judged log discharges the hypothesis
  (`Module.plainRaces_of_noAtomicReads`); a decidable check on the module that gives it is not
  built. Such a check must exclude every source of an atomic read: atomic loads,
  read-modify-writes, `cmpxchg`, the thread library's mutexes, condition variables and guards, and
  heap allocation that may reuse freed storage (an allocation that reuses a block logs an acquire
  read of its end byte, `gHeapMark`), so `malloc`, `calloc` or `new` together with `free` or
  `delete`; and every `fence seq_cst`.

A RC11-consistent log is default-consistent with no hypothesis (`llvmDefault_wcons_of_rc11`), so
the RC11 variant is safe whenever the default is (`Module.safeThreadsRC11_of_default`).

**The exact verdict** (`Module.ThreadsUB`, `Module.ThreadsUndecided`, `Module.SafeThreadsExact`,
`IR/Concurrency/Safety.lean`) agrees too under the same hypothesis
(`Module.threadsUBDefault_iff_rc11`, `Module.threadsUndecidedDefault_iff_rc11`,
`Module.safeThreadsExactDefault_iff_rc11`): a reading judges runs the safety judgement examines
(`RunJ.ubAlways_of_reading`), so UB under each reading agrees at each redrawable choice function
(`llvmUB_congr`).
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races

/-! ## The logs the safety judgement examines are logs the guessing memory reaches

A request logs its accesses together, all of one kind (read, write, update or fence). Every log of
a run the safety judgement examines (`RunJ (Judge.ubAlways notWrite notAccess p po)`) is a log the
guessing memory reaches
(`greaches_of_silRunU`): each move's events are (`Binding.move_greaches`), and a faulting move's
events filtered by kind are too, as a request's accesses are all kept or all dropped
(`greaches_filter`). -/

section Reach

/-- The kind of an access: a read, a write, an update or a fence. -/
def BAcc.kindTag : BAcc → Nat
  | .read .. => 0
  | .write .. => 1
  | .update .. => 2
  | .fence .. => 3

/-- **A request's accesses are of one kind.** -/
theorem accs_kind {β : Type} (q : BReq β) (c : q.Ch) :
    ∃ k, ∀ a ∈ q.accs c, BAcc.kindTag a = k := by
  cases q with
  | read m g x => exact ⟨0, fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; rfl⟩
  | write m g x bs => exact ⟨1, fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; rfl⟩
  | upd m mf g x f =>
    obtain ⟨c, k⟩ := c
    simp only [BReq.accs]
    split
    · exact ⟨2, fun a ha => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; rfl⟩
    · exact ⟨0, fun a ha => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha; rfl⟩
  | fence m g x => exact ⟨3, fun a ha => by
      simp only [BReq.accs, List.mem_singleton] at ha; subst ha; rfl⟩

/-- A filter on events that reads only an access's kind. -/
def KindBlind {E : Type} (keep : Ev E BAcc → Bool) : Prop :=
  ∀ t a a', BAcc.kindTag a = BAcc.kindTag a' → keep (t, .mem a) = keep (t, .mem a')

theorem kindBlind_notWrite {E : Type} : KindBlind (Binding.notWrite (E := E) (X := ByteLoc)
    (V := Byte) (Md := AMd)) := by
  intro t a a' h
  cases a <;> cases a' <;> simp_all [BAcc.kindTag, Binding.notWrite]

theorem kindBlind_notAccess {E : Type} : KindBlind (Binding.notAccess (E := E) (X := ByteLoc)
    (V := Byte) (Md := AMd)) := by
  intro t a a' _
  rfl

variable {E O : Type} {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
  {obs : E → Option O}

local notation "bL" => llvmBinding sm race obs

/-- **What the guessing memory reaches is closed under concatenation**: it has no state. -/
theorem greaches_append {H : BLog E} (h : (bL).GReaches H ()) :
    ∀ {H' : BLog E} {m : Unit}, (bL).GReaches H' m → (bL).GReaches (H ++ H') m := by
  intro H' m h'
  induction h' with
  | nil => rw [List.append_nil]; exact h
  | @req H₀ m₀ t β q c v m' _ hr ih =>
    have := GReachesOf.req (D := (bL).D) (run := (bL).run) (init := (bL).init) (acc := (bL).acc)
      t q c ih hr
    simpa [List.append_assoc] using this
  | pool t e _ hne ih =>
    simpa [List.append_assoc] using GReachesOf.pool t e ih hne

/-- **And under a filter blind to everything but an access's kind**: a request's accesses are all
kept or all dropped. -/
theorem greaches_filter {keep : Ev E BAcc → Bool} (hk : KindBlind keep) :
    ∀ {H : BLog E} {m : Unit}, (bL).GReaches H m → (bL).GReaches (H.filter keep) () := by
  intro H m h
  induction h with
  | nil => exact .nil
  | @req H₀ m₀ t β q c v m' _ hr ih =>
    rw [List.filter_append]
    obtain ⟨k, hk'⟩ := accs_kind q c
    change (bL).GReaches (H₀.filter keep ++ (tagAccs t (q.accs c)).filter keep) ()
    by_cases hex : ∃ a ∈ q.accs c, keep (t, .mem a) = true
    · obtain ⟨a0, ha0, hk0⟩ := hex
      have hall : ∀ a ∈ q.accs c, keep (t, .mem a) = true := fun a ha =>
        (hk t a a0 ((hk' a ha).trans (hk' a0 ha0).symm)).trans hk0
      have : (tagAccs t (q.accs c)).filter keep = tagAccs t (q.accs c) := by
        rw [List.filter_eq_self]
        intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        exact hall a ha
      rw [this]
      exact greaches_req t q c ih
    · have hnone : ∀ a ∈ q.accs c, keep (t, .mem a) = false := fun a ha => by
        cases hka : keep (t, .mem a)
        · rfl
        · exact absurd ⟨a, ha, hka⟩ hex
      have : (tagAccs t (q.accs c)).filter keep = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
        simp [hnone a ha]
      rw [this, List.append_nil]
      exact ih
  | pool t e _ hne ih =>
    rw [List.filter_append]
    by_cases hke : keep (t, e) = true
    · simpa [List.filter, hke] using GReachesOf.pool t e ih hne
    · simpa [List.filter, hke] using ih

/-- **Every log of a run the safety judgement examines is a log the guessing memory reaches**:
each move's events are, and a faulting move's events filtered by kind are too. -/
theorem greaches_of_silRunU (pick : Pick) (cfg : SemCfg) (m : Module) {po : POrc}
    {k₀ : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {L : BLog Event} {A}
    {sm : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O} {obs : Event → Option O}
    (h : RunJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) cfg m) po) (tprogG (H := GMem pick) cfg m) po k₀ L A) :
    (llvmBinding sm race obs).GReaches L () := by
  have hext : ∀ (i : Tid) (x x' : GSh) (H : BLog Event) (mm : Unit),
      (llvmBinding sm race obs).GReaches H mm → ∃ mm' : Unit,
        (llvmBinding sm race obs).GReaches
          (H ++ tagAccs i ((tprogG (H := GMem pick) cfg m).ext x x')) mm' :=
    fun i _ _ _ mm hH => ⟨(), greaches_ops i _ (by cases mm; exact hH)⟩
  have hmove : ∀ {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid}
      {l : BLog Event} {res},
      FVM.Concurrency.move (tprogG (H := GMem pick) cfg m) po k i = some (.ret l (res, k')) →
      ∀ {H : BLog Event}, (llvmBinding sm race obs).GReaches H () →
        (llvmBinding sm race obs).GReaches (H ++ l) () := fun hm H hH => by
    obtain ⟨mm, h'⟩ := Binding.move_greaches (b := llvmBinding sm race obs) hext hm hH
    cases mm; exact h'
  have hjudged : ∀ {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid}
      {f} {l' l'' : BLog Event},
      MoveFault (tprogG (H := GMem pick) cfg m) po k i l' f k' →
      Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) cfg m) po k i f l' l'' →
      ∀ {H : BLog Event}, (llvmBinding sm race obs).GReaches H () →
        (llvmBinding sm race obs).GReaches (H ++ l'') () := by
    intro k k' i f l' l'' herr hj H hH
    have hl' : (llvmBinding sm race obs).GReaches l' () := by
      simpa using hmove herr (H := []) .nil
    rcases hj with rfl | rfl | ⟨-, rfl⟩
    · exact hmove herr hH
    · exact greaches_append hH (greaches_filter kindBlind_notWrite hl')
    · exact greaches_append hH (greaches_filter kindBlind_notAccess hl')
  have hreach : ∀ {L : BLog Event} {k} {A}, ReachJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) cfg m) po) (tprogG (H := GMem pick) cfg m) po
      k₀ L k A → (llvmBinding sm race obs).GReaches L () := by
    intro L k A hr
    induction hr with
    | refl => exact .nil
    | step _ _ hs ih => exact hmove hs ih
    | fault _ _ _ herr hj ih => exact hjudged herr hj ih
  cases h with
  | reach hr => exact hreach hr
  | ends hr _ herr hj => exact hjudged herr hj (hreach hr)

end Reach

variable {E O : Type}

/-! ## Per log -/

/-- The graph of a log of the default, its racing reads measured as the default measures them. -/
abbrev llvmDefaultGraph (obs : E → Option O) (L : BLog E) : Graph ByteMode ByteLoc Byte O :=
  (llvmDefault obs).graph L

/-- **Theorem B's condition at LLVM's default, per log**: (H1)–(H3) on the log's graph
(`Graph.PlainRaces`), its racing reads measured as the default measures them. -/
def LlvmPlainRaces (obs : E → Option O) (L : BLog E) : Prop :=
  (llvmDefaultGraph obs L).PlainRaces ((RC11.hb RC11.rs20).den (llvmDefaultGraph obs L))

/-- **A log the default accepts, meeting the condition, has an acyclic accepted revaluation**
(Theorem B with no tearing in coherence, `Graph.RaceValOk.acyclicReval_of_plainRaces_noTearC`;
every source joint classifies the updates alike, `JointRel.updLocal_any`). -/
theorem llvmDefault_acyclicReval_of_plainRaces {obs : E → Option O} {L : BLog E}
    (hB : LlvmPlainRaces obs L) (h : (llvmDefault obs).WCons L) : LlvmAcyclicReval obs L := by
  have hok : (llvmDefaultGraph obs L).RaceValOk ((Coh.splitInitJ ByteMode.group ByteMode.idx
      ByteInitAt.initAt RC11.rs20 .any).withNoTearC ByteMode.group ByteMode.idx).cons
      ((RC11.hb RC11.rs20).den (llvmDefaultGraph obs L)) poisonRead :=
    (Binding.raceVal_wcons.mp ((llvmPoison_wcons (race := (llvmRaceRule RC11.rs20))).mp
      (llvmDefault_wcons.mp h).1)).2
  exact hok.acyclicReval_of_plainRaces_noTearC (.inl rfl) JointRel.updLocal_any hB

/-- **A log the RC11 variant accepts has an acyclic accepted revaluation of the default's model**
(`Binding.raceVal_wcons_iff_acyclic`). -/
theorem llvmDefault_acyclicReval_of_rc11 {obs : E → Option O} {L : BLog E}
    (h : (llvmDefaultRC11 obs).WCons L) : LlvmAcyclicReval obs L :=
  ((Binding.raceVal_wcons_iff_acyclic (llvmBinding llvmDefaultModel (llvmRaceRule RC11.rs20) obs)
    (sR := llvmDefaultRC11Model) (fun _ => llvmDefaultRC11Model_cons_iff)).mp
      ((llvmPoison_wcons (race := (llvmRaceRule RC11.rs20))).mp
        (byteRuleW_wcons (sm := llvmDefaultRC11Model) (rs := RC11.rs20) (W := LlvmUpdNoneOk)
          |>.mp h).1)).2

/-- **The default accepts every log its RC11 variant accepts.** -/
theorem llvmDefault_wcons_of_rc11 {obs : E → Option O} {L : BLog E}
    (h : (llvmDefaultRC11 obs).WCons L) : (llvmDefault obs).WCons L :=
  (llvmDefault_wcons_iff_rc11 (llvmDefault_acyclicReval_of_rc11 h)).mpr h

/-- **Theorem B at LLVM's default, per log**: on a log whose graph meets (H1)–(H3), the default
and its RC11 variant agree. -/
theorem llvmDefault_wcons_iff_rc11_of_plainRaces {obs : E → Option O} {L : BLog E}
    (hB : LlvmPlainRaces obs L) :
    (llvmDefault obs).WCons L ↔ (llvmDefaultRC11 obs).WCons L :=
  ⟨fun h => (llvmDefault_wcons_iff_rc11 (llvmDefault_acyclicReval_of_plainRaces hB h)).mp h,
    llvmDefault_wcons_of_rc11⟩

/-- **The condition is needed only where the default accepts**: on a log the default rejects, the
RC11 variant rejects it too. -/
theorem llvmDefault_wcons_iff_rc11_of_accepted {obs : E → Option O} {L : BLog E}
    (hB : (llvmDefault obs).WCons L → LlvmPlainRaces obs L) :
    (llvmDefault obs).WCons L ↔ (llvmDefaultRC11 obs).WCons L :=
  ⟨fun h => (llvmDefault_wcons_iff_rc11_of_plainRaces (hB h)).mp h, llvmDefault_wcons_of_rc11⟩

/-! ## The label-only condition (P0) -/

/-- **P0 gives the condition**, on a log the default accepts: no atomic read and no `fence seq_cst`
give (H1)–(H3) (`Graph.PlainRaces.of_noAtomicReads_noTearC`). -/
theorem llvmPlainRaces_of_noAtomicReads {obs : E → Option O} {L : BLog E}
    (hn : (llvmDefaultGraph obs L).NoAtomicReads) (hf : (llvmDefaultGraph obs L).NoScFence)
    (h : (llvmDefault obs).WCons L) : LlvmPlainRaces obs L := by
  have hok : (llvmDefaultGraph obs L).RaceValOk ((Coh.splitInitJ ByteMode.group ByteMode.idx
      ByteInitAt.initAt RC11.rs20 .any).withNoTearC ByteMode.group ByteMode.idx).cons
      ((RC11.hb RC11.rs20).den (llvmDefaultGraph obs L)) poisonRead :=
    (Binding.raceVal_wcons.mp ((llvmPoison_wcons (race := (llvmRaceRule RC11.rs20))).mp
      (llvmDefault_wcons.mp h).1)).2
  exact Graph.PlainRaces.of_noAtomicReads_noTearC (.inl rfl) ScLaws.sc_atomic hn hf hok

/-- **Theorem B at LLVM's default under P0**: on a log with no atomic read and no `fence seq_cst`,
the default and its RC11 variant agree, for every log. -/
theorem llvmDefault_wcons_iff_rc11_of_noAtomicReads {obs : E → Option O} {L : BLog E}
    (hn : (llvmDefaultGraph obs L).NoAtomicReads) (hf : (llvmDefaultGraph obs L).NoScFence) :
    (llvmDefault obs).WCons L ↔ (llvmDefaultRC11 obs).WCons L :=
  ⟨fun h => (llvmDefault_wcons_iff_rc11_of_plainRaces (llvmPlainRaces_of_noAtomicReads hn hf h)).mp
    h, llvmDefault_wcons_of_rc11⟩

/-! ## Per module -/

section Module

variable {σ μ ε C R : Type}

/-- **The safety judgement agrees for two whole-run judgements that agree on the logs of the runs it
examines**, two cross-thread checks that agree, and two checks of GlobalOpt's localization that
agree (`NoLocUnsup`). -/
theorem llvmSafe_congr {sm sm' : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
    {obs : E → Option O} {q : Prog σ μ ε E C R BAcc} {k₀ : Cfg σ μ E C R}
    (hw : ∀ po L A, RunJ (Judge.ubAlways Binding.notWrite Binding.notAccess q po) q po k₀ L A →
      (llvmWhole sm race obs (.fin L) ↔ llvmWhole sm' race obs (.fin L)))
    (hx : ∀ L, llvmXViol sm race obs L ↔ llvmXViol sm' race obs L)
    (hl : NoLocUnsup sm race obs q k₀ ↔ NoLocUnsup sm' race obs q k₀) :
    LlvmSafe sm race obs q k₀ ↔ LlvmSafe sm' race obs q k₀ := by
  have key : ∀ {s s' : SplitModel ByteMode ByteLoc Byte O},
      (∀ po L A, RunJ (Judge.ubAlways Binding.notWrite Binding.notAccess q po) q po k₀ L A →
        llvmWhole s' race obs (.fin L) → llvmWhole s race obs (.fin L)) →
      (∀ L, llvmXViol s' race obs L → llvmXViol s race obs L) →
      (NoLocUnsup s race obs q k₀ → NoLocUnsup s' race obs q k₀) →
      LlvmSafe s race obs q k₀ → LlvmSafe s' race obs q k₀ := by
    intro s s' hle hxle hlle ⟨h1, h2, h3, h4⟩
    refine ⟨fun po ⟨L, i, f, hk, ⟨A, hr, hm⟩, hw'⟩ => h1 po ⟨L, i, f, hk, ⟨A, hr, hm⟩,
      hle po L A hr hw'⟩, fun po L A hr hw' => h2 po L A hr (hle po L A hr hw'),
      fun po L A hr hw' hx' => h3 po L A hr (hle po L A hr hw') (hxle L hx'), hlle h4⟩
  exact ⟨key (fun po L A hr => (hw po L A hr).mpr) (fun L => (hx L).mpr) hl.mp,
    key (fun po L A hr => (hw po L A hr).mp) (fun L => (hx L).mp) hl.mpr⟩

/-- **UB under a reading agrees for two whole-run judgements that agree on the logs of the runs the
safety judgement examines**, and two cross-thread checks that agree: the runs a reading judges are
among them (`RunJ.ubAlways_of_reading`). -/
theorem llvmUB_congr {sm sm' : SplitModel ByteMode ByteLoc Byte O} {race : LlvmRule O}
    {obs : E → Option O} {q : Prog σ μ ε E C R BAcc} {k₀ : Cfg σ μ E C R} (r : Reading)
    (hw : ∀ po L A, RunJ (Judge.ubAlways Binding.notWrite Binding.notAccess q po) q po k₀ L A →
      (llvmWhole sm race obs (.fin L) ↔ llvmWhole sm' race obs (.fin L)))
    (hx : ∀ L, llvmXViol sm race obs L ↔ llvmXViol sm' race obs L) :
    LlvmUB sm race obs r q k₀ ↔ LlvmUB sm' race obs r q k₀ := by
  have key : ∀ {s s' : SplitModel ByteMode ByteLoc Byte O},
      (∀ po L A, RunJ (Judge.ubAlways Binding.notWrite Binding.notAccess q po) q po k₀ L A →
        llvmWhole s race obs (.fin L) → llvmWhole s' race obs (.fin L)) →
      (∀ L, llvmXViol s race obs L → llvmXViol s' race obs L) →
      LlvmUB s race obs r q k₀ → LlvmUB s' race obs r q k₀ := by
    intro s s' hle hxle ⟨po, h⟩
    refine ⟨po, ?_⟩
    rcases h with ⟨L, i, f, hk, ⟨A, hr, hi⟩, hw'⟩ | ⟨L, A, hr, hw', hx'⟩
    · exact .inl ⟨L, i, f, hk, ⟨A, hr, hi⟩, hle po L A (RunJ.ubAlways_of_reading hr) hw'⟩
    · exact .inr ⟨L, A, hr, hle po L A (RunJ.ubAlways_of_reading hr) hw', hxle L hx'⟩
  exact ⟨key (fun po L A hr => (hw po L A hr).mp) (fun L => (hx L).mp),
    key (fun po L A hr => (hw po L A hr).mpr) (fun L => (hx L).mpr)⟩

/-- The RC11 variant's model under the race rule, with `LlvmUpdNoneOk` beside it, as the safety
judgement takes it. -/
abbrev llvmDefaultRC11Rule : SplitModel ByteMode ByteLoc Byte O :=
  ((llvmModel llvmDefaultRC11Ix).raceVal RC11.rs20 (Lab.ReadsVal Byte.poison)).withFin
    LlvmUpdNoneOk

/-- **Its binding is `llvmDefaultRC11 obs`.** -/
theorem Module.safeThreadsRC11_binding (obs : Event → Option O) :
    llvmBinding llvmDefaultRC11Rule (llvmRaceRule RC11.rs20) obs = llvmDefaultRC11 obs :=
  rfl

/-- **The whole-run judgements of the default and its RC11 variant agree on a log that meets the
condition where the default accepts it**: the model part by Theorem B (or both reject it), the
address-reuse and `nofree` checks read the graph and happens-before, which the two share. -/
theorem llvmWhole_default_iff_rc11 {obs : Event → Option O} {L : BLog Event}
    (hB : (llvmDefault obs).WCons L → LlvmPlainRaces obs L) :
    llvmWhole llvmDefaultRule (llvmRaceRule RC11.rs20) obs (.fin L) ↔
      llvmWhole llvmDefaultRC11Rule (llvmRaceRule RC11.rs20) obs (.fin L) :=
  and_congr (llvmDefault_wcons_iff_rc11_of_accepted hB) Iff.rfl

end Module

/-- **The accepted logs the safety judgement examines meet Theorem B's condition**: at every
redrawable choice function of the guessing heap (`Pick.Redraw`, the ones the judgement ranges over),
every run of `f` with silenced threads from the start that sets the
module up (`RunJ (Judge.ubAlways notWrite notAccess p po)`, the runs `Module.SafeThreads`
examines) whose log the default accepts has a
log that meets (H1)–(H3) (`LlvmPlainRaces`). A named
hypothesis; P0 on those logs discharges it (`Module.plainRaces_of_noAtomicReads`), and a decidable
check on the module that gives it is not built (the module doc says what it must exclude). -/
def Module.PlainRaces (m : Module) (obs : Event → Option O) (cfg : SemCfg) (f : FnId)
    (args : List Val) : Prop :=
  ∀ (pick : Pick), Pick.Redraw pick → ∀ po L A,
    RunJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) cfg m) po)
      (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick (entrySetup m f args) m.spawns) L A →
      (llvmDefault obs).WCons L → LlvmPlainRaces obs L

/-- **P0 on every accepted judged log discharges it**: no atomic read and no `fence seq_cst` in
every log of a run the safety judgement examines that the default accepts. -/
theorem Module.plainRaces_of_noAtomicReads {m : Module} {obs : Event → Option O} {cfg : SemCfg}
    {f : FnId} {args : List Val}
    (h : ∀ (pick : Pick), Pick.Redraw pick → ∀ po L A,
      RunJ (Judge.ubAlways Binding.notWrite Binding.notAccess (tprogG (H := GMem pick) cfg m) po)
        (tprogG (H := GMem pick) cfg m) po (gThreadsInit pick (entrySetup m f args) m.spawns) L A →
      (llvmDefault obs).WCons L →
        (llvmDefaultGraph obs L).NoAtomicReads ∧ (llvmDefaultGraph obs L).NoScFence) :
    m.PlainRaces obs cfg f args := fun pick hp po L A hr hw =>
  llvmPlainRaces_of_noAtomicReads (h pick hp po L A hr hw).1 (h pick hp po L A hr hw).2 hw

/-- **The check of GlobalOpt's localization at the RC11 variant follows from the default's**: the
variant accepts fewer localized runs (`llvmDefault_wcons_of_rc11` on the log with the armed reads
left out), and the graph and happens-before are the default's. -/
theorem noLocUnsup_rc11_of_default {σ μ ε C R : Type} {obs : E → Option O}
    {q : Prog σ μ ε E C R BAcc} {k₀ : Cfg σ μ E C R}
    (h : NoLocUnsup llvmDefaultRule (llvmRaceRule RC11.rs20) obs q k₀) :
    NoLocUnsup llvmDefaultRC11Rule (llvmRaceRule RC11.rs20) obs q k₀ :=
  fun po L A hr ⟨hwf, hown, hw, ha⟩ => h po L A hr ⟨hwf, hown, llvmDefault_wcons_of_rc11 hw, ha⟩

/-- **The localized runs the default accepts beyond its RC11 variant have no read GlobalOpt's
localization can tell** at every redrawable `pick` (a named hypothesis of the module theorems below): the converse of
`noLocUnsup_rc11_of_default`. Theorem B's condition (`Module.PlainRaces`) is on the judged logs, not
on the logs with the armed reads left out (`llvmLocCut`), so it does not give it. -/
def Module.LocDefaultOfRC11 (m : Module) (obs : Event → Option O) (cfg : SemCfg) (f : FnId)
    (args : List Val) : Prop :=
  ∀ pick : Pick, Pick.Redraw pick →
    NoLocUnsup llvmDefaultRC11Rule (llvmRaceRule RC11.rs20) obs (tprogG (H := GMem pick) cfg m)
        (gThreadsInit pick (entrySetup m f args) m.spawns) →
      NoLocUnsup llvmDefaultRule (llvmRaceRule RC11.rs20) obs (tprogG (H := GMem pick) cfg m)
        (gThreadsInit pick (entrySetup m f args) m.spawns)

/-- **Theorem B for a module**: on a module whose judged logs meet the condition
(`Module.PlainRaces`), and whose localized runs the default accepts beyond its RC11 variant have no
read GlobalOpt's localization can tell (`Module.LocDefaultOfRC11`), LLVM's default is safe exactly
when its RC11 variant is. -/
theorem Module.safeThreadsDefault_iff_rc11 {m : Module} {T : AATable} {obs : Event → Option O}
    {cfg : SemCfg} {f : FnId} {args : List Val} (h : m.PlainRaces obs cfg f args)
    (hloc : m.LocDefaultOfRC11 obs cfg f args) :
    m.SafeThreadsDefault T obs cfg f args ↔
      m.SafeThreads T llvmDefaultRC11Rule (llvmRaceRule RC11.rs20) obs cfg f args := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun pick =>
    imp_congr_right fun hp => ?_)))
  exact llvmSafe_congr (fun po L A hr => llvmWhole_default_iff_rc11
    (h pick hp po L A hr)) (fun _ => Iff.rfl) ⟨noLocUnsup_rc11_of_default, hloc pick hp⟩

/-- **Theorem B for UB under a reading**: on a module whose judged logs meet the condition
(`Module.PlainRaces`), each reading has UB at a redrawable choice function at LLVM's default
exactly when it has at its RC11 variant. -/
theorem Module.llvmUBDefault_iff_rc11 {m : Module} {obs : Event → Option O} {cfg : SemCfg}
    {f : FnId} {args : List Val} (h : m.PlainRaces obs cfg f args) (r : Reading) (pick : Pick)
    (hp : Pick.Redraw pick) :
    LlvmUB llvmDefaultRule (llvmRaceRule RC11.rs20) obs r
        (tprogG (H := GMem pick) cfg m) (gThreadsInit pick (entrySetup m f args) m.spawns) ↔
      LlvmUB llvmDefaultRC11Rule (llvmRaceRule RC11.rs20) obs r (tprogG (H := GMem pick) cfg m)
        (gThreadsInit pick (entrySetup m f args) m.spawns) :=
  llvmUB_congr r (fun po L A hr => llvmWhole_default_iff_rc11
    (h pick hp po L A hr)) (fun _ => Iff.rfl)

/-- **Theorem B for the exact verdict UB** (`Module.ThreadsUB`): on a module whose judged logs meet
the condition, it holds at LLVM's default exactly when it holds at its RC11 variant. -/
theorem Module.threadsUBDefault_iff_rc11 {m : Module} {obs : Event → Option O} {cfg : SemCfg}
    {f : FnId} {args : List Val} (h : m.PlainRaces obs cfg f args) :
    m.ThreadsUB llvmDefaultRule (llvmRaceRule RC11.rs20)
        obs cfg f args ↔ m.ThreadsUB llvmDefaultRC11Rule (llvmRaceRule RC11.rs20) obs cfg f args :=
  and_congr Iff.rfl <| forall_congr' fun r => exists_congr fun pick =>
    and_congr_right fun hp => Module.llvmUBDefault_iff_rc11 h r pick hp

/-- **And for a run on which the readings differ** (`Module.ThreadsUndecided`). -/
theorem Module.threadsUndecidedDefault_iff_rc11 {m : Module} {obs : Event → Option O}
    {cfg : SemCfg} {f : FnId} {args : List Val} (h : m.PlainRaces obs cfg f args) :
    m.ThreadsUndecided llvmDefaultRule
        (llvmRaceRule RC11.rs20) obs cfg f args ↔
      m.ThreadsUndecided llvmDefaultRC11Rule (llvmRaceRule RC11.rs20) obs cfg f args :=
  and_congr (exists_congr fun r => exists_congr fun pick =>
      and_congr_right fun hp => Module.llvmUBDefault_iff_rc11 h r pick hp)
    (not_congr (Module.threadsUBDefault_iff_rc11 h))

/-- **And for the exact claim** (`Module.SafeThreadsExact`): on a module whose judged logs meet the
condition, and with `Module.LocDefaultOfRC11`, LLVM's default is exactly safe exactly when its RC11
variant is. -/
theorem Module.safeThreadsExactDefault_iff_rc11 {m : Module} {T : AATable}
    {obs : Event → Option O} {cfg : SemCfg} {f : FnId} {args : List Val}
    (h : m.PlainRaces obs cfg f args) (hloc : m.LocDefaultOfRC11 obs cfg f args) :
    m.SafeThreadsExact T llvmDefaultRule
        (llvmRaceRule RC11.rs20) obs cfg f args ↔
      m.SafeThreadsExact T llvmDefaultRC11Rule (llvmRaceRule RC11.rs20) obs cfg f args := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (not_congr
    (Module.threadsUBDefault_iff_rc11 h)) (and_congr (not_congr
      (Module.threadsUndecidedDefault_iff_rc11 h)) (forall_congr' fun pick =>
        imp_congr_right fun hp => ?_)))))
  exact and_congr ⟨fun hu po L A hr hw => hu po L A hr ((llvmWhole_default_iff_rc11
      (h pick hp po L A hr)).mpr hw),
    fun hu po L A hr hw => hu po L A hr ((llvmWhole_default_iff_rc11
      (h pick hp po L A hr)).mp hw)⟩ ⟨noLocUnsup_rc11_of_default, hloc pick hp⟩

/-- **The RC11 variant is safe whenever the default is**, on every module: it accepts fewer
logs. -/
theorem Module.safeThreadsRC11_of_default {m : Module} {T : AATable} {obs : Event → Option O}
    {cfg : SemCfg} {f : FnId} {args : List Val} (h : m.SafeThreadsDefault T obs cfg f args) :
    m.SafeThreads T llvmDefaultRC11Rule (llvmRaceRule RC11.rs20) obs cfg f args := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, h2, fun pick hp => ?_⟩
  obtain ⟨r1, r2, r3, r4⟩ := h3 pick hp
  have hle : ∀ L, llvmWhole llvmDefaultRC11Rule (llvmRaceRule RC11.rs20) obs (.fin L) →
      llvmWhole llvmDefaultRule (llvmRaceRule RC11.rs20)
        obs (.fin L) := fun L ⟨hw, ha⟩ => ⟨llvmDefault_wcons_of_rc11 hw, ha⟩
  exact ⟨fun po ⟨L, i, f', hk, hr, hw⟩ => r1 po ⟨L, i, f', hk, hr, hle L hw⟩,
    fun po L A hr hw => r2 po L A hr (hle L hw), fun po L A hr hw => r3 po L A hr (hle L hw),
    noLocUnsup_rc11_of_default r4⟩

end LLVM2Lean.IR
