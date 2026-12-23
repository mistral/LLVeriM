import FVM.Libraries.Memory.Binding.LogicRace

/-!
# The run-level happens-before with barriers and rendezvous

`RunHB` (`FVM.Libraries.Memory.Binding.LogicRace`) orders a log's positions by program order,
spawns, joins and synchronisation at updates. Threads that synchronise at barriers and rendezvous
are ordered by them too: a synchronising arrival at a barrier's phase precedes every leave of that
phase and every test that found it completed; a synchronising drop logged at phase `n`, the leaves
and true tests of the first phase it counts in (a phase `m ≥ n` whose leaves follow the drops
logged from a phase `k ≤ n` on); and a synchronising meeting of a rendezvous precedes every
gathering of its round. The pool labels a meeting as an arrival, a gathering and a test that found
its phase completed as a leave (`PoolEv.lab`), so all are the graph's barrier edges (`Graph.barE`,
program order).
Provisional: no released language uses it yet, so a release may change or remove it without an
alias (docs: building a language on FVM, "Keeping in step with FVM").

* `RunStepS`: `RunStep`'s edges, the same edges between core and synchronisation events
  (`PoolEv.isOrd`), so that a leave orders its thread's later events, and the five above;
  `RunHBS`, its transitive closure.
* `hb_of_runHBS`: the edges are happens-before in a graph of the log, for RC11 and SC
  (`hb_of_runHB` for the base edges, program order for the others).
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open Graph RE

section RunGraph

variable {E Loc V Md O : Type} [ModeClass Md]

/-- **The pool events the run-level order with barriers and rendezvous relates**: the core events
(`PoolEv.isCore`: accesses, spawns that order, joins), a synchronising arrival or drop, a leave, a
test that found its phase completed (labelled as its leave), a synchronising meeting and a
gathering, all labelled in the run's graph (`PoolEv.lab`). -/
def _root_.FVM.Concurrency.PoolEv.isOrd {M : Type} : PoolEv E M → Bool
  | .mem _ | .spawn _ .sync | .join _ => true
  | .arrive _ _ .sync _ | .drop _ _ .sync | .leave _ _ _ | .test _ _ (some _) _ => true
  | .rdv _ (.meet _ .sync) | .rdv _ (.gathered _) => true
  | _ => false

/-- A core event is one the order with barriers and rendezvous relates. -/
theorem _root_.FVM.Concurrency.PoolEv.isOrd_of_isCore {M : Type} {e : PoolEv E M}
    (h : e.isCore = true) : e.isOrd = true := by
  cases e with
  | spawn t kd => cases kd <;> simp_all [PoolEv.isCore, PoolEv.isOrd]
  | _ => simp_all [PoolEv.isCore, PoolEv.isOrd]

/-- **One edge of the run-level happens-before with barriers and rendezvous**, between positions
`a < b` of a log: an edge of `RunStep`; a synchronising arrival at phase `n` of barrier `β`
before a leave of that phase; a synchronising drop logged at phase `n` before a leave of the first
phase it counts in, a phase `m ≥ n` whose leave follows the drops logged from a phase `k ≤ n` on
(`Graph.barE`); a synchronising meeting at round `n` of rendezvous `r` before a gathering of that
round. -/
inductive RunStepS (Lf : List (Ev E (Access Loc V Md))) : Nat → Nat → Prop where
  /-- an edge of `RunStep` -/
  | base {a b : Nat} : RunStep Lf a b → RunStepS Lf a b
  /-- two events of one thread, in run order, each a core or synchronisation event -/
  | sb {a b : Nat} {x : Tid} {ea eb : PoolEv E (Access Loc V Md)} : a < b →
      Lf[a]? = some (x, ea) → Lf[b]? = some (x, eb) → ea.isOrd = true → eb.isOrd = true →
      RunStepS Lf a b
  /-- a spawn that orders of `t` before `t`'s core or synchronisation events -/
  | spawn {a b : Nat} {x t : Tid} {eb : PoolEv E (Access Loc V Md)} : a < b →
      Lf[a]? = some (x, .spawn t) → Lf[b]? = some (t, eb) → eb.isOrd = true → RunStepS Lf a b
  /-- `t`'s core or synchronisation events before a join of `t` -/
  | join {a b : Nat} {y t : Tid} {ea : PoolEv E (Access Loc V Md)} : a < b →
      Lf[a]? = some (t, ea) → ea.isOrd = true → Lf[b]? = some (y, .join t) → RunStepS Lf a b
  /-- a synchronising arrival at a phase before a leave of it -/
  | bar {a b : Nat} {x y β : Tid} {n : Nat} {nd : BarArr} {d : Option Nat} : a < b →
      Lf[a]? = some (x, .arrive β n .sync nd) → Lf[b]? = some (y, .leave β n d) →
      RunStepS Lf a b
  /-- a synchronising drop logged at phase `n` before a leave of phase `m` that follows the drops
  logged from phase `k` on, `k ≤ n ≤ m`: the first phase the drop counts in -/
  | drop {a b : Nat} {x y β : Tid} {n m k : Nat} : a < b →
      Lf[a]? = some (x, .drop β n .sync) → Lf[b]? = some (y, .leave β m (some k)) →
      k ≤ n → n ≤ m → RunStepS Lf a b
  /-- a synchronising arrival at a phase before a test that found it completed -/
  | barTest {a b : Nat} {x y β : Tid} {n n' : Nat} {nd : BarArr} {d : Option Nat} : a < b →
      Lf[a]? = some (x, .arrive β n .sync nd) → Lf[b]? = some (y, .test β n' (some n) d) →
      RunStepS Lf a b
  /-- a synchronising drop logged at phase `n` before a test that found phase `m` completed and
  follows the drops logged from phase `k` on, `k ≤ n ≤ m` -/
  | dropTest {a b : Nat} {x y β : Tid} {n n' m k : Nat} : a < b →
      Lf[a]? = some (x, .drop β n .sync) → Lf[b]? = some (y, .test β n' (some m) (some k)) →
      k ≤ n → n ≤ m → RunStepS Lf a b
  /-- a synchronising meeting of a round before a gathering of it -/
  | rdv {a b : Nat} {x y r : Tid} {n : Nat} : a < b →
      Lf[a]? = some (x, .rdv r (.meet n .sync)) → Lf[b]? = some (y, .rdv r (.gathered n)) →
      RunStepS Lf a b

/-- **The run-level happens-before with barriers and rendezvous**: the transitive closure of
`RunStepS`. -/
def RunHBS (Lf : List (Ev E (Access Loc V Md))) : Nat → Nat → Prop :=
  Relation.TransGen (RunStepS Lf)

/-- **The run-level happens-before is in the one with barriers and rendezvous.** -/
theorem RunHB.runHBS {Lf : List (Ev E (Access Loc V Md))} {a b : Nat} (h : RunHB Lf a b) :
    RunHBS Lf a b := by
  induction h with
  | single h => exact .single (.base h)
  | tail _ h ih => exact .tail ih (.base h)

/-- **Each edge goes forward in the log.** -/
theorem RunStepS.lt {Lf : List (Ev E (Access Loc V Md))} {a b : Nat} (h : RunStepS Lf a b) :
    a < b := by
  cases h with
  | base h => cases h <;> assumption
  | sb h => exact h
  | spawn h => exact h
  | join h => exact h
  | bar h => exact h
  | drop h => exact h
  | barTest h => exact h
  | dropTest h => exact h
  | rdv h => exact h

omit [ModeClass Md] in
/-- **An event the order relates is labelled.** -/
theorem _root_.FVM.Concurrency.PoolEv.lab_of_ord (obs : E → Option O)
    {e : PoolEv E (Access Loc V Md)}
    (h : e.isOrd = true) : ∃ l, PoolEv.lab obs e = some l := by
  cases e with
  | spawn t kd => cases kd <;> simp_all [PoolEv.isOrd, PoolEv.lab]
  | test b n m d => cases m <;> simp_all [PoolEv.isOrd, PoolEv.lab]
  | arrive b n kd nd => cases kd <;> simp_all [PoolEv.isOrd, PoolEv.lab]
  | drop b n kd => cases kd <;> simp_all [PoolEv.isOrd, PoolEv.lab]
  | rdv r e =>
    cases e with
    | meet n kd => cases kd <;> simp_all [PoolEv.isOrd, PoolEv.lab]
    | _ => simp_all [PoolEv.isOrd, PoolEv.lab]
  | _ => simp_all [PoolEv.isOrd, PoolEv.lab]

variable {obs : E → Option O} {Lf : List (Ev E (Access Loc V Md))} {G : Graph Md Loc V O}
  {n : Nat}

/-- **One edge of the run-level order with barriers and rendezvous is happens-before** in a graph
of the log, for RC11 and for SC: a barrier or rendezvous edge is a barrier edge of program order. -/
theorem hb_of_runStepS (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hn : ∀ e ∈ Lf, e.1.enc < n) (hrf : RfLast obs Lf G) {rs : RE Md Loc V O}
    (hrs : RsChain rs) {a b : Nat} (h : RunStepS Lf a b) :
    (RC11.hb rs).den G (eidAt obs Lf a) (eidAt obs Lf b) ∧
      (SC.cat : Cat Md Loc V O).hb.den G (eidAt obs Lf a) (eidAt obs Lf b) := by
  have hpo : G.poStep (eidAt obs Lf a) (eidAt obs Lf b) →
      (RC11.hb rs).den G (eidAt obs Lf a) (eidAt obs Lf b) ∧
        (SC.cat : Cat Md Loc V O).hb.den G (eidAt obs Lf a) (eidAt obs Lf b) := fun h =>
    ⟨RC11.po_sub_hb rs _ _ (.single h), .single (.inl (den_po ▸ .single h))⟩
  cases h with
  | base h => exact hb_of_runStep hthr hn hrf hrs h
  | @sb x ea eb hab ha hb hea heb =>
    obtain ⟨la, hla⟩ := PoolEv.lab_of_ord obs hea
    obtain ⟨lb, hlb⟩ := PoolEv.lab_of_ord obs heb
    refine hpo ⟨_, _, lab_eidAt hthr hn ha hla, lab_eidAt hthr hn hb hlb, .inl ⟨?_, ?_⟩⟩
    · rw [eidAt_eq ha, eidAt_eq hb]
    · rw [eidAt_eq ha, eidAt_eq hb]; exact labsOf_take_lt hab ha hla
  | @spawn x t eb hab ha hb heb =>
    obtain ⟨lb, hlb⟩ := PoolEv.lab_of_ord obs heb
    refine hpo ⟨_, _, lab_eidAt hthr hn ha rfl, lab_eidAt hthr hn hb hlb, .inr (.inl ?_)⟩
    rw [eidAt_eq hb]
  | @join y t ea hab ha hea hb =>
    obtain ⟨la, hla⟩ := PoolEv.lab_of_ord obs hea
    refine hpo ⟨_, _, lab_eidAt hthr hn ha hla, lab_eidAt hthr hn hb rfl, .inr (.inr (.inl ?_))⟩
    rw [eidAt_eq ha]
  | @bar x y β m nd d _ ha hb =>
    exact hpo ⟨_, _, lab_eidAt hthr hn ha rfl, lab_eidAt hthr hn hb rfl,
      .inr (.inr (.inr (.inr (.inr (.inr ⟨β.enc, m, .inl ⟨rfl, d, rfl⟩⟩)))))⟩
  | @drop x y β n m k _ ha hb hk hm =>
    exact hpo ⟨_, _, lab_eidAt hthr hn ha rfl, lab_eidAt hthr hn hb rfl,
      .inr (.inr (.inr (.inr (.inr (.inr ⟨β.enc, n, .inr ⟨rfl, m, k, rfl, hk, hm⟩⟩)))))⟩
  | @barTest x y β m m' nd d _ ha hb =>
    exact hpo ⟨_, _, lab_eidAt hthr hn ha rfl, lab_eidAt hthr hn hb rfl,
      .inr (.inr (.inr (.inr (.inr (.inr ⟨β.enc, m, .inl ⟨rfl, d, rfl⟩⟩)))))⟩
  | @dropTest x y β n m' m k _ ha hb hk hm =>
    exact hpo ⟨_, _, lab_eidAt hthr hn ha rfl, lab_eidAt hthr hn hb rfl,
      .inr (.inr (.inr (.inr (.inr (.inr ⟨β.enc, n, .inr ⟨rfl, m, k, rfl, hk, hm⟩⟩)))))⟩
  | @rdv x y r m _ ha hb =>
    exact hpo ⟨_, _, lab_eidAt hthr hn ha rfl, lab_eidAt hthr hn hb rfl,
      .inr (.inr (.inr (.inr (.inr (.inr ⟨r.enc, m, .inl ⟨rfl, some m, rfl⟩⟩)))))⟩

/-- **The run-level happens-before with barriers and rendezvous is happens-before** in a graph of
the log, for RC11 and SC. -/
theorem hb_of_runHBS (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hn : ∀ e ∈ Lf, e.1.enc < n) (hrf : RfLast obs Lf G) {rs : RE Md Loc V O}
    (hrs : RsChain rs) {a b : Nat} (h : RunHBS Lf a b) :
    (RC11.hb rs).den G (eidAt obs Lf a) (eidAt obs Lf b) ∧
      (SC.cat : Cat Md Loc V O).hb.den G (eidAt obs Lf a) (eidAt obs Lf b) := by
  induction h with
  | single h => exact hb_of_runStepS hthr hn hrf hrs h
  | tail _ h ih =>
    obtain ⟨h1, h2⟩ := hb_of_runStepS hthr hn hrf hrs h
    exact ⟨Relation.TransGen.trans ih.1 h1, Relation.TransGen.trans ih.2 h2⟩

end RunGraph

end FVM.Memory.Binding
