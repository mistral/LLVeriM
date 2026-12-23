import FVM.Libraries.Memory.Races.Clock

/-!
# The wait queue's ghost updates in the clock pass: exactly the queue's own order

A queue that synchronises (`QueueParams.sync`) orders the queue events of a key by happens-before
in run order: that is the queue's own specification. FVM's races pass (`Memory.Races`) judges a
run's races with the order of its accesses and their orderings, so the queue makes each queue event
a sequentially consistent update of a ghost word of its key (`QueueOps.ghost`,
`QueueOps.SyncSpec`). This module proves, over any run in which only such updates touch the ghost
words, that the pass then sees exactly the queue's own order: every edge it asks for, and no other.

* **A ghost word in a run** (`GhostWord`): an access whose location overlaps it is an update of
  exactly that word, atomic, acquiring and releasing (`GhostAcc`); the pass reads the word as
  overlapping and synchronising with itself, and no update of the word is marked as reading
  nothing.
* **The updates of a ghost word are chained** (`ghost_chain`): of two of them, the later one's
  clock holds, thread by thread, at least the earlier one's, so the earlier happens before the
  later; and whatever happens before an update happens before every later update of the word
  (`hb_ghost_chain`). The proof compares clocks with the laws of `FVM.Memory.Races.Clock`.
* **The queue's own order as a pass** (`ChainRun`, `chainAccs`): the reference. It reads each access
  of a ghost word as a queue event of its key, which is no access: the thread takes the key's
  clock, and the key's clock takes what the thread has seen (`ChainRun.queueEv`), so the queue
  events of a key are chained in run order and order nothing else; every other event is the pass's.
* **No other edge** (`hbAccs_filter_offGhost`, `hbPairs_chainAccs`): in a run whose ghost words
  are `gw` (`GhostWords`), the pass records every access other than a ghost update as the
  reference does, clocks included, and finds the reference's races, no more and no fewer.

Under `sync`, a wait's read that finds the expected value sits between two ghost updates, and
under `QueueParams.syncOnMismatch` every wait's read does (`WaitQueue.wait_run_sync`). Not here:
that a run of the protocol meets `GhostWords`, since no theorem takes a pool run of the queue to its
events (the tests write their runs by hand); and that a woken thread's resumption, which the run may
schedule after other queue events of its key, orders more and hides no race, which compares runs
(docs: synchronisation objects, "The wait queue"; synchronisation objects, "Limits").
-/

namespace FVM.SyncObjects.QueueRaces

open FVM.Concurrency FVM.Memory.Races

/-! ## A ghost word in a run -/

variable {Md X V O E : Type} [ModeClass Md]

/-- **An access that leaves the ghost word `g` alone, or updates it as a queue event**: if its
location overlaps `g`, it is an update of exactly `g`, atomic, acquiring and releasing. -/
def GhostAcc (c : HbCfg X) (g : X) (l : Lab Md X V O) : Prop :=
  ∀ x, l.loc? = some x → c.ov x g = true →
    ∃ m vr vw, l = .upd m g vr vw ∧ ModeClass.atomic m = true ∧ ModeClass.acq m = true ∧
      ModeClass.rel m = true

/-- **A ghost word in a run** `evs`, as the pass reads it with `c` and `noSrc`: it overlaps and
synchronises with itself, no update of it is marked as reading nothing, and every access of the
run leaves it alone or updates it as a queue event (`GhostAcc`). That no access of a language's
programs touches a ghost word is the instance's assumption "ghost words left alone" (docs:
synchronisation objects, "What the guarantees assume"). -/
structure GhostWord (c : HbCfg X) (noSrc : Nat → X → Bool) (g : X)
    (evs : List (Ev E (Lab Md X V O))) : Prop where
  /-- the word overlaps itself -/
  ov : c.ov g g = true
  /-- the word is its own exact location, so its updates synchronise -/
  same : c.same g g = true
  /-- every read of the word reads a write -/
  src : ∀ n, noSrc n g = false
  /-- every access leaves the word alone or updates it as a queue event -/
  acc : ∀ t l, (t, PoolEv.mem l) ∈ evs → GhostAcc c g l

/-! ## The pass over a run with a ghost word -/

/-- The pass's search for the write a read of `x` reads: a write whose location overlaps `x`. -/
private def ovAt (c : HbCfg X) (x : X) (a : HbRec Md X V O) : Bool :=
  match a.lab.loc? with
  | some y => c.ov y x
  | none => false

/-- An access of the pass is recorded at the next position, with its label, and only the record
lists and the position change beyond the threads' parts. -/
private theorem access_shape (c : HbCfg X) (noSrc : Nat → X → Bool) (s : HbRun Md X V O) (t : Tid)
    (l : Lab Md X V O) :
    ∃ r : HbRec Md X V O, (s.access c noSrc t l).accs = r :: s.accs ∧ r.pos = s.pos ∧
      r.lab = l ∧ (s.access c noSrc t l).ws = (if l.isW then r :: s.ws else s.ws) ∧
      (s.access c noSrc t l).pos = s.pos + 1 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- An update of the ghost word that acquires and releases: its record's clock holds what the
write it reads released, and what it releases holds its clock. -/
private theorem access_ghost (c : HbCfg X) (noSrc : Nat → X → Bool) (s : HbRun Md X V O) (t : Tid)
    (m : Md) (g : X) (vr vw : V) (hd : c.apart = false) (hs : c.same g g = true)
    (hn : noSrc s.pos g = false)
    (hat : ModeClass.atomic m = true) (hac : ModeClass.acq m = true)
    (hre : ModeClass.rel m = true)
    (hw : ∀ w ∈ s.ws, ovAt c g w = true → w.lab.loc? = some g) :
    ∃ r : HbRec Md X V O, (s.access c noSrc t (.upd m g vr vw)).accs = r :: s.accs ∧
      (s.access c noSrc t (.upd m g vr vw)).ws = r :: s.ws ∧
      (s.access c noSrc t (.upd m g vr vw)).pos = s.pos + 1 ∧ r.pos = s.pos ∧
      r.lab = .upd m g vr vw ∧ (∀ u, r.clock.get u ≤ r.rel.get u) ∧
      ∀ w, s.ws.find? (ovAt c g) = some w → ∀ u, w.rel.get u ≤ r.clock.get u := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, fun u => ?_, fun w hfw u => ?_⟩
  · simp only [HbThr.release, hat, hre, ite_true]
    exact Nat.le_trans (VClock.le_get_join_left _ _ u) (VClock.le_get_join_left _ _ u)
  · have hwl : w.lab.loc? = some g := hw w (List.mem_of_find?_eq_some hfw) (List.find?_some hfw)
    have htp : (s.tick t).pos = s.pos := rfl
    have htw : (s.tick t).ws = s.ws := rfl
    have hlu : (Lab.upd m g vr vw : Lab Md X V O).loc? = some g := rfl
    have hlr : (Lab.upd m g vr vw : Lab Md X V O).isR = true := rfl
    simp only [hlu, hlr, htp, htw, hn, Bool.not_false, Bool.and_self, ite_true, HbThr.acquire, hac]
    split
    · rename_i w' x hf hx
      cases hx
      have hw' : w' = w := Option.some.inj (hf.symm.trans hfw)
      subst hw'
      simp only [hwl, hs, HbCfg.apartL, hd, Bool.false_and, Bool.not_false, Bool.and_self, ite_true]
      exact VClock.le_get_join_right _ _ u
    · rename_i hne
      exact absurd rfl (hne w g hfw)

/-- An event other than an access changes neither the records nor the position. -/
private theorem step_other (c : HbCfg X) (noSrc : Nat → X → Bool) (s : HbRun Md X V O)
    (e : Ev E (Lab Md X V O)) (he : ∀ l, e.2 ≠ .mem l) :
    (s.step c noSrc e).accs = s.accs ∧ (s.step c noSrc e).ws = s.ws ∧
      (s.step c noSrc e).pos = s.pos := by
  obtain ⟨t, p⟩ := e
  cases p with
  | mem l => exact absurd rfl (he l)
  | spawn u kd => cases kd <;> exact ⟨rfl, rfl, rfl⟩
  | arrive b n kd =>
    cases kd <;> first
      | exact ⟨rfl, rfl, rfl⟩
      | (simp only [HbRun.step]; split <;> exact ⟨rfl, rfl, rfl⟩)
  | drop b n kd =>
    cases kd <;> first
      | exact ⟨rfl, rfl, rfl⟩
      | (simp only [HbRun.step]; split <;> exact ⟨rfl, rfl, rfl⟩)
  | leave b n => simp only [HbRun.step]; split <;> exact ⟨rfl, rfl, rfl⟩
  | test b n m =>
    cases m <;> first
      | exact ⟨rfl, rfl, rfl⟩
      | (simp only [HbRun.step]; split <;> exact ⟨rfl, rfl, rfl⟩)
  | rdv r e =>
    cases e with
    | meet n kd =>
      cases kd <;> first
        | exact ⟨rfl, rfl, rfl⟩
        | (simp only [HbRun.step]; split <;> exact ⟨rfl, rfl, rfl⟩)
    | gathered n => simp only [HbRun.step]; split <;> exact ⟨rfl, rfl, rfl⟩
    | _ => exact ⟨rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl⟩

/-- **What the pass keeps of a ghost word** `g`: records at earlier positions; the updates of `g`
chained by their clocks; each update's clock held by what the latest write overlapping `g`
releases; and every write overlapping `g` an update of `g`. -/
private structure Inv (c : HbCfg X) (g : X) (s : HbRun Md X V O) : Prop where
  pos : ∀ a ∈ s.accs, a.pos < s.pos
  chain : ∀ a ∈ s.accs, ∀ b ∈ s.accs, a.lab.loc? = some g → b.lab.loc? = some g →
    a.pos < b.pos → ∀ u, a.clock.get u ≤ b.clock.get u
  last : ∀ a ∈ s.accs, a.lab.loc? = some g →
    ∃ w, s.ws.find? (ovAt c g) = some w ∧ ∀ u, a.clock.get u ≤ w.rel.get u
  ws : ∀ w ∈ s.ws, ovAt c g w = true → w.lab.loc? = some g

private theorem inv_step {c : HbCfg X} {noSrc : Nat → X → Bool} {g : X} {s : HbRun Md X V O}
    {e : Ev E (Lab Md X V O)} (hd : c.apart = false) (hov : c.ov g g = true)
    (hs : c.same g g = true) (hn : ∀ n, noSrc n g = false)
    (he : ∀ l, e.2 = .mem l → GhostAcc c g l) (h : Inv c g s) :
    Inv c g (s.step c noSrc e) := by
  by_cases hm : ∃ l, e.2 = .mem l
  · obtain ⟨l, hl⟩ := hm
    obtain ⟨t, p⟩ := e
    simp only at hl
    subst hl
    have hgl := he l rfl
    show Inv c g (s.access c noSrc t l)
    by_cases hg : ∃ x, l.loc? = some x ∧ c.ov x g = true
    · obtain ⟨x, hx, hxo⟩ := hg
      obtain ⟨m, vr, vw, rfl, hat, hac, hre⟩ := hgl x hx hxo
      obtain ⟨r, hacc, hws, hpos, hrp, hrl, hrr, hwr⟩ :=
        access_ghost c noSrc s t m g vr vw hd hs (hn _) hat hac hre h.ws
      have hrg : r.lab.loc? = some g := by rw [hrl]; rfl
      have hro : ovAt c g r = true := by simp only [ovAt, hrg, hov]
      have hfind : (r :: s.ws).find? (ovAt c g) = some r := by simp [hro]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hacc, hws, hpos, List.mem_cons]
      · rintro a (rfl | ha)
        · omega
        · have := h.pos a ha; omega
      · rintro a (rfl | ha) b (rfl | hb) hla hlb hlt
        · omega
        · have := h.pos b hb; omega
        · obtain ⟨w, hfw, hle⟩ := h.last a ha hla
          exact fun u => Nat.le_trans (hle u) (hwr w hfw u)
        · exact h.chain a ha b hb hla hlb hlt
      · rintro a (rfl | ha) hla
        · exact ⟨_, hfind, hrr⟩
        · obtain ⟨w, hfw, hle⟩ := h.last a ha hla
          exact ⟨_, hfind, fun u => Nat.le_trans (hle u) (Nat.le_trans (hwr w hfw u) (hrr u))⟩
      · rintro w (rfl | hw) hwo
        · exact hrg
        · exact h.ws w hw hwo
    · obtain ⟨r, hacc, hrp, hrl, hws, hpos⟩ := access_shape c noSrc s t l
      have hrg : r.lab.loc? ≠ some g := fun e => hg ⟨g, hrl ▸ e, hov⟩
      have hro : ovAt c g r = false := by
        unfold ovAt
        split
        · rename_i y hy
          cases h' : c.ov y g
          · rfl
          · exact absurd ⟨y, hrl ▸ hy, h'⟩ hg
        · rfl
      have hfind : (if l.isW then r :: s.ws else s.ws).find? (ovAt c g) =
          s.ws.find? (ovAt c g) := by
        split
        · simp [hro]
        · rfl
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hacc, hws, hpos, hfind, List.mem_cons]
      · rintro a (rfl | ha)
        · omega
        · have := h.pos a ha; omega
      · rintro a (rfl | ha) b (rfl | hb) hla hlb hlt
        · exact absurd hla hrg
        · exact absurd hla hrg
        · exact absurd hlb hrg
        · exact h.chain a ha b hb hla hlb hlt
      · rintro a (rfl | ha) hla
        · exact absurd hla hrg
        · exact h.last a ha hla
      · intro w hw hwo
        split at hw
        · rcases List.mem_cons.mp hw with rfl | hw
          · rw [hro] at hwo
            contradiction
          · exact h.ws w hw hwo
        · exact h.ws w hw hwo
  · obtain ⟨ha, hw, hp⟩ := step_other c noSrc s e (fun l hl => hm ⟨l, hl⟩)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ha, hw, hp]
    · exact h.pos
    · exact h.chain
    · exact h.last
    · exact h.ws

private theorem inv_foldl {c : HbCfg X} {noSrc : Nat → X → Bool} {g : X} (hd : c.apart = false)
    (hov : c.ov g g = true) (hs : c.same g g = true) (hn : ∀ n, noSrc n g = false) :
    ∀ (evs : List (Ev E (Lab Md X V O))) (s : HbRun Md X V O),
      (∀ t l, (t, PoolEv.mem l) ∈ evs → GhostAcc c g l) → Inv c g s →
      Inv c g (evs.foldl (HbRun.step c noSrc) s)
  | [], _, _, h => h
  | e :: evs, s, ha, h => by
    refine inv_foldl hd hov hs hn evs _ (fun t l hm => ha t l (List.mem_cons_of_mem _ hm)) ?_
    refine inv_step hd hov hs hn (fun l hl => ?_) h
    obtain ⟨t, p⟩ := e
    subst hl
    exact ha t l (List.mem_cons_self ..)

/-! ## The updates of a ghost word are chained -/

/-- **The updates of a ghost word are chained by happens-before in run order**: of two updates of
`g` in a run where `g` is a ghost word (`GhostWord`), the later one's clock holds, thread by
thread, at least the earlier one's, and the earlier happens before the later, when the pass reads
no apartness (`HbCfg.apart`, its default, by `rfl` for a configuration that keeps it), so that the
word's updates act together. -/
theorem ghost_chain {c : HbCfg X} {noSrc : Nat → X → Bool} {g : X}
    {evs : List (Ev E (Lab Md X V O))} (hg : GhostWord c noSrc g evs) {a b : HbRec Md X V O}
    (ha : a ∈ hbAccs c noSrc evs) (hb : b ∈ hbAccs c noSrc evs) (hla : a.lab.loc? = some g)
    (hlb : b.lab.loc? = some g) (hlt : a.pos < b.pos) (hd : c.apart = false := by exact rfl) :
    (∀ u, a.clock.get u ≤ b.clock.get u) ∧ a.hb b = true := by
  have hi := inv_foldl (c := c) (noSrc := noSrc) hd hg.ov hg.same hg.src evs {} hg.acc
    ⟨nofun, nofun, nofun, nofun⟩
  simp only [hbAccs, List.mem_reverse] at ha hb
  have hle := hi.chain a ha b hb hla hlb hlt
  refine ⟨hle, ?_⟩
  simp only [HbRec.hb, VClock.sees, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, hle _⟩

/-- **What happens before an update of a ghost word happens before every later update of it**:
the queue events of a key carry the order of each one to every later one, when the pass reads no
apartness (as for `ghost_chain`). -/
theorem hb_ghost_chain {c : HbCfg X} {noSrc : Nat → X → Bool} {g : X}
    {evs : List (Ev E (Lab Md X V O))} (hg : GhostWord c noSrc g evs) {x a b : HbRec Md X V O}
    (ha : a ∈ hbAccs c noSrc evs) (hb : b ∈ hbAccs c noSrc evs) (hla : a.lab.loc? = some g)
    (hlb : b.lab.loc? = some g) (hlt : a.pos < b.pos) (hx : x.hb a = true) (hxb : x.pos ≠ b.pos)
    (hd : c.apart = false := by exact rfl) :
    x.hb b = true := by
  have hle := (ghost_chain hg ha hb hla hlb hlt hd).1
  simp only [HbRec.hb, VClock.sees, bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq]
    at hx ⊢
  exact ⟨hxb, Nat.le_trans hx.2 (hle _)⟩

/-! ## The queue's own order in place of its ghost updates -/

section Chain

variable [DecidableEq X]

/-- **An access that is no ghost update**: its location, if it has one, is no ghost word (`gw`). -/
def offGhost (gw : X → Bool) (a : HbRec Md X V O) : Bool :=
  match a.lab.loc? with
  | some x => !gw x
  | none => true

/-- **The ghost words of a run** (`gw`): each is a ghost word of the run (`GhostWord`), the pass
reads overlap with each symmetrically, and it keeps its default readings of acting together and of
releases (`HbCfg.apart`, `HbCfg.relThread`). -/
structure GhostWords (c : HbCfg X) (noSrc : Nat → X → Bool) (gw : X → Bool)
    (evs : List (Ev E (Lab Md X V O))) : Prop where
  /-- each ghost word is one of the run -/
  word : ∀ g, gw g = true → GhostWord c noSrc g evs
  /-- a location overlaps a ghost word exactly when the ghost word overlaps it -/
  ov_comm : ∀ g, gw g = true → ∀ x, c.ov x g = c.ov g x
  /-- the pass reads acting together and releases as by default (`HbCfg.apart`,
  `HbCfg.relThread`): the ghost updates act together, and no write continues a release of its
  thread's through a ghost word -/
  readings : c.apart = false ∧ c.relThread = false := by exact ⟨rfl, rfl⟩

/-- **The pass with the queue's own order** (`QueueParams.sync`: the queue events of a key chained
by happens-before in run order), the reference that the ghost updates are measured against: the
pass's state over the run's other events, and a clock per key, named by its ghost word, holding
what the key's queue events so far have seen. -/
structure ChainRun (Md X V O : Type) where
  /-- the pass over the run's events other than the queue events -/
  run : HbRun Md X V O := {}
  /-- each key's clock, by its ghost word -/
  key : X → VClock Tid := fun _ => []

namespace ChainRun

/-- **A queue event** of thread `t` at the key of ghost word `g`, which the pass would see as an
update of `g`: the thread moves on and takes the key's clock, so that every earlier queue event of
the key happens before it; the key's clock takes what the thread has seen, its clock with its clock
at its last release fence, so that it happens before every later one; the event takes a position
and is no access. -/
def queueEv (s : ChainRun Md X V O) (t : Tid) (g : X) : ChainRun Md X V O :=
  let r := s.run.tick t
  let th := r.get t
  let th : HbThr Tid := { th with clock := th.clock.join (s.key g) }
  { run := { r.put t th with pos := r.pos + 1 }
    key := fun y => if y = g then (th.clock.join th.relF).join (s.key g) else s.key y }

/-- **One event of the reference**: an access of a ghost word is a queue event of its key
(`queueEv`); every other event is the pass's (`HbRun.step`). -/
def step (gw : X → Bool) (c : HbCfg X) (noSrc : Nat → X → Bool) (s : ChainRun Md X V O) :
    Ev E (Lab Md X V O) → ChainRun Md X V O
  | (t, .mem l) =>
    match l.loc? with
    | some g =>
      if gw g then s.queueEv t g else { s with run := s.run.access c noSrc t l }
    | none => { s with run := s.run.access c noSrc t l }
  | e => { s with run := s.run.step c noSrc e }

end ChainRun

/-- **The accesses of a run under the queue's own order**, oldest first: those of the reference
(`ChainRun.step`), which records no queue event as an access. -/
def chainAccs (gw : X → Bool) (c : HbCfg X) (noSrc : Nat → X → Bool)
    (evs : List (Ev E (Lab Md X V O))) : List (HbRec Md X V O) :=
  ((evs.foldl (ChainRun.step gw c noSrc) {}).run.accs).reverse

/-- The pass's state without the records of its ghost updates. -/
private def strip (gw : X → Bool) (s : HbRun Md X V O) : HbRun Md X V O :=
  { s with accs := s.accs.filter (offGhost gw), ws := s.ws.filter (offGhost gw) }

/-- What the latest update of ghost word `g` released, as the next one acquires it. -/
private def keyOf (c : HbCfg X) (s : HbRun Md X V O) (g : X) : VClock Tid :=
  match s.ws.find? (ovAt c g) with
  | some w => w.rel
  | none => []

/-- **The ghost pass and the reference agree**: the reference's pass is the ghost pass without
its ghost records, each key's clock is what the latest update of its ghost word released, and
every write overlapping a ghost word updates it. -/
private structure Sim (gw : X → Bool) (c : HbCfg X) (s : HbRun Md X V O) (q : ChainRun Md X V O) :
    Prop where
  run : q.run = strip gw s
  key : ∀ g, gw g = true → q.key g = keyOf c s g
  ws : ∀ g, gw g = true → ∀ w ∈ s.ws, ovAt c g w = true → w.lab.loc? = some g

private theorem find?_filter_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) : (l.filter q).find? p = l.find? p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    by_cases hp : p a = true
    · simp [h a (List.mem_cons_self ..) hp, hp]
    · by_cases hq : q a = true <;> simp [hq, hp, ih']

private theorem find?_eq_of {α : Type} (l : List α) {p q : α → Bool} (h : ∀ a, p a = q a) :
    l.find? p = l.find? q := by
  rw [funext h]

omit [DecidableEq X] in
private theorem strip_step_other (gw : X → Bool) (c : HbCfg X) (noSrc : Nat → X → Bool)
    (s : HbRun Md X V O) (e : Ev E (Lab Md X V O)) (he : ∀ l, e.2 ≠ .mem l) :
    (strip gw s).step c noSrc e = strip gw (s.step c noSrc e) := by
  obtain ⟨t, p⟩ := e
  cases p with
  | mem l => exact absurd rfl (he l)
  | spawn u kd => cases kd <;> rfl
  | arrive b n kd =>
    cases kd <;> first
      | rfl
      | (cases hb : c.bars <;>
          simp only [HbRun.step, hb, ite_true, ite_false, Bool.false_eq_true] <;> rfl)
  | drop b n kd =>
    cases kd <;> first
      | rfl
      | (cases hb : c.bars <;>
          simp only [HbRun.step, hb, ite_true, ite_false, Bool.false_eq_true] <;> rfl)
  | leave b n =>
    cases hb : c.bars <;> simp only [HbRun.step, hb, ite_true, ite_false, Bool.false_eq_true] <;>
      rfl
  | test b n m =>
    cases m <;> first
      | rfl
      | (cases hb : c.bars <;>
          simp only [HbRun.step, hb, ite_true, ite_false, Bool.false_eq_true] <;> rfl)
  | rdv r e =>
    cases e with
    | meet n kd =>
      cases kd <;> first
        | rfl
        | (cases hb : c.bars <;>
            simp only [HbRun.step, hb, ite_true, ite_false, Bool.false_eq_true] <;> rfl)
    | gathered n =>
      cases hb : c.bars <;> simp only [HbRun.step, hb, ite_true, ite_false, Bool.false_eq_true] <;>
        rfl
    | _ => rfl
  | _ => rfl

omit [DecidableEq X] in
private theorem strip_access (gw : X → Bool) (c : HbCfg X) (noSrc : Nat → X → Bool)
    (hd : c.apart = false ∧ c.relThread = false) (s : HbRun Md X V O) (t : Tid) (l : Lab Md X V O)
    (hno : ∀ x, l.loc? = some x →
      gw x = false ∧ ∀ w ∈ s.ws, ovAt c x w = true → offGhost gw w = true) :
    (strip gw s).access c noSrc t l = strip gw (s.access c noSrc t l) := by
  have hng : ∀ p t' clk rel src,
      offGhost gw (⟨p, t', clk, l, rel, src⟩ : HbRec Md X V O) = true := by
    intro p t' clk rel src
    unfold offGhost
    split
    · rename_i x hx
      simp [(hno x hx).1]
    · rfl
  cases hl : l.loc? with
  | none =>
    cases hw : l.isW <;>
      simp only [HbRun.access, hl, hw, strip, HbRun.tick, HbRun.put, List.filter_cons, hng,
        VClock.join_nil, ite_true, ite_false, Bool.false_eq_true] <;> rfl
  | some x =>
    have hf : ∀ (P : HbRec Md X V O → Bool), (∀ a, P a = ovAt c x a) →
        (s.ws.filter (offGhost gw)).find? P = s.ws.find? P := fun P hP =>
      find?_filter_of_imp _ _ _ fun a ha hp => (hno x hl).2 a ha (by rw [← hP]; exact hp)
    cases hw : l.isW <;>
      simp only [HbRun.access, hl, hw, strip, HbRun.tick, HbRun.put, List.filter_cons, hng,
        hd.2, Bool.false_and, VClock.join_nil, ite_true, ite_false, Bool.false_eq_true] <;>
      rw [hf] <;>
      all_goals first
        | rfl
        | (intro a; rfl)

omit [DecidableEq X] in
private theorem access_ghost_eq (c : HbCfg X) (noSrc : Nat → X → Bool)
    (hd : c.apart = false ∧ c.relThread = false) (s : HbRun Md X V O)
    (t : Tid) (m : Md) (g : X) (vr vw : V) (hs : c.same g g = true) (hn : noSrc s.pos g = false)
    (hat : ModeClass.atomic m = true) (hac : ModeClass.acq m = true)
    (hre : ModeClass.rel m = true)
    (hw : ∀ w ∈ s.ws, ovAt c g w = true → w.lab.loc? = some g) :
    let th0 := (s.tick t).get t
    let th : HbThr Tid := { th0 with clock := th0.clock.join (keyOf c s g) }
    let r : HbRec Md X V O := ⟨s.pos, t, th.clock, .upd m g vr vw,
      (th.clock.join th.relF).join (keyOf c s g), (s.ws.find? (ovAt c g)).map (·.pos)⟩
    s.access c noSrc t (.upd m g vr vw) =
      { (s.tick t).put t th with accs := r :: s.accs, ws := r :: s.ws, pos := s.pos + 1 } := by
  intro th0 th r
  have hlu : (Lab.upd m g vr vw : Lab Md X V O).loc? = some g := rfl
  have hlr : (Lab.upd m g vr vw : Lab Md X V O).isR = true := rfl
  have hlw : (Lab.upd m g vr vw : Lab Md X V O).isW = true := rfl
  have htp : (s.tick t).pos = s.pos := rfl
  have htw : (s.tick t).ws = s.ws := rfl
  simp only [HbRun.access, hlu, hlr, hlw, htp, htw, hn, Bool.not_false, Bool.and_self, ite_true,
    HbThr.acquire, hac, HbThr.release, hat, hre, HbCfg.apartL, hd.1, hd.2, Bool.false_and,
    Bool.and_true, Bool.false_eq_true, ite_false, VClock.join_nil]
  split
  · rename_i w x heq hx
    cases hx
    have hf : s.ws.find? (ovAt c g) = some w := heq
    have hwl := hw w (List.mem_of_find?_eq_some hf) (List.find?_some hf)
    have hk : keyOf c s g = w.rel := by simp [keyOf, hf]
    simp only [r, th, th0, hk, hwl, hs, ite_true]
    rfl
  · rename_i hne
    have hf : s.ws.find? (ovAt c g) = none := by
      cases h : s.ws.find? (ovAt c g) with
      | none => rfl
      | some w => exact absurd rfl (hne w g h)
    have hk : keyOf c s g = [] := by simp [keyOf, hf]
    simp only [r, th, th0, hk]
    rfl

private theorem sim_step {gw : X → Bool} {c : HbCfg X} {noSrc : Nat → X → Bool}
    {s : HbRun Md X V O} {q : ChainRun Md X V O} {e : Ev E (Lab Md X V O)}
    (hd : c.apart = false ∧ c.relThread = false)
    (hg : ∀ g, gw g = true → c.ov g g = true ∧ c.same g g = true ∧ ∀ n, noSrc n g = false)
    (hsym : ∀ g, gw g = true → ∀ x, c.ov x g = c.ov g x)
    (he : ∀ l, e.2 = .mem l → ∀ g, gw g = true → GhostAcc c g l) (h : Sim gw c s q) :
    Sim gw c (s.step c noSrc e) (q.step gw c noSrc e) := by
  by_cases hm : ∃ l, e.2 = .mem l
  · obtain ⟨l, hl⟩ := hm
    obtain ⟨t, p⟩ := e
    simp only at hl
    subst hl
    have hgl := he l rfl
    show Sim gw c (s.access c noSrc t l) (q.step gw c noSrc (t, .mem l))
    -- an access at a location that overlaps a ghost word `g` is an update of `g`
    have hat : ∀ x g, l.loc? = some x → gw g = true → (c.ov x g = true ∨ c.ov g x = true) →
        x = g := by
      intro x g hx hg' ho
      have ho' : c.ov x g = true := by
        rcases ho with ho | ho
        · exact ho
        · rwa [hsym g hg' x]
      obtain ⟨m, vr, vw, hlm, -, -, -⟩ := hgl g hg' x hx ho'
      subst hlm
      simpa [Lab.loc?] using hx.symm
    by_cases hgh : ∃ g, l.loc? = some g ∧ gw g = true
    · obtain ⟨g, hx, hgw⟩ := hgh
      obtain ⟨hov, hsm, hns⟩ := hg g hgw
      obtain ⟨m, vr, vw, rfl, hma, hac, hre⟩ := hgl g hgw g hx hov
      have hq : q.step gw c noSrc ((t, .mem (.upd m g vr vw)) : Ev E (Lab Md X V O)) =
          q.queueEv t g := by
        simp only [ChainRun.step, Lab.loc?, hgw, ite_true]
      rw [hq, access_ghost_eq c noSrc hd s t m g vr vw hsm (hns _) hma hac hre (h.ws g hgw)]
      have hng : ∀ p t' clk rel src,
          offGhost gw (⟨p, t', clk, .upd m g vr vw, rel, src⟩ : HbRec Md X V O) = false := by
        intro p t' clk rel src
        simp [offGhost, Lab.loc?, hgw]
      have hro : ∀ g', gw g' = true → ∀ p t' clk rel src,
          ovAt c g' (⟨p, t', clk, .upd m g vr vw, rel, src⟩ : HbRec Md X V O) =
            decide (g' = g) := by
        intro g' hg' p t' clk rel src
        simp only [ovAt, Lab.loc?]
        by_cases he' : g' = g
        · subst he'
          simp [hov]
        · have : c.ov g g' = false := by
            cases h' : c.ov g g'
            · rfl
            · exact absurd (hat g g' hx hg' (.inl h')).symm he'
          simp [this, he']
      refine ⟨?_, ?_, ?_⟩
      · simp only [ChainRun.queueEv, h.run, h.key g hgw, strip, List.filter_cons, hng,
          Bool.false_eq_true, ite_false]
        rfl
      · intro g' hg'
        simp only [ChainRun.queueEv, keyOf, List.find?_cons, hro g' hg']
        by_cases he' : g' = g
        · subst he'
          simp only [decide_true, ite_true, h.key g' hgw, h.run]
          rfl
        · simp only [he', decide_false, ite_false]
          exact h.key g' hg'
      · intro g' hg' w hw hwo
        rcases List.mem_cons.mp hw with rfl | hw
        · rw [hro g' hg'] at hwo
          have := of_decide_eq_true hwo
          subst this
          rfl
        · exact h.ws g' hg' w hw hwo
    · have hq : q.step gw c noSrc ((t, .mem l) : Ev E (Lab Md X V O)) =
          { q with run := q.run.access c noSrc t l } := by
        simp only [ChainRun.step]
        split
        · rename_i g hx
          have : gw g = false := by
            cases h' : gw g
            · rfl
            · exact absurd ⟨g, hx, h'⟩ hgh
          simp [this]
        · rfl
      rw [hq]
      obtain ⟨r, hacc, -, hrl, hws, -⟩ := access_shape c noSrc s t l
      have hro : ∀ g, gw g = true → ovAt c g r = false := by
        intro g hg'
        simp only [ovAt, hrl]
        split
        · rename_i x hx
          cases h' : c.ov x g
          · rfl
          · exact absurd ⟨g, hat x g hx hg' (.inl h') ▸ hx, hg'⟩ hgh
        · rfl
      refine ⟨?_, ?_, ?_⟩
      · show q.run.access c noSrc t l = strip gw (s.access c noSrc t l)
        rw [h.run]
        refine strip_access gw c noSrc hd s t l fun x hx => ⟨?_, fun w hw hwo => ?_⟩
        · cases h' : gw x
          · rfl
          · exact absurd ⟨x, hx, h'⟩ hgh
        · simp only [ovAt] at hwo
          simp only [offGhost]
          split at hwo
          · rename_i y hy
            cases h' : gw y
            · rfl
            · exact absurd ⟨x, hx, (hat x y hx h' (.inr hwo)) ▸ h'⟩ hgh
          · simp at hwo
      · intro g hg'
        rw [h.key g hg']
        have hfind : (if l.isW then r :: s.ws else s.ws).find? (ovAt c g) =
            s.ws.find? (ovAt c g) := by
          split
          · simp [hro g hg']
          · rfl
        simp only [keyOf, hws, hfind]
      · intro g hg' w hw hwo
        rw [hws] at hw
        split at hw
        · rcases List.mem_cons.mp hw with rfl | hw
          · rw [hro g hg'] at hwo
            contradiction
          · exact h.ws g hg' w hw hwo
        · exact h.ws g hg' w hw hwo
  · have hq : q.step gw c noSrc e = { q with run := q.run.step c noSrc e } := by
      obtain ⟨t, p⟩ := e
      cases p <;> first | rfl | exact absurd ⟨_, rfl⟩ hm
    rw [hq]
    obtain ⟨-, hw, -⟩ := step_other c noSrc s e (fun l hl => hm ⟨l, hl⟩)
    refine ⟨?_, ?_, ?_⟩
    · show q.run.step c noSrc e = strip gw (s.step c noSrc e)
      rw [h.run]
      exact strip_step_other gw c noSrc s e (fun l hl => hm ⟨l, hl⟩)
    · intro g hg'
      rw [h.key g hg']
      simp only [keyOf, hw]
    · intro g hg'
      rw [hw]
      exact h.ws g hg'

/-- What the pass keeps of the labels of its records: each leaves the ghost words alone or
updates one as a queue event. -/
private structure Ord (gw : X → Bool) (c : HbCfg X) (s : HbRun Md X V O) : Prop where
  lab : ∀ a ∈ s.accs, ∀ g, gw g = true → GhostAcc c g a.lab

omit [DecidableEq X] in
private theorem ord_step {gw : X → Bool} {c : HbCfg X} {noSrc : Nat → X → Bool}
    {s : HbRun Md X V O} {e : Ev E (Lab Md X V O)}
    (he : ∀ l, e.2 = .mem l → ∀ g, gw g = true → GhostAcc c g l) (h : Ord gw c s) :
    Ord gw c (s.step c noSrc e) := by
  by_cases hm : ∃ l, e.2 = .mem l
  · obtain ⟨l, hl⟩ := hm
    obtain ⟨t, p⟩ := e
    simp only at hl
    subst hl
    obtain ⟨r, hacc, -, hrl, -, -⟩ := access_shape c noSrc s t l
    show Ord gw c (s.access c noSrc t l)
    refine ⟨?_⟩
    rw [hacc]
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [hrl]
      exact he l rfl
    · exact h.lab a ha
  · obtain ⟨ha, -, -⟩ := step_other c noSrc s e (fun l hl => hm ⟨l, hl⟩)
    exact ⟨by rw [ha]; exact h.lab⟩

omit [DecidableEq X] in
/-- An update of a ghost word races with no access of the run. -/
private theorem races_ghost {gw : X → Bool} {c : HbCfg X} (hd : c.apart = false)
    (hsym : ∀ g, gw g = true → ∀ x, c.ov x g = c.ov g x)
    (hov : ∀ g, gw g = true → c.ov g g = true) (hsame : ∀ g, gw g = true → c.same g g = true)
    {a b : HbRec Md X V O} (ha : offGhost gw a = false)
    (hla : ∀ g, gw g = true → GhostAcc c g a.lab) (hlb : ∀ g, gw g = true → GhostAcc c g b.lab) :
    a.races c b = false ∧ b.races c a = false := by
  have hga : ∃ g, gw g = true ∧ a.lab.loc? = some g := by
    unfold offGhost at ha
    split at ha
    · rename_i x hx
      exact ⟨x, by simpa using ha, hx⟩
    · simp at ha
  obtain ⟨g, hg, hx⟩ := hga
  obtain ⟨ma, vr, vw, hal, hma, -, -⟩ := hla g hg g hx (hov g hg)
  have ham : a.lab.mode? = some ma := by rw [hal]; rfl
  cases hy : b.lab.loc? with
  | none => simp [HbRec.races, hx, hy]
  | some y =>
    cases hmb : b.lab.mode? with
    | none => simp [HbRec.races, hx, hy, hmb]
    | some mb =>
      by_cases hov' : c.ov g y = true
      · obtain ⟨mb', ur, uw, hbl, hmb', -, -⟩ := hlb g hg y hy (by rw [hsym g hg y]; exact hov')
        have hy' : y = g := by rw [hbl] at hy; simpa [Lab.loc?] using hy.symm
        have hm' : mb = mb' := by rw [hbl] at hmb; simpa [Lab.mode?] using hmb.symm
        subst hy' hm'
        simp [HbRec.races, hx, hy, ham, hmb, hma, hmb', hsame _ hg, HbCfg.apartL, hd]
      · have h1 : c.ov g y = false := by simpa using hov'
        have h2 : c.ov y g = false := by rw [hsym g hg y]; exact h1
        simp [HbRec.races, hx, hy, ham, hmb, h1, h2]

private theorem sim_foldl {gw : X → Bool} {c : HbCfg X} {noSrc : Nat → X → Bool}
    (hd : c.apart = false ∧ c.relThread = false)
    (hg : ∀ g, gw g = true → c.ov g g = true ∧ c.same g g = true ∧ ∀ n, noSrc n g = false)
    (hsym : ∀ g, gw g = true → ∀ x, c.ov x g = c.ov g x) :
    ∀ (evs : List (Ev E (Lab Md X V O))) (s : HbRun Md X V O) (q : ChainRun Md X V O),
      (∀ t l, (t, PoolEv.mem l) ∈ evs → ∀ g, gw g = true → GhostAcc c g l) → Sim gw c s q →
      Ord gw c s →
      Sim gw c (evs.foldl (HbRun.step c noSrc) s) (evs.foldl (ChainRun.step gw c noSrc) q) ∧
        Ord gw c (evs.foldl (HbRun.step c noSrc) s)
  | [], _, _, _, h, ho => ⟨h, ho⟩
  | e :: evs, s, q, ha, h, ho => by
    have he : ∀ l, e.2 = .mem l → ∀ g, gw g = true → GhostAcc c g l := by
      intro l hl
      obtain ⟨t, p⟩ := e
      subst hl
      exact ha t l (List.mem_cons_self ..)
    exact sim_foldl hd hg hsym evs _ _ (fun t l hm => ha t l (List.mem_cons_of_mem _ hm))
      (sim_step hd hg hsym he h) (ord_step he ho)

/-- **Every access other than a ghost update is recorded as under the queue's own order**: in a
run whose ghost words are `gw` (`GhostWords`), the pass's records, without those of the ghost
updates, are the reference's (`chainAccs`), clocks included. -/
theorem hbAccs_filter_offGhost {gw : X → Bool} {c : HbCfg X} {noSrc : Nat → X → Bool}
    {evs : List (Ev E (Lab Md X V O))} (hg : GhostWords c noSrc gw evs) :
    (hbAccs c noSrc evs).filter (offGhost gw) = chainAccs gw c noSrc evs := by
  obtain ⟨hs, -⟩ := sim_foldl (noSrc := noSrc) hg.readings
    (fun g h => ⟨(hg.word g h).ov, (hg.word g h).same, (hg.word g h).src⟩) hg.ov_comm evs {} {}
    (fun t l hm g h => (hg.word g h).acc t l hm)
    ⟨rfl, fun _ _ => rfl, fun _ _ w hw => by simp at hw⟩ ⟨nofun⟩
  simp only [hbAccs, chainAccs, hs.run, strip, List.filter_reverse]

/-- **The ghost updates give the races of the queue's own order, no more and no fewer**: in a run
whose ghost words are `gw` (`GhostWords`), the pass finds the races that it finds under the queue's
own order (`chainAccs`), at the same positions. -/
theorem hbPairs_chainAccs {gw : X → Bool} {c : HbCfg X} {noSrc : Nat → X → Bool}
    {evs : List (Ev E (Lab Md X V O))} (hg : GhostWords c noSrc gw evs) :
    hbPairs c (hbAccs c noSrc evs) = hbPairs c (chainAccs gw c noSrc evs) := by
  rw [← hbAccs_filter_offGhost hg]
  obtain ⟨-, ho⟩ := sim_foldl (noSrc := noSrc) hg.readings
    (fun g h => ⟨(hg.word g h).ov, (hg.word g h).same, (hg.word g h).src⟩) hg.ov_comm evs {} {}
    (fun t l hm g h => (hg.word g h).acc t l hm)
    ⟨rfl, fun _ _ => rfl, fun _ _ w hw => by simp at hw⟩ ⟨nofun⟩
  refine (hbPairs_filter ?_ ?_).symm
  · exact hbAccs_pairwise c noSrc evs
  · intro a ha hq b hb
    simp only [hbAccs, List.mem_reverse] at ha hb
    exact races_ghost hg.readings.1 hg.ov_comm (fun g h => (hg.word g h).ov)
      (fun g h => (hg.word g h).same) hq (ho.lab a ha) (ho.lab b hb)

end Chain

end FVM.SyncObjects.QueueRaces
