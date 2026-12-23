import FVM.Libraries.Concurrency.Pool.Barrier.Basic

/-!
# The rendezvous object

A rendezvous is a pool object at which threads meet in **meetings**, each named by the threads that
take part in it (its **member list**), and exchange values: each thread arrives with its member
list, a key and a **payload** (`Rdv.meet`), and, once the meeting completes, leaves with what the
meeting **gathered**, every participant's payload (`Rdv.result`). The thread then computes what it
needs from the gathered payloads, by a function its language supplies: the rendezvous passes values
and computes nothing.

**Why not a barrier.** A barrier (`Bar`, `Pool.Barrier.Basic`) counts arrivals per phase against
a count: two groups of threads with disjoint member lists meeting at once at one barrier share its
phases, their arrivals counting toward the same phases whichever group they come from, unless the
barrier is strict and the groups' keys differ, which is a fault (`BarFail.diverge`); and a barrier
per member list cannot be named by threads none of which created it (a barrier's id is its
creator's next child). A rendezvous holds several
meetings at once, each waiting for its own members.

**Meetings.** A meeting is the set of pending arrivals with one key and one member list, compared
by equality. Member lists are the language's, taken as given: the rendezvous neither sorts them nor
removes repeats. One set in two orders makes two meetings, so a language whose member sets have
several encodings gives each one list (such as its threads in ascending order); and a thread listed
twice is gathered twice. A meeting gets a number when its first arrival opens it (`Rdv.next`),
so `(r, n)` names one meeting of rendezvous `r` along the whole run. It **completes** in the move
that makes each of its members either arrived at it or gone (`Rdv.close`): its arrivals leave the
pending ones and what it gathered, each member that arrived, in member order, with its payload, is
kept as the meeting's result (`Rdv.done`). A completed meeting never reopens: the results only
grow (`Rdv.meet_done`, `Rdv.quit_done`), so a thread waiting for a meeting that has completed
stays able to leave it.

**Leaving for good.** A thread **quits** the rendezvous for good (`Rdv.quit`), at its end: from
then on it counts as arrived at every meeting it is a member of, and is absent from what they
gather. That is the release of threads that wait only for the members that have not ended.

**Faults** (`BarFail`, the barrier's reasons, so the kind of each is the language's,
`PoolKinds.bar`):

* `gone`: a thread that has quit arrives or quits again;
* `notMember`: a thread arrives with a member list it is not in. The rendezvous does not know its
  threads: a thread of another group may arrive with a member list it is in, which a language whose
  rendezvous serves a fixed group keeps from happening;
* `exit`, with **exit order**: an arrival with a member list naming a thread that has quit, or a
  thread quitting while an arrival pends at a meeting that lists it, for groups whose members must
  all reach each meeting while none has ended. The order is per meeting: a quit of a thread that no
  pending meeting lists, and arrivals whose lists do not name it, are no breach;
* `diverge`, at a **strict** rendezvous: an arrival whose member list shares a thread that has not
  quit with a pending arrival's and differs from it, or carries another key. Two meetings that
  share such a thread cannot both complete while it waits at one of them: at a rendezvous that is
  not strict, the other waits (a deadlock, if nothing else moves, is a stop). Lists that share only
  threads that have quit do not clash: each such thread counts as arrived at both meetings
  (`Rdv.overlapsLive`).

The language sets both flags at each creation (`RdvReq.new`); neither has a default. The pool adds
the fault of a pool stuck with a thread waiting at a strict rendezvous, as for a strict barrier.

Not modelled: a thread arriving twice at one meeting (the pool keeps a thread waiting until its
meeting completes, so it cannot), destroying a rendezvous, and payloads of another type than
`List Nat` (a language encodes its values, as it encodes a barrier's key).
-/

namespace FVM.Concurrency

/-- **A pending arrival at a rendezvous**: its thread, its key, its member list and its payload. -/
structure RArr where
  /-- the thread that arrived -/
  tid : Tid
  /-- the language's key: arrivals meet only with arrivals of the same key -/
  key : BKey
  /-- the threads the meeting waits for, the arriving one among them -/
  members : List Tid
  /-- the value the thread brings to the meeting, encoded -/
  val : List Nat
  deriving DecidableEq, Repr

/-- **A rendezvous object**: its id, whether it is strict and keeps exit order, the number its next
meeting gets, the pending arrivals with the number of the meeting each is at, the threads that have
quit, and the completed meetings with what they gathered. -/
structure Rdv where
  /-- the rendezvous's id, built like a thread id -/
  id : Tid
  /-- whether two pending arrivals whose member lists share a thread must agree on the key and the
  member list -/
  strict : Bool
  /-- whether no arrival may name a thread that has quit in its member list, nor a thread quit
  while an arrival pends at a meeting that lists it; without it, a quit counts as the thread's
  arrival at every meeting it is a member of -/
  exitOrd : Bool
  /-- the number the next meeting opened gets -/
  next : Nat := 0
  /-- the pending arrivals, oldest first, each with the number of its meeting -/
  pending : List (Nat × RArr) := []
  /-- the threads that have quit; each counts as arrived at every meeting it is a member of -/
  gone : List Tid := []
  /-- the completed meetings, by number, with what each gathered; it only grows -/
  done : List (Nat × Gather) := []
  deriving DecidableEq, Repr

namespace Rdv

/-- A new rendezvous with id `r`, strict when `s`, keeping exit order when `eo`: no meeting, no
thread gone. -/
def mk' (r : Tid) (s eo : Bool) : Rdv := { id := r, strict := s, exitOrd := eo }

/-- The arrivals pending at meeting `n`, oldest first. -/
def arrivals (o : Rdv) (n : Nat) : List RArr := (o.pending.filter (·.1 == n)).map (·.2)

/-- The number of the open meeting with key `key` and member list `ms`, if one is open. -/
def find (o : Rdv) (key : BKey) (ms : List Tid) : Option Nat :=
  (o.pending.find? fun p => p.2.key == key && p.2.members == ms).map (·.1)

/-- **Whether meeting `n`, of member list `ms`, is complete**: it has an arrival, and each member
has arrived at it or has gone. -/
def complete (o : Rdv) (n : Nat) (ms : List Tid) : Bool :=
  !(o.arrivals n).isEmpty && ms.all fun t => t ∈ o.gone || (o.arrivals n).any (·.tid == t)

/-- **What meeting `n` of member list `ms` gathers**: each member that arrived at it, in member
order, with its payload; a member listed twice in `ms`, twice. -/
def gather (o : Rdv) (n : Nat) (ms : List Tid) : Gather :=
  ms.filterMap fun t => ((o.arrivals n).find? (·.tid == t)).map fun a => (t, a.val)

/-- **Close meeting `n` of member list `ms` if it is complete**: its arrivals leave the pending
ones and what it gathered becomes its result. -/
def close (o : Rdv) (n : Nat) (ms : List Tid) : Rdv :=
  if o.complete n ms then
    { o with pending := o.pending.filter (·.1 != n), done := o.done ++ [(n, o.gather n ms)] }
  else o

/-- The open meetings, by number with their member lists, each once. -/
def opens (o : Rdv) : List (Nat × List Tid) := (o.pending.map fun p => (p.1, p.2.members)).eraseDups

/-- Close every open meeting that is complete. -/
def closeAll (o : Rdv) : Rdv := o.opens.foldl (fun o' m => o'.close m.1 m.2) o

/-- Whether two member lists share a thread. -/
def overlaps (a b : List Tid) : Bool := a.any (· ∈ b)

/-- Whether two member lists share a thread that has not quit. -/
def overlapsLive (o : Rdv) (a b : List Tid) : Bool := a.any fun t => t ∈ b && t ∉ o.gone

/-- Member lists that share a thread that has not quit share a thread. -/
theorem overlaps_of_overlapsLive {o : Rdv} {a b : List Tid} (h : o.overlapsLive a b = true) :
    overlaps a b = true := by
  simp only [overlapsLive, overlaps, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨t, ht, hb, -⟩ := h
  exact ⟨t, ht, hb⟩

/-- **Whether an arrival clashes at a strict rendezvous**: a pending arrival's member list shares a
thread that has not quit with `ms` and differs from it, or carries another key than `key`. -/
def clash (o : Rdv) (key : BKey) (ms : List Tid) : Bool :=
  o.pending.any fun p => o.overlapsLive p.2.members ms && (p.2.key != key || p.2.members != ms)

/-- The meeting an arrival with key `key` and member list `ms` joins, by number, and the
rendezvous once it is open: the open one with that key and list, or a new one. -/
def seat (o : Rdv) (key : BKey) (ms : List Tid) : Nat × Rdv :=
  match o.find key ms with
  | some n => (n, o)
  | none => (o.next, { o with next := o.next + 1 })

/-- **Thread `i` arrives with key `key`, member list `ms` and payload `v`**: a fault if it has
quit, if it is not in `ms`, with exit order if a thread of `ms` has quit, at a strict rendezvous if
the arrival clashes with a pending one; otherwise it is recorded at its meeting, which closes if it
is complete. The answer carries the meeting's number. -/
def meet (o : Rdv) (i : Tid) (key : BKey) (ms : List Tid) (v : List Nat) :
    Except BarFail (Rdv × Nat) :=
  if i ∈ o.gone then .error .gone
  else if i ∉ ms then .error .notMember
  else if o.exitOrd && ms.any (· ∈ o.gone) then .error .exit
  else if o.strict && o.clash key ms then .error .diverge
  else
    let s := o.seat key ms
    .ok (({ s.2 with pending := s.2.pending ++ [(s.1, RArr.mk i key ms v)] }).close s.1 ms, s.1)

/-- **Thread `i` quits for good**: a fault if it has quit already, or, with exit order, if an
arrival pends at a meeting that lists `i`; otherwise it counts as arrived at every meeting it is a
member of, and every meeting that this completes closes. -/
def quit (o : Rdv) (i : Tid) : Except BarFail Rdv :=
  if i ∈ o.gone then .error .gone
  else if o.exitOrd && o.pending.any (fun p => i ∈ p.2.members) then .error .exit
  else .ok { o with gone := o.gone ++ [i] }.closeAll

/-- **The result of meeting `n`**, once it has completed: what it gathered. -/
def result (o : Rdv) (n : Nat) : Option Gather := o.done.lookup n

/-! ## Lemmas -/

/-- Closing a meeting keeps the id. -/
@[simp] theorem close_id (o : Rdv) (n : Nat) (ms : List Tid) : (o.close n ms).id = o.id := by
  unfold close; split <;> rfl

/-- Closing a meeting keeps whether the rendezvous is strict. -/
@[simp] theorem close_strict (o : Rdv) (n : Nat) (ms : List Tid) :
    (o.close n ms).strict = o.strict := by
  unfold close; split <;> rfl

/-- Closing a meeting keeps the threads gone. -/
@[simp] theorem close_gone (o : Rdv) (n : Nat) (ms : List Tid) :
    (o.close n ms).gone = o.gone := by
  unfold close; split <;> rfl

/-- **Closing a meeting only adds results.** -/
theorem close_done (o : Rdv) (n : Nat) (ms : List Tid) :
    ∃ l, (o.close n ms).done = o.done ++ l := by
  unfold close; split
  · exact ⟨_, rfl⟩
  · exact ⟨[], by simp⟩

/-- Closing every complete meeting keeps the id. -/
@[simp] theorem closeAll_id (o : Rdv) : o.closeAll.id = o.id := by
  unfold closeAll
  generalize o.opens = l
  induction l generalizing o with
  | nil => rfl
  | cons m l ih => simp only [List.foldl_cons]; rw [ih]; simp

/-- **Closing every complete meeting only adds results.** -/
theorem closeAll_done (o : Rdv) : ∃ l, o.closeAll.done = o.done ++ l := by
  unfold closeAll
  generalize o.opens = l
  induction l generalizing o with
  | nil => exact ⟨[], by simp⟩
  | cons m l ih =>
    simp only [List.foldl_cons]
    obtain ⟨l₁, h₁⟩ := ih (o.close m.1 m.2)
    obtain ⟨l₂, h₂⟩ := close_done o m.1 m.2
    exact ⟨l₂ ++ l₁, by rw [h₁, h₂, List.append_assoc]⟩

/-- **An arrival's answer**: the arrival recorded at the meeting `seat` gives, which closes if it
is complete. -/
theorem meet_ok {o o' : Rdv} {i : Tid} {key : BKey} {ms : List Tid} {v : List Nat} {n : Nat}
    (h : o.meet i key ms v = .ok (o', n)) :
    n = (o.seat key ms).1 ∧ o' = ({ (o.seat key ms).2 with
      pending := (o.seat key ms).2.pending ++ [(n, RArr.mk i key ms v)] }).close n ms := by
  unfold meet at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  cases h; exact ⟨rfl, rfl⟩

/-- **An arrival whose thread is not in its member list faults**, unless the thread has quit
(then it faults as gone). -/
theorem meet_notMember {o : Rdv} {i : Tid} {key : BKey} {ms : List Tid} {v : List Nat}
    (hg : i ∉ o.gone) (hm : i ∉ ms) : o.meet i key ms v = .error .notMember := by
  simp [meet, hg, hm]

/-- An arrival keeps the id. -/
theorem meet_id {o o' : Rdv} {i : Tid} {key : BKey} {ms : List Tid} {v : List Nat} {n : Nat}
    (h : o.meet i key ms v = .ok (o', n)) : o'.id = o.id := by
  obtain ⟨rfl, rfl⟩ := meet_ok h
  unfold seat; split <;> simp

/-- **An arrival never removes a result**: completed meetings stay completed. -/
theorem meet_done {o o' : Rdv} {i : Tid} {key : BKey} {ms : List Tid} {v : List Nat} {n : Nat}
    (h : o.meet i key ms v = .ok (o', n)) : ∃ l, o'.done = o.done ++ l := by
  obtain ⟨rfl, rfl⟩ := meet_ok h
  obtain ⟨l, hl⟩ := close_done
    { (o.seat key ms).2 with pending := (o.seat key ms).2.pending ++ [((o.seat key ms).1,
      RArr.mk i key ms v)] } (o.seat key ms).1 ms
  refine ⟨l, ?_⟩
  rw [hl]; unfold seat; split <;> rfl

/-- **A quit's answer**: the thread gone, every complete meeting closed. -/
theorem quit_ok {o o' : Rdv} {i : Tid} (h : o.quit i = .ok o') :
    o' = { o with gone := o.gone ++ [i] }.closeAll := by
  unfold quit at h
  split at h; · cases h
  split at h; · cases h
  cases h; rfl

/-- A quit keeps the id. -/
theorem quit_id {o o' : Rdv} {i : Tid} (h : o.quit i = .ok o') : o'.id = o.id := by
  rw [quit_ok h]; simp

/-- **A quit never removes a result.** -/
theorem quit_done {o o' : Rdv} {i : Tid} (h : o.quit i = .ok o') : ∃ l, o'.done = o.done ++ l := by
  rw [quit_ok h]; exact closeAll_done _

/-- **A result stays**: once meeting `n` has a result, every later answer keeps it. -/
theorem result_of_append {o o' : Rdv} {n : Nat} {g : Gather} (l : List (Nat × Gather))
    (h : o'.done = o.done ++ l) (hr : o.result n = some g) : o'.result n = some g := by
  unfold result at *
  rw [h]
  generalize o.done = d at hr ⊢
  induction d with
  | nil => simp at hr
  | cons p d ih =>
    obtain ⟨m, x⟩ := p
    cases hb : (n == m) <;> simp only [List.cons_append, List.lookup, hb] at hr ⊢
    · exact ih hr
    · exact hr

/-- **What a meeting gathers when every member arrived with its value**: if each member `t` of
`ms` has an arrival at meeting `n` with payload `val t`, the meeting gathers every member with its
value, in member order. -/
theorem gather_all {o : Rdv} {n : Nat} {ms : List Tid} {val : Tid → List Nat}
    (h : ∀ t ∈ ms, ((o.arrivals n).find? (·.tid == t)).map (·.val) = some (val t)) :
    o.gather n ms = ms.map fun t => (t, val t) := by
  unfold gather
  induction ms with
  | nil => rfl
  | cons t ms ih =>
    have ht := h t (by simp)
    have hr := ih fun u hu => h u (by simp [hu])
    simp only [List.filterMap_cons, List.map_cons]
    cases hf : (o.arrivals n).find? (·.tid == t) with
    | none => simp [hf] at ht
    | some a =>
      simp only [hf, Option.map_some, Option.some.injEq] at ht
      simp [ht, hr]

/-- **Closing a complete meeting gives it its result**: what it gathered, if no meeting with its
number had completed. -/
theorem result_close {o : Rdv} {n : Nat} {ms : List Tid} (hc : o.complete n ms = true)
    (hn : o.result n = none) : (o.close n ms).result n = some (o.gather n ms) := by
  unfold close
  simp only [hc, ↓reduceIte]
  unfold result at hn ⊢
  generalize o.done = l at hn ⊢
  induction l with
  | nil => simp
  | cons d l ih =>
    obtain ⟨m, x⟩ := d
    cases hb : (n == m) <;> simp only [List.lookup, hb, List.cons_append] at hn ⊢
    · exact ih hn
    · cases hn

/-- **What every participant of a meeting receives**: when meeting `n` of member list `ms` is
complete, each member having arrived at it with payload `val t`, and no meeting with its number
had completed, closing it makes its result every member with its payload, in member order. This is
what a rule for the rendezvous promises each participant: the values of all the others. -/
theorem result_all {o : Rdv} {n : Nat} {ms : List Tid} {val : Tid → List Nat}
    (hc : o.complete n ms = true) (hn : o.result n = none)
    (h : ∀ t ∈ ms, ((o.arrivals n).find? (·.tid == t)).map (·.val) = some (val t)) :
    (o.close n ms).result n = some (ms.map fun t => (t, val t)) := by
  rw [result_close hc hn, gather_all h]

/-! ## Arrivals first

A meeting's arrivals all come before its result: a completed meeting's number is never given to a
later arrival (`Rdv.meet_fresh`), since its arrivals left the pending ones when it completed, and a
new meeting gets a number above every number given so far. That is what lets a model of runs order
every arrival at meeting `(r, n)` before every leave of it. -/

/-- **The numbering of a rendezvous's meetings is sound**: every pending arrival's meeting and
every completed meeting has a number below `next`, and no pending arrival is at a completed
meeting. -/
structure Ok (o : Rdv) : Prop where
  /-- every pending arrival is at a meeting numbered below `next` -/
  pending_lt : ∀ p ∈ o.pending, p.1 < o.next
  /-- every completed meeting is numbered below `next` -/
  done_lt : ∀ d ∈ o.done, d.1 < o.next
  /-- no pending arrival is at a completed meeting -/
  disj : ∀ p ∈ o.pending, ∀ d ∈ o.done, p.1 ≠ d.1

/-- A new rendezvous's numbering is sound. -/
theorem ok_mk' (r : Tid) (s eo : Bool) : (mk' r s eo).Ok :=
  ⟨fun _ h => by simp [mk'] at h, fun _ h => by simp [mk'] at h, fun _ h => by simp [mk'] at h⟩

/-- Closing a meeting keeps the numbering sound. -/
theorem Ok.close {o : Rdv} (h : o.Ok) (n : Nat) (ms : List Tid) : (o.close n ms).Ok := by
  unfold Rdv.close
  split
  · next hc =>
    have hn : n < o.next := by
      simp only [complete, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        List.isEmpty_eq_false_iff] at hc
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hc.1
      simp only [arrivals, List.mem_map, List.mem_filter, beq_iff_eq] at ha
      obtain ⟨p, ⟨hp, rfl⟩, -⟩ := ha
      exact h.pending_lt p hp
    refine ⟨fun p hp => ?_, fun d hd => ?_, fun p hp d hd => ?_⟩
    · simp only [List.mem_filter] at hp
      exact h.pending_lt p hp.1
    · simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact h.done_lt d hd
      · exact hn
    · simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact h.disj p hp.1 d hd
      · exact hp.2
  · exact h

/-- Closing every complete meeting keeps the numbering sound. -/
theorem Ok.closeAll {o : Rdv} (h : o.Ok) : o.closeAll.Ok := by
  unfold Rdv.closeAll
  generalize o.opens = l
  induction l generalizing o with
  | nil => exact h
  | cons m l ih => exact ih (h.close m.1 m.2)

/-- **The meeting `seat` gives**: an open one, numbered as a pending arrival's, the rendezvous
unchanged; or a new one, numbered `next`, which goes up by one. -/
theorem seat_cases (o : Rdv) (key : BKey) (ms : List Tid) :
    ((o.seat key ms).2 = o ∧ ∃ p ∈ o.pending, p.1 = (o.seat key ms).1) ∨
      ((o.seat key ms).2 = { o with next := o.next + 1 } ∧ (o.seat key ms).1 = o.next) := by
  unfold seat find
  cases hf : o.pending.find? (fun p => p.2.key == key && p.2.members == ms) with
  | none => exact .inr ⟨rfl, rfl⟩
  | some p => exact .inl ⟨rfl, p, List.mem_of_find?_eq_some hf, rfl⟩

/-- A completed meeting is among the results. -/
theorem mem_of_result {o : Rdv} {n : Nat} {g : Gather} (h : o.result n = some g) :
    ∃ d ∈ o.done, d.1 = n := by
  unfold result at h
  generalize o.done = l at h ⊢
  induction l with
  | nil => simp at h
  | cons d l ih =>
    obtain ⟨m, x⟩ := d
    cases hb : (n == m) <;> simp only [List.lookup, hb] at h
    · obtain ⟨d, hd, e⟩ := ih h
      exact ⟨d, List.mem_cons_of_mem _ hd, e⟩
    · exact ⟨(m, x), List.mem_cons_self, (beq_iff_eq.mp hb).symm⟩

/-- **An arrival keeps the numbering sound.** -/
theorem Ok.meet {o o' : Rdv} (h : o.Ok) {i : Tid} {key : BKey} {ms : List Tid} {v : List Nat}
    {n : Nat} (hm : o.meet i key ms v = .ok (o', n)) : o'.Ok := by
  obtain ⟨rfl, rfl⟩ := meet_ok hm
  apply Ok.close
  rcases seat_cases o key ms with ⟨hs, p, hp, hpn⟩ | ⟨hs, hn⟩
  · rw [hs]
    refine ⟨fun q hq => ?_, h.done_lt, fun q hq d hd => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact h.pending_lt q hq
      · rw [← hpn]; exact h.pending_lt p hp
    · simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact h.disj q hq d hd
      · rw [← hpn]; exact h.disj p hp d hd
  · rw [hs, hn]
    refine ⟨fun q hq => ?_, fun d hd => Nat.lt_succ_of_lt (h.done_lt d hd), fun q hq d hd => ?_⟩
    · simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact Nat.lt_succ_of_lt (h.pending_lt q hq)
      · exact Nat.lt_succ_self _
    · simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact h.disj q hq d hd
      · exact Nat.ne_of_gt (h.done_lt d hd)

/-- **A quit keeps the numbering sound.** -/
theorem Ok.quit {o o' : Rdv} (h : o.Ok) {i : Tid} (hq : o.quit i = .ok o') : o'.Ok := by
  rw [quit_ok hq]
  exact Ok.closeAll ⟨h.pending_lt, h.done_lt, h.disj⟩

/-- **Arrivals first**: at a rendezvous whose numbering is sound, an arrival never joins a meeting
that has completed. So every arrival at a meeting comes before the meeting's result exists, and
before every leave of it. -/
theorem meet_fresh {o o' : Rdv} (h : o.Ok) {i : Tid} {key : BKey} {ms : List Tid} {v : List Nat}
    {n n' : Nat} {g : Gather} (hr : o.result n' = some g) (hm : o.meet i key ms v = .ok (o', n)) :
    n ≠ n' := by
  obtain ⟨d, hd, rfl⟩ := mem_of_result hr
  obtain ⟨rfl, -⟩ := meet_ok hm
  rcases seat_cases o key ms with ⟨-, p, hp, hpn⟩ | ⟨-, hn⟩
  · rw [← hpn]; exact h.disj p hp d hd
  · rw [hn]; exact Nat.ne_of_gt (h.done_lt d hd)

end Rdv

end FVM.Concurrency
