import FVM.Libraries.Memory.Binding.Basic
import FVM.Libraries.Memory.WeakModels.Extension.Group

/-!
# Programs over requests, run by the pool over a binding's guessing memory

A binding's obligations are about the memory: what it answers, what it logs, which choices keep a
log consistent. To run a program against it, the pool needs the program's steps written against the
instance's requests rather than against one memory, so that the same program runs over the guessing
memory and over the sequential memory. **The smallest such interface** (`Act`, `RProg`): a thread's
step at a control either asks the memory one request and goes on at a control computed from the
answer, or finishes, spawns or joins. One request per step is the pool's own discipline (a step is
atomic; docs: pool, "Atomic steps"), so the interface loses nothing a pool step could express about
shared memory; local computation folds into the control.

* `Binding.prog p pick`: the pool program of `p` over the binding's guessing memory with
  logging: a thread's language state is the logging memory (`Logged`, `Events/Logged`) and the
  position of its next oracle choice; a request reads its choice from the thread's own oracle
  (`pick` decodes it), runs the guessing memory's operation and appends its accesses to the log
  (`lrun`); the pool's memory events are the appended accesses (`Logged.delta`).
* **The bridge** (`reach_reaches`, `reaches_of_reach`): every log of a pool run of such a program
  is a log the guessing memory reaches (`Binding.GReaches`), its pool events (`spawn`, `join`) in
  between. The decoder's obligations quantify over such logs, so they apply to the pool's runs.
* **A joined thread has finished** (`Reach.join_done`, `FVM.Libraries.Concurrency.Pool.Run`), so a
  running thread is not joined (`notJoined_of_reach`), and after a `pre`-consistent pool log a
  lawful decoder has an answer to every request of a running thread, each keeping the log
  `pre`-consistent (`answer_of_reach`). The pool's own choices come from `pick`, not from the
  decoder.
* **The bridge for any pool program** (`reach_greaches_of_ext`): a program over its own memory
  (an instance's heap whose reads take their values from the oracle) logs what the guessing memory
  reaches when each step's memory events do, through an abstraction of the memory; the other moves
  log pool events only (`greaches_pools`).
* **Logs that agree on what their graphs read** (`view`: the thread, the label, a read's source
  key, a write's key) have the same graph and are `pre`-consistent together (`graph_congr`,
  `pre_congr`, from `poolGraph_congr`); keys given to keyless writes keep a log `pre`-consistent
  (`pre_rekey`, from `poolGraph_rekey`): a decoder that keys every write reaches the labels of
  runs with keyless writes (decoder completeness, `Lawful.choose_onto`, over admissible accesses).
* **A log extended by a group of accesses** (one request's, several locations) has the graph
  extended by their labels (`graph_append_snocs`) when each read names the key of the write it
  reads in the log's graph and each write a key above every key of the log and above the keys of
  the group's earlier writes at its location (the writes of one group at distinct locations may
  share a key, as an instance's one key per untorn request has them); a model extensible by
  such groups (`ExtList`, SC and RC11 with initial values) keeps the log `pre`-consistent
  (`pre_append_group`): the decoder's nonemptiness (`Lawful.choose_nonempty`) for an instance whose
  requests make several accesses.
-/

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory

/-- **One step of a thread written against requests**: ask the memory one request and go on at
the control `k` gives for the answer, finish with a result, spawn a thread at `c₀` (going on at
the control `k` gives for its id), or join thread `t` (going on at the control `k` gives for its
result). -/
inductive Act (Q : Type → Type) (C R : Type) : Type 1 where
  /-- ask the memory `q`; the thread goes on at `k` of the answer -/
  | req {β : Type} (q : Q β) (k : β → C)
  /-- the thread finishes with result `r` -/
  | done (r : R)
  /-- a new thread starts at `c₀`; the thread goes on at `k` of its id -/
  | spawn (c₀ : C) (k : Tid → C)
  /-- the thread waits for thread `t` to finish and goes on at `k` of its result -/
  | join (t : Tid) (k : R → C)
  /-- the thread waits until the memory may answer `q` with a value `ready` accepts
  (`Binding.wake`), then goes on at `k`, which re-issues the request as a step of its own: a
  wait for an interrupt, a spin on a lock. A scheduling condition: it emits no event. -/
  | await {β : Type} (q : Q β) (ready : β → Bool) (k : C)

/-- **A program over requests**: thread `i` at control `c` takes the step `step i c`. -/
structure RProg (Q : Type → Type) (C R : Type) : Type 1 where
  /-- the step of thread `i` at control `c`: one request, or a pool action -/
  step : Tid → C → Act Q C R

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} (b : Binding Q Err E Md X V O)

/-- The logging memory over the guessing memory. -/
abbrev LMem := Logged b.μ (Access X V b.AMd)

/-- A thread's language state: the logging memory and the position of its next oracle choice. -/
structure TSt (b : Binding Q Err E Md X V O) where
  /-- the logging memory: the guessing memory's state and the accesses logged so far -/
  mem : b.LMem
  /-- the position of the thread's next choice in its own oracle -/
  tick : Nat

/-- The lens onto the logging memory. -/
def lens : Lens b.TSt b.LMem where
  get s := s.mem
  set m s := { s with mem := m }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- **The logging handler of the guessing memory**: run, then append the accesses (`Logged.run`,
on the binding's handler and accesses). -/
def lrun {β : Type} (o : b.Op β) (s : b.LMem) : Except Err (β × b.LMem) :=
  match b.run o s.mem with
  | .ok (v, m') => .ok (v, ⟨m', s.log ++ b.acc o s.mem v m'⟩)
  | .error e => .error e

variable {C R : Type}

/-- The result of one step from state `s`, the thread's oracle being `orc`. A spawned thread
starts its own oracle at position `0`. -/
def stepRes (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) (orc : Orc) (s : b.TSt) :
    Act Q C R → Except Err (Next b.TSt b.LMem C R) × b.TSt
  | .req q k =>
    match b.lrun (b.D.dec q (pick q (orc.int s.tick))) s.mem with
    | .ok (v, m') => (.ok (.cont (k v)), ⟨m', s.tick + 1⟩)
    | .error e => (.error e, ⟨s.mem, s.tick + 1⟩)
  | .done r => (.ok (.done r), s)
  | .spawn c₀ k => (.ok (.spawn c₀ ⟨s.mem, 0⟩ k), s)
  | .join t k => (.ok (.block (.join t k)), s)
  | .await q ready k => (.ok (.block (.cond (fun m => b.wake q ready m.mem) k)), s)

/-- **A program over requests as a pool program** over the guessing memory with logging, its
errors classified by the binding (`kind`), and the pool's own faults by the binding's kinds of them
(`poolKinds`). -/
def prog (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    Prog b.TSt b.LMem Err E C R (Access X V b.AMd) where
  L := b.lens
  step i c := fun orc => ExceptT.mk fun s => T.ret [] (b.stepRes pick orc s (p.step i c))
  ext := Logged.delta
  kind := b.kind
  poolKinds := b.poolKinds

/-- **A program over requests classifies its errors as the binding does.** -/
@[simp] theorem prog_kind (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    (b.prog p pick).kind = b.kind := rfl

/-- **A program over requests gives the pool's own faults the binding's kinds**, so a binding that
gives none has the pool's defaults (`{}`). -/
@[simp] theorem prog_poolKinds (p : RProg Q C R) (pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q) :
    (b.prog p pick).poolKinds = b.poolKinds := rfl

/-- The initial configuration: the main thread at `c₀`, an empty log. -/
def initCfg (c₀ : C) : Cfg b.TSt b.LMem E C R := Cfg.init ⟨b.init, []⟩ ⟨⟨b.init, []⟩, 0⟩ c₀

variable {b}

/-- **A move of a program over requests** is a request answered by the guessing memory, logging
its accesses as the thread's memory events, or a move that leaves the guessing memory alone and
emits at most one pool event (`spawn`, `join`, a barrier event). -/
theorem pstep_prog {p : RProg Q C R} {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q}
    {po : POrc} {k k' : Cfg b.TSt b.LMem E C R} {i : Tid} {l : List (Ev E (Access X V b.AMd))}
    (h : MoveOk (b.prog p pick) po k i l k') :
    (∃ (β : Type) (q : Q β) (c : b.D.Ch q) (v : β) (m' : b.μ),
      b.run (b.D.dec q c) k.mem.mem = .ok (v, m') ∧ l = b.evs i (b.D.dec q c) k.mem.mem v m' ∧
        k'.mem.mem = m') ∨
    (k'.mem.mem = k.mem.mem ∧ (l = [] ∨ ∃ e, (∀ a, e ≠ .mem a) ∧ l = [(i, e)])) := by
  rcases h.cases with @⟨th, c, l₁, nx, s', -, -, hrun, -⟩ | @⟨th, u, t, f, r, -, -, -, -, -⟩ |
    ⟨-, -, -⟩ | ⟨-, -, hb⟩ | @⟨th, u, t, c, -, -, -, -, -⟩
  · have h2 : T.ret [] (b.stepRes pick (po.thr i) (k.stateOf (b.prog p pick) th) (p.step i c)) =
        T.ret l₁ (Except.ok nx, s') := hrun
    injection h2 with h3 h4
    subst h3
    have hmem : (k.stateOf (b.prog p pick) th).mem = k.mem := rfl
    revert h4 hmem
    generalize k.stateOf (b.prog p pick) th = st
    intro h4 hmem
    have hk' : (k.after (b.prog p pick) i th [] s' nx).mem = s'.mem := rfl
    cases hact : p.step i c with
    | req q kk =>
      rw [hact] at h4
      simp only [stepRes] at h4
      split at h4
      · rename_i v m' hl
        simp only [Prod.mk.injEq, Except.ok.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        unfold lrun at hl
        split at hl
        · rename_i v₀ m₀ hr
          simp only [Except.ok.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          refine .inl ⟨_, q, pick q ((po.thr i).int st.tick), v₀, m₀, by rw [← hmem]; exact hr,
            ?_, rfl⟩
          simp [tagEv, tagMem, tagAccs, prog, lens, Next.evs, hmem, evs]
        · cases hl
      · cases h4
    | done r =>
      rw [hact] at h4; simp only [stepRes, Prod.mk.injEq, Except.ok.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact .inr ⟨by rw [hk']; exact congrArg Logged.mem hmem,
        .inl (by simp [tagEv, tagMem, tagAccs, prog, lens, Next.evs, hmem])⟩
    | spawn c₀ kk =>
      rw [hact] at h4; simp only [stepRes, Prod.mk.injEq, Except.ok.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact .inr ⟨by rw [hk']; exact congrArg Logged.mem hmem,
        .inr ⟨.spawn th.next, (fun _ h => by cases h),
          by simp [tagEv, tagMem, tagAccs, prog, lens, Next.evs, hmem]⟩⟩
    | join t kk =>
      rw [hact] at h4; simp only [stepRes, Prod.mk.injEq, Except.ok.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact .inr ⟨by rw [hk']; exact congrArg Logged.mem hmem,
        .inl (by simp [tagEv, tagMem, tagAccs, prog, lens, Next.evs, hmem])⟩
    | await q ready kk =>
      rw [hact] at h4; simp only [stepRes, Prod.mk.injEq, Except.ok.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact .inr ⟨by rw [hk']; exact congrArg Logged.mem hmem,
        .inl (by simp [tagEv, tagMem, tagAccs, prog, lens, Next.evs, hmem])⟩
  · exact .inr ⟨rfl, .inr ⟨.join t, (fun _ h => by cases h), rfl⟩⟩
  · exact .inr ⟨rfl, .inl rfl⟩
  · obtain ⟨pe, st, rfl, hpe, hm, -⟩ := Cfg.barMove_ok hb
    exact .inr ⟨congrArg Logged.mem hm, .inr ⟨pe, fun a h => by subst h; simp [PoolEv.isBarOrRdv] at hpe,
      rfl⟩⟩
  · exact .inr ⟨by simp, .inr ⟨.detach t, (fun _ h => by cases h), rfl⟩⟩

/-- **The bridge**: every pool run of a program over requests logs what the guessing memory
reaches, from what it reached before. -/
theorem reach_reaches {p : RProg Q C R} {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q}
    {po : POrc} {k₀ k : Cfg b.TSt b.LMem E C R} {L : List (Ev E (Access X V b.AMd))}
    (h : Reach (b.prog p pick) po k₀ L k) {H₀ : List (Ev E (Access X V b.AMd))}
    (h₀ : b.GReaches H₀ k₀.mem.mem) : b.GReaches (H₀ ++ L) k.mem.mem := by
  induction h with
  | refl => simpa using h₀
  | tail _ hs ih =>
    rw [← List.append_assoc]
    rcases pstep_prog hs with ⟨β, q, c, v, m', hr, rfl, hm⟩ | ⟨hm, rfl | ⟨e, he, rfl⟩⟩
    · rw [hm]; exact .req _ q c ih hr
    · rw [hm, List.append_nil]; exact ih
    · rw [hm]; exact .pool _ e ih he

/-- **A running thread is not joined**: no event of a pool run joins the model's thread of a
thread that is running at its end, when the binding keeps the pool's threads apart (`thr`
injective; a binding that merges threads cannot tell a join of one from a join of another). -/
theorem notJoined_of_reach (hthr : Function.Injective b.thr) {p : RProg Q C R}
    {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} {po : POrc} {k₀ k : Cfg b.TSt b.LMem E C R}
    {L : List (Ev E (Access X V b.AMd))} (h : Reach (b.prog p pick) po k₀ L k) {i : Tid}
    {th : Thr b.TSt b.LMem E C R} {c : C} (hi : k.get i = some th) (hc : th.status = .run c) :
    b.NotJoined L i := by
  rintro ⟨j, pe⟩ he hl
  have hpe : pe = .join i := by
    simp only [Binding.lab] at hl
    cases pe with
    | ev e => cases h' : b.obs e <;> simp [Binding.plab, PoolEv.labVia, h'] at hl
    | mem a => cases a <;> simp [Binding.plab, PoolEv.labVia, Binding.alab, Access.lab, Lab.mapMd] at hl
    | spawn u kd => cases kd <;> simp [Binding.plab, PoolEv.labVia] at hl
    | join u =>
      simp only [Binding.plab, PoolEv.labVia, Option.some.injEq, Lab.join.injEq] at hl
      rw [hthr hl]
    | badJoin u why => cases why <;> simp [Binding.plab, PoolEv.labVia] at hl
    | detach u => simp [Binding.plab, PoolEv.labVia] at hl
    | newBar u => simp [Binding.plab, PoolEv.labVia] at hl
    | arrive u n kd => cases kd <;> simp [Binding.plab, PoolEv.labVia] at hl
    | leave u n => simp [Binding.plab, PoolEv.labVia] at hl
    | test u n m => cases m <;> simp [Binding.plab, PoolEv.labVia] at hl
    | free u => simp [Binding.plab, PoolEv.labVia] at hl
    | drop u n kd => simp [Binding.plab, PoolEv.labVia] at hl
    | badBar u why => simp [Binding.plab, PoolEv.labVia] at hl
    | rdv u e => cases e <;> simp [Binding.plab, PoolEv.labVia] at hl
  subst hpe
  obtain ⟨u, r, hu, hus⟩ := h.join_done i j he
  rw [hi] at hu; cases hu; rw [hc] at hus; cases hus

/-- From the initial configuration, a pool run's log is reached by the guessing memory. -/
theorem reaches_of_reach {p : RProg Q C R} {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q}
    {po : POrc} {c₀ : C} {k : Cfg b.TSt b.LMem E C R} {L : List (Ev E (Access X V b.AMd))}
    (h : Reach (b.prog p pick) po (b.initCfg c₀) L k) : b.GReaches L k.mem.mem := by
  simpa using reach_reaches h (H₀ := []) .nil

/-- **After a `pre`-consistent pool log, the decoder has an answer to every request of a running
thread, and each such answer keeps the log `pre`-consistent.** The pool itself takes its choices
from the program's `pick` and the thread's oracle, not from the decoder: this says that a run can
be continued consistently from any `pre`-consistent point, not that the pool's runs follow the
decoder. -/
theorem answer_of_reach [DecidableEq X] [hb : b.Lawful] (hthr : Function.Injective b.thr)
    {p : RProg Q C R} {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} {po : POrc} {c₀ : C}
    {k : Cfg b.TSt b.LMem E C R} {L : List (Ev E (Access X V b.AMd))}
    (h : Reach (b.prog p pick) po (b.initCfg c₀) L k) (hP : b.Pre L)
    {i : Tid} {th : Thr b.TSt b.LMem E C R} {c : C} (hi : k.get i = some th) (hc : th.status = .run c)
    {β : Type} (q : Q β) :
    ∃ ch, b.choose L i q ch ∧ ∀ v m', b.run (b.D.dec q ch) k.mem.mem = .ok (v, m') →
      b.Pre (L ++ b.evs i (b.D.dec q ch) k.mem.mem v m') := by
  have hr := reaches_of_reach h
  obtain ⟨ch, hch⟩ := hb.choose_nonempty L _ hr i q hP (notJoined_of_reach hthr h hi hc)
  exact ⟨ch, hch, fun v m' hrun => hb.choose_sound L _ hr i q ch v m' hP hch hrun⟩

/-! ## The bridge for any pool program

A pool program whose memory is not a binding's guessing memory with logging (an instance's own
heap whose reads take their values from the oracle) logs what
the guessing memory reaches when each step's memory events do, through an abstraction of its
memory (`reach_greaches_of_ext`). -/

/-- The memory after a step is the one the step left. -/
theorem _root_.FVM.Concurrency.Cfg.after_mem {σ μ ε C R M : Type} (p : Prog σ μ ε E C R M)
    (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (l : List E) (s' : σ)
    (nx : Next σ μ C R) : (k.after p i th l s' nx).mem = p.L.get s' := rfl

variable (b) in
/-- **Pool events that are no memory events extend what the guessing memory reaches.** -/
theorem greaches_pools {H : List (Ev E (Access X V b.AMd))} {m : b.μ} (h : b.GReaches H m) :
    ∀ l : List (Ev E (Access X V b.AMd)), (∀ e ∈ l, ∀ a, e.2 ≠ .mem a) → b.GReaches (H ++ l) m
  | [], _ => by simpa using h
  | e :: l, hl => by
    have h1 : b.GReaches (H ++ [e]) m := .pool e.1 e.2 h (hl e (.head _))
    simpa using greaches_pools h1 l fun e' he' => hl e' (.tail _ he')

variable (b) in
/-- **The bridge, for any pool program**: when the memory events of every step are, from what the
guessing memory reached at the memory before it, a log it reaches at the memory after it (through
the abstraction `α`), every log of a pool run is one the guessing memory reaches. The other moves
(a join, a wake-up, a barrier's move) leave the memory and log pool events only. For a program over
requests (`prog`), `reach_reaches`. -/
theorem reach_greaches_of_ext {σ μ ε C R : Type} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    (α : μ → b.μ)
    (hext : ∀ (i : Tid) (m m' : μ) (H : List (Ev E (Access X V b.AMd))),
      b.GReaches H (α m) → b.GReaches (H ++ tagAccs i (p.ext m m')) (α m'))
    {po : POrc} {k₀ k : Cfg σ μ E C R} {L : List (Ev E (Access X V b.AMd))}
    (h : Reach p po k₀ L k) {H₀ : List (Ev E (Access X V b.AMd))}
    (h₀ : b.GReaches H₀ (α k₀.mem)) : b.GReaches (H₀ ++ L) (α k.mem) := by
  induction h with
  | refl => simpa using h₀
  | @tail _ _ _ _ i _ hs ih =>
    rw [← List.append_assoc]
    rcases hs.cases with
      @⟨th, c, l₁, nx, s', -, -, -, -⟩ | ⟨-, -, -, -, -⟩ | ⟨-, -, -⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, -⟩
    · have h1 := b.greaches_pools ih (tagEv i l₁) (by simp [tagEv])
      have h2 := hext i _ (p.L.get s') _ h1
      have h3 := b.greaches_pools h2 (nx.evs i th.next) (by cases nx <;> simp [Next.evs])
      rw [Cfg.after_mem]
      simpa [tagMem, List.append_assoc] using h3
    · exact b.greaches_pools ih _ (by simp)
    · rw [List.append_nil]; exact ih
    · obtain ⟨pe, st, rfl, hpe, hm, -⟩ := Cfg.barMove_ok hb
      rw [hm]
      exact b.greaches_pools ih _ (by
        simp only [List.mem_singleton, forall_eq]
        intro a h; subst h; simp [PoolEv.isBarOrRdv] at hpe)
    · rw [Cfg.detachT_mem]; exact b.greaches_pools ih _ (by simp)

/-! ## Logs that agree on what their graphs read -/

/-- A pool event with its memory event changed by `g`. -/
def _root_.FVM.Concurrency.PoolEv.mapMem {M : Type} (g : M → M) : PoolEv E M → PoolEv E M
  | .mem a => .mem (g a)
  | e => e

section Congr

variable [DecidableEq X]

/-- **What the graph of a log reads of an entry** (`Binding.graph`): the model's thread, the
label, the source a reading access names and the key a writing access carries. -/
def view (e : Ev E (Access X V b.AMd)) : Nat × Option (Lab Md X V O) × Option b.K × Option b.K :=
  (b.thr e.1, b.plab e.2, PoolEv.src b.rsrc e.2, PoolEv.key b.wkey e.2)

/-- **Logs that agree entry by entry on what their graphs read have the same graph**
(`poolGraph_congr`). -/
theorem graph_congr {L L' : List (Ev E (Access X V b.AMd))} (h : L.map b.view = L'.map b.view) :
    b.graph L = b.graph L' := by
  have hm : (b.mlog L).map (fun p => (p.1, b.plab p.2, PoolEv.src b.rsrc p.2,
      PoolEv.key b.wkey p.2)) = (b.mlog L').map (fun p => (p.1, b.plab p.2, PoolEv.src b.rsrc p.2,
      PoolEv.key b.wkey p.2)) := by
    simp only [mlog, List.map_map, Function.comp_def]; exact h
  have hn : numThr (b.mlog L) = numThr (b.mlog L') := nthr_congr (by
    have := congrArg (List.map Prod.fst) hm
    simpa only [List.map_map, Function.comp_def] using this)
  unfold graph
  rw [hn]
  exact poolGraph_congr b.plab b.plab _ _ _ _ hm _

/-- **And they are `pre`-consistent together**: their prefixes agree too. -/
theorem pre_congr {L L' : List (Ev E (Access X V b.AMd))} (h : L.map b.view = L'.map b.view) :
    b.Pre L ↔ b.Pre L' := by
  have hn : ∀ n, b.graph (L.take n) = b.graph (L'.take n) := fun n =>
    b.graph_congr (by rw [List.map_take, List.map_take, h])
  exact ⟨fun hP n => by unfold CG; rw [← hn]; exact hP n,
    fun hP n => by unfold CG; rw [hn]; exact hP n⟩

/-- **Keys given to keyless writes keep a log `pre`-consistent** (`poolGraph_rekey`): changing
each access by `g`, which keeps its label and the source it names, and keeps its key when it has
one. A keyless write in a well-formed graph is the only write at its location, so a decoder that
keys every write still reaches the labels of a log with keyless writes. -/
theorem pre_rekey (hirr : ∀ k : b.K, ¬ k < k) (g : Access X V b.AMd → Access X V b.AMd)
    (hlab : ∀ a, b.alab (g a) = b.alab a)
    (hsrc : ∀ a, PoolEv.src (E := E) b.rsrc (.mem (g a)) = PoolEv.src (E := E) b.rsrc (.mem a))
    (hkey : ∀ a, PoolEv.key (E := E) b.wkey (.mem a) = none ∨
      PoolEv.key (E := E) b.wkey (.mem (g a)) = PoolEv.key (E := E) b.wkey (.mem a))
    {L : List (Ev E (Access X V b.AMd))} (hP : b.Pre L) :
    b.Pre (L.map fun e => (e.1, e.2.mapMem g)) := by
  intro n
  rw [← List.map_take]
  obtain ⟨hW, hc⟩ := hP n
  have hg : b.graph ((L.take n).map fun e => (e.1, e.2.mapMem g)) = b.graph (L.take n) := by
    unfold graph
    have hm : b.mlog ((L.take n).map fun e => (e.1, e.2.mapMem g)) =
        (b.mlog (L.take n)).map fun p => (p.1, p.2.mapMem g) := by
      simp only [mlog, List.map_map, Function.comp_def]
    have hn : numThr (b.mlog ((L.take n).map fun e => (e.1, e.2.mapMem g))) =
        numThr (b.mlog (L.take n)) :=
      nthr_congr (by rw [hm]; simp only [List.map_map, Function.comp_def])
    rw [hn, hm, poolGraph_map b.plab _ _ (PoolEv.mapMem g)]
    have hl : b.plab ∘ PoolEv.mapMem g = b.plab := by
      funext e
      cases e with
      | mem a => simp only [Function.comp, PoolEv.mapMem, plab, PoolEv.labVia, hlab]
      | _ => rfl
    have hs : PoolEv.src b.rsrc ∘ PoolEv.mapMem (E := E) g = PoolEv.src b.rsrc := by
      funext e
      cases e with
      | mem a => exact hsrc a
      | _ => rfl
    rw [hl, hs]
    refine poolGraph_rekey b.plab (PoolEv.src b.rsrc) hirr (fun p => ?_) hW
    cases p with
    | mem a => exact hkey a
    | _ => exact .inr rfl
  unfold CG
  rw [hg]
  exact ⟨hW, hc⟩

end Congr

/-! ## A log extended by a group of accesses -/

theorem _root_.FVM.Concurrency.Graph.snocs_append (G : Graph Md X V O) (t : Nat)
    (es es' : List (Lab Md X V O × Option Eid)) :
    G.snocs t (es ++ es') = (G.snocs t es).snocs t es' := by
  induction es generalizing G with
  | nil => rfl
  | cons e es ih => obtain ⟨l, s⟩ := e; exact ih _

section Group

variable [DecidableEq X]

/-- **The graph of a log no event of which joins `t` has no join of `t`'s model thread.** -/
theorem graph_notJoined {H : List (Ev E (Access X V b.AMd))} {t : Tid} (hJ : b.NotJoined H t) :
    ∀ a, (b.graph H).lab a ≠ some (.join (b.thr t)) := fun a ha => by
  obtain ⟨⟨j, q⟩, hq, hql⟩ := lab_poolGraph_mem _ _ _ ha
  obtain ⟨⟨i, q'⟩, hq', he⟩ := List.mem_map.mp hq
  simp only [Prod.mk.injEq] at he
  exact hJ _ hq' (by simp only [Binding.lab, he.2]; exact hql)

omit [DecidableEq X] in
/-- The run's event behind a graph event is an entry of the event's thread. -/
theorem _root_.FVM.Memory.Binding.evAt_mem_tid {P : Type} (lab : P → Option (Lab Md X V O))
    {L : List (Nat × P)} {e : Eid} {p : P} (h : evAt lab L e = some p) : (e.tid, p) ∈ L := by
  unfold evAt at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have h2 := List.mem_filter.mp (List.mem_filter.mp (List.mem_of_getElem? hx)).1
  obtain ⟨a, b⟩ := x
  have : a = e.tid := by simpa using h2.2
  subst this
  exact h2.1

omit [DecidableEq X] in
/-- **Every labelled entry of a run is behind an event of its thread.** -/
theorem _root_.FVM.Memory.Binding.exists_evAt {P : Type} (lab : P → Option (Lab Md X V O))
    {L : List (Nat × P)} {q : Nat × P} (hq : q ∈ L) (hl : (lab q.2).isSome) :
    ∃ e : Eid, e.tid = q.1 ∧ evAt lab L e = some q.2 := by
  have hm : q ∈ (Concurrency.projThr Prod.fst L q.1).filter fun p => (lab p.2).isSome :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hq, by simp⟩, hl⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  exact ⟨⟨q.1, i⟩, rfl, by simp [evAt, hi]⟩

omit [DecidableEq X] in
/-- **The entry behind a write of a run's graph** is of the write's thread, has the write's label,
which writes, and gives it its key. -/
theorem _root_.FVM.Memory.Binding.keyAt_lab_of_isW {P K : Type} (lab : P → Option (Lab Md X V O))
    (key : P → Option K) {L : List (Nat × P)} {n : Nat} {w : Eid}
    (hw : (poolLabels lab L n).isW w) :
    ∃ q ∈ L, q.1 = w.tid ∧ lab q.2 = (poolLabels lab L n).lab w ∧ (lab q.2).any Lab.isW = true ∧
      keyAt lab key L w = key q.2 := by
  obtain ⟨l, hl, hW⟩ := hw
  have ht : w.tid < n := by
    refine Classical.byContradiction fun hn => ?_
    rw [Graph.lab_getD, thr_poolLabels, ite_eq_right hn] at hl
    cases hl
  have hl' := hl
  rw [lab_evAt lab L n _ _ w ht] at hl
  obtain ⟨p, hp, hpl⟩ := Option.bind_eq_some_iff.mp hl
  exact ⟨(w.tid, p), evAt_mem_tid lab hp, rfl, hpl.trans hl'.symm, by simp [hpl, hW],
    by simp [keyAt, hp]⟩

/-- **A log extended by a group of accesses of thread `t` has the graph of the log extended by
their labels** (`Graph.snocs`): access `A i` (`i < n`) reads from the write `S i` of the log's
graph whose key it names (none if it names none), and a writing access carries a key above the
keys of the writing entries of the log and of the writing accesses before it at its location (the
accesses of one group at distinct locations may share a key). -/
theorem graph_append_snocs (hirr : ∀ k : b.K, ¬ k < k)
    (htr : ∀ x y z : b.K, x < y → y < z → x < z) {H : List (Ev E (Access X V b.AMd))} {t : Tid}
    (A : Nat → Access X V b.AMd) (S : Nat → Option Eid) {n : Nat}
    (hW : ∀ j ≤ n,
      ((b.graph H).snocs (b.thr t) ((List.range j).map fun i => (b.alab (A i), S i))).Wf)
    (hs0 : ∀ i < n, PoolEv.src (E := E) b.rsrc (.mem (A i)) = none → S i = none)
    (hs : ∀ i < n, ∀ k, PoolEv.src (E := E) b.rsrc (.mem (A i)) = some k → ∃ w, S i = some w ∧
      (b.graph H).isW w ∧ (b.graph H).loc? w = (b.alab (A i)).loc? ∧
      keyAt b.plab (PoolEv.key b.wkey) (b.mlog H) w = some k)
    (hk : ∀ i < n, (b.alab (A i)).isW = true → ∃ kn,
      PoolEv.key (E := E) b.wkey (.mem (A i)) = some kn ∧
      (∀ e ∈ H, (b.plab e.2).any Lab.isW = true → ∃ k, PoolEv.key b.wkey e.2 = some k ∧ k < kn) ∧
      ∀ i' < i, (b.alab (A i')).isW = true → (b.alab (A i')).loc? = (b.alab (A i)).loc? →
        ∃ k, PoolEv.key (E := E) b.wkey (.mem (A i')) = some k ∧ k < kn) :
    ∀ j ≤ n, b.graph (H ++ tagAccs t ((List.range j).map A)) =
      (b.graph H).snocs (b.thr t) ((List.range j).map fun i => (b.alab (A i), S i)) := by
  intro j
  induction j with
  | zero => intro _; simp [tagAccs, Graph.snocs]
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hjn : j < n := by omega
    have hmlog : ∀ M : List (Ev E (Access X V b.AMd)), b.mlog (H ++ M) = b.mlog H ++ b.mlog M :=
      fun M => List.map_append ..
    rw [List.range_succ, List.map_append, List.map_append, Graph.snocs_append]
    simp only [List.map_cons, List.map_nil, Graph.snocs]
    have hsplit : H ++ tagAccs t ((List.range j).map A ++ [A j]) =
        (H ++ tagAccs t ((List.range j).map A)) ++ [(t, .mem (A j))] := by
      simp [tagAccs]
    rw [hsplit, ← ih']
    -- the graph of the log so far
    let L := b.mlog (H ++ tagAccs t ((List.range j).map A))
    have hL : ∀ M, b.mlog ((H ++ tagAccs t ((List.range j).map A)) ++ M) = L ++ b.mlog M :=
      fun M => List.map_append ..
    have hG : poolGraph b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) L (numThr L) =
        (b.graph H).snocs (b.thr t) ((List.range j).map fun i => (b.alab (A i), S i)) := ih'
    have hWL : (poolGraph b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) L (numThr L)).Wf := by
      rw [hG]; exact hW j (by omega)
    have hLH : L = b.mlog H ++ b.mlog (tagAccs t ((List.range j).map A)) := hmlog _
    unfold graph
    rw [hL [(t, .mem (A j))]]
    refine poolGraph_snoc' b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) hirr htr
      (p := .mem (A j)) (l := b.alab (A j)) rfl hWL (S j) (hs0 j hjn) ?_ ?_
    · intro k hk'
      obtain ⟨w, hSw, hw, hwl, hwk⟩ := hs j hjn k hk'
      have hwm : (b.graph H).mem w := Graph.mem_of_has hw
      have hlab : (poolGraph b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) L (numThr L)).lab w =
          (b.graph H).lab w := by
        rw [hG]; exact Graph.lab_snocs_of_mem hwm _
      refine ⟨w, hSw, ?_, ?_, ?_⟩
      · obtain ⟨l, hl, hlW⟩ := hw
        exact ⟨l, hlab.trans hl, hlW⟩
      · simp only [Graph.loc?, hlab]; exact hwl
      · rw [hLH, keyAt_append_of_mem b.plab _ hwm]; exact hwk
    · intro hlW
      obtain ⟨kn, hkn, hkH, hkA⟩ := hk j hjn hlW
      refine .inl ⟨kn, hkn, fun w hw hwl => ?_⟩
      obtain ⟨q, hq, -, hql, hqW, hqk⟩ := keyAt_lab_of_isW b.plab (PoolEv.key b.wkey) hw
      rw [hqk]
      rw [hLH] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
        exact hkH e he hqW
      · simp only [mlog, tagAccs, List.map_map, List.mem_map, List.mem_range,
          Function.comp_def] at hq
        obtain ⟨i', hi', rfl⟩ := hq
        refine hkA i' hi' hqW ?_
        have : (poolGraph b.plab (PoolEv.src b.rsrc) (PoolEv.key b.wkey) L (numThr L)).loc? w =
            (b.alab (A i')).loc? := by
          simp only [Graph.loc?]
          exact (congrArg (·.bind Lab.loc?) hql).symm
        rw [← this, hwl]

/-- **A `pre`-consistent log extended by a group of accesses of a thread no event joins stays
`pre`-consistent** when the group's labels, with their sources, extend the log's graph
(`ExtList`) and the model is extensible by such groups (`hext`: SC and RC11 with initial values,
`ExtList.snocs_pre`, `ExtList.snocs_pre_rc11`); sources and keys as in `graph_append_snocs`. -/
theorem pre_append_group {init : X → V} (hirr : ∀ k : b.K, ¬ k < k)
    (htr : ∀ x y z : b.K, x < y → y < z → x < z) {H : List (Ev E (Access X V b.AMd))} {t : Tid}
    (hext : ∀ (G : Graph Md X V O) (es : List (Lab Md X V O × Option Eid)),
      ExtList init (b.thr t) G es → G.Wf → b.model.pre G →
      (∀ a, G.lab a ≠ some (.join (b.thr t))) →
        (G.snocs (b.thr t) es).Wf ∧ b.model.pre (G.snocs (b.thr t) es))
    (hP : b.Pre H) (hJ : b.NotJoined H t)
    (A : Nat → Access X V b.AMd) (S : Nat → Option Eid) {n : Nat}
    (hE : ExtList init (b.thr t) (b.graph H) ((List.range n).map fun i => (b.alab (A i), S i)))
    (hs0 : ∀ i < n, PoolEv.src (E := E) b.rsrc (.mem (A i)) = none → S i = none)
    (hs : ∀ i < n, ∀ k, PoolEv.src (E := E) b.rsrc (.mem (A i)) = some k → ∃ w, S i = some w ∧
      (b.graph H).isW w ∧ (b.graph H).loc? w = (b.alab (A i)).loc? ∧
      keyAt b.plab (PoolEv.key b.wkey) (b.mlog H) w = some k)
    (hk : ∀ i < n, (b.alab (A i)).isW = true → ∃ kn,
      PoolEv.key (E := E) b.wkey (.mem (A i)) = some kn ∧
      (∀ e ∈ H, (b.plab e.2).any Lab.isW = true → ∃ k, PoolEv.key b.wkey e.2 = some k ∧ k < kn) ∧
      ∀ i' < i, (b.alab (A i')).isW = true → (b.alab (A i')).loc? = (b.alab (A i)).loc? →
        ∃ k, PoolEv.key (E := E) b.wkey (.mem (A i')) = some k ∧ k < kn) :
    b.Pre (H ++ tagAccs t ((List.range n).map A)) := by
  obtain ⟨hW0, hc0⟩ := hP H.length
  rw [List.take_length] at hW0 hc0
  have hlive := b.graph_notJoined hJ
  have hpre : ∀ j ≤ n,
      ((b.graph H).snocs (b.thr t) ((List.range j).map fun i => (b.alab (A i), S i))).Wf ∧
      b.model.pre ((b.graph H).snocs (b.thr t) ((List.range j).map fun i => (b.alab (A i), S i))) :=
    fun j hj => by
      have := hE.take j
      rw [← List.map_take, List.take_range, Nat.min_eq_left hj] at this
      exact hext _ _ this hW0 hc0 hlive
  have heq := b.graph_append_snocs hirr htr A S (fun j hj => (hpre j hj).1) hs0 hs hk
  intro m
  by_cases hm : m ≤ H.length
  · rw [List.take_append_of_le_length hm]; exact hP m
  · rw [List.take_append, List.take_of_length_le (by omega), tagAccs, ← List.map_take,
      ← List.map_take, List.take_range]
    have hj : min (m - H.length) n ≤ n := Nat.min_le_right _ _
    unfold CG
    have := heq _ hj
    simp only [tagAccs] at this
    rw [this]
    exact hpre _ hj

end Group

end Binding

end FVM.Memory.Binding
