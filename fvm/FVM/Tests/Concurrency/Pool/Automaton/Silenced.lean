import FVM.Libraries.Concurrency.Pool.Automaton
import FVM.Tests.Concurrency.Pool.Toy

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Automaton`: a silenced thread and a join on the toy

Two threads of the toy language (`FVM.Tests.Concurrency.Pool.Toy`), started by `k0`: the main
thread spawns a child, `[1]`, joins it and emits its result (`codeM`); the child stores `4` at cell
`2` and loads it back, so that it finishes with the result `4` (`codeC`); thread `[0]` emits
register `0` (zero), then stores at cell `9`, out of block 0's four cells, an error of kind `ub`
(`codeF`). Under the schedule that picks the first ready thread, the truncating run ends at `[0]`'s
fault; the letter-first run silences `[0]` there, and the main thread, blocked on its join until
the child finishes, then joins it and emits `4` (`#guard`s below).

**The automaton** (`auto`) has data: the main thread's state keeps the id it spawned, and its join
must be of that id; `[0]`'s first emission is `0`; any other thread emits nothing. The run lemma
(`RunJ.accepts`) gives, for every log of a run with silenced threads, at every pool oracle, its
faulting moves judged by `Judge.ubAlways`: the main thread's events are a prefix of the spawn of
some `t`, the join of `t` and one emission, or the spawn of `t` and a failed join of it
(`main_of_runJ`); `[0]`'s are a prefix of `[0]` (`first_of_runJ`); any other thread has none
(`child_of_runJ`). Its faults are placed (`Ends`, through `RunJ.ends_at`): a fault of `[0]` is the
error of its own step, after all of `[0]`'s events, `[0]` (`fault_first_of_runJ`); a fault of the
main thread is a fault of its join of the thread it spawned (`fault_main_of_runJ`).

The invariant the moves follow (`Inv`, `follows`) places each control of the three codes at a
state of the automaton, and a blocked thread at the main thread's join of the thread it spawned, so
the join's step that blocks and the pool's join move that resumes it are both followed; a finished
thread is at any state. The automaton reads a failed join too: the invariant reads the main
thread's own part only, and whether its join fails depends on the joined thread's entry.
-/

namespace FVM.Tests.Concurrency.Pool.Automaton.Silenced

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy FVM.Tests.Concurrency.Pool.Toy

/-- The child: store `4` at cell `2`, load it into register `1`; it finishes with the result `4`. -/
def codeC : List Ins := [.st 2 4, .ld 1 2]

/-- The main thread: spawn a child at `codeC`, its id's code into register `1`; join it, its result
into register `2`; emit the result. -/
def codeM : List Ins := [.spawn 1 codeC, .join 2 1, .out 2]

/-- Thread `[0]`: emit register `0` (zero), then store at cell `9`, out of block 0's four cells. -/
def codeF : List Ins := [.out 0, .st 9 1]

/-- The start: the main thread at `codeM`, thread `[0]` at `codeF`. -/
abbrev k0 : Cfg TM TM Nat Ctl Nat := start [codeM, codeF]

/-- Thread `[0]`. -/
abbrev idF : Tid := Tid.root.child 0

/-- The main thread's child, `[1]`. -/
abbrev idC : Tid := Tid.root.child 1

/-- The configuration after the main thread's first two moves, its spawn and its join's step. -/
def k2 : Option (Cfg TM TM Nat Ctl Nat) :=
  match move prog (orc []) k0 .root with
  | some (.ret _ (.ok (), k1)) =>
    match move prog (orc []) k1 .root with
    | some (.ret _ (.ok (), k)) => some k
    | _ => none
  | _ => none

-- After its spawn of `[1]` and its join's step the main thread is blocked on the join of `[1]`,
-- and cannot move while `[1]` has not finished.
#guard match k2 with
  | some k => (match (k.get .root).map Thr.status with
      | some (.blocked (.join t _)) => t == idC
      | _ => false) && !k.ready .root
  | none => false

/-- The letter-first run of `k0` under the schedule that picks the first ready thread. -/
def lf : Option (List (Ev Nat Unit) × LetterFirst.End TM TM TErr Nat Ctl Nat) :=
  match LetterFirst.run prog (orc []) k0 with
  | .ret l e => some (l, e)
  | .div _ => none

-- The truncating run ends at `[0]`'s fault: the main thread's spawn of `[1]`, then `[0]`'s `0`.
#guard runTrace 20 [] k0 == [(.root, .spawn idC), (idF, .ev 0)]
-- The letter-first run silences `[0]` at the error of its store, after its `0`: the first fault,
-- after the log's first two events. The child runs to its end, with the result `4`, and the main
-- thread joins it and emits `4`, after the fault.
#guard match lf with
  | some (l, e) =>
      l == [(.root, .spawn idC), (idF, .ev 0), (.root, .join idC), (.root, .ev 4)] &&
      (match e.st.silenced with
        | [(i, .err _)] => i == idF
        | _ => false) && (e.stop matches .ok ()) &&
      e.st.first.map (fun f => (f.tid, l.take f.len)) ==
        some (idF, [(.root, .spawn idC), (idF, .ev 0)]) &&
      (e.st.cfg.get idC).bind explore.results == some 4
  | none => false

/-! ## The automaton -/

/-- The states of the reading: the main thread's, `[0]`'s and a child's. -/
inductive St where
  /-- the main thread, before its spawn -/
  | main
  /-- the main thread, having spawned `t` -/
  | spawned (t : Tid)
  /-- the main thread, having joined `t` -/
  | joined (t : Tid)
  /-- the main thread, having emitted `v` after its join of `t` -/
  | said (t : Tid) (v : Nat)
  /-- the main thread, its join of `t` failed for the reason `why` -/
  | failed (t : Tid) (why : JoinFail)
  /-- `[0]`, before its emission -/
  | fresh
  /-- `[0]`, having emitted `0` -/
  | emitted
  /-- a child, which emits nothing -/
  | child

/-- **One step of the reading**: the main thread's spawn binds the id `t` it created, and its join,
or its failed join, must be of `t`; its emission after the join binds the value; `[0]`'s emission
is `0`. -/
def stepSt : St → PoolEv Nat Unit → St → Prop
  | .main, .spawn t kd, q' => kd = .sync ∧ q' = .spawned t
  | .spawned t, .join t', q' => t' = t ∧ q' = .joined t
  | .spawned t, .badJoin t' why, q' => t' = t ∧ q' = .failed t why
  | .joined t, .ev v, q' => q' = .said t v
  | .fresh, .ev v, q' => v = 0 ∧ q' = .emitted
  | _, _, _ => False

/-- **The automaton**: the main thread starts at `main`, `[0]` at `fresh`, any other thread at
`child`. -/
def auto : ThreadAuto (PoolEv Nat Unit) St where
  init t q := (t = .root ∧ q = .main) ∨ (t = idF ∧ q = .fresh) ∨
    (t ≠ .root ∧ t ≠ idF ∧ q = .child)
  step := stepSt

theorem step_main {a : PoolEv Nat Unit} {q' : St} :
    auto.step .main a q' ↔ ∃ t, a = .spawn t ∧ q' = .spawned t := by
  cases a <;> simp [auto, stepSt, and_assoc]

theorem step_spawned {t : Tid} {a : PoolEv Nat Unit} {q' : St} :
    auto.step (.spawned t) a q' ↔
      (a = .join t ∧ q' = .joined t) ∨ ∃ why, a = .badJoin t why ∧ q' = .failed t why := by
  cases a <;> simp [auto, stepSt, and_assoc]

theorem step_joined {t : Tid} {a : PoolEv Nat Unit} {q' : St} :
    auto.step (.joined t) a q' ↔ ∃ v, a = .ev v ∧ q' = .said t v := by
  cases a <;> simp [auto, stepSt]

theorem step_fresh {a : PoolEv Nat Unit} {q' : St} :
    auto.step .fresh a q' ↔ a = .ev 0 ∧ q' = .emitted := by
  cases a <;> simp [auto, stepSt]

theorem not_step_said {t : Tid} {v : Nat} {a : PoolEv Nat Unit} {q' : St} :
    ¬ auto.step (.said t v) a q' := by
  cases a <;> simp [auto, stepSt]

theorem not_step_failed {t : Tid} {why : JoinFail} {a : PoolEv Nat Unit} {q' : St} :
    ¬ auto.step (.failed t why) a q' := by
  cases a <;> simp [auto, stepSt]

theorem not_step_emitted {a : PoolEv Nat Unit} {q' : St} : ¬ auto.step .emitted a q' := by
  cases a <;> simp [auto, stepSt]

theorem not_step_child {a : PoolEv Nat Unit} {q' : St} : ¬ auto.step .child a q' := by
  cases a <;> simp [auto, stepSt]

/-- **Where a thread may stop in a fault**: `[0]` after its emission and a child anywhere, in an
error of their own; the main thread at its join of the thread it spawned, in a fault of that
join. -/
def Ends (_ : Tid) (f : Fault TErr) : St → Prop
  | .emitted | .child => ∃ e, f = .err e
  | .spawned t => ∃ why, f = .join t why
  | .failed t why => f = .join t why
  | _ => False

/-! ## What the automaton reads -/

/-- **What the main thread's reading reads**: a prefix of a spawn of some `t`, its join and one
emission, or a spawn of `t` and a failed join of it. -/
theorem main_of_reads {w : List (PoolEv Nat Unit)} {q : St} (h : auto.Reads .main w q) :
    (∃ t v, w <+: [.spawn t, .join t, .ev v]) ∨ ∃ t why, w = [.spawn t, .badJoin t why] := by
  cases h with
  | nil => exact .inl ⟨.root, 0, List.nil_prefix⟩
  | cons hs h =>
    obtain ⟨t, rfl, rfl⟩ := step_main.mp hs
    cases h with
    | nil => exact .inl ⟨t, 0, by simp⟩
    | cons hs h =>
      rcases step_spawned.mp hs with ⟨rfl, rfl⟩ | ⟨why, rfl, rfl⟩
      · cases h with
        | nil => exact .inl ⟨t, 0, by simp⟩
        | cons hs h =>
          obtain ⟨v, rfl, rfl⟩ := step_joined.mp hs
          cases h with
          | nil => exact .inl ⟨t, v, List.prefix_refl _⟩
          | cons hs _ => exact (not_step_said hs).elim
      · cases h with
        | nil => exact .inr ⟨t, why, rfl⟩
        | cons hs _ => exact (not_step_failed hs).elim

/-- **Where the main thread's reading may stop in a fault**: after the spawn of some `t`, in a
fault of its join of `t`, with the failed join's event or without it. -/
theorem main_ends {w : List (PoolEv Nat Unit)} {q : St} {i : Tid} {f : Fault TErr}
    (h : auto.Reads .main w q) (he : Ends i f q) :
    ∃ t why, f = .join t why ∧ (w = [.spawn t] ∨ w = [.spawn t, .badJoin t why]) := by
  cases h with
  | nil => exact he.elim
  | cons hs h =>
    obtain ⟨t, rfl, rfl⟩ := step_main.mp hs
    cases h with
    | nil => obtain ⟨why, rfl⟩ := he; exact ⟨t, why, rfl, .inl rfl⟩
    | cons hs h =>
      rcases step_spawned.mp hs with ⟨rfl, rfl⟩ | ⟨why, rfl, rfl⟩
      · cases h with
        | nil => exact he.elim
        | cons hs h =>
          obtain ⟨v, rfl, rfl⟩ := step_joined.mp hs
          cases h with
          | nil => exact he.elim
          | cons hs _ => exact (not_step_said hs).elim
      · cases h with
        | nil => exact ⟨t, why, he, .inr rfl⟩
        | cons hs _ => exact (not_step_failed hs).elim

/-- **What `[0]`'s reading reads**: nothing, staying at `fresh`, or `[0]`, to `emitted`. -/
theorem fresh_of_reads {w : List (PoolEv Nat Unit)} {q : St} (h : auto.Reads .fresh w q) :
    (w = [] ∧ q = .fresh) ∨ (w = [.ev 0] ∧ q = .emitted) := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons hs h =>
    obtain ⟨rfl, rfl⟩ := step_fresh.mp hs
    cases h with
    | nil => exact .inr ⟨rfl, rfl⟩
    | cons hs _ => exact (not_step_emitted hs).elim

/-- **A child's reading reads nothing.** -/
theorem child_of_reads {w : List (PoolEv Nat Unit)} {q : St} (h : auto.Reads .child w q) :
    w = [] ∧ q = .child := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hs _ => exact (not_step_child hs).elim

/-! ## The invariant -/

/-- **Where the reading of thread `i` at control `c` stands**, `n` its count of creations: along
`codeM`, at `main` before the spawn (with a creation counted already, so that the child is not
`[0]`), at `spawned t` before the join, `t` in register `1` and not `i`, at `joined t` before the
emission, at `said` after it; along `codeF`, at `fresh` before the emission (register `0` zero),
at `emitted` after it; along `codeC`, at `child`. -/
def pos (i : Tid) (n : Nat) (c : Ctl) (q : St) : Prop :=
  (c.code = codeM ∧ ((c.pc = 0 ∧ n ≠ 0 ∧ 1 < c.regs.length ∧ q = .main) ∨
      (c.pc = 1 ∧ ∃ t, c.get 1 = t.enc ∧ t ≠ i ∧ q = .spawned t) ∨
      (c.pc = 2 ∧ ∃ t, q = .joined t) ∨ (3 ≤ c.pc ∧ ∃ t v, q = .said t v))) ∨
    (c.code = codeF ∧ ((c.pc = 0 ∧ c.get 0 = 0 ∧ q = .fresh) ∨ (1 ≤ c.pc ∧ q = .emitted))) ∨
    (c.code = codeC ∧ q = .child)

/-- **The invariant on a status**: a running thread's control at its place (`pos`); a finished
thread anywhere; a blocked thread at the join of `codeM`, of the thread `t` it spawned, at
`spawned t`. -/
def InvS (i : Tid) (n : Nat) : Status TM Ctl Nat → St → Prop
  | .run c, q => pos i n c q
  | .done _, _ => True
  | .blocked w, q => ∃ (c : Ctl) (t : Tid), c.code = codeM ∧ c.pc = 1 ∧ t ≠ i ∧ q = .spawned t ∧
      w = .join t (fun v => c.next.set 2 v)

/-- **The invariant**, on a thread's id, count of creations and status. -/
def Inv (i : Tid) (th : Thr TM TM Nat Ctl Nat) (q : St) : Prop := InvS i th.kids th.status q

/-! ## A toy step at the instructions of the three codes -/

theorem step_none {i : Tid} {c : Ctl} {o : Orc} {s s' : TM} {l : List Nat}
    {x : Except TErr (Next TM TM Ctl Nat)} (h0 : c.code[c.pc]? = none)
    (h : (step i c).run o s = .ret l (x, s')) : l = [] ∧ x = .ok (.done c.enc) := by
  simp only [step, h0, SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.1.symm⟩

theorem step_out {i : Tid} {c : Ctl} {o : Orc} {s s' : TM} {l : List Nat}
    {x : Except TErr (Next TM TM Ctl Nat)} {r : Nat} (h0 : c.code[c.pc]? = some (.out r))
    (h : (step i c).run o s = .ret l (x, s')) : l = [c.get r] ∧ x = .ok (.cont c.next) := by
  simp only [step, h0, SemM.run_bind, SemM.run_emit, T.ret_bind, SemM.run_pure, T.prepend_ret,
    T.ret.injEq, Prod.mk.injEq] at h
  exact ⟨by simpa using h.1.symm, h.2.1.symm⟩

theorem step_st {i : Tid} {c : Ctl} {o : Orc} {s s' : TM} {l : List Nat}
    {x : Except TErr (Next TM TM Ctl Nat)} {y v : Nat} (h0 : c.code[c.pc]? = some (.st y v))
    (h : (step i c).run o s = .ret l (x, s')) :
    l = [] ∧ (x = .ok (.cont c.next) ∨ ∃ e, x = .error e) := by
  simp only [step, h0, acc, SemM.run_bind, run_memOp, T.ret_bind] at h
  split at h <;> simp only [SemM.run_pure, T.pure_eq, T.prepend_ret, List.append_nil, T.ret.injEq,
    Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, -⟩ := h <;>
    first | (simp; done) | exact ⟨rfl, .inl ⟨_, rfl⟩⟩

theorem step_ld {i : Tid} {c : Ctl} {o : Orc} {s s' : TM} {l : List Nat}
    {x : Except TErr (Next TM TM Ctl Nat)} {r y : Nat} (h0 : c.code[c.pc]? = some (.ld r y))
    (h : (step i c).run o s = .ret l (x, s')) :
    l = [] ∧ ((∃ v, x = .ok (.cont (c.next.set r v))) ∨ ∃ e, x = .error e) := by
  simp only [step, h0, acc, SemM.run_bind, run_memOp, T.ret_bind] at h
  split at h <;> simp only [SemM.run_pure, T.pure_eq, T.prepend_ret, List.append_nil, T.ret.injEq,
    Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, -⟩ := h <;>
    first | (simp; done) | exact ⟨rfl, .inl ⟨_, rfl⟩⟩

theorem step_spawn {i : Tid} {c : Ctl} {o : Orc} {s s' : TM} {l : List Nat}
    {x : Except TErr (Next TM TM Ctl Nat)} {r : Nat} {code : List Ins}
    (h0 : c.code[c.pc]? = some (.spawn r code)) (h : (step i c).run o s = .ret l (x, s')) :
    l = [] ∧ ∃ s₀, x = .ok (.spawn { code } s₀ fun n => c.next.set r n.enc) := by
  have hrun : (step i c).run o s =
      .ret [] (.ok (.spawn { code } s fun n => c.next.set r n.enc), s) := by
    simp only [step, h0]; rfl
  rw [hrun] at h
  simp only [T.ret.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, _, h.2.1.symm⟩

theorem step_join {i : Tid} {c : Ctl} {o : Orc} {s s' : TM} {l : List Nat}
    {x : Except TErr (Next TM TM Ctl Nat)} {r t : Nat} (h0 : c.code[c.pc]? = some (.join r t))
    (h : (step i c).run o s = .ret l (x, s')) :
    l = [] ∧ x = .ok (.block (.join (Tid.dec (c.get t)) fun v => c.next.set r v)) := by
  simp only [step, h0, SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.1.symm⟩


/-- **A step of a thread placed by `pos`**, `nt` the id a child it spawns gets (not `i`): it ends
in an error with no event where `Ends` places an error, or goes on with events read from its state,
to a state at which its status after the step is placed (`InvS`); a child it spawns starts at
`codeC`, after a creation counted already. -/
theorem step_pos {i nt : Tid} {n : Nat} {c : Ctl} {q : St} (hp : pos i n c q) (hnt : nt ≠ i)
    {o : Orc} {s s' : TM} {l : List Nat} {x : Except TErr (Next TM TM Ctl Nat)}
    (h : (step i c).run o s = .ret l (x, s')) :
    (∃ e, x = .error e ∧ l = [] ∧ Ends i (.err e) q) ∨
      ∃ nx q', x = .ok nx ∧ nx.fault (ε := TErr) i = none ∧
        auto.Reads q (l.map PoolEv.ev ++ (nx.evs (E := Nat) (M := Unit) i nt).map Prod.snd) q' ∧
        InvS i (nx.kids n) (nx.status nt) q' ∧
        ∀ u ∈ nx.child (E := Nat) nt, u.status = .run { code := codeC } ∧ n ≠ 0 := by
  rcases hp with
    ⟨hc, ⟨h0, hn, hlen, rfl⟩ | ⟨h1, t, hget, hti, rfl⟩ | ⟨h2, t, rfl⟩ | ⟨h3, t, v, rfl⟩⟩ |
    ⟨hc, ⟨h0, hr0, rfl⟩ | ⟨h1, rfl⟩⟩ | ⟨hc, rfl⟩
  · -- `codeM`, the spawn
    obtain ⟨rfl, s₀, rfl⟩ := step_spawn (by rw [hc, h0]; rfl) h
    refine .inr ⟨_, .spawned nt, rfl, rfl, ?_, ?_, ?_⟩
    · exact ThreadAuto.reads_singleton.mpr (step_main.mpr ⟨nt, rfl, rfl⟩)
    · refine .inl ⟨by simp [Ctl.next, Ctl.set, hc],
        .inr (.inl ⟨by simp [Ctl.next, Ctl.set, h0], nt, ?_, hnt, rfl⟩)⟩
      simp [Ctl.get, Ctl.set, Ctl.next, hlen]
    · intro u hu
      simp only [Next.child, List.mem_singleton] at hu
      subst hu
      exact ⟨rfl, hn⟩
  · -- `codeM`, the join's step, which blocks
    obtain ⟨rfl, rfl⟩ := step_join (by rw [hc, h1]; rfl) h
    refine .inr ⟨_, .spawned t, rfl, ?_, .nil _, ⟨c, t, hc, h1, hti, rfl, ?_⟩, by simp [Next.child]⟩
    · simp [Next.fault, hget, hti]
    · simp [hget]
  · -- `codeM`, the emission of the result
    obtain ⟨rfl, rfl⟩ := step_out (by rw [hc, h2]; rfl) h
    exact .inr ⟨_, .said t (c.get 2), rfl, rfl,
      ThreadAuto.reads_singleton.mpr (step_joined.mpr ⟨_, rfl, rfl⟩),
      .inl ⟨by simp [Ctl.next, hc], .inr (.inr (.inr ⟨by simp [Ctl.next, h2], t, _, rfl⟩))⟩,
      by simp [Next.child]⟩
  · -- `codeM`, past its end
    obtain ⟨rfl, rfl⟩ := step_none (by rw [hc]; simp [codeM]; omega) h
    exact .inr ⟨_, .said t v, rfl, rfl, .nil _, trivial, by simp [Next.child]⟩
  · -- `codeF`, the emission of register `0`
    obtain ⟨rfl, rfl⟩ := step_out (by rw [hc, h0]; rfl) h
    exact .inr ⟨_, .emitted, rfl, rfl,
      ThreadAuto.reads_singleton.mpr (step_fresh.mpr ⟨by rw [hr0], rfl⟩),
      .inr (.inl ⟨by simp [Ctl.next, hc], .inr ⟨by simp [Ctl.next], rfl⟩⟩), by simp [Next.child]⟩
  · rcases Nat.lt_or_ge c.pc 2 with hlt | hge
    · -- `codeF`, the store out of block 0
      obtain ⟨rfl, hx | ⟨e, rfl⟩⟩ := step_st (by rw [hc, (by omega : c.pc = 1)]; rfl) h
      · subst hx
        exact .inr ⟨_, .emitted, rfl, rfl, .nil _,
          .inr (.inl ⟨by simp [Ctl.next, hc], .inr ⟨by simp [Ctl.next], rfl⟩⟩),
          by simp [Next.child]⟩
      · exact .inl ⟨e, rfl, rfl, e, rfl⟩
    · -- `codeF`, past its end
      obtain ⟨rfl, rfl⟩ := step_none (by rw [hc]; simp [codeF]; omega) h
      exact .inr ⟨_, .emitted, rfl, rfl, .nil _, trivial, by simp [Next.child]⟩
  · rcases Nat.lt_or_ge c.pc 2 with hlt | hge
    · rcases (by omega : c.pc = 0 ∨ c.pc = 1) with h0 | h0
      · -- `codeC`, the store
        obtain ⟨rfl, hx | ⟨e, rfl⟩⟩ := step_st (by rw [hc, h0]; rfl) h
        · subst hx
          exact .inr ⟨_, .child, rfl, rfl, .nil _, .inr (.inr ⟨by simp [Ctl.next, hc], rfl⟩),
            by simp [Next.child]⟩
        · exact .inl ⟨e, rfl, rfl, e, rfl⟩
      · -- `codeC`, the load
        obtain ⟨rfl, ⟨v, hx⟩ | ⟨e, rfl⟩⟩ := step_ld (by rw [hc, h0]; rfl) h
        · subst hx
          exact .inr ⟨_, .child, rfl, rfl, .nil _,
            .inr (.inr ⟨by simp [Ctl.next, Ctl.set, hc], rfl⟩), by simp [Next.child]⟩
        · exact .inl ⟨e, rfl, rfl, e, rfl⟩
    · -- `codeC`, past its end
      obtain ⟨rfl, rfl⟩ := step_none (by rw [hc]; simp [codeC]; omega) h
      exact .inr ⟨_, .child, rfl, rfl, .nil _, trivial, by simp [Next.child]⟩

/-- **A join's wake-up that faults** is a fault of that join, whose event is the move's only one. -/
theorem resume_join_fault {k : Cfg TM TM Nat Ctl Nat} {i t : Tid} {th : Thr TM TM Nat Ctl Nat}
    {g : Nat → Ctl} {l' : List (Ev Nat Unit)} {f : Fault TErr} {k' : Cfg TM TM Nat Ctl Nat}
    (h : k.resume i th (.join t g) = some (.ret l' (.error f, k'))) :
    ∃ why, f = .join t why ∧ l' = [(i, .badJoin t why)] := by
  simp only [Cfg.resume] at h
  repeat' (first | split at h | simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq,
    Except.error.injEq] at h)
  all_goals first | (obtain ⟨rfl, rfl, -⟩ := h; exact ⟨_, rfl, rfl⟩) | simp_all

/-! ## The moves follow the invariant -/

/-- **The moves of the three codes follow the invariant**, faulting moves judged by
`Judge.ubAlways` with any filters: a step of a running thread by `step_pos`, the join move of the
main thread blocked on its child, and a faulting move where `Ends` places it, the error of a step
or a failed join. -/
theorem follows (keep drop : Ev Nat Unit → Bool) (po : POrc) :
    auto.Follows (Judge.ubAlways keep drop prog po) prog po Inv Ends where
  step := by
    intro k k' i th q l hth hv hm
    have hnt : th.next ≠ i := by
      show th.id.child th.kids ≠ i
      rw [Cfg.get_id hth]; exact Tid.child_ne_self _ _
    cases MoveOk.cases hm with
    | @step th₁ c l₁ nx s' hth₁ hst hr hf =>
      rw [hth] at hth₁; cases hth₁
      change InvS i th.kids th.status q at hv
      rw [hst] at hv
      rcases step_pos hv hnt hr with ⟨e, he, -⟩ | ⟨nx', q', hx, -, hrd, hinv, -⟩
      · cases he
      · cases hx
        refine ⟨q', by simpa [tagEv, tagMem, tagAccs, prog, Function.comp_def] using hrd,
          fun th' h' => ?_⟩
        rw [Cfg.get_after prog k hth, ite_eq_left rfl] at h'
        cases h'; exact hinv
    | @join th₁ u t f r hth₁ hst hu hus hj =>
      rw [hth] at hth₁; cases hth₁
      change InvS i th.kids th.status q at hv
      rw [hst] at hv
      obtain ⟨c, t', hc, hpc, hti, rfl, hw⟩ := hv
      cases hw
      refine ⟨.joined t, ThreadAuto.reads_singleton.mpr (step_spawned.mpr (.inl ⟨rfl, rfl⟩)),
        fun th' h' => ?_⟩
      rw [Cfg.get_wake k _ hth hu (Ne.symm hti), ite_eq_left rfl] at h'
      cases h'
      exact .inl ⟨by simp [Ctl.next, Ctl.set, hc],
        .inr (.inr (.inl ⟨by simp [Ctl.next, Ctl.set, hpc], t, rfl⟩))⟩
    | wake hth₁ hst =>
      rw [hth] at hth₁; cases hth₁
      change InvS i th.kids th.status q at hv
      rw [hst] at hv
      obtain ⟨_, _, _, _, _, _, ⟨⟩⟩ := hv
    | bar hth₁ hst =>
      rw [hth] at hth₁; cases hth₁
      change InvS i th.kids th.status q at hv
      rw [hst] at hv
      obtain ⟨_, _, _, _, _, _, ⟨⟩⟩ := hv
    | detach hth₁ hst =>
      rw [hth] at hth₁; cases hth₁
      change InvS i th.kids th.status q at hv
      rw [hst] at hv
      obtain ⟨_, _, _, _, _, _, ⟨⟩⟩ := hv
  spawn := by
    intro k k' i t th u q l hth hv hm ht hu
    have hid : th.id = i := Cfg.get_id hth
    have hti : t ≠ i := by rintro rfl; rw [hth] at ht; cases ht
    cases MoveOk.cases hm with
    | @step th₁ c l₁ nx s' hth₁ hst hr hf =>
      rw [hth] at hth₁; cases hth₁
      change InvS i th.kids th.status q at hv
      rw [hst] at hv
      rw [Cfg.get_after prog k hth, ite_eq_right hti, ht] at hu
      obtain ⟨rfl, hm'⟩ := Next.find?_child (by simpa using hu)
      have hnt : th.next ≠ i := by
        show th.id.child th.kids ≠ i
        rw [hid]; exact Tid.child_ne_self _ _
      rcases step_pos hv hnt hr with ⟨e, he, -⟩ | ⟨nx', q', hx, -, -, -, hkid⟩
      · cases he
      · cases hx
        obtain ⟨hus, hn⟩ := hkid u hm'
        refine ⟨.child, .inr (.inr ⟨?_, ?_, rfl⟩), ?_⟩
        · show th.id.child th.kids ≠ _
          exact Tid.child_ne_root _ _
        · show th.id.child th.kids ≠ Tid.root.child 0
          intro h
          exact hn (Tid.child_inj.mp h).2
        · change InvS _ u.kids u.status .child
          rw [hus]
          exact .inr (.inr ⟨rfl, rfl⟩)
    | @join th₁ u₀ t₀ f r hth₁ hst hu0 hus hj =>
      rw [hth] at hth₁; cases hth₁
      change InvS i th.kids th.status q at hv
      rw [hst] at hv
      obtain ⟨c, t', _, _, hti', rfl, hw⟩ := hv
      cases hw
      rw [Cfg.get_wake k _ hth hu0 (Ne.symm hti'), ite_eq_right hti] at hu
      by_cases htt : t = t₀
      · subst htt; rw [hu0] at ht; cases ht
      · rw [ite_eq_right htt, ht] at hu; cases hu
    | wake hth₁ hst =>
      rw [hth] at hth₁; cases hth₁
      change InvS i th.kids th.status q at hv
      rw [hst] at hv
      obtain ⟨_, _, _, _, _, _, ⟨⟩⟩ := hv
    | bar hth₁ hst =>
      rw [hth] at hth₁; cases hth₁
      change InvS i th.kids th.status q at hv
      rw [hst] at hv
      obtain ⟨_, _, _, _, _, _, ⟨⟩⟩ := hv
    | detach hth₁ hst =>
      rw [hth] at hth₁; cases hth₁
      change InvS i th.kids th.status q at hv
      rw [hst] at hv
      obtain ⟨_, _, _, _, _, _, ⟨⟩⟩ := hv
  fault := by
    intro k k' i th q f l' l'' hth hv he hj
    change InvS i th.kids th.status q at hv
    have hnil : l' = [] → l'' = [] := by
      rintro rfl
      rcases hj with rfl | rfl | ⟨-, rfl⟩ <;> rfl
    have hone : ∀ x, l' = [x] → l'' = [] ∨ l'' = [x] := by
      rintro x rfl
      rcases hj with rfl | rfl | ⟨-, rfl⟩
      · exact .inr rfl
      all_goals (simp only [List.filter_cons, List.filter_nil]; split <;> simp)
    unfold MoveFault move at he
    simp only [hth] at he
    cases hst : th.status with
    | done r => simp [hst] at he
    | run c =>
      rw [hst] at hv
      simp only [hst, Option.some.injEq] at he
      have hnt : th.next ≠ i := by
        show th.id.child th.kids ≠ i
        rw [Cfg.get_id hth]; exact Tid.child_ne_self _ _
      cases hr : (prog.step i c).run (po.thr i) (k.stateOf prog th) with
      | div s => rw [hr] at he; cases he
      | ret l₁ x =>
        rw [hr] at he
        obtain ⟨x, s'⟩ := x
        rcases step_pos hv hnt hr with ⟨e, rfl, rfl, hend⟩ | ⟨nx, q', rfl, hf, -, -, -⟩
        · simp only [Cfg.answerT, Cfg.answer, T.ret.injEq, Prod.mk.injEq, Except.error.injEq] at he
          obtain ⟨hl, rfl, -⟩ := he
          rw [hnil (by simp [← hl, tagEv, tagMem, tagAccs, prog])]
          exact ⟨q, .nil q, hend⟩
        · simp [Cfg.answerT, Cfg.answer, hf] at he
    | blocked w =>
      rw [hst] at hv
      simp only [hst] at he
      obtain ⟨c, t, -, -, -, rfl, rfl⟩ := hv
      obtain ⟨why, rfl, rfl⟩ := resume_join_fault he
      rcases hone _ rfl with rfl | rfl
      · exact ⟨.spawned t, .nil _, why, rfl⟩
      · exact ⟨.failed t why,
          ThreadAuto.reads_singleton.mpr (step_spawned.mpr (.inr ⟨why, rfl, rfl⟩)), rfl⟩

/-! ## Every judged log, from the run lemma -/

/-- **The start is at the invariant**: the main thread at the first instruction of `codeM`, one
creation counted, `[0]` at the first instruction of `codeF` with register `0` zero. -/
theorem init_inv :
    ∀ t th, k0.get t = some th → ∃ q₀, auto.init t q₀ ∧ Inv t th.own q₀ := by
  intro t th ht
  have hid := Cfg.get_id ht
  have hm := Cfg.get_mem ht
  simp only [k0, start, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl <;> simp [startId] at hid <;> subst hid
  · exact ⟨.main, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, .inl ⟨rfl, by decide, by decide, rfl⟩⟩⟩
  · exact ⟨.fresh, .inr (.inl ⟨rfl, rfl⟩), .inr (.inl ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩)⟩

/-- **The main thread's events in every judged log**, at every pool oracle, the faulting moves
judged by `Judge.ubAlways`: a prefix of the spawn of some `t`, the join of that `t` and one
emission, or the spawn of `t` and a failed join of it (`RunJ.accepts`). -/
theorem main_of_runJ (keep drop : Ev Nat Unit → Bool) (po : POrc) {L : List (Ev Nat Unit)}
    {As : List (Tid × Fault TErr)} (h : RunJ (Judge.ubAlways keep drop prog po) prog po k0 L As) :
    (∃ t v, L.filterMap (selThr .root) <+: [.spawn t, .join t, .ev v]) ∨
      ∃ t why, L.filterMap (selThr .root) = [.spawn t, .badJoin t why] := by
  rcases RunJ.accepts (Judge.ubAlways_sub keep drop prog po).ofThread (follows keep drop po)
    init_inv h .root with hn | ⟨q₀, q, hi, hr⟩
  · exact .inl ⟨.root, 0, by rw [hn]; exact List.nil_prefix⟩
  · rcases hi with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact main_of_reads hr
    · exact absurd h (by decide)
    · exact absurd rfl h

/-- **`[0]`'s events in every judged log**: a prefix of `[0]`. -/
theorem first_of_runJ (keep drop : Ev Nat Unit → Bool) (po : POrc) {L : List (Ev Nat Unit)}
    {As : List (Tid × Fault TErr)} (h : RunJ (Judge.ubAlways keep drop prog po) prog po k0 L As) :
    L.filterMap (selThr idF) <+: [.ev 0] := by
  rcases RunJ.accepts (Judge.ubAlways_sub keep drop prog po).ofThread (follows keep drop po)
    init_inv h idF with hn | ⟨q₀, q, hi, hr⟩
  · rw [hn]; exact List.nil_prefix
  · rcases hi with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨-, h, -⟩
    · exact absurd h (by decide)
    · rcases fresh_of_reads hr with ⟨hw, -⟩ | ⟨hw, -⟩ <;> rw [hw]
      · exact List.nil_prefix
      · exact List.prefix_refl _
    · exact absurd rfl h

/-- **Any other thread has no event in a judged log.** -/
theorem child_of_runJ (keep drop : Ev Nat Unit → Bool) (po : POrc) {L : List (Ev Nat Unit)}
    {As : List (Tid × Fault TErr)} (h : RunJ (Judge.ubAlways keep drop prog po) prog po k0 L As)
    {t : Tid} (h0 : t ≠ .root) (h1 : t ≠ idF) : L.filterMap (selThr t) = [] := by
  rcases RunJ.accepts (Judge.ubAlways_sub keep drop prog po).ofThread (follows keep drop po)
    init_inv h t with hn | ⟨q₀, q, hi, hr⟩
  · exact hn
  · rcases hi with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, rfl⟩
    · exact absurd h h0
    · exact absurd h h1
    · exact (child_of_reads hr).1

/-- **Where `[0]`'s fault happens**: a judged log in which a fault silenced `[0]` has all of `[0]`'s
events, `[0]`, and the fault is the error of its own step (`RunJ.ends_at`). -/
theorem fault_first_of_runJ (keep drop : Ev Nat Unit → Bool) (po : POrc) {L : List (Ev Nat Unit)}
    {As : List (Tid × Fault TErr)} (h : RunJ (Judge.ubAlways keep drop prog po) prog po k0 L As)
    {f : Fault TErr} (hf : (idF, f) ∈ As) :
    L.filterMap (selThr idF) = [.ev 0] ∧ ∃ e, f = .err e := by
  obtain ⟨q₀, q, hi, hr, he⟩ := RunJ.ends_at (Judge.ubAlways_sub keep drop prog po).ofThread
    (follows keep drop po) init_inv h hf
  rcases hi with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨-, h, -⟩
  · exact absurd h (by decide)
  · rcases fresh_of_reads hr with ⟨-, rfl⟩ | ⟨hw, rfl⟩
    · exact he.elim
    · exact ⟨hw, he⟩
  · exact absurd rfl h

/-- **Where the main thread's fault happens**: at its join of the thread `t` it spawned, a fault
of that join, after the spawn and with the failed join's event or without it. -/
theorem fault_main_of_runJ (keep drop : Ev Nat Unit → Bool) (po : POrc) {L : List (Ev Nat Unit)}
    {As : List (Tid × Fault TErr)} (h : RunJ (Judge.ubAlways keep drop prog po) prog po k0 L As)
    {f : Fault TErr} (hf : (.root, f) ∈ As) :
    ∃ t why, f = .join t why ∧ (L.filterMap (selThr .root) = [.spawn t] ∨
      L.filterMap (selThr .root) = [.spawn t, .badJoin t why]) := by
  obtain ⟨q₀, q, hi, hr, he⟩ := RunJ.ends_at (Judge.ubAlways_sub keep drop prog po).ofThread
    (follows keep drop po) init_inv h hf
  rcases hi with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact main_ends hr he
  · exact absurd h (by decide)
  · exact absurd rfl h

end FVM.Tests.Concurrency.Pool.Automaton.Silenced
