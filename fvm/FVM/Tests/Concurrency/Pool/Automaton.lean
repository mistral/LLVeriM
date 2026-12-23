import FVM.Libraries.Concurrency.Pool.Automaton
import FVM.Tests.Concurrency.Pool.Toy

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Automaton`: a spin loop's shape on the toy

Two threads of the toy language (`FVM.Tests.Concurrency.Pool.Toy`), started by `start`: the main
thread stores `5` at cell `1`, then the flag `1` at cell `0` (`codeA`); the other, `[0]`, emits
register `0` (zero), spins until the flag is set (`wait 0`: one load per step, no event), loads cell
`1` into register `2` and emits it twice (`codeB`).

**Its shape** (`shape`): an automaton with data whose state counts the emissions read and keeps the
value the second one bound. Thread `[0]`'s events are a prefix of `[0, v, v]` for some `v`
(`prefix_of_accepts`), the value `v` free: nothing per thread says what the load reads. The run
lemma (`RunJ.accepts`) gives it for every log of a run with silenced threads, at every pool oracle,
its faulting moves judged by `Judge.ubAlways` (`shape_of_runJ`). A log may stop inside the spin
loop: a run that schedules `[0]` alone emits `0` and spins (`#guard` below), and its events are read
too, as the log of a run. Its faults are placed too (`fault_of_runJ`, through `RunJ.ends_at`): only
a store, the spin or the load can fault, so a thread a fault silenced emitted at most the first `0`.
No run of this start faults, as every cell the codes touch exists: a run that does is tested in
`FVM.Tests.Concurrency.Pool.Automaton.Silenced`.

**Facts about any automaton**, on an automaton over labels that counts even numbers (`evens`): a
property every step keeps (`fst_le_of_reads`, through `ThreadAuto.Reads.inv`), a word read within
a property (`evens_reads`, `ThreadAuto.Reads.of_inv`), a reading split at an event (`evens_split`,
`ThreadAuto.Reads.split`), and the labels of a thread's events read through a partial map, a spawn
read in place (`ThreadAuto.comap`, `ThreadAuto.accepts_comap`).

The invariant the moves follow (`Inv`, `follows`) places each control of the two codes at a state of
the automaton; a finished thread is at any state, and no thread of these codes blocks or spawns.
-/

namespace FVM.Tests.Concurrency.Pool.Automaton

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy FVM.Tests.Concurrency.Pool.Toy

/-- The main thread: store `5` at cell `1`, then the flag `1` at cell `0`. -/
def codeA : List Ins := [.st 1 5, .st 0 1]

/-- Thread `[0]`: emit register `0`, spin until the flag is set, load cell `1` into register `2`,
emit it twice. -/
def codeB : List Ins := [.out 0, .wait 0, .ld 2 1, .out 2, .out 2]

/-- The start: the main thread at `codeA`, thread `[0]` at `codeB`. -/
abbrev k0 : Cfg TM TM Nat Ctl Nat := start [codeA, codeB]

-- Thread `[0]`, alone, emits `0` and then spins: the run stops inside the loop after any number
-- of moves.
#guard (runTrace 6 [1, 1, 1, 1, 1, 1] k0).filterMap (selThr (Tid.root.child 0)) = [.ev 0]

-- Both threads to their end: `[0]` emits `0`, then `5` twice.
#guard (runTrace 20 [1, 0, 0] k0).filterMap (selThr (Tid.root.child 0)) = [.ev 0, .ev 5, .ev 5]

/-! ## The shape -/

/-- **The shape**, an automaton with data: state `(n, v)` after `n` emissions, `v` the value the
second bound. The first emission is `0`; the second binds its value; the third repeats it. -/
def shape : ThreadAuto (PoolEv Nat Unit) (Nat × Nat) where
  init _ q := q = (0, 0)
  step q a q' := ∃ v, a = .ev v ∧
    ((q.1 = 0 ∧ v = 0 ∧ q' = (1, 0)) ∨ (q.1 = 1 ∧ q' = (2, v)) ∨
      (q.1 = 2 ∧ v = q.2 ∧ q' = (3, q.2)))

/-- **What the shape reads from its start is a prefix of `[0, v, v]`**, for some `v`. -/
theorem prefix_of_reads {w : List (PoolEv Nat Unit)} {q : Nat × Nat} (h : shape.Reads (0, 0) w q) :
    ∃ v, w <+: [.ev 0, .ev v, .ev v] := by
  rcases h with _ | ⟨⟨v₁, rfl, h₁⟩, h⟩
  · exact ⟨0, List.nil_prefix⟩
  rcases h₁ with ⟨-, rfl, rfl⟩ | ⟨hq, -⟩ | ⟨hq, -⟩
  rotate_left
  · simp at hq
  · simp at hq
  rcases h with _ | ⟨⟨v₂, rfl, h₂⟩, h⟩
  · exact ⟨0, by simp⟩
  rcases h₂ with ⟨hq, -⟩ | ⟨-, rfl⟩ | ⟨hq, -⟩
  rotate_right
  · simp at hq
  · simp at hq
  rcases h with _ | ⟨⟨v₃, rfl, h₃⟩, h⟩
  · exact ⟨v₂, by simp⟩
  rcases h₃ with ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨-, rfl, rfl⟩
  · simp at hq
  · simp at hq
  rcases h with _ | ⟨⟨v₄, rfl, h₄⟩, h⟩
  · exact ⟨_, List.prefix_refl _⟩
  rcases h₄ with ⟨hq, -⟩ | ⟨hq, -⟩ | ⟨hq, -⟩ <;> simp at hq

/-- **The same, from a thread's events read**. -/
theorem prefix_of_accepts {t : Tid} {w : List (PoolEv Nat Unit)} (h : shape.Accepts t w) :
    ∃ v, w <+: [.ev 0, .ev v, .ev v] := by
  obtain ⟨q₀, q, rfl, hr⟩ := h
  exact prefix_of_reads hr

/-- **Reading moves the count forward**: a property every step keeps (`ThreadAuto.Reads.inv`). -/
theorem fst_le_of_reads {q q' : Nat × Nat} {w : List (PoolEv Nat Unit)} (h : shape.Reads q w q') :
    q.1 ≤ q'.1 := by
  refine h.inv (P := fun r => q.1 ≤ r.1) (fun r a r' hs hr => ?_) (Nat.le_refl _)
  obtain ⟨v, -, h⟩ := hs
  rcases h with ⟨h0, -, rfl⟩ | ⟨h1, rfl⟩ | ⟨h2, -, rfl⟩ <;> simp only <;> omega

/-- **What the shape reads from its start to a count of at most one is a prefix of `[0]`.** -/
theorem prefix_one_of_reads {w : List (PoolEv Nat Unit)} {q : Nat × Nat}
    (h : shape.Reads (0, 0) w q) (hq : q.1 ≤ 1) : w <+: [.ev 0] := by
  rcases h with _ | ⟨⟨v₁, rfl, h₁⟩, h⟩
  · exact List.nil_prefix
  rcases h₁ with ⟨-, rfl, rfl⟩ | ⟨hq', -⟩ | ⟨hq', -⟩
  rotate_left
  · simp at hq'
  · simp at hq'
  rcases h with _ | ⟨⟨v₂, rfl, h₂⟩, h⟩
  · exact List.prefix_refl _
  rcases h₂ with ⟨hq', -⟩ | ⟨-, rfl⟩ | ⟨hq', -⟩
  rotate_right
  · simp at hq'
  · simp at hq'
  have := fst_le_of_reads h
  simp only at this
  omega

/-! ## The invariant -/

/-- **Where the reading of a thread at control `c` stands**: at the start throughout `codeA`; along
`codeB`, at the start before the first emission (register `0` still zero), after it until the
second, at the value of register `2` after the second, and done after the third. -/
def pos (c : Ctl) (q : Nat × Nat) : Prop :=
  (c.code = codeA ∧ q = (0, 0)) ∨
    (c.code = codeB ∧ ((c.pc = 0 ∧ c.get 0 = 0 ∧ q = (0, 0)) ∨
      ((c.pc = 1 ∨ c.pc = 2 ∨ c.pc = 3) ∧ q = (1, 0)) ∨ (c.pc = 4 ∧ q = (2, c.get 2)) ∨
      (5 ≤ c.pc ∧ q.1 = 3)))

/-- **The invariant on a status**: a running thread's control at its place (`pos`); a finished
thread anywhere; no thread blocked. -/
def InvS (st : Status TM Ctl Nat) (q : Nat × Nat) : Prop :=
  match st with
  | .run c => pos c q
  | .done _ => True
  | .blocked _ => False

/-- **The invariant**, on a thread's status alone. -/
def Inv (_ : Tid) (th : Thr TM TM Nat Ctl Nat) (q : Nat × Nat) : Prop := InvS th.status q

/-! ## A toy step at the instructions of the two codes -/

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

theorem step_wait {i : Tid} {c : Ctl} {o : Orc} {s s' : TM} {l : List Nat}
    {x : Except TErr (Next TM TM Ctl Nat)} {y : Nat} (h0 : c.code[c.pc]? = some (.wait y))
    (h : (step i c).run o s = .ret l (x, s')) :
    l = [] ∧ (x = .ok (.cont c) ∨ x = .ok (.cont c.next) ∨ ∃ e, x = .error e) := by
  simp only [step, h0, acc, SemM.run_bind, run_memOp, T.ret_bind] at h
  split at h <;> simp only [SemM.run_pure, T.pure_eq, T.prepend_ret, List.append_nil, T.ret.injEq,
    Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, -⟩ := h <;>
    first | (simp; done) | (split <;> simp)

/-- **A step of a thread placed by `pos`**: it emits what the shape reads from its state, and
either ends in an error having emitted nothing, at most one emission in, or goes on at a control
placed at the state after, or finishes; it never spawns, blocks or joins. -/
theorem step_pos {i : Tid} {c : Ctl} {q : Nat × Nat} (hp : pos c q) {o : Orc} {s s' : TM}
    {l : List Nat} {x : Except TErr (Next TM TM Ctl Nat)}
    (h : (step i c).run o s = .ret l (x, s')) :
    (∃ e, x = .error e ∧ l = [] ∧ q.1 ≤ 1) ∨
      ∃ q', shape.Reads q (l.map PoolEv.ev) q' ∧
        ((∃ c', x = .ok (.cont c') ∧ pos c' q') ∨ ∃ r, x = .ok (.done r)) := by
  rcases hp with ⟨hc, rfl⟩ | ⟨hc, ⟨h0, hr0, rfl⟩ | ⟨hpc, rfl⟩ | ⟨h4, rfl⟩ | ⟨h5, hq⟩⟩
  · -- `codeA`: two stores, then the end
    rcases Nat.lt_or_ge c.pc 2 with hlt | hge
    · have : ∃ y v, c.code[c.pc]? = some (.st y v) := by
        rw [hc]; rcases (by omega : c.pc = 0 ∨ c.pc = 1) with h | h <;> simp [h, codeA]
      obtain ⟨y, v, h0⟩ := this
      obtain ⟨rfl, hx | ⟨e, rfl⟩⟩ := step_st h0 h
      · exact .inr ⟨(0, 0), .nil _, .inl ⟨c.next, hx, .inl ⟨by simp [Ctl.next, hc], rfl⟩⟩⟩
      · exact .inl ⟨e, rfl, rfl, by decide⟩
    · have h0 : c.code[c.pc]? = none := by rw [hc]; simp [codeA]; omega
      obtain ⟨rfl, rfl⟩ := step_none h0 h
      exact .inr ⟨(0, 0), .nil _, .inr ⟨_, rfl⟩⟩
  · -- `codeB` at `out 0`, register `0` zero
    obtain ⟨rfl, rfl⟩ := step_out (by rw [hc, h0]; rfl) h
    refine .inr ⟨(1, 0), ?_, .inl ⟨c.next, rfl, .inr ⟨by simp [Ctl.next, hc], .inr (.inl
      ⟨.inl (by simp [Ctl.next, h0]), rfl⟩)⟩⟩⟩
    rw [hr0]
    exact ThreadAuto.reads_singleton.mpr ⟨0, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  · rcases hpc with h1 | h2 | h3
    · -- the spin
      obtain ⟨rfl, hx | hx | ⟨e, rfl⟩⟩ := step_wait (by rw [hc, h1]; rfl) h
      · exact .inr ⟨(1, 0), .nil _, .inl ⟨c, hx, .inr ⟨hc, .inr (.inl ⟨.inl h1, rfl⟩)⟩⟩⟩
      · exact .inr ⟨(1, 0), .nil _, .inl ⟨c.next, hx, .inr ⟨by simp [Ctl.next, hc], .inr (.inl
          ⟨.inr (.inl (by simp [Ctl.next, h1])), rfl⟩)⟩⟩⟩
      · exact .inl ⟨e, rfl, rfl, by decide⟩
    · -- the load
      obtain ⟨rfl, ⟨v, hx⟩ | ⟨e, rfl⟩⟩ := step_ld (by rw [hc, h2]; rfl) h
      · exact .inr ⟨(1, 0), .nil _, .inl ⟨_, hx, .inr ⟨by simp [Ctl.next, Ctl.set, hc], .inr (.inl
          ⟨.inr (.inr (by simp [Ctl.next, Ctl.set, h2])), rfl⟩)⟩⟩⟩
      · exact .inl ⟨e, rfl, rfl, by decide⟩
    · -- the first emission of register `2`
      obtain ⟨rfl, rfl⟩ := step_out (by rw [hc, h3]; rfl) h
      refine .inr ⟨(2, c.get 2), ThreadAuto.reads_singleton.mpr ⟨_, rfl, .inr (.inl ⟨rfl, rfl⟩)⟩,
        .inl ⟨c.next, rfl, .inr ⟨by simp [Ctl.next, hc], .inr (.inr (.inl ⟨by simp [Ctl.next, h3],
        rfl⟩))⟩⟩⟩
  · -- the second emission of register `2`
    obtain ⟨rfl, rfl⟩ := step_out (by rw [hc, h4]; rfl) h
    refine .inr ⟨(3, c.get 2), ThreadAuto.reads_singleton.mpr ⟨_, rfl, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩,
      .inl ⟨c.next, rfl, .inr ⟨by simp [Ctl.next, hc], .inr (.inr (.inr ⟨by simp [Ctl.next, h4],
      rfl⟩))⟩⟩⟩
  · -- past the end
    have h0 : c.code[c.pc]? = none := by rw [hc]; simp [codeB]; omega
    obtain ⟨rfl, rfl⟩ := step_none h0 h
    exact .inr ⟨q, .nil _, .inr ⟨_, rfl⟩⟩

/-! ## The moves follow the invariant -/

/-- **The moves of the two codes follow the invariant**, faulting moves judged by `Judge.ubAlways`
with any filters. -/
theorem follows (keep drop : Ev Nat Unit → Bool) (po : POrc) :
    shape.Follows (Judge.ubAlways keep drop prog po) prog po Inv (fun _ _ q => q.1 ≤ 1) where
  step := by
    intro k k' i th q l hth hv hm
    cases MoveOk.cases hm with
    | @step th₁ c l₁ nx s' hth₁ hst hr hf =>
      rw [hth] at hth₁; cases hth₁
      change InvS th.status q at hv
      rw [hst] at hv
      rcases step_pos hv hr with ⟨e, he, -⟩ | ⟨q', hrd, ⟨c', hx, hp⟩ | ⟨r, hx⟩⟩
      · cases he
      · cases hx
        refine ⟨q', by simpa [tagEv, tagMem, tagAccs, prog, Next.evs, Function.comp_def] using hrd,
          fun th' h' => ?_⟩
        rw [Cfg.get_after prog k hth, ite_eq_left rfl] at h'
        cases h'; exact hp
      · cases hx
        refine ⟨q', by simpa [tagEv, tagMem, tagAccs, prog, Next.evs, Function.comp_def] using hrd,
          fun th' h' => ?_⟩
        rw [Cfg.get_after prog k hth, ite_eq_left rfl] at h'
        cases h'; trivial
    | join hth₁ hst =>
      rw [hth] at hth₁; cases hth₁; change InvS th.status q at hv; rw [hst] at hv; exact hv.elim
    | wake hth₁ hst =>
      rw [hth] at hth₁; cases hth₁; change InvS th.status q at hv; rw [hst] at hv; exact hv.elim
    | bar hth₁ hst =>
      rw [hth] at hth₁; cases hth₁; change InvS th.status q at hv; rw [hst] at hv; exact hv.elim
    | detach hth₁ hst =>
      rw [hth] at hth₁; cases hth₁; change InvS th.status q at hv; rw [hst] at hv; exact hv.elim
  spawn := by
    intro k k' i t th u q l hth hv hm ht hu
    exfalso
    cases MoveOk.cases hm with
    | @step th₁ c l₁ nx s' hth₁ hst hr hf =>
      rw [hth] at hth₁; cases hth₁
      change InvS th.status q at hv
      rw [hst] at hv
      have hti : t ≠ i := by rintro rfl; rw [hth] at ht; cases ht
      rw [Cfg.get_after prog k hth, ite_eq_right hti, ht] at hu
      obtain ⟨-, hm'⟩ := Next.find?_child (by simpa using hu)
      rcases step_pos hv hr with ⟨e, he, -⟩ | ⟨q', -, ⟨c', hx, -⟩ | ⟨r, hx⟩⟩
      · cases he
      · cases hx; simp [Next.child] at hm'
      · cases hx; simp [Next.child] at hm'
    | join hth₁ hst =>
      rw [hth] at hth₁; cases hth₁; change InvS th.status q at hv; rw [hst] at hv; exact hv.elim
    | wake hth₁ hst =>
      rw [hth] at hth₁; cases hth₁; change InvS th.status q at hv; rw [hst] at hv; exact hv.elim
    | bar hth₁ hst =>
      rw [hth] at hth₁; cases hth₁; change InvS th.status q at hv; rw [hst] at hv; exact hv.elim
    | detach hth₁ hst =>
      rw [hth] at hth₁; cases hth₁; change InvS th.status q at hv; rw [hst] at hv; exact hv.elim
  fault := by
    intro k k' i th q f l' l'' hth hv he hj
    have hnil : l' = [] ∧ q.1 ≤ 1 := by
      unfold MoveFault move at he
      simp only [hth] at he
      cases hst : th.status with
      | done r => simp [hst] at he
      | blocked w => change InvS th.status q at hv; rw [hst] at hv; exact hv.elim
      | run c =>
        change InvS th.status q at hv
        rw [hst] at hv
        simp only [hst, Option.some.injEq] at he
        cases hr : (prog.step i c).run (po.thr i) (k.stateOf prog th) with
        | div s => rw [hr] at he; cases he
        | ret l₁ x =>
          rw [hr] at he
          obtain ⟨x, s'⟩ := x
          rcases step_pos hv hr with ⟨e, rfl, rfl, hq⟩ | ⟨q', -, ⟨c', rfl, -⟩ | ⟨r, rfl⟩⟩
          · simp only [Cfg.answerT, Cfg.answer, T.ret.injEq] at he
            exact ⟨by simp [← he.1, tagEv, tagMem, tagAccs, prog], hq⟩
          · simp [Cfg.answerT, Cfg.answer, Next.fault] at he
          · simp [Cfg.answerT, Cfg.answer, Next.fault] at he
    obtain ⟨rfl, hq⟩ := hnil
    have : l'' = [] := List.eq_nil_iff_forall_not_mem.mpr fun e hm =>
      by cases Judge.ubAlways_sub keep drop prog po _ _ _ _ _ hj e hm
    subst this
    exact ⟨q, .nil q, hq⟩

/-! ## The shape of every judged log -/

/-- **The start is at the invariant**: the main thread at `codeA`, `[0]` at the first
instruction of `codeB` with register `0` zero. -/
theorem init_inv :
    ∀ t th, k0.get t = some th → ∃ q₀, shape.init t q₀ ∧ Inv t th.own q₀ := by
  intro t th ht
  have hm := Cfg.get_mem ht
  simp only [k0, start, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨(0, 0), rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨(0, 0), rfl, .inr ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩⟩

/-- **Every thread's events in every judged log are read by the shape**, at every pool oracle,
the faulting moves judged by `Judge.ubAlways`: the run lemma, from the invariant at the start. -/
theorem shape_of_runJ (keep drop : Ev Nat Unit → Bool) (po : POrc) {L : List (Ev Nat Unit)}
    {As : List (Tid × Fault TErr)} (h : RunJ (Judge.ubAlways keep drop prog po) prog po k0 L As)
    (t : Tid) : ∃ v, L.filterMap (selThr t) <+: [.ev 0, .ev v, .ev v] := by
  have hJ := (Judge.ubAlways_sub keep drop prog po).ofThread (p := prog) (po := po)
  rcases RunJ.accepts hJ (follows keep drop po) init_inv h t with hn | ha
  · exact ⟨0, by rw [hn]; exact List.nil_prefix⟩
  · exact prefix_of_accepts ha

/-- **Where the faults happen**: a thread a fault silenced emitted at most the first `0`, since
only the stores, the spin and the load can fault (`RunJ.ends_at`). -/
theorem fault_of_runJ (keep drop : Ev Nat Unit → Bool) (po : POrc) {L : List (Ev Nat Unit)}
    {As : List (Tid × Fault TErr)} (h : RunJ (Judge.ubAlways keep drop prog po) prog po k0 L As)
    {i : Tid} {f : Fault TErr} (hf : (i, f) ∈ As) : L.filterMap (selThr i) <+: [.ev 0] := by
  have hJ := (Judge.ubAlways_sub keep drop prog po).ofThread (p := prog) (po := po)
  obtain ⟨q₀, q, rfl, hr, hq⟩ := RunJ.ends_at hJ (follows keep drop po) init_inv h hf
  exact prefix_one_of_reads hr hq

/-! ## Facts about any automaton -/

/-- **An automaton over labels**: it reads even numbers only, and counts them. -/
def evens : ThreadAuto Nat Nat where
  init _ q := q = 0
  step q a q' := a % 2 = 0 ∧ q' = q + 1

/-- **A word of even numbers is read**, step by step within the property that holds of every state
(`ThreadAuto.Reads.of_inv`). -/
theorem evens_reads {w : List Nat} (hw : ∀ a ∈ w, a % 2 = 0) : ∃ q, evens.Reads 0 w q := by
  obtain ⟨q, hr, -⟩ := ThreadAuto.Reads.of_inv (A := evens) (P := fun _ => True) (q := 0)
    (fun q _ a ha => ⟨q + 1, ⟨hw a ha, rfl⟩, trivial⟩) trivial
  exact ⟨q, hr⟩

/-- **A reading of `[0, 2, 4]` split at `2`** (`ThreadAuto.Reads.split`). -/
theorem evens_split {q : Nat} (h : evens.Reads 0 [0, 2, 4] q) :
    ∃ q₁ q₂, evens.Reads 0 [0] q₁ ∧ evens.step q₁ 2 q₂ ∧ evens.Reads q₂ [4] q :=
  h.split (j := 1) (a := 2) rfl

/-- The label of a toy thread's event: the value of an emission; no label for any other event. -/
def evOf : PoolEv Nat Unit → Option Nat
  | .ev v => some v
  | _ => none

/-- **The labels of a thread's events, read through `evOf`**: a spawn between two emissions is read
in place (`ThreadAuto.comap`, `ThreadAuto.accepts_comap`). -/
example (t : Tid) : (evens.comap evOf).Accepts t [.ev 0, .spawn t, .ev 2] :=
  ThreadAuto.accepts_comap.mpr ⟨0, 2, rfl, .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil 2))⟩

-- An odd emission is not read: the lifted automaton gets stuck on it.
example (t : Tid) : ¬ (evens.comap evOf).Accepts t [.ev 1] := by
  rintro ⟨q₀, q, -, h⟩
  cases ThreadAuto.reads_comap.mp h with
  | cons hs _ => exact absurd hs.1 (by decide)

end FVM.Tests.Concurrency.Pool.Automaton
