import FVM.Libraries.Concurrency.Pool.Births
import FVM.Tests.Concurrency.Pool.Toy

/-!
# Tests of `FVM.Libraries.Concurrency.Pool.Births`: one child per tag on the toy

One thread of the toy language (`FVM.Tests.Concurrency.Pool.Toy`), the main thread at `codeM`: it
spawns a thread at `outs 1` (one emission), then one at `outs 2` (two emissions), and ends.

**The tags** (`tagA`, `tagB`): an automaton whose state holds the thread's tag (`start`, the
emissions its code makes; `0` for the main thread), the emissions read so far, and the children it
tagged: its first spawn gives its child tag `1`, its second tag `2`, and only a thread of tag `0`
spawns. A thread's events read from a start of tag `n > 0` are at most `n` emissions
(`len_le_of_reads`).

Read one thread at a time (`RunJ.accepts`), nothing ties a child's tag to its parent's spawns:
every child could start at tag `2`. Through births (`RunJ.births`, `follows`), each child's tag
is the one its parent gave it, so **at most one created thread emits twice** (`twice_once`): its
tag is `2`, its parent has tag `0`, hence is the main thread, which gives tag `2` once.
-/

namespace FVM.Tests.Concurrency.Pool.Births

open FVM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy FVM.Tests.Concurrency.Pool.Toy

/-- A child's code: `n` emissions of register `0`. -/
def outs (n : Nat) : List Ins := List.replicate n (.out 0)

/-- The main thread: spawn a thread at `outs 1`, then one at `outs 2`. -/
def codeM : List Ins := [.spawn 0 (outs 1), .spawn 1 (outs 2)]

/-- The start: the main thread alone. -/
abbrev k0 : Cfg TM TM Nat Ctl Nat := start [codeM]

-- The main thread spawns `[0]` and `[1]`; `[1]` emits twice, `[0]` once.
#guard (runTrace 20 [0, 0, 2, 2, 1] k0).filterMap (selThr (Tid.root.child 1)) = [.ev 0, .ev 0]
#guard (runTrace 20 [0, 0, 2, 2, 1] k0).filterMap (selThr (Tid.root.child 0)) = [.ev 0]

/-! ## The tags -/

/-- **A thread's reading**: its tag (`start`: the emissions its code makes, `0` for the main
thread), the emissions read so far, and the children it gave tags `1` and `2`. -/
structure St where
  start : Nat
  outs : Nat := 0
  c1 : Option Tid := none
  c2 : Option Tid := none

instance : Nonempty St := ⟨{ start := 0 }⟩

/-- **The tags**: a thread starts with no emission read and no child tagged; it reads an emission
while it has read fewer than its tag; a thread of tag `0` reads its first spawn by tagging the
child `1`, its second by tagging it `2`. -/
def tagA : ThreadAuto (PoolEv Nat Unit) St where
  init _ q := q.outs = 0 ∧ q.c1 = none ∧ q.c2 = none
  step q a q' :=
    (∃ v, a = .ev v ∧ q.outs < q.start ∧ q' = { q with outs := q.outs + 1 }) ∨
    (∃ t kd, a = .spawn t kd ∧ q.start = 0 ∧ q.c1 = none ∧ q.c2 = none ∧
      q' = { q with c1 := some t }) ∨
    (∃ t kd, a = .spawn t kd ∧ q.start = 0 ∧ q.c1 ≠ none ∧ q.c2 = none ∧
      q' = { q with c2 := some t })

/-- **The births**: a parent gave `t` the tag of the spawn that recorded it; a start carries its
tag. -/
def tagB : tagA.Births Nat where
  give q t := if q.c1 = some t then some 1 else if q.c2 = some t then some 2 else none
  tag q := some q.start
  keep := by
    intro q q' a hs t c h
    rcases hs with ⟨v, -, -, rfl⟩ | ⟨u, kd, -, -, h1, h2, rfl⟩ | ⟨u, kd, -, -, h1, h2, rfl⟩
    · exact h
    · simp [h1, h2] at h
    · by_cases hc : q.c1 = some t
      · simpa [hc] using h
      · simp [hc, h2] at h

theorem give_some {q : St} {t : Tid} {c : Nat} (h : tagB.give q t = some c) :
    (c = 1 ∧ q.c1 = some t) ∨ (c = 2 ∧ q.c1 ≠ some t ∧ q.c2 = some t) := by
  simp only [tagB] at h
  split at h
  · cases h; exact .inl ⟨rfl, by assumption⟩
  · split at h
    · cases h; exact .inr ⟨rfl, by assumption, by assumption⟩
    · cases h

theorem step_start {q q' : St} {a : PoolEv Nat Unit} (h : tagA.step q a q') :
    q'.start = q.start := by
  rcases h with ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩ | ⟨-, -, -, -, -, -, rfl⟩ <;> rfl

/-- **A reading from a tag `n > 0` reads at most `n` emissions, and nothing else.** -/
theorem len_le_of_reads {q q' : St} {w : List (PoolEv Nat Unit)} (h : tagA.Reads q w q')
    (hs : 0 < q.start) (ho : q.outs ≤ q.start) : q.outs + w.length ≤ q.start := by
  induction h with
  | nil => simpa using ho
  | cons hs' _ ih =>
    rcases hs' with ⟨-, -, hlt, rfl⟩ | ⟨-, -, -, h0, -⟩ | ⟨-, -, -, h0, -⟩
    · have := ih hs (by simp; omega); simp at this ⊢; omega
    · omega
    · omega

/-- **A tag given along a reading was given at its start, or by a spawn of a thread of tag `0`.** -/
theorem give_of_reads {q q' : St} {w : List (PoolEv Nat Unit)} (h : tagA.Reads q w q') {t : Tid}
    {c : Nat} (hc : tagB.give q' t = some c) : tagB.give q t = some c ∨ q.start = 0 := by
  induction h with
  | nil => exact .inl hc
  | cons hs _ ih =>
    rcases ih hc with h | h
    · rcases hs with ⟨-, -, -, rfl⟩ | ⟨-, -, -, h0, -⟩ | ⟨-, -, -, h0, -⟩
      · exact .inl h
      · exact .inr h0
      · exact .inr h0
    · exact .inr (by rw [← step_start hs]; exact h)

/-! ## The invariant -/

/-- **The main thread's place**: tag `0`, no emission; before its first spawn nothing tagged and
no child; between the two, its first child tagged `1` and one child; then the end. -/
def posM (id : Tid) (kids : Nat) (c : Ctl) (q : St) : Prop :=
  c.code = codeM ∧ q.start = 0 ∧ q.outs = 0 ∧
    ((c.pc = 0 ∧ q.c1 = none ∧ q.c2 = none ∧ kids = 0) ∨
      (c.pc = 1 ∧ q.c1 = some (id.child 0) ∧ q.c2 = none ∧ kids = 1) ∨ 2 ≤ c.pc)

/-- **A child's place**: tag `1` or `2`, at its code, one emission read per instruction passed,
nothing tagged. -/
def posC (c : Ctl) (q : St) : Prop :=
  (q.start = 1 ∨ q.start = 2) ∧ c.code = outs q.start ∧ q.outs = c.pc ∧ c.pc ≤ q.start ∧
    q.c1 = none ∧ q.c2 = none

/-- **The invariant on a thread's id, count of creations and status**: a running thread at its
place; a finished thread anywhere; no thread blocked. -/
def InvT (id : Tid) (kids : Nat) (st : Status TM Ctl Nat) (q : St) : Prop :=
  match st with
  | .run c => posM id kids c q ∨ posC c q
  | .done _ => True
  | .blocked _ => False

/-- **The invariant**, on a thread's own part. -/
def Inv (_ : Tid) (th : Thr TM TM Nat Ctl Nat) (q : St) : Prop := InvT th.id th.kids th.status q

/-! ## A toy step at the instructions of the codes -/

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

theorem step_spawn {i : Tid} {c : Ctl} {o : Orc} {s s' : TM} {l : List Nat}
    {x : Except TErr (Next TM TM Ctl Nat)} {r : Nat} {code : List Ins}
    (h0 : c.code[c.pc]? = some (.spawn r code)) (h : (step i c).run o s = .ret l (x, s')) :
    l = [] ∧ x = .ok (.spawn { code } s fun n => c.next.set r n.enc) ∧ s' = s := by
  have hget : (get : SemM TErr TM Nat TM).run o s = .ret [] (.ok s, s) := rfl
  simp only [step, h0, SemM.run_bind, hget, T.ret_bind, SemM.run_pure, T.prepend_ret,
    T.ret.injEq, Prod.mk.injEq] at h
  exact ⟨by simpa using h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- **A step of a thread at its place**: it ends without an error and without blocking, its events
(its emissions, then its spawn's) are read from its state, it goes on at its place after, and the
thread it spawns, if any, starts at its place, at the tag the parent's state after gives it. -/
theorem step_pos {i id : Tid} {kids : Nat} {c : Ctl} {q : St} (hp : posM id kids c q ∨ posC c q)
    {o : Orc} {s s' : TM} {l : List Nat} {x : Except TErr (Next TM TM Ctl Nat)}
    (h : (step i c).run o s = .ret l (x, s')) :
    ∃ nx, x = .ok nx ∧ (∀ w, nx ≠ .block w) ∧ ∃ q',
      tagA.Reads q (l.map PoolEv.ev ++ (nx.evs (E := Nat) (M := Unit) i (id.child kids)).map
        Prod.snd) q' ∧
      InvT id (nx.kids kids) (nx.status (id.child kids)) q' ∧
      ∀ u ∈ nx.child (E := Nat) (id.child kids), ∃ q₀ n, tagA.init u.id q₀ ∧
        InvT u.id u.kids u.status q₀ ∧ tagB.give q' u.id = some n ∧ tagB.tag q₀ = some n := by
  rcases hp with ⟨hc, h0, hq0, ⟨hpc, h1, h2, rfl⟩ | ⟨hpc, h1, h2, rfl⟩ | hpc⟩ |
    ⟨hs, hc, hq, hle, h1, h2⟩
  · -- the first spawn
    obtain ⟨rfl, rfl, rfl⟩ := step_spawn (by rw [hc, hpc]; rfl) h
    refine ⟨_, rfl, (fun w hw => nomatch hw), { q with c1 := some (id.child 0) }, ?_, ?_, ?_⟩
    · exact ThreadAuto.reads_singleton.mpr (.inr (.inl ⟨_, _, rfl, h0, h1, h2, rfl⟩))
    · exact .inl ⟨by simp [Ctl.next, Ctl.set, hc], h0, hq0, .inr (.inl
        ⟨by simp [Ctl.next, Ctl.set, hpc], rfl, h2, rfl⟩)⟩
    · intro u hu
      simp only [Next.child, List.mem_singleton] at hu
      subst hu
      refine ⟨{ start := 1 }, 1, ⟨rfl, rfl, rfl⟩, .inr ⟨.inl rfl, rfl, rfl, by simp, rfl, rfl⟩,
        by simp [tagB], rfl⟩
  · -- the second spawn
    obtain ⟨rfl, rfl, rfl⟩ := step_spawn (by rw [hc, hpc]; rfl) h
    refine ⟨_, rfl, (fun w hw => nomatch hw), { q with c2 := some (id.child 1) }, ?_, ?_, ?_⟩
    · exact ThreadAuto.reads_singleton.mpr (.inr (.inr ⟨_, _, rfl, h0, by simp [h1], h2, rfl⟩))
    · exact .inl ⟨by simp [Ctl.next, Ctl.set, hc], h0, hq0, .inr (.inr
        (by simp [Ctl.next, Ctl.set, hpc]))⟩
    · intro u hu
      simp only [Next.child, List.mem_singleton] at hu
      subst hu
      refine ⟨{ start := 2 }, 2, ⟨rfl, rfl, rfl⟩, .inr ⟨.inr rfl, rfl, rfl, by simp, rfl, rfl⟩,
        ?_, rfl⟩
      simp [tagB, h1, Tid.child_inj]
  · -- the main thread's end
    obtain ⟨rfl, rfl⟩ := step_none (by rw [hc]; simp [codeM]; omega) h
    exact ⟨_, rfl, (fun w hw => nomatch hw), q, .nil q, trivial, fun u hu => nomatch hu⟩
  · rcases Nat.lt_or_ge c.pc q.start with hlt | hge
    · -- an emission
      obtain ⟨rfl, rfl⟩ := step_out (r := 0) (by rw [hc]; simp [outs, hlt]) h
      refine ⟨_, rfl, (fun w hw => nomatch hw), { q with outs := q.outs + 1 }, ?_, ?_,
        fun u hu => nomatch hu⟩
      · exact ThreadAuto.reads_singleton.mpr (.inl ⟨_, rfl, by omega, rfl⟩)
      · exact .inr ⟨hs, by simp [Ctl.next, hc], by simp [Ctl.next, hq], by simp [Ctl.next]; omega,
          h1, h2⟩
    · -- a child's end
      obtain ⟨rfl, rfl⟩ := step_none (by rw [hc]; simp [outs]; omega) h
      exact ⟨_, rfl, (fun w hw => nomatch hw), q, .nil q, trivial, fun u hu => nomatch hu⟩

/-! ## The moves follow the invariant, with births -/

/-- **The moves of the codes follow the invariant with births**, faulting moves judged by
`Judge.ubAlways` with any filters: no move of these codes faults. -/
theorem follows (keep drop : Ev Nat Unit → Bool) (po : POrc) :
    tagB.Follows (Judge.ubAlways keep drop prog po) prog po Inv (fun _ _ _ => True) where
  step := by
    intro k k' i th q l hth hv hm
    cases MoveOk.cases hm with
    | @step th₁ c l₁ nx s' hth₁ hst hr hf =>
      rw [hth] at hth₁; cases hth₁
      change InvT th.id th.kids th.status q at hv
      rw [hst] at hv
      obtain ⟨nx', hx, -, q', hrd, hinv, hch⟩ := step_pos hv hr
      cases hx
      refine ⟨q', by simpa [tagEv, tagMem, tagAccs, prog, Function.comp_def, Thr.next] using hrd,
        fun th' h' => ?_, fun t u ht hu => ?_⟩
      · rw [Cfg.get_after prog k hth, ite_eq_left rfl] at h'
        cases h'; exact hinv
      · have hti : t ≠ i := by rintro rfl; rw [hth] at ht; cases ht
        rw [Cfg.get_after prog k hth, ite_eq_right hti, ht] at hu
        obtain ⟨rfl, hm'⟩ := Next.find?_child (by simpa using hu)
        have hid : u.id = th.next := by simpa using List.find?_some hu
        obtain ⟨q₀, n, hi, hv₀, hg, htg⟩ := hch u hm'
        rw [hid] at hi hg
        exact ⟨q₀, n, hi, hv₀, hg, htg⟩
    | join hth₁ hst =>
      rw [hth] at hth₁; cases hth₁; change InvT th.id th.kids th.status q at hv; rw [hst] at hv
      exact hv.elim
    | wake hth₁ hst =>
      rw [hth] at hth₁; cases hth₁; change InvT th.id th.kids th.status q at hv; rw [hst] at hv
      exact hv.elim
    | bar hth₁ hst =>
      rw [hth] at hth₁; cases hth₁; change InvT th.id th.kids th.status q at hv; rw [hst] at hv
      exact hv.elim
    | detach hth₁ hst =>
      rw [hth] at hth₁; cases hth₁; change InvT th.id th.kids th.status q at hv; rw [hst] at hv
      exact hv.elim
  fault := by
    intro k k' i th q f l' l'' hth hv he hj
    exfalso
    unfold MoveFault move at he
    simp only [hth] at he
    cases hst : th.status with
    | done r => simp [hst] at he
    | blocked w => change InvT th.id th.kids th.status q at hv; rw [hst] at hv; exact hv.elim
    | run c =>
      change InvT th.id th.kids th.status q at hv
      rw [hst] at hv
      simp only [hst, Option.some.injEq] at he
      cases hr : (prog.step i c).run (po.thr i) (k.stateOf prog th) with
      | div s => rw [hr] at he; cases he
      | ret l₁ x =>
        rw [hr] at he
        obtain ⟨x, s'⟩ := x
        obtain ⟨nx, rfl, hnb, -⟩ := step_pos hv hr
        cases nx with
        | block w => exact hnb w rfl
        | _ => simp [Cfg.answerT, Cfg.answer, Next.fault] at he

/-! ## One child per tag -/

/-- **The start is at the invariant**: the main thread at its first spawn, tag `0`. -/
theorem init_inv :
    ∀ t th, k0.get t = some th → ∃ q₀, tagA.init t q₀ ∧ Inv t th.own q₀ := by
  intro t th ht
  have hm := Cfg.get_mem ht
  simp only [k0, start, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  subst hm
  exact ⟨{ start := 0 }, ⟨rfl, rfl, rfl⟩, .inl ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩⟩

theorem get_k0 {t : Tid} (ht : t ≠ Tid.root) : k0.get t = none := by
  cases hk : k0.get t with
  | none => rfl
  | some th =>
    have hm := Cfg.get_mem hk
    have hid := Cfg.get_id hk
    simp only [k0, start, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hm
    subst hm
    exact absurd hid.symm ht

/-- **At most one thread the run creates emits twice**, in every judged log, at every pool
oracle: its tag is `2`, given by a thread of tag `0`, the main thread, which gives tag `2` once
(`RunJ.births`). -/
theorem twice_once (keep drop : Ev Nat Unit → Bool) (po : POrc) {L : List (Ev Nat Unit)}
    {As : List (Tid × Fault TErr)} (h : RunJ (Judge.ubAlways keep drop prog po) prog po k0 L As)
    {t t' : Tid} (hr : t ≠ Tid.root) (hr' : t' ≠ Tid.root)
    (ht : 2 ≤ (L.filterMap (selThr t)).length) (ht' : 2 ≤ (L.filterMap (selThr t')).length) :
    t = t' := by
  obtain ⟨W, hrd, -, hb⟩ :=
    RunJ.births (Judge.ubAlways_sub keep drop prog po).ofThread (follows keep drop po) init_inv h
  -- a created thread with events was tagged `1` or `2` by a thread of tag `0`, the main thread
  have hpar : ∀ x, x ≠ Tid.root → L.filterMap (selThr x) ≠ [] →
      ∃ n, tagB.give (W Tid.root).2 x = some n ∧ (W x).1.start = n := by
    intro x hx hne
    obtain ⟨i, n, kd, -, ⟨hi0, hri⟩, hsp, hg, htg⟩ := hb x (get_k0 hx) hne
    refine ⟨n, ?_, by simpa [tagB] using htg⟩
    by_cases hir : i = Tid.root
    · rw [← hir]; exact hg
    · exfalso
      have hgi : (W i).1.start = 0 := by
        rcases give_of_reads hri hg with h0 | h0
        · simp [tagB, hi0.2.1, hi0.2.2] at h0
        · exact h0
      have hnei : L.filterMap (selThr i) ≠ [] := List.ne_nil_of_mem hsp
      obtain ⟨j, m, -, -, -, -, hgj, htj⟩ := hb i (get_k0 hir) hnei
      simp only [tagB, hgi, Option.some.injEq] at htj
      subst htj
      rcases give_some hgj with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  -- a thread with two events read from tag `n > 0` has `n = 2`
  have htwo : ∀ x, x ≠ Tid.root → 2 ≤ (L.filterMap (selThr x)).length →
      (W Tid.root).2.c2 = some x := by
    intro x hx hlen
    have hne : L.filterMap (selThr x) ≠ [] := by intro hn; rw [hn] at hlen; simp at hlen
    obtain ⟨n, hg, hst⟩ := hpar x hx hne
    rcases hrd x with hn | ⟨hi, hrx⟩
    · exact absurd hn hne
    have hle := len_le_of_reads hrx
    rcases give_some hg with ⟨rfl, -⟩ | ⟨rfl, -, hc2⟩
    · have := hle (by omega) (by rw [hi.1]; omega); rw [hi.1] at this; omega
    · exact hc2
  have h1 := htwo t hr ht
  have h2 := htwo t' hr' ht'
  rw [h1] at h2
  exact Option.some.inj h2

end FVM.Tests.Concurrency.Pool.Births
