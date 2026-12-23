import FVM.Tests.Memory.Binding.DRF.LockRule

/-!
# DRF-SC with locks for a binding: a contended mutex on a toy language with updates

The contended mutex of `FVM.Tests.Memory.Binding.DRF.LockRule`, written as a program over
requests (`mutexProg`) and run by the pool over a binding to RC11 under the race rule (`bM`), so
that DRF-SC under the rule (`Binding.drf_sc_ruleAW`) applies to the binding's behaviours, not only
to a hand-written set of label functions.

* **The language** (`MReq`): read and write a register, compare-and-exchange (`cas`: the value
  read; an update if it is the expected one, a read otherwise), and the update of a register that
  holds a known value (`own`: the release of a lock the thread holds; the toy has no release of a
  lock it does not hold). The guessing memory (`MOp`) takes a read's value, its source key and a
  write's coherence key from the oracle, never fails, and logs one access per request, its mode
  carrying the keys (`MAM`). The binding (`bM`) reads them, labels as the model's, over RC11 with
  every read sourced (`RC11.split .forbidden`).
* **The program** (`mutexProg`): the main thread writes `x := 0`, `m := 0` plainly, spawns threads
  `1` and `2`, finishes; each spawned thread tries `cas` on `m` from `0` to its number until it
  succeeds (a failed attempt reads a non-zero value: a gate read), then its critical section
  (thread `1` writes `x := 1`, thread `2` reads `x`), then releases `m` back to `0`.
* **The run invariant** (`Inv`, `inv_reach`): along every run, each thread's labels are a prefix of
  what its control says: the main thread's four, a spawned thread's failed attempts then its take,
  critical section and release; a spawned thread exists once the main thread spawned it; no other
  thread exists. No run faults (`no_perr`): the memory has no error and no thread blocks. So the
  label function of every run of the program is one of `mutexRuns` (`runLabs_mutex`), with any
  number of failed attempts: contention included.
* **DRF-SC with locks and gate reads for every behaviour** (`toy_drf`, on
  `Binding.drf_sc_ruleAW` and `mutex_free`): race-free (failed attempts included), the lock
  word ordered, RC11 accepts it, and SC accepts every erasure of its failed attempts.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open FVM.Concurrency.Check.Litmus (choose)

namespace FVM.Tests.Memory.Binding.DRF.LockToy

open FVM FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Tests.Memory.Binding.DRF
open FVM.Tests.Memory.Binding.DRF.LockRule

/-! ## A move of a program over requests, with the threads' controls -/

section Step
variable {Q : Type → Type} {Err E Md X V O : Type} {b : Binding Q Err E Md X V O} {C R : Type}
  {p : RProg Q C R} {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} {po : POrc}

/-- a thread's status and the number of threads it spawned -/
def sk {σ μ : Type} (u : Option (Thr σ μ E C R)) : Option (Status μ C R × Nat) :=
  u.map fun u => (u.status, u.kids)

/-- **A move of a program over requests, with the controls**: a running thread's step is its
program's action at its control: a request answered by the guessing memory for some choices, its
accesses logged and the thread going on at the control of the answer; a finish; a spawn, the
child starting at its control with the thread's next id; or a join. A blocked thread may move too
(a join, a wake-up, a barrier). The other threads keep their status and count of spawns. -/
theorem step_prog {k k' : Cfg b.TSt b.LMem E C R} {i : Tid} {l : List (Ev E (Access X V b.AMd))}
    (h : MoveOk (b.prog p pick) po k i l k') :
    ∃ th, k.get i = some th ∧
      ((∃ c, th.status = .run c ∧
        ((∃ (β : Type) (q : Q β) (kk : β → C) (ch : b.D.Ch q) (v : β) (m' : b.μ),
            p.step i c = .req q kk ∧ b.run (b.D.dec q ch) k.mem.mem = .ok (v, m') ∧
            l = b.evs i (b.D.dec q ch) k.mem.mem v m' ∧
            ∀ t, sk (k'.get t) = if t = i then some (.run (kk v), th.kids) else sk (k.get t)) ∨
         (∃ r, p.step i c = .done r ∧ l = [] ∧
            ∀ t, sk (k'.get t) = if t = i then some (.done r, th.kids) else sk (k.get t)) ∨
         (∃ c₀ kk, p.step i c = .spawn c₀ kk ∧ l = [(i, .spawn th.next)] ∧
            ∀ t, sk (k'.get t) = if t = i then some (.run (kk th.next), th.kids + 1)
              else (sk (k.get t)).or (if t = th.next then some (.run c₀, 0) else none)) ∨
         (∃ t kk, p.step i c = .join t kk) ∨
         (∃ (β : Type) (q : Q β) (ready : β → Bool) (kk : C), p.step i c = .await q ready kk))) ∨
       ∃ w, th.status = .blocked w) := by
  rcases h.cases with @⟨th, c, l₁, nx, s', hth, hst, hrun, -⟩ |
    @⟨th, u, t, f, r, hth, hst, -, -, -⟩ | @⟨th, q, c, hth, hst, -⟩ |
    @⟨th, r, l', k'', hth, hst, -⟩ | @⟨th, u, t, c, hth, hst, -, -, -⟩
  · refine ⟨th, hth, .inl ⟨c, hst, ?_⟩⟩
    have h2 : T.ret [] (b.stepRes pick (po.thr i) (k.stateOf (b.prog p pick) th) (p.step i c)) =
        T.ret l₁ (Except.ok nx, s') := hrun
    injection h2 with h3 h4
    subst h3
    have hget := Cfg.get_after (b.prog p pick) k hth [] s' nx
    have hmem : (k.stateOf (b.prog p pick) th).mem = k.mem := rfl
    revert h4 hmem
    generalize k.stateOf (b.prog p pick) th = st
    intro h4 hmem
    cases hact : p.step i c with
    | req q kk =>
      rw [hact] at h4
      simp only [Binding.stepRes] at h4
      split at h4
      · rename_i v m' hl
        simp only [Prod.mk.injEq, Except.ok.injEq] at h4
        obtain ⟨rfl, rfl⟩ := h4
        unfold Binding.lrun at hl
        split at hl
        · rename_i v₀ m₀ hr
          simp only [Except.ok.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          refine .inl ⟨_, q, kk, _, v₀, m₀, rfl, by rw [← hmem]; exact hr, ?_, fun t => ?_⟩
          · simp [tagEv, tagMem, tagAccs, Binding.prog, Binding.lens, Next.evs, hmem,
              Binding.evs]
          · rw [hget t]
            split
            · simp [sk, Next.status, Next.kids]
            · simp [sk, Next.child]
        · cases hl
      · cases h4
    | done r =>
      rw [hact] at h4; simp only [Binding.stepRes, Prod.mk.injEq, Except.ok.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      refine .inr (.inl ⟨r, rfl, by simp [tagEv, tagMem, tagAccs, Binding.prog, Binding.lens,
        Next.evs, hmem], fun t => ?_⟩)
      rw [hget t]
      split
      · simp [sk, Next.status, Next.kids]
      · simp [sk, Next.child]
    | spawn c₀ kk =>
      rw [hact] at h4; simp only [Binding.stepRes, Prod.mk.injEq, Except.ok.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      refine .inr (.inr (.inl ⟨c₀, kk, rfl, by simp [tagEv, tagMem, tagAccs, Binding.prog,
        Binding.lens, Next.evs, hmem], fun t => ?_⟩))
      rw [hget t]
      split
      · simp [sk, Next.status, Next.kids]
      · rename_i hti
        cases hg : k.get t with
        | some u => simp [sk]
        | none =>
          by_cases htn : t = th.next
          · subst htn; simp [sk, Next.child]
          · simp [sk, Next.child, htn, Ne.symm htn]
    | join t kk => exact .inr (.inr (.inr (.inl ⟨t, kk, rfl⟩)))
    | await q ready kk => exact .inr (.inr (.inr (.inr ⟨_, q, ready, kk, rfl⟩)))
  · exact ⟨th, hth, .inr ⟨_, hst⟩⟩
  · exact ⟨th, hth, .inr ⟨_, hst⟩⟩
  · exact ⟨th, hth, .inr ⟨_, hst⟩⟩
  · exact ⟨th, hth, .inr ⟨_, hst⟩⟩

/-- **What a running thread's move does, by its action**: a request answered for some choices,
its accesses logged, the thread going on at the control of the answer; a finish; a spawn of the
thread's next id, the child at its control; nothing said of a join. -/
def ActMove (k k' : Cfg b.TSt b.LMem E C R) (i : Tid) (th : Thr b.TSt b.LMem E C R)
    (l : List (Ev E (Access X V b.AMd))) : Act Q C R → Prop
  | .req q kk => ∃ (ch : b.D.Ch q) (v : _) (m' : b.μ),
      b.run (b.D.dec q ch) k.mem.mem = .ok (v, m') ∧ l = b.evs i (b.D.dec q ch) k.mem.mem v m' ∧
      ∀ t, sk (k'.get t) = if t = i then some (.run (kk v), th.kids) else sk (k.get t)
  | .done r => l = [] ∧
      ∀ t, sk (k'.get t) = if t = i then some (.done r, th.kids) else sk (k.get t)
  | .spawn c₀ kk => l = [(i, .spawn th.next)] ∧
      ∀ t, sk (k'.get t) = if t = i then some (.run (kk th.next), th.kids + 1)
        else (sk (k.get t)).or (if t = th.next then some (.run c₀, 0) else none)
  | .join _ _ => True
  | .await _ _ _ => True

/-- **A move is a running thread's action at its control** (`ActMove`), or a blocked thread's. -/
theorem step_act {k k' : Cfg b.TSt b.LMem E C R} {i : Tid} {l : List (Ev E (Access X V b.AMd))}
    (h : MoveOk (b.prog p pick) po k i l k') :
    ∃ th, k.get i = some th ∧
      ((∃ c, th.status = .run c ∧ ActMove k k' i th l (p.step i c)) ∨
        ∃ w, th.status = .blocked w) := by
  obtain ⟨th, hth, ⟨c, hst, h1 | h1 | h1 | h1 | h1⟩ | hb⟩ := step_prog h
  · obtain ⟨β, q, kk, ch, v, m', hact, hr, hl, hk⟩ := h1
    exact ⟨th, hth, .inl ⟨c, hst, by rw [hact]; exact ⟨ch, v, m', hr, hl, hk⟩⟩⟩
  · obtain ⟨r, hact, hl, hk⟩ := h1
    exact ⟨th, hth, .inl ⟨c, hst, by rw [hact]; exact ⟨hl, hk⟩⟩⟩
  · obtain ⟨c₀, kk, hact, hl, hk⟩ := h1
    exact ⟨th, hth, .inl ⟨c, hst, by rw [hact]; exact ⟨hl, hk⟩⟩⟩
  · obtain ⟨t, kk, hact⟩ := h1
    exact ⟨th, hth, .inl ⟨c, hst, by rw [hact]; trivial⟩⟩
  · obtain ⟨β, q, ready, kk, hact⟩ := h1
    exact ⟨th, hth, .inl ⟨c, hst, by rw [hact]; trivial⟩⟩
  · exact ⟨th, hth, .inr hb⟩

/-- **A program over requests that never joins, over a guessing memory with no error, does not
fault** from a configuration where no thread is blocked: a fault is a thread's error, a join or a
barrier's. -/
theorem no_perr {b : Binding Q Empty E Md X V O} {p : RProg Q C R}
    {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} (hj : ∀ i c t kk, p.step i c ≠ .join t kk)
    {k k' : Cfg b.TSt b.LMem E C R}
    (hk : ∀ t u, k.get t = some u → ∀ w, u.status ≠ .blocked w) {i : Tid}
    {l : List (Ev E (Access X V b.AMd))} {f : Fault Empty} :
    ¬ MoveFault (b.prog p pick) po k i l f k' := by
  intro h
  cases f with
  | err e => exact e.elim
  | join t =>
    rcases MoveFault.join h with ⟨th, c, l₁, s', g, -, -, hrun, -, -, -⟩ |
      ⟨th, hth, ⟨g, hst⟩ | ⟨g, hst⟩, -⟩
    · have h2 : T.ret [] (b.stepRes pick (po.thr i) (k.stateOf (b.prog p pick) th) (p.step i c)) =
          T.ret l₁ (Except.ok (.block (.join t g)), s') := hrun
      injection h2 with _ h4
      cases hact : p.step i c with
      | req q kk =>
        rw [hact] at h4; simp only [Binding.stepRes] at h4
        split at h4 <;> simp at h4
      | done r => rw [hact] at h4; simp [Binding.stepRes] at h4
      | spawn c₀ kk => rw [hact] at h4; simp [Binding.stepRes] at h4
      | join t' kk => exact hj _ _ _ _ hact
      | await q ready kk => rw [hact] at h4; simp [Binding.stepRes] at h4
    · exact hk _ _ hth _ hst
    · exact hk _ _ hth _ hst
  | bar b' why =>
    obtain ⟨th, r, hth, hst, -⟩ := MoveFault.bar h
    exact hk _ _ hth _ hst

end Step

/-- **With no fault from a reachable configuration, a run under a post-UB rule is a run of the
pool** and takes no fault. -/
theorem reachU_reach {σ μ ε E C R M : Type} {P : Prog σ μ ε E C R M} {po : POrc}
    {k₀ k : Cfg σ μ E C R} {L : List (Ev E M)} {A : List (Tid × Fault ε)} {u : PostUB}
    (hnf : ∀ l k, Reach P po k₀ l k → ∀ i l' f k', ¬ MoveFault P po k i l' f k')
    (h : PostUB.Reach u P po k₀ L k A) : Reach P po k₀ L k ∧ A = [] := by
  induction h with
  | refl => exact ⟨.refl _, rfl⟩
  | step _ _ hs ih => exact ⟨ih.1.tail hs, ih.2⟩
  | fault _ _ _ _ he ih => exact (hnf _ _ ih.1 _ _ _ _ he).elim
  | arb _ hm _ ih => rw [ih.2] at hm; cases hm

/-- **With no fault from a reachable configuration, the logs of a program's runs are those of
its pool runs**: a run with a fault has none. -/
theorem runLog_reach {Q : Type → Type} {Err E Md X V O C R : Type}
    {b : Binding Q Err E Md X V O} {p : RProg Q C R}
    {pick : {β : Type} → (q : Q β) → Nat → b.D.Ch q} {c₀ : C}
    {L : List (Ev E (Access X V b.AMd))}
    (hnf : ∀ po l k, Reach (b.prog p pick) po (b.initCfg c₀) l k → ∀ i l' f k',
      ¬ MoveFault (b.prog p pick) po k i l' f k')
    (h : b.RunLog p pick c₀ L) : ∃ po k, Reach (b.prog p pick) po (b.initCfg c₀) L k := by
  obtain ⟨po, ⟨k, hr⟩ | ⟨u, i, f, hf⟩⟩ := h
  · exact ⟨po, k, hr⟩
  · cases u with
    | stop =>
      obtain ⟨l, k, l', k', hr, he, -⟩ := hf
      exact (hnf po _ _ hr _ _ _ _ he).elim
    | arb =>
      obtain ⟨A, ha, hm⟩ := hf
      cases ha with
      | reach hr => rw [(reachU_reach (hnf po) hr).2] at hm; cases hm
      | ends hr _ he => exact (hnf po _ _ (reachU_reach (hnf po) hr).1 _ _ _ _ he).elim

/-! ## The language -/

/-- **The toy's requests**, each with an access mode. -/
inductive MReq : Type → Type where
  /-- read register `x` -/
  | read (m : Mo) (x : Nat) : MReq Nat
  /-- write `v` to register `x` -/
  | write (m : Mo) (x v : Nat) : MReq Unit
  /-- compare-and-exchange: read `x` and, if it holds `e`, write `n` in the same access; the
  answer is the value read -/
  | cas (m : Mo) (x e n : Nat) : MReq Nat
  /-- update register `x`, which holds `e`, to `n`: the release of a lock the thread holds -/
  | own (m : Mo) (x e n : Nat) : MReq Unit

/-- The guessing memory's access modes: the mode, a read's source key, a write's coherence key. -/
abbrev MAM := Mo × Option Nat × Option Nat

/-- The guessing memory's operations: a request with its choices made. -/
inductive MOp : Type → Type where
  /-- read `x`, returning `a` from the write of key `s` (none: no source) -/
  | read (m : Mo) (x : Nat) (a : Nat) (s : Option Nat) : MOp Nat
  /-- write `v` to `x` at coherence key `k` -/
  | write (m : Mo) (x v : Nat) (k : Nat) : MOp Unit
  /-- compare-and-exchange reading `a` from the write of key `s`, writing at key `k` -/
  | cas (m : Mo) (x e n : Nat) (a : Nat) (s : Option Nat) (k : Nat) : MOp Nat
  /-- the update of `x` from `e` to `n`, reading the write of key `s`, writing at key `k` -/
  | own (m : Mo) (x e n : Nat) (s : Option Nat) (k : Nat) : MOp Unit

/-- The oracle choices of a request. -/
def MReq.Ch : {β : Type} → MReq β → Type
  | _, .read .. => Nat × Option Nat
  | _, .write .. => Nat
  | _, .cas .. => Nat × Option Nat × Nat
  | _, .own .. => Option Nat × Nat

/-- A request with its choices. -/
def MReq.dec : {β : Type} → (q : MReq β) → q.Ch → MOp β
  | _, .read m x, c => .read m x c.1 c.2
  | _, .write m x v, k => .write m x v k
  | _, .cas m x e n, c => .cas m x e n c.1 c.2.1 c.2.2
  | _, .own m x e n, c => .own m x e n c.1 c.2

/-- The request of an operation. -/
def MOp.erase : {β : Type} → MOp β → MReq β
  | _, .read m x _ _ => .read m x
  | _, .write m x v _ => .write m x v
  | _, .cas m x e n _ _ _ => .cas m x e n
  | _, .own m x e n _ _ => .own m x e n

/-- How the guessing memory carries the toy's choices. -/
def mdecode : Decode MReq MOp where
  Ch := MReq.Ch
  dec := MReq.dec
  erase := MOp.erase
  erase_dec q _ := by cases q <;> rfl

/-- The guessing memory: no state; a read returns its choice; no error. -/
def mrun : {β : Type} → MOp β → Unit → Except Empty (β × Unit)
  | _, .read _ _ a _, _ => .ok (a, ())
  | _, .write .., _ => .ok ((), ())
  | _, .cas _ _ _ _ a _ _, _ => .ok (a, ())
  | _, .own .., _ => .ok ((), ())

/-- The access of an operation, its mode carrying the keys: a failed compare-and-exchange is a
read. -/
def macc : {β : Type} → MOp β → Unit → β → Unit → List (Access Nat Nat MAM)
  | _, .read m x a s, _, _, _ => [.read x a (m, s, none)]
  | _, .write m x v k, _, _, _ => [.write x v (m, none, some k)]
  | _, .cas m x e n a s k, _, _, _ =>
    if a = e then [.update x e n (m, s, some k)] else [.read x a (m, s, none)]
  | _, .own m x e n s k, _, _, _ => [.update x e n (m, s, some k)]

/-- The registers after a write. -/
def mupd (s : Nat → Nat) (x v : Nat) : Nat → Nat := fun y => if y = x then v else s y

/-- The sequential memory: registers. -/
def mseq : {β : Type} → MReq β → (Nat → Nat) → Except Empty (β × (Nat → Nat))
  | _, .read _ x, s => .ok (s x, s)
  | _, .write _ x v, s => .ok ((), mupd s x v)
  | _, .cas _ x e n, s => .ok (s x, if s x = e then mupd s x n else s)
  | _, .own _ x _ n, s => .ok ((), mupd s x n)

/-- The instance's labels of a request answered with a value. -/
def mqlab : {β : Type} → MReq β → β → List L
  | _, .read m x, v => [.rd m x v]
  | _, .write m x v, _ => [.wr m x v]
  | _, .cas m x e n, v => if v = e then [.upd m x e n] else [.rd m x v]
  | _, .own m x e n, _ => [.upd m x e n]

/-- **The toy bound to RC11** (C++11 release sequence), every read sourced. -/
abbrev bM : Binding MReq Empty Empty Mo Nat Nat Empty where
  model := RC11.split .forbidden RC11.rs11
  obs := some
  Op := MOp
  μ := Unit
  D := mdecode
  run := mrun
  init := ()
  AMd := MAM
  mode := Prod.fst
  K := Nat
  rsrc a := a.2.1
  wkey a := a.2.2
  acc := macc
  σ := Nat → Nat
  runSeq := mseq
  initSeq _ := 0
  qlab := mqlab
  choose _ _ _ _ _ := True
  rule := RaceRule.c11 RC11.rs11 .model fun _ _ => some .ub

/-- **The binding under the race rule**: a racing read's label reads `7` (`Lab.ReadsVal 7`). -/
abbrev bR : Binding MReq Empty Empty Mo Nat Nat Empty := bM.raceVal RC11.rs11 (Lab.ReadsVal 7)

/-! ## The program -/

/-- The controls: the main thread before its `n`-th step; a spawned thread `t` trying to take `m`,
in its critical section, releasing `m`; finished. -/
inductive MCtl where
  /-- the main thread before its `n`-th step -/
  | root (n : Nat)
  /-- thread `t` tries to take `m` -/
  | take (t : Nat)
  /-- thread `t` holds `m` -/
  | crit (t : Nat)
  /-- thread `t` releases `m` -/
  | unl (t : Nat)
  /-- done -/
  | fin

/-- **The mutex program's steps**: the main thread writes `x := 0`, `m := 0`, spawns threads `1`
and `2`; thread `t` tries `cas` on `m` from `0` to `t` until it reads `0`, then its critical
section, then releases `m`. -/
def mstep : MCtl → Act MReq MCtl Nat
  | .root 0 => .req (.write .na 0 0) fun _ => .root 1
  | .root 1 => .req (.write .na 3 0) fun _ => .root 2
  | .root 2 => .spawn (.take 1) fun _ => .root 3
  | .root 3 => .spawn (.take 2) fun _ => .root 4
  | .root _ => .done 0
  | .take t => .req (.cas .acq 3 0 t) fun a => if a = 0 then .crit t else .take t
  | .crit 1 => .req (.write .na 0 1) fun _ => .unl 1
  | .crit t => .req (.read .na 0) fun _ => .unl t
  | .unl t => .req (.own .rel 3 t 0) fun _ => .fin
  | .fin => .done 0

/-- **The mutex program**: every thread steps by its control. -/
def mutexProg : RProg MReq MCtl Nat := ⟨fun _ => mstep⟩

theorem mutex_noJoin : ∀ i c t kk, mutexProg.step i c ≠ .join t kk := by
  intro i c t kk h
  simp only [mutexProg] at h
  rcases c with (_ | _ | _ | _ | n) | t' | (_ | _ | t') | t' | _ <;> simp [mstep] at h

/-! ## The labels of a log -/

/-- a log of the binding -/
abbrev Lg := List (Ev Empty (Access Nat Nat MAM))

/-- **The labels of the model's thread `n`** in a log, in order. -/
def labsAt (H : Lg) (n : Nat) : List L :=
  H.filterMap fun x => if Tid.enc x.1 = n then bR.lab x else none

@[simp] theorem labsAt_append (H H' : Lg) (n : Nat) :
    labsAt (H ++ H') n = labsAt H n ++ labsAt H' n := List.filterMap_append

theorem labsAt_single (x : Ev Empty (Access Nat Nat MAM)) (n : Nat) :
    labsAt [x] n = if Tid.enc x.1 = n then (bR.lab x).toList else [] := by
  unfold labsAt
  by_cases h : Tid.enc x.1 = n
  · simp only [List.filterMap_cons, List.filterMap_nil, h, ite_true]
    cases bR.lab x <;> rfl
  · simp [h]

theorem proj_labsAt (H : Lg) (t : Nat) :
    (Concurrency.projThr Prod.fst (bR.mlog H) t).filterMap (bR.plab ·.2) = labsAt H t := by
  induction H with
  | nil => rfl
  | cons x H ih =>
    rw [← List.singleton_append, labsAt_append, ← ih, labsAt_single]
    by_cases h : Tid.enc x.1 = t
    · subst h
      cases hb : bR.plab x.2 <;> simp [Binding.mlog, Concurrency.projThr, Binding.lab, hb]
    · simp [Binding.mlog, Concurrency.projThr, h]

/-- **The graph's label of an event** is the `e.idx`-th label of its thread in the log. -/
theorem graph_lab (H : Lg) (e : Eid) : (bR.graph H).lab e = (labsAt H e.tid)[e.idx]? := by
  have hproj : (labelRun bR.plab (bR.mlog H)).proj e.tid = labsAt H e.tid := by
    rw [labelRun_proj, proj_labsAt]
  show ((List.range (numThr (bR.mlog H))).map (labelRun bR.plab (bR.mlog H)).proj)[e.tid]?.bind
    (·[e.idx]?) = _
  by_cases hlt : e.tid < numThr (bR.mlog H)
  · simp [List.getElem?_map, List.getElem?_range hlt, hproj]
  · have h0 : labsAt H e.tid = [] := by
      rw [← hproj, labelRun_proj, List.filterMap_eq_nil_iff]
      intro q hq
      have := lt_nthr (List.mem_filter.mp hq).1
      have : q.1 = e.tid := by simpa using (List.mem_filter.mp hq).2
      omega
    have hn : (List.range (numThr (bR.mlog H)))[e.tid]? = none :=
      List.getElem?_eq_none_iff.mpr (by simp; omega)
    simp [List.getElem?_map, hn, h0]

/-- The labels of a request's events: its accesses' labels, at its thread. -/
theorem labsAt_tagAccs (i : Tid) (as : List (Access Nat Nat MAM)) (n : Nat) :
    labsAt (tagAccs i as) n = if Tid.enc i = n then as.map bR.alab else [] := by
  induction as with
  | nil => by_cases h : Tid.enc i = n <;> simp [h, tagAccs, labsAt]
  | cons a as ih =>
    rw [show tagAccs i (a :: as) = [(i, .mem a)] ++ tagAccs (E := Empty) i as from rfl,
      labsAt_append, ih, labsAt_single]
    by_cases h : Tid.enc i = n <;> simp [h, Binding.lab, Binding.plab, PoolEv.labVia]

theorem labsAt_evs {β : Type} (i : Tid) (o : MOp β) (m : Unit) (v : β) (m' : Unit) (n : Nat) :
    labsAt (bR.evs i o m v m') n = if Tid.enc i = n then (macc o m v m').map bR.alab else [] :=
  labsAt_tagAccs i _ n

/-- Events of thread `i` only are no events of another model thread. -/
theorem labsAt_own {l : Lg} {i : Tid} (hl : ∀ x ∈ l, x.1 = i) {n : Nat} (hn : Tid.enc i ≠ n) :
    labsAt l n = [] := by
  rw [labsAt, List.filterMap_eq_nil_iff]
  intro x hx
  simp [hl x hx, hn]

theorem enc_kid {j : Nat} (hj : j < 2) : Tid.enc [j] = j + 1 := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl

/-! ## The run invariant -/

/-- a configuration of the program over the binding -/
abbrev Cf := Cfg bR.TSt bR.LMem Empty MCtl Nat

/-- a thread's status and count of spawns -/
abbrev SN := Option (Status bR.LMem MCtl Nat × Nat)

/-- thread `t`'s status and count of spawns in `k` -/
abbrev S (k : Cf) (t : Tid) : SN := sk (k.get t)

/-- the main thread's labels: `x := 0`, `m := 0`, spawn `1`, spawn `2` -/
def rootL : List L := [.wr .na 0 0, .wr .na 3 0, .spawn 1, .spawn 2]

/-- failed attempts reading `g` -/
def gates (g : List Nat) : List L := g.map fun v => .rd .acq 3 v

/-- **The main thread**: before its `n`-th step (`n ≤ 4`), or finished after its four; it spawned
`n - 2` threads; its labels are the first `n` of `rootL`. -/
def RootOk (s : SN) (ls : List L) : Prop :=
  ∃ n, n ≤ 4 ∧ (s = some (.run (.root n), n - 2) ∨ n = 4 ∧ ∃ r, s = some (.done r, 2)) ∧
    ls = rootL.take n

/-- **Thread `t`**: failed attempts reading non-zero values, then, as its control says, its take,
its critical section, its release; it spawns nothing. -/
def KidOk (t : Nat) (s : SN) (ls : List L) : Prop :=
  ∃ g, (∀ v ∈ g, v ≠ 0) ∧
    (s = some (.run (.take t), 0) ∧ ls = gates g ∨
     s = some (.run (.crit t), 0) ∧ ls = gates g ++ [.upd .acq 3 0 t] ∨
     ∃ c, Crit t c ∧
       (s = some (.run (.unl t), 0) ∧ ls = gates g ++ [.upd .acq 3 0 t, c] ∨
        (s = some (.run .fin, 0) ∨ ∃ r, s = some (.done r, 0)) ∧
          ls = gates g ++ [.upd .acq 3 0 t, c, .upd .rel 3 t 0]))

/-- **The run invariant**: the log's events are of the main thread and its two children; no other
thread exists; the main thread's labels are what its control says, and so are a child's, or the
child does not exist yet and has no label; a child exists once the main thread spawned it. -/
structure Inv (k : Cf) (H : Lg) : Prop where
  tids : ∀ x ∈ H, x.1 = [] ∨ x.1 = [0] ∨ x.1 = [1]
  other : ∀ t, t ≠ [] → t ≠ [0] → t ≠ [1] → S k t = none
  root : RootOk (S k []) (labsAt H 0)
  kid : ∀ j, j < 2 → (S k [j] = none ∧ labsAt H (j + 1) = []) ∨
    KidOk (j + 1) (S k [j]) (labsAt H (j + 1))
  spawned : ∀ j, j < 2 → (S k [j]).isSome → ∃ s n, S k [] = some (s, n) ∧ j < n

theorem inv_init : Inv (bR.initCfg (.root 0)) [] := by
  have hget : ∀ t, (bR.initCfg (.root 0) : Cf).get t =
      if t = [] then some { id := [], st := ⟨⟨(), []⟩, 0⟩, status := .run (.root 0) }
      else none := by
    intro t
    by_cases h : t = []
    · subst h; rfl
    · simp only [h, ↓reduceIte]
      simp only [Binding.initCfg, Cfg.init, Cfg.get, List.find?_cons, List.find?_nil]
      have : ¬ ((Tid.root == t) = true) := fun h' => h (beq_iff_eq.mp h').symm
      simp only [this]
  refine ⟨by simp, fun t h0 _ _ => by simp [S, sk, hget, h0], ⟨0, by omega, .inl ?_, rfl⟩,
    fun j _ => .inl ⟨by simp [S, sk, hget], rfl⟩, fun j _ h => by simp [S, sk, hget] at h⟩
  simp [S, sk, hget]

/-- No status a thread's description admits is blocked. -/
def Live (s : SN) : Prop := ∀ st n, s = some (st, n) → ∀ w, st ≠ .blocked w

theorem RootOk.live {s : SN} {ls : List L} (h : RootOk s ls) : Live s := by
  rintro st m hs w rfl
  obtain ⟨n, -, h | ⟨-, r, h⟩, -⟩ := h <;> rw [hs] at h <;> simp at h

theorem KidOk.live {t : Nat} {s : SN} {ls : List L} (h : KidOk t s ls) : Live s := by
  rintro st m hs w rfl
  obtain ⟨g, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨c, -, ⟨h, -⟩ | ⟨h | ⟨r, h⟩, -⟩⟩⟩ := h <;> rw [hs] at h <;>
    simp at h

/-- **No thread of a configuration with the invariant is blocked.** -/
theorem Inv.live {k : Cf} {H : Lg} (hI : Inv k H) :
    ∀ t u, k.get t = some u → ∀ w, u.status ≠ .blocked w := by
  intro t u hu w hw
  have hs : S k t = some (u.status, u.kids) := by simp [S, sk, hu]
  by_cases h0 : t = []
  · subst h0; exact hI.root.live _ _ hs w hw
  by_cases h1 : t = [0]
  · subst h1
    rcases hI.kid 0 (by omega) with ⟨h, -⟩ | h
    · rw [hs] at h; cases h
    · exact h.live _ _ hs w hw
  by_cases h2 : t = [1]
  · subst h2
    rcases hI.kid 1 (by omega) with ⟨h, -⟩ | h
    · rw [hs] at h; cases h
    · exact h.live _ _ hs w hw
  rw [hI.other t h0 h1 h2] at hs; cases hs

/-- **A move of thread `i` that changes only its own entry** keeps the invariant if its new
description holds. -/
theorem inv_own {k k' : Cf} {H l : Lg} {i : Tid} (hI : Inv k H)
    (hi : i = [] ∨ i = [0] ∨ i = [1]) (hex : (S k i).isSome) (hl : ∀ x ∈ l, x.1 = i)
    (hS : ∀ t, t ≠ i → S k' t = S k t)
    (hroot : i = [] → RootOk (S k' []) (labsAt H 0 ++ labsAt l 0) ∧
      ∀ s n, S k [] = some (s, n) → ∃ s' n', S k' [] = some (s', n') ∧ n ≤ n')
    (hkid : ∀ j, j < 2 → i = [j] →
      KidOk (j + 1) (S k' [j]) (labsAt H (j + 1) ++ labsAt l (j + 1))) :
    Inv k' (H ++ l) := by
  have hlab : ∀ t, t ≠ i → labsAt l (Tid.enc t) = [] := fun t ht =>
    labsAt_own hl fun h => ht (Tid.enc_inj h).symm
  refine ⟨fun x hx => ?_, fun t h0 h1 h2 => ?_, ?_, fun j hj => ?_, fun j hj hs => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hI.tids x hx
    · rw [hl x hx]; exact hi
  · rw [hS t (by rintro rfl; rcases hi with rfl | rfl | rfl <;> contradiction)]
    exact hI.other t h0 h1 h2
  · by_cases h0 : i = []
    · rw [labsAt_append]; exact (hroot h0).1
    · rw [hS [] (Ne.symm h0), labsAt_append, show labsAt l 0 = [] from hlab [] (Ne.symm h0),
        List.append_nil]
      exact hI.root
  · have he := enc_kid hj
    by_cases hij : i = [j]
    · exact .inr (by rw [labsAt_append]; exact hkid j hj hij)
    · have := hlab [j] (Ne.symm hij)
      rw [he] at this
      rw [hS [j] (Ne.symm hij), labsAt_append, this, List.append_nil]
      exact hI.kid j hj
  · by_cases hij : i = [j]
    · subst hij
      obtain ⟨s, n, hs0, hn⟩ := hI.spawned j hj hex
      exact ⟨s, n, by rw [hS [] (by simp)]; exact hs0, hn⟩
    · rw [hS [j] (Ne.symm hij)] at hs
      obtain ⟨s, n, hs0, hn⟩ := hI.spawned j hj hs
      by_cases h0 : i = []
      · subst h0
        obtain ⟨s', n', h', hle⟩ := (hroot rfl).2 s n hs0
        exact ⟨s', n', h', by omega⟩
      · exact ⟨s, n, by rw [hS [] (Ne.symm h0)]; exact hs0, hn⟩

/-- **A move of thread `i` that changes its status only** keeps the invariant if the thread's new
description holds. -/
theorem inv_move {k k' : Cf} {H l : Lg} {i : Tid} {s₀ s' : Status bR.LMem MCtl Nat} {n : Nat}
    (hI : Inv k H) (hi : i = [] ∨ i = [0] ∨ i = [1]) (hS : S k i = some (s₀, n))
    (hl : ∀ x ∈ l, x.1 = i) (hk : ∀ t, S k' t = if t = i then some (s', n) else S k t)
    (hroot : i = [] → RootOk (some (s', n)) (labsAt H 0 ++ labsAt l 0))
    (hkid : ∀ j, j < 2 → i = [j] →
      KidOk (j + 1) (some (s', n)) (labsAt H (j + 1) ++ labsAt l (j + 1))) :
    Inv k' (H ++ l) := by
  refine inv_own hI hi (by simp [hS]) hl (fun t ht => by rw [hk t, ite_eq_right ht]) (fun h0 => ?_)
    (fun j hj hij => by rw [hk [j], ite_eq_left hij.symm]; exact hkid j hj hij)
  subst h0
  refine ⟨by rw [hk [], ite_eq_left rfl]; exact hroot rfl, fun s m hs => ⟨s', n, by simp [hk], ?_⟩⟩
  rw [hS] at hs; cases hs; exact Nat.le_refl _

theorem mem_evs {β : Type} {i : Tid} {o : MOp β} {m : Unit} {v : β} {m' : Unit}
    {x : Ev Empty (Access Nat Nat MAM)} (hx : x ∈ bR.evs i o m v m') : x.1 = i := by
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx; rfl

/-- **The main thread's spawn** of its `j`-th child keeps the invariant. -/
theorem inv_spawn {k k' : Cf} {H : Lg} {j : Nat} (hj : j < 2) (hI : Inv k H)
    (hS : S k [] = some (.run (.root (j + 2)), j))
    (hk : ∀ t, S k' t = if t = [] then some (.run (.root (j + 3)), j + 1)
      else (S k t).or (if t = [j] then some (.run (.take (j + 1)), 0) else none)) :
    Inv k' (H ++ [([], .spawn [j])]) := by
  have he := enc_kid hj
  have hnone : S k [j] = none := by
    cases h : S k [j] with
    | none => rfl
    | some x =>
      obtain ⟨s, n, h0, hn⟩ := hI.spawned j hj (by simp [h])
      rw [hS] at h0; cases h0; omega
  have hlj : labsAt H (j + 1) = [] := by
    rcases hI.kid j hj with ⟨-, h⟩ | h
    · exact h
    · exfalso; rw [hnone] at h
      obtain ⟨g, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨c, -, ⟨h, -⟩ | ⟨h | ⟨r, h⟩, -⟩⟩⟩ := h <;> cases h
  have hl : ∀ n, labsAt [(([] : Tid), (.spawn [j] : PoolEv Empty (Access Nat Nat MAM)))] n =
      if n = 0 then [.spawn (j + 1)] else [] := by
    intro n
    rw [labsAt_single]
    by_cases h0 : n = 0
    · subst h0
      refine (ite_eq_left rfl).trans ?_
      show [Lab.spawn (Tid.enc [j])] = _
      rw [he]; exact (ite_eq_left rfl).symm
    · simp only [show Tid.enc [] = 0 from rfl, h0, ↓reduceIte]
      rw [ite_eq_right (Ne.symm h0)]
  obtain ⟨n, -, hrs, hls⟩ := hI.root
  rw [hS] at hrs
  replace hrs := hrs.resolve_right fun ⟨_, r, h⟩ => by cases h
  simp only [Option.some.injEq, Prod.mk.injEq, Status.run.injEq, MCtl.root.injEq] at hrs
  obtain ⟨rfl, -⟩ := hrs
  refine ⟨fun x hx => ?_, fun t h0 h1 h2 => ?_, ⟨j + 3, by omega, .inl ?_, ?_⟩, fun j' hj' => ?_,
    fun j' hj' hs => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact hI.tids x hx
    · simp at hx; subst hx; exact .inl rfl
  · have : t ≠ [j] := by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> assumption
    rw [hk t, ite_eq_right h0, ite_eq_right this, hI.other t h0 h1 h2]; rfl
  · rw [hk [], ite_eq_left rfl, show j + 3 - 2 = j + 1 by omega]
  · rw [labsAt_append, hls, hl, ite_eq_left rfl]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
  · rw [labsAt_append, hl, ite_eq_right (by omega), List.append_nil]
    by_cases hjj : j' = j
    · subst hjj
      refine .inr ⟨[], by simp, .inl ⟨?_, hlj⟩⟩
      rw [hk [j'], ite_eq_right (by simp), hnone, ite_eq_left rfl]; rfl
    · rw [hk [j'], ite_eq_right (by simp), ite_eq_right (by simpa using hjj), Option.or_none]
      exact hI.kid j' hj'
  · refine ⟨_, j + 1, by rw [hk [], ite_eq_left rfl], ?_⟩
    by_cases hjj : j' = j
    · omega
    · rw [hk [j'], ite_eq_right (by simp), ite_eq_right (by simpa using hjj), Option.or_none] at hs
      obtain ⟨s, n, h0, hn⟩ := hI.spawned j' hj' hs
      rw [hS] at h0; cases h0; omega

/-- **A move keeps the invariant**: the main thread's writes and spawns; a child's failed
attempt, take, critical section, release; a finish. -/
theorem inv_step {k k' : Cf} {H l : Lg} {i : Tid} {po : POrc}
    {pick : {β : Type} → (q : MReq β) → Nat → bR.D.Ch q}
    (hI : Inv k H) (h : MoveOk (bR.prog mutexProg pick) po k i l k') : Inv k' (H ++ l) := by
  obtain ⟨th, hth, hc⟩ := step_act h
  obtain ⟨c, hst, hm⟩ := hc.resolve_right fun ⟨w, hw⟩ => hI.live i th hth w hw
  have hS : S k i = some (.run c, th.kids) := by simp [S, sk, hth, hst]
  have hid : th.id = i := Cfg.get_id hth
  by_cases h0 : i = []
  · subst h0
    have hnext : th.next = [th.kids] := by simp [Thr.next, hid, Tid.child]
    obtain ⟨n, hn4, hrs, hls⟩ := hI.root
    rw [hS] at hrs
    replace hrs := hrs.resolve_right fun ⟨_, r, h⟩ => by cases h
    simp only [Option.some.injEq, Prod.mk.injEq, Status.run.injEq] at hrs
    obtain ⟨rfl, hkids⟩ := hrs
    have hroot : ∀ {β : Type} (o : MOp β) (v : β) (m m' : Unit) (n' : Nat), n' ≤ 4 →
        (n' = n + 1 ∨ n' = 4) → th.kids = n' - 2 →
        labsAt H 0 ++ (macc o m v m').map bR.alab = rootL.take n' →
        ∀ s', (s' = .run (.root n') ∨ n' = 4 ∧ ∃ r, s' = .done r) →
        (∀ t, S k' t = if t = [] then some (s', th.kids) else S k t) →
        l = bR.evs [] o m v m' → Inv k' (H ++ l) := by
      intro β o v m m' n' hn' _ hk' hlab s' hs' hk hl
      subst hl
      refine inv_move hI (.inl rfl) hS (fun x hx => mem_evs hx) hk (fun _ => ⟨n', hn', ?_, ?_⟩)
        (fun j _ hj => by cases hj)
      · rcases hs' with rfl | ⟨rfl, r, rfl⟩
        · exact .inl (by rw [hk'])
        · exact .inr ⟨rfl, r, by rw [hk']⟩
      · rw [labsAt_evs]; exact (congrArg (labsAt H 0 ++ ·) (ite_eq_left rfl)).trans hlab
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨ch, v, m', -, rfl, hk⟩ := hm
      exact hroot _ v _ m' 1 (by omega) (.inl rfl) hkids (by rw [hls]; rfl) _ (.inl rfl) hk rfl
    · obtain ⟨ch, v, m', -, rfl, hk⟩ := hm
      exact hroot _ v _ m' 2 (by omega) (.inl rfl) hkids (by rw [hls]; rfl) _ (.inl rfl) hk rfl
    · obtain ⟨rfl, hk⟩ := hm
      simp only [hnext, show th.kids = 0 from hkids] at hk
      rw [hnext, show th.kids = 0 from hkids]
      exact inv_spawn (j := 0) (by omega) hI (hS.trans (by rw [hkids])) hk
    · obtain ⟨rfl, hk⟩ := hm
      simp only [hnext, show th.kids = 1 from hkids] at hk
      rw [hnext, show th.kids = 1 from hkids]
      exact inv_spawn (j := 1) (by omega) hI (hS.trans (by rw [hkids])) hk
    · obtain ⟨rfl, hk⟩ := hm
      refine inv_move hI (.inl rfl) hS (by simp) hk (fun _ => ⟨4, Nat.le_refl 4, .inr ⟨rfl, 0, ?_⟩,
        by rw [hls]; rfl⟩) (fun j _ hj => by cases hj)
      rw [hkids]
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < 2 ∧ i = [j] := by
    by_cases h1 : i = [0]
    · exact ⟨0, by omega, h1⟩
    by_cases h2 : i = [1]
    · exact ⟨1, by omega, h2⟩
    have := hI.other i h0 h1 h2
    rw [hS] at this; cases this
  have he := enc_kid hj
  have hi : [j] = [] ∨ [j] = [0] ∨ [j] = [1] := by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
  have hkid : ∀ s', (∀ t, S k' t = if t = [j] then some (s', th.kids) else S k t) →
      (∀ x ∈ l, x.1 = [j]) →
      KidOk (j + 1) (some (s', th.kids)) (labsAt H (j + 1) ++ labsAt l (j + 1)) →
      Inv k' (H ++ l) := fun s' hk hl hok =>
    inv_move hI hi hS hl hk (fun h => by cases h) (fun j' _ hjj => by cases hjj; exact hok)
  rcases hI.kid j hj with ⟨hn, -⟩ | ⟨g, hg, hc⟩
  · rw [hS] at hn; cases hn
  rcases hc with ⟨hs, hls⟩ | ⟨hs, hls⟩ | ⟨c', hcr, ⟨hs, hls⟩ | ⟨hs | ⟨r, hs⟩, hls⟩⟩ <;>
    rw [hS] at hs
  · -- a failed attempt or the take
    simp only [Option.some.injEq, Prod.mk.injEq, Status.run.injEq] at hs
    obtain ⟨rfl, hkids⟩ := hs
    obtain ⟨⟨a, s, key⟩, v, m', hr, rfl, hk⟩ := hm
    cases hr
    by_cases ha : a = 0
    · subst ha
      refine hkid _ hk (fun x hx => mem_evs hx) ⟨g, hg, .inr (.inl ⟨by rw [hkids]; rfl, ?_⟩)⟩
      rw [hls, labsAt_evs, ite_eq_left he]; rfl
    · refine hkid _ hk (fun x hx => mem_evs hx) ⟨g ++ [a], fun v hv => ?_, .inl ⟨?_, ?_⟩⟩
      · rcases List.mem_append.mp hv with hv | hv
        · exact hg v hv
        · simp at hv; omega
      · rw [hkids]; simp [ha]
      · rw [hls, labsAt_evs, ite_eq_left he]
        show gates g ++ (if a = 0 then [Access.update 3 0 (j + 1) ((Mo.acq, s, some key) : MAM)]
          else [Access.read 3 a ((Mo.acq, s, none) : MAM)]).map bR.alab = gates (g ++ [a])
        rw [ite_eq_right ha, gates, gates, List.map_append]; rfl
  · -- the critical section
    simp only [Option.some.injEq, Prod.mk.injEq, Status.run.injEq] at hs
    obtain ⟨rfl, hkids⟩ := hs
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · obtain ⟨ch, v, m', -, rfl, hk⟩ := hm
      refine hkid _ hk (fun x hx => mem_evs hx) ⟨g, hg, .inr (.inr ⟨.wr .na 0 1, .inl ⟨rfl, rfl⟩,
        .inl ⟨by rw [hkids], ?_⟩⟩)⟩
      rw [hls, labsAt_evs, ite_eq_left he, List.append_assoc]; rfl
    · obtain ⟨⟨u, s⟩, v, m', hr, rfl, hk⟩ := hm
      cases hr
      refine hkid _ hk (fun x hx => mem_evs hx) ⟨g, hg, .inr (.inr ⟨.rd .na 0 u,
        .inr ⟨rfl, u, rfl⟩, .inl ⟨by rw [hkids], ?_⟩⟩)⟩
      rw [hls, labsAt_evs, ite_eq_left he, List.append_assoc]; rfl
  · -- the release
    simp only [Option.some.injEq, Prod.mk.injEq, Status.run.injEq] at hs
    obtain ⟨rfl, hkids⟩ := hs
    obtain ⟨ch, v, m', -, rfl, hk⟩ := hm
    refine hkid _ hk (fun x hx => mem_evs hx) ⟨g, hg, .inr (.inr ⟨c', hcr,
      .inr ⟨.inl (by rw [hkids]), ?_⟩⟩)⟩
    rw [hls, labsAt_evs, ite_eq_left he, List.append_assoc]; rfl
  · -- the finish
    simp only [Option.some.injEq, Prod.mk.injEq, Status.run.injEq] at hs
    obtain ⟨rfl, hkids⟩ := hs
    obtain ⟨rfl, hk⟩ := hm
    exact hkid _ hk (by simp) ⟨g, hg, .inr (.inr ⟨c', hcr, .inr ⟨.inr ⟨0, by rw [hkids]⟩,
      by rw [hls, show labsAt [] (j + 1) = [] from rfl, List.append_nil]⟩⟩)⟩
  · simp at hs

theorem inv_reach {po : POrc} {pick : {β : Type} → (q : MReq β) → Nat → bR.D.Ch q} {H : Lg}
    {k : Cf} (h : Reach (bR.prog mutexProg pick) po (bR.initCfg (.root 0)) H k) : Inv k H := by
  induction h with
  | refl => exact inv_init
  | tail _ hs ih => exact inv_step ih hs

/-! ## The labels of the program's runs -/

/-- **A child's labels, one by one**: a failed attempt; the take, after failed attempts only; the
critical section, right after the take; the release, right after the critical section. -/
theorem KidOk.lab {t : Nat} {s : SN} {ls : List L} (h : KidOk t s ls) {i : Nat} {l : L}
    (hl : ls[i]? = some l) :
    (∃ v, v ≠ 0 ∧ l = .rd .acq 3 v) ∨
    (l = .upd .acq 3 0 t ∧ ∀ j, j < i → ∃ v, v ≠ 0 ∧ ls[j]? = some (.rd .acq 3 v)) ∨
    (Crit t l ∧ 0 < i ∧ ls[i - 1]? = some (.upd .acq 3 0 t)) ∨
    (l = .upd .rel 3 t 0 ∧ 0 < i ∧ ∃ c, Crit t c ∧ ls[i - 1]? = some c) := by
  obtain ⟨g, hg, hc⟩ := h
  obtain ⟨suf, rfl, hsuf⟩ : ∃ suf, ls = gates g ++ suf ∧ (suf = [] ∨ suf = [.upd .acq 3 0 t] ∨
      ∃ c, Crit t c ∧
        (suf = [.upd .acq 3 0 t, c] ∨ suf = [.upd .acq 3 0 t, c, .upd .rel 3 t 0])) := by
    rcases hc with ⟨-, h⟩ | ⟨-, h⟩ | ⟨c, hc, ⟨-, h⟩ | ⟨-, h⟩⟩
    · exact ⟨[], by simp [h], .inl rfl⟩
    · exact ⟨_, h, .inr (.inl rfl)⟩
    · exact ⟨_, h, .inr (.inr ⟨c, hc, .inl rfl⟩)⟩
    · exact ⟨_, h, .inr (.inr ⟨c, hc, .inr rfl⟩)⟩
  have hgl : (gates g).length = g.length := by simp [gates]
  have hgate : ∀ j, j < g.length → ∃ v, v ≠ 0 ∧ (gates g ++ suf)[j]? = some (.rd .acq 3 v) := by
    intro j hj
    refine ⟨g[j], hg _ (List.getElem_mem hj), ?_⟩
    rw [List.getElem?_append_left (by rw [hgl]; exact hj)]
    simp [gates, hj]
  have hidx : ∀ e, (gates g ++ suf)[g.length + e]? = suf[e]? := fun e => by
    rw [List.getElem?_append_right (by omega), hgl, Nat.add_sub_cancel_left]
  by_cases hi : i < g.length
  · obtain ⟨v, hv, h⟩ := hgate i hi
    rw [hl] at h; cases h; exact .inl ⟨v, hv, rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d, i = g.length + d := ⟨i - g.length, by omega⟩
  rw [hidx] at hl
  have hprev : ∀ e, (gates g ++ suf)[g.length + (e + 1) - 1]? = suf[e]? := fun e => by
    rw [show g.length + (e + 1) - 1 = g.length + e by omega, hidx]
  clear hc
  rcases hsuf with rfl | rfl | ⟨c, hcr, rfl | rfl⟩ <;> rcases d with _ | _ | _ | d <;>
    simp at hl <;> subst hl <;>
    first
    | exact .inr (.inl ⟨rfl, fun j hj => hgate j (by omega)⟩)
    | exact .inr (.inr (.inl ⟨hcr, by omega, (hprev 0).trans rfl⟩))
    | exact .inr (.inr (.inr ⟨rfl, by omega, _, hcr, (hprev (0 + 1)).trans rfl⟩))

/-- **The labels of a log with the invariant are the mutex program's** (`mutexRuns`). -/
theorem Inv.runs {k : Cf} {H : Lg} (hI : Inv k H) : mutexRuns (bR.graph H).lab := by
  have hF : ∀ e, (bR.graph H).lab e = (labsAt H e.tid)[e.idx]? := graph_lab H
  have hsp : ∀ j, j < 2 → labsAt H (j + 1) ≠ [] →
      (bR.graph H).lab ⟨0, j + 1 + 1⟩ = some (.spawn (j + 1)) := by
    intro j hj hne
    rw [hF]
    have hex : (S k [j]).isSome := by
      rcases hI.kid j hj with ⟨-, hl⟩ | ⟨g, -, hc⟩
      · exact absurd hl hne
      · rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨c, -, ⟨h, -⟩ | ⟨h | ⟨r, h⟩, -⟩⟩ <;> simp [h]
    obtain ⟨s, n, h0, hn⟩ := hI.spawned j hj hex
    obtain ⟨m, hm4, hrs, hls⟩ := hI.root
    rw [h0] at hrs
    have hm : j + 3 ≤ m := by
      rcases hrs with h | ⟨rfl, r, h⟩ <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;>
        omega
    show (labsAt H 0)[j + 1 + 1]? = _
    rw [hls, List.getElem?_take, ite_eq_left (by omega)]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
  rintro ⟨t, x⟩ l hl
  rw [hF] at hl
  simp only at hl
  by_cases h0 : t = 0
  · subst h0
    obtain ⟨m, -, -, hls⟩ := hI.root
    rw [hls, List.getElem?_take] at hl
    split at hl
    · rcases x with _ | _ | _ | _ | x <;> simp [rootL] at hl <;> subst hl
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · cases hl
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < 2 ∧ t = j + 1 := by
    have hne : labsAt H t ≠ [] := fun h => by rw [h] at hl; cases hl
    refine ⟨t - 1, Classical.byContradiction fun h3 => hne ?_, by omega⟩
    rw [labsAt, List.filterMap_eq_nil_iff]
    intro y hy
    rcases hI.tids y hy with h | h | h <;> simp only [h] <;>
      rw [ite_eq_right (by intro h'; simp [Tid.enc, Tid.pair, Tid.tri] at h'; omega)]
  have hne : labsAt H (j + 1) ≠ [] := fun h => by rw [h] at hl; cases hl
  rcases hI.kid j hj with ⟨-, h⟩ | hk
  · exact absurd h hne
  have hF' : ∀ y, (bR.graph H).lab ⟨j + 1, y⟩ = (labsAt H (j + 1))[y]? := fun y => hF _
  refine .inr (.inr (.inr (.inr ⟨by show j + 1 = 1 ∨ j + 1 = 2; omega, hsp j hj hne, ?_⟩)))
  rcases hk.lab hl with ⟨v, hv, rfl⟩ | ⟨rfl, hg⟩ | ⟨hc, hx, hp⟩ | ⟨rfl, hx, c, hc, hp⟩
  · exact .inl ⟨v, hv, rfl⟩
  · exact .inr (.inl ⟨rfl, fun y hy => by
      obtain ⟨v, hv, h⟩ := hg y hy; exact ⟨v, hv, (hF' y).trans h⟩⟩)
  · exact .inr (.inr (.inl ⟨hc, hx, (hF' _).trans hp⟩))
  · exact .inr (.inr (.inr ⟨rfl, hx, c, hc, (hF' _).trans hp⟩))

/-- **The label function of every run of the toy mutex program is one of `mutexRuns`**: no run
faults, so its log is a pool run's, which keeps the invariant. -/
theorem runLabs_mutex {pick : {β : Type} → (q : MReq β) → Nat → bR.D.Ch q}
    {F : Eid → Option L} (h : bR.RunLabs mutexProg pick (.root 0) F) : mutexRuns F := by
  obtain ⟨H, hlog, rfl⟩ := h
  obtain ⟨po, k, hr⟩ := runLog_reach (fun _ _ _ hr _ _ _ _ =>
    no_perr mutex_noJoin (inv_reach hr).live) hlog
  exact (inv_reach hr).runs

/-! ## DRF-SC with locks for the binding's behaviours -/

/-- **DRF-SC with locks and gate reads for every behaviour of the toy mutex program under the
race rule** (`Binding.drf_sc_ruleAW`): the program's executions under the rule that are SC
but at their failed attempts are race-free (`mutex_free`, through `runLabs_mutex`); the
behaviour's graph is in the fragment of locks (`mutex_lockSync`), its lock word built from updates
(`mutex_ordUpd`), and every racing read has an initialising write before it (`mutex_src`). So the
behaviour is race-free (failed attempts
included), its lock word ordered, no read gets the rule's value, RC11 accepts it, and SC accepts
every erasure of its failed attempts. -/
theorem toy_drf {pick : {β : Type} → (q : MReq β) → Nat → bR.D.Ch q} {po : POrc} {H : Lg}
    {β : Behaviour Empty} (h : bR.BehavesW mutexProg pick po (.root 0) H β) :
    (bM.graph H).RaceFree RC11.rs11 ∧ (bM.graph H).OrdFree RC11.rs11 ordM (mgate (bM.graph H).lab) ∧
      (∀ r, ¬ (bM.graph H).RacyRead (hb11 (bM.graph H)) r) ∧
      (RC11.cat RC11.rs11).cons .forbidden (bM.graph H) ∧
      ∀ (G' : FVM.Tests.Concurrency.Model.Gr) f, G'.Wf → (bM.graph H).Erased (fun e => ¬ mgate (bM.graph H).lab e) G' f →
        (SC.cat : Cat Mo Nat Nat Empty).cons .forbidden G' := by
  obtain ⟨hlog, hw⟩ := h.runLog
  have hP : mutexRuns (bM.graph H).lab := runLabs_mutex ⟨H, hlog, rfl⟩
  obtain ⟨hW, hok⟩ := Binding.raceVal_wcons.mp hw
  have hc : (bM.graph H).RaceValOk ((RC11.cat RC11.rs11).cons .forbidden) (hb11 (bM.graph H))
      (Lab.ReadsVal 7) := hok.mono fun _ h => h.1
  have hsync := mutex_lockSync hP
  have r := Binding.drf_sc_ruleAW (b := bM) (.src .forbidden) mgate rfl rs11_lock rs11_rule
    (fun G hG hWG hok hca _ => raceFreeA_iff.mpr ⟨mutex_free _ G (runLabs_mutex hG) hWG
      (hok.mono fun _ h => h.1) hca, Graph.apartFree_of (fun _ _ => rfl) _⟩) h hsync.toLockModes
    (fun _ _ => ((mutex_ordUpd hP (valOk_of_rule hc) hW).ordFree_ruleA rs11_lock.toRsOk rs11_rule
      hW hsync.toLockModes hsync.nap.ordNap hc).atomic) (.inr (mutex_src hP))
  exact ⟨r.1.raceFree, r.2.1, r.2.2.1, r.2.2.2.1.1, fun G' f hW' he =>
    r.2.2.2.2.1.erased hW hW' (fun _ hw => hsync.keep_of_isW hw) he⟩

end FVM.Tests.Memory.Binding.DRF.LockToy
