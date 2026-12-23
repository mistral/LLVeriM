import FVM.Libraries.Concurrency.Pool.Run

/-!
# The memory-event hook and its erasure

Memory events reach the trace through a hook (docs: pool, "Memory events in the run").
Requests emit no event (`memOp`); instead, a pool program carries a hook `ext : μ → μ → List M`,
the memory events a step appended, read off the memory before and after it; the pool emits them
after each thread step, tagged with the thread (`Cfg.answer`). A memory whose state keeps a log of
its requests can supply the hook: what the log gained over the step. The erasure here compares one
program with and without the hook; the hook never touches a configuration, so it is
near-definitional. The pool's runs over a memory that keeps such a log and its runs over the
memory without it (different language states and steps) are related in `Pool.Project`: a judged
run whose steps project is a judged run of the other program, its memory events aside
(`RunJ.proj`). Holds, for `p.noExt`, the program with no memory events:

- the hook changes no configuration: a move with the hook is the move without it, its memory
  events dropped (`move_noExt`); so is reachability (`Reach.noExt`, `Reach.of_noExt`);
- **erasure** (`run_noExt`, `run_of_noExt`): a run that halts, with the hook, halts
  without it with its memory events dropped and the same end, and conversely; so one diverges
  exactly when the other does (`run_div_iff`).

The streams of two diverging runs are not compared: dropping events from an infinite stream is not
a pointwise map of the trace base.
-/

namespace FVM.Concurrency

open FVM FVM.Memory Lean.Order

variable {σ μ ε E C R M : Type}

/-- The program with no memory events. -/
def Prog.noExt (p : Prog σ μ ε E C R M) : Prog σ μ ε E C R M := { p with ext := fun _ _ => [] }

/-- Whether a pool event is a memory event. -/
def PoolEv.isMem : PoolEv E M → Bool
  | .mem _ => true
  | _ => false

/-- Drop the memory events of a trace. -/
def eraseMem (l : List (Ev E M)) : List (Ev E M) := l.filter fun e => !e.2.isMem

/-- Drop the memory events of a halting run; a diverging one is kept. -/
def eraseT {α : Type} : T (Ev E M) α → T (Ev E M) α
  | .ret l a => .ret (eraseMem l) a
  | .div s => .div s

@[simp] theorem eraseMem_append (l l' : List (Ev E M)) :
    eraseMem (l ++ l') = eraseMem l ++ eraseMem l' := List.filter_append ..

@[simp] theorem eraseMem_tagEv (i : Tid) (l : List E) :
    eraseMem (tagEv (M := M) i l) = tagEv i l := by
  simp only [eraseMem, tagEv, List.filter_map, Function.comp_def, PoolEv.isMem]
  rw [List.filter_eq_self.mpr (by simp)]

@[simp] theorem eraseMem_tagMem (p : Prog σ μ ε E C R M) (i : Tid) (m m' : μ) :
    eraseMem (tagMem p i m m') = [] := by
  simp [eraseMem, tagMem, tagAccs, List.filter_map, Function.comp_def, PoolEv.isMem]

@[simp] theorem eraseMem_evs (i n : Tid) (nx : Next σ μ C R) :
    eraseMem (nx.evs (E := E) (M := M) i n) = nx.evs i n := by
  cases nx <;> simp [Next.evs, eraseMem, PoolEv.isMem]

@[simp] theorem eraseMem_join (i t : Tid) :
    eraseMem ([(i, .join t)] : List (Ev E M)) = [(i, .join t)] := by
  simp [eraseMem, PoolEv.isMem]

@[simp] theorem eraseMem_faultEvs (i : Tid) (f : Fault ε) :
    eraseMem (f.evs i : List (Ev E M)) = f.evs i := by
  cases f <;> simp [Fault.evs, eraseMem, PoolEv.isMem]

@[simp] theorem Prog.noExt_step (p : Prog σ μ ε E C R M) : p.noExt.step = p.step := rfl
@[simp] theorem Prog.noExt_L (p : Prog σ μ ε E C R M) : p.noExt.L = p.L := rfl
@[simp] theorem Cfg.stateOf_noExt (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R)
    (th : Thr σ μ E C R) :
    k.stateOf p.noExt th = k.stateOf p th := rfl

@[simp] theorem Cfg.save_noExt (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R) :
    k.save p.noExt = k.save p := rfl
@[simp] theorem Cfg.after_noExt (p : Prog σ μ ε E C R M) (k : Cfg σ μ E C R) :
    k.after p.noExt = k.after p := rfl

@[simp] theorem tagMem_noExt (p : Prog σ μ ε E C R M) (i : Tid) (m m' : μ) :
    tagMem p.noExt i m m' = [] := rfl

/-- A barrier move emits no memory event, so dropping them changes nothing. -/
theorem Cfg.barMove_erase (k : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (q : BarReq C) :
    (k.barMove (ε := ε) (M := M) i th q).map eraseT = k.barMove i th q := by
  cases hb : k.barMove (ε := ε) (M := M) i th q with
  | none => rfl
  | some x =>
    cases x with
    | div s => rfl
    | ret l r =>
      obtain ⟨res, k'⟩ := r
      have : ∃ pe : PoolEv E M, l = [(i, pe)] ∧ pe.isMem = false := by
        cases res with
        | ok u =>
          cases u
          obtain ⟨pe, st, rfl, hpe, -⟩ := Cfg.barMove_ok hb
          exact ⟨pe, rfl, by cases pe <;> simp_all [PoolEv.isBarOrRdv, PoolEv.isMem]⟩
        | error f =>
          obtain ⟨b, why, -, rfl, -⟩ := Cfg.barMove_err hb
          exact ⟨_, rfl, rfl⟩
      obtain ⟨pe, rfl, hm⟩ := this
      simp [eraseT, eraseMem, hm]

/-- **The hook changes no configuration**: a move without it is the move with it, its memory
events dropped. -/
theorem move_noExt (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R) (i : Tid) :
    move p.noExt po k i = (move p po k i).map eraseT := by
  unfold move
  cases k.get i with
  | none => rfl
  | some th =>
    dsimp only
    cases th.status with
    | done r => rfl
    | run c =>
      show some _ = some _
      congr 1
      simp only [Prog.noExt_step, Cfg.stateOf_noExt]
      cases (p.step i c).run (po.thr i) (k.stateOf p th) with
      | div s => rfl
      | ret l q =>
        obtain ⟨r, s'⟩ := q
        cases r with
        | error e => simp [Cfg.answerT, Cfg.answer, eraseT]
        | ok nx =>
          simp only [Cfg.answerT, Cfg.answer]
          split <;> simp [eraseT]
    | blocked w =>
      cases w with
      | join t f =>
        simp only [Cfg.resume]
        cases k.get t with
        | none => rfl
        | some u =>
          dsimp only
          cases u.status with
          | done r =>
            cases u.joined <;> cases u.detached <;> simp [eraseT, eraseMem, PoolEv.isMem]
          | run _ | blocked _ => cases u.detached <;> simp [eraseT, eraseMem, PoolEv.isMem]
      | cond q c =>
        simp only [Cfg.resume]
        cases q k.mem <;> simp [eraseT, eraseMem]
      | bar q => exact (Cfg.barMove_erase k i th q).symm
      | detach t c =>
        simp only [Cfg.resume]
        cases k.get t with
        | none => rfl
        | some u =>
          dsimp only
          cases u.joined <;> cases u.detached <;> simp [eraseT, eraseMem, PoolEv.isMem]

theorem MoveOk.noExt {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} (h : MoveOk p po k i l k') : MoveOk p.noExt po k i (eraseMem l) k' := by
  unfold MoveOk at h ⊢; rw [move_noExt, h]; rfl

theorem MoveOk.of_noExt {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l₀ : List (Ev E M)} (h : MoveOk p.noExt po k i l₀ k') :
    ∃ l, MoveOk p po k i l k' ∧ eraseMem l = l₀ := by
  unfold MoveOk at h ⊢
  rw [move_noExt] at h
  cases hm : move p po k i with
  | none => rw [hm] at h; cases h
  | some x =>
    rw [hm] at h
    cases x with
    | div s => cases h
    | ret l q => cases h; exact ⟨l, rfl, rfl⟩

/-- Reachability with the hook gives reachability without it, the memory events dropped. -/
theorem Reach.noExt {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {l : List (Ev E M)} (h : Reach p po k l k') : Reach p.noExt po k (eraseMem l) k' := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => rw [eraseMem_append]; exact .tail ih hs.noExt

/-- Reachability without the hook is reachability with it, the memory events dropped. -/
theorem Reach.of_noExt {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R}
    {l₀ : List (Ev E M)} (h : Reach p.noExt po k l₀ k') :
    ∃ l, Reach p po k l k' ∧ eraseMem l = l₀ := by
  induction h with
  | refl => exact ⟨[], .refl _, rfl⟩
  | tail _ hs ih =>
    obtain ⟨l, hr, rfl⟩ := ih
    obtain ⟨l', hs', rfl⟩ := hs.of_noExt
    exact ⟨l ++ l', .tail hr hs', eraseMem_append _ _⟩

theorem poolStep_noExt (p : Prog σ μ ε E C R M) (po : POrc) (x : Nat × Cfg σ μ E C R) :
    poolStep p.noExt po x = eraseT (poolStep p po x) := by
  obtain ⟨n, k⟩ := x
  simp only [poolStep]
  cases k.pick (po.sched n) with
  | none => rfl
  | some i =>
    dsimp only
    rw [move_noExt]
    cases move p po k i with
    | none => rfl
    | some x =>
      cases x with
      | div s => rfl
      | ret l q => simp [T.map_ret, eraseT]

/-- **Erasure**: a run with the hook that halts also halts without it, with its memory events
dropped and the same end. -/
theorem run_noExt (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R)
    {l : List (Ev E M)} {o : Out σ μ ε E C R} (h : run p po k = .ret l o) :
    run p.noExt po k = .ret (eraseMem l) o := by
  suffices H : ∀ x l o, iter (poolStep p po) x = .ret l o →
      iter (poolStep p.noExt po) x = .ret (eraseMem l) o from H _ _ _ h
  apply iter.fixpoint_induct (poolStep p po) (fun X => ∀ x l o, X x = .ret l o →
    iter (poolStep p.noExt po) x = .ret (eraseMem l) o)
  · exact admissible_pi _ fun x => adm_at x (T.adm_of_div (fun y : T (Ev E M) (Out σ μ ε E C R) =>
      ∀ l o, y = .ret l o → iter (poolStep p.noExt po) x = .ret (eraseMem l) o)
        fun _ _ _ h => by cases h)
  · intro X ih x l o hx
    replace hx : (poolStep p po x >>= kont X) = .ret l o := hx
    rw [iter_unfold, poolStep_noExt]
    cases hs : poolStep p po x with
    | div s => rw [hs] at hx; cases hx
    | ret l₁ r =>
      rw [hs, T.ret_bind] at hx
      simp only [eraseT, T.ret_bind]
      cases r with
      | inr o' =>
        simp only [kont_inr, T.pure_eq, T.prepend_ret] at hx ⊢
        cases hx; simp
      | inl y =>
        simp only [kont_inl] at hx ⊢
        obtain ⟨l', hy, rfl⟩ := T.prepend_eq_ret hx
        rw [ih y l' o hy]; simp

/-- **Erasure, converse**: a run without the hook that halts is a halting run with it,
memory events dropped. -/
theorem run_of_noExt (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R)
    {l₀ : List (Ev E M)} {o : Out σ μ ε E C R} (h : run p.noExt po k = .ret l₀ o) :
    ∃ l, run p po k = .ret l o ∧ eraseMem l = l₀ := by
  suffices H : ∀ x l₀ o, iter (poolStep p.noExt po) x = .ret l₀ o →
      ∃ l, iter (poolStep p po) x = .ret l o ∧ eraseMem l = l₀ from H _ _ _ h
  apply iter.fixpoint_induct (poolStep p.noExt po) (fun X => ∀ x l₀ o, X x = .ret l₀ o →
    ∃ l, iter (poolStep p po) x = .ret l o ∧ eraseMem l = l₀)
  · exact admissible_pi _ fun x => adm_at x (T.adm_of_div (fun y : T (Ev E M) (Out σ μ ε E C R) =>
      ∀ l₀ o, y = .ret l₀ o → ∃ l, iter (poolStep p po) x = .ret l o ∧ eraseMem l = l₀)
        fun _ _ _ h => by cases h)
  · intro X ih x l₀ o hx
    replace hx : (poolStep p.noExt po x >>= kont X) = .ret l₀ o := hx
    rw [poolStep_noExt] at hx
    rw [iter_unfold]
    cases hs : poolStep p po x with
    | div s => rw [hs] at hx; cases hx
    | ret l₁ r =>
      rw [hs] at hx
      simp only [eraseT, T.ret_bind] at hx ⊢
      cases r with
      | inr o' =>
        simp only [kont_inr, T.pure_eq, T.prepend_ret] at hx ⊢
        cases hx; exact ⟨l₁, by simp, by simp⟩
      | inl y =>
        simp only [kont_inl] at hx ⊢
        obtain ⟨l', hy, rfl⟩ := T.prepend_eq_ret hx
        obtain ⟨l, hl, rfl⟩ := ih y l' o hy
        exact ⟨l₁ ++ l, by rw [hl]; simp, by simp⟩

/-- A run with the hook diverges exactly when the run without it does. -/
theorem run_div_iff (p : Prog σ μ ε E C R M) (po : POrc) (k : Cfg σ μ E C R) :
    (∃ s, run p po k = .div s) ↔ ∃ s, run p.noExt po k = .div s := by
  constructor
  · rintro ⟨s, hs⟩
    cases h : run p.noExt po k with
    | div s' => exact ⟨s', rfl⟩
    | ret l o =>
      obtain ⟨l', h', -⟩ := run_of_noExt p po k h
      rw [hs] at h'; cases h'
  · rintro ⟨s, hs⟩
    cases h : run p po k with
    | div s' => exact ⟨s', rfl⟩
    | ret l o => rw [run_noExt p po k h] at hs; cases hs

end FVM.Concurrency
