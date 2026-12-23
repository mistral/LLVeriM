import FVM.Libraries.Concurrency.Pool.Barrier.Uniform
import FVM.Libraries.Concurrency.Pool.Run.Ids

/-!
# Uniform arrivals at barriers reached in loops

The third level of `Pool.Barrier.Uniform`, **one key per phase** (docs: pool, "Uniform
arrivals"): a barrier reached at several instances, in a loop, needs the key of each phase and the
count of each thread's arrivals against the barrier's phase, which a count per thread that no move
reads (`Slots`) and the barrier's own counting (`BarAcct`) give. Every move keeps both (`PhInv`),
so the arrivals are uniform (`arrUniform_of_phSteps`) and no run faults with a key mismatch
(`no_diverge_of_phSteps`), under a property of each thread's steps with their slots (`PhSteps`).
The accounting admits only arrivals that wait for their phase and name no count, and no
rendezvous request (`PhStatus`): it needs one arrival per member per phase, and the phase's count to
be the expected number. So this level does not prove a barrier reached in a loop by arrivals that do
not wait, or that name a count: once a phase's count is below the number of members, or a thread
arrives again without waiting, a thread's `n`-th arrival need not fall in phase `n`. That is a known
limit; lifting it would count arrivals per unit of the phase's count rather than per member.

**Credits.** Freedom from barrier divergence as a property to prove follows A. Betts, N. Chong,
A. F. Donaldson, S. Qadeer and P. Thomson, "GPUVerify: A Verifier for GPU Kernels", OOPSLA 2012
(docs: credits, "The pool").
-/

namespace FVM.Concurrency

/-! ## Uniform arrivals at barriers reached in loops

`GoodSteps` gives one key per barrier, whatever the phase: each thread reaches the barrier at one
dynamic instance. An arrival in a loop is made once per iteration, and when its key carries the
iteration count the key of an arrival depends on its phase: the arrivals are uniform under
`κ b n`, the key of the `n`-th arrival at `b`. That a thread's `n`-th arrival at `b` is in phase
`n` is a property of the members together, not of one thread's steps: every member arrives once
per phase, since a phase completes only when every member has arrived or gone.

It is derived here from a per-thread property and the barrier's own counting, through an assignment
of slots that no move reads: each thread holds **slots** (`Slots`), one per membership, each with
the number of arrivals it has made. A barrier's creator holds every slot of it, at count `0`, and
hands them to the threads it spawns; an arrival hands the slot in to the barrier, the leave of the
phase gives it back one count further, a drop gives it up for good.

* **The per-thread property** (`PhSteps`) is `GoodSteps` with the slots: every step from a control
  in `G` at slots `v` ends in `G` at the same slots (`PhNext`), a spawn splitting them between
  parent and child, and an arrival at `b` carries the key `K b n` of its slot's count `n`
  (`PhStatus`).
* **The barrier's side** (`BarAcct`) is the barrier's own counting, against the slots: a barrier
  expects its slots and its members gone, a slot held is at the current phase, a slot handed in is
  at the current phase or the one before, and the arrivals of the phase are as many as the slots
  handed in at it. So a phase completes only when every slot is handed in at it
  (`BarAcct.full_all`, `BarAcct.settle`).

Every move keeps both (`PhInv`, `PhInv.step`), so a held slot's count is its barrier's phase, the
arrivals are uniform under `K` in every reachable configuration (`arrUniform_of_phSteps`), and no
run faults with a key mismatch (`no_diverge_of_phSteps`). What a program must do for it: the
creator of a barrier holds its slots until it hands them to the threads that arrive at it, and a
thread arrives at or drops only a barrier it holds a slot of. A thread may end holding a slot: its
barrier then never completes a phase again, a deadlock, not a key mismatch. -/

section Phase

variable {σ μ ε E C R M : Type}

/-- **A thread's slots at the barriers**, which no move reads: for each slot it holds and has not
handed in, the barrier and the number of arrivals the slot has made, its holder's next arrival being
the slot's arrival of that number. -/
abbrev Slots := List (Tid × Nat)

/-- **A thread status whose controls satisfy `G`**, under the slots `v` it holds and its state
`s`, every arrival carrying the key `K b n` of its slot's count `n`:

* running, or blocked on a join, a condition or a detach: `G` at the control it runs or resumes
  at;
* a barrier's creation: whatever the new barrier's id `b`, `G` at the resumption, holding `n` more
  slots of `b`, at count `0` (the creator holds every slot of the barrier it creates);
* an arrival at `b`, which waits for its phase and names no count: the thread's first slot is one
  of `b`, at count `n`; the key is `K b n`; the resumption is in `G` with the slot moved on to
  `n + 1` (an arrival that does not wait or names a count, and an operation on the pending count
  alone, are not admitted; an arrival's change of the pending count is free);
* a wait for phase `n` of `b`: the slot it arrived with is not in `v` (the barrier holds it), and
  the resumption is in `G` with it back, at `n + 1`;
* a drop at `b`: the thread's first slot is one of `b`, which it gives up; the resumption is in `G`
  without it;
* a test of a phase (`BarReq.test`), a free (`BarReq.free`), or a rendezvous request or wait
  (`BarReq.rdv`): not admitted. -/
def PhStatus (G : Slots → σ → C → Prop) (K : Tid → Nat → BKey) (v : Slots) (s : σ) :
    Status μ C R → Prop
  | .run c => G v s c
  | .done _ => True
  | .blocked (.join _ f) => ∀ r, G v s (f r)
  | .blocked (.cond _ c) => G v s c
  | .blocked (.detach _ c) => G v s c
  | .blocked (.bar (.new n _ f _)) => ∀ b, G (v ++ List.replicate n (b, 0)) s (f b)
  | .blocked (.bar (.arrive b key c opt)) => opt.wait = true ∧ opt.need = none ∧
    opt.arrives = true ∧
    ∃ n v', v = (b, n) :: v' ∧ key = K b n ∧ G ((b, n + 1) :: v') s c
  | .blocked (.bar (.phase b n c)) => G ((b, n + 1) :: v) s c
  | .blocked (.bar (.drop b _ c)) => ∃ n v', v = (b, n) :: v' ∧ G v' s c
  | .blocked (.bar (.test _ _ _)) => False
  | .blocked (.bar (.free _ _)) => False
  | .blocked (.bar (.rdv _)) => False

/-- **A step's end whose controls satisfy `G`**, from slots `v`, in state `s` after the step: going
on in `G`; a spawn that splits the slots between the child (`v₂`, at the child's state) and the
parent (`v₁`); a block (`PhStatus`), never directly a wait for a phase (only an arrival leads
there). -/
def PhNext (G : Slots → σ → C → Prop) (K : Tid → Nat → BKey) (v : Slots) (s : σ) :
    Next σ μ C R → Prop
  | .cont c => G v s c
  | .done _ => True
  | .spawn c₀ s₀ k _ => ∃ v₁ v₂, v = v₂ ++ v₁ ∧ G v₂ s₀ c₀ ∧ ∀ n, G v₁ s (k n)
  | .block (.bar (.phase _ _ _)) => False
  | .block w => PhStatus (μ := μ) (R := R) G K v s (.blocked w)

/-- **Every step from a control in `G` ends in `G`**, at the same slots (`PhNext`), whatever the
thread, its oracle, its state and the shared memory it sees: a property of the program's step
function, which does not mention the other threads. -/
def PhSteps (p : Prog σ μ ε E C R M) (G : Slots → σ → C → Prop) (K : Tid → Nat → BKey) : Prop :=
  ∀ i v c s m o l nx s', G v s c → (p.step i c).run o (p.L.set m s) = .ret l (.ok nx, s') →
    PhNext (μ := μ) G K v s' nx

/-- The slot a status has handed in to a barrier: a wait for phase `n` of `b`, as `(b, n, true)`. -/
def phSlot : Status μ C R → List (Tid × Nat × Bool)
  | .blocked (.bar (.phase b n _)) => [(b, n, true)]
  | _ => []

/-- **A thread's slots**, under the slot assignment `vw`: those it holds (`false`), then the one it
has handed in (`true`). -/
def thrSlots (vw : Tid → Slots) (th : Thr σ μ E C R) : List (Tid × Nat × Bool) :=
  (vw th.id).map (fun x => (x.1, x.2, false)) ++ phSlot th.status

/-- **Every thread's slots**, under the slot assignment `vw`. -/
def cfgSlots (k : Cfg σ μ E C R) (vw : Tid → Slots) : List (Tid × Nat × Bool) :=
  k.thr.flatMap (thrSlots vw)

/-- **Barrier `o` of id `b` agrees with the slots `S`**: a slot held is at the current phase, a
slot handed in at the current phase or at the one before (which completed); the barrier expects
its slots and the members gone; the arrivals of the phase are as many as the slots handed in at
it; and no arrival of the phase has named a count, so the phase's count is the expected one. It
does not read the pending count. -/
def BarAcct (S : List (Tid × Nat × Bool)) (b : Tid) (o : Bar) : Prop :=
  (∀ x ∈ S, x.1 = b → if x.2.2 then x.2.1 = o.phase ∨ x.2.1 + 1 = o.phase else x.2.1 = o.phase) ∧
  o.expected = S.countP (fun x => decide (x.1 = b)) + o.exited.length ∧
  o.arrived.length = S.countP (fun x => decide (x = (b, o.phase, true))) ∧
  o.need = none

/-- The agreement depends on the slots as a multiset. -/
theorem BarAcct.perm {S S' : List (Tid × Nat × Bool)} {b : Tid} {o : Bar} (hp : S.Perm S')
    (h : BarAcct S b o) : BarAcct S' b o :=
  ⟨fun x hx => h.1 x (hp.mem_iff.mpr hx), by rw [← hp.countP_eq]; exact h.2.1,
    by rw [← hp.countP_eq]; exact h.2.2.1, h.2.2.2⟩

/-- Slots of other barriers do not matter. -/
theorem BarAcct.frame {X X' R : List (Tid × Nat × Bool)} {b : Tid} {o : Bar}
    (hX : ∀ x ∈ X, x.1 ≠ b) (hX' : ∀ x ∈ X', x.1 ≠ b) (h : BarAcct (X ++ R) b o) :
    BarAcct (X' ++ R) b o := by
  have h0 : ∀ Y : List (Tid × Nat × Bool), (∀ x ∈ Y, x.1 ≠ b) →
      Y.countP (fun x => decide (x.1 = b)) = 0 ∧
      Y.countP (fun x => decide (x = (b, o.phase, true))) = 0 := by
    intro Y hY
    refine ⟨List.countP_eq_zero.mpr fun x hx => by simpa using hY x hx,
      List.countP_eq_zero.mpr fun x hx => ?_⟩
    simp only [decide_eq_true_eq]
    intro he; exact hY x hx (by rw [he])
  obtain ⟨h1, h2⟩ := h0 X hX
  obtain ⟨h1', h2'⟩ := h0 X' hX'
  refine ⟨fun x hx hb => ?_, ?_, ?_, h.2.2.2⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact absurd hb (hX' x hx)
    · exact h.1 x (List.mem_append_right _ hx) hb
  · rw [List.countP_append, h1', h.2.1, List.countP_append, h1]
  · rw [List.countP_append, h2', h.2.2.1, List.countP_append, h2]

/-- Counting the elements that satisfy `p` gives no more than counting those that satisfy `q`,
which imply `p`, only when every element satisfying `p` satisfies `q`. -/
private theorem countP_imp_of_le {α : Type} {p q : α → Bool} (hqp : ∀ x, q x = true → p x = true) :
    ∀ {S : List α}, S.countP p ≤ S.countP q → ∀ x ∈ S, p x = true → q x = true
  | [], _, x, hx, _ => by cases hx
  | y :: S, hle, x, hx, hp => by
    rw [List.countP_cons, List.countP_cons] at hle
    have hS : S.countP q ≤ S.countP p := List.countP_mono_left fun x _ h => hqp x h
    have hy : (if q y = true then 1 else 0) ≤ (if p y = true then 1 else 0) := by
      cases hq : q y
      · simp
      · simp [hqp y hq]
    rcases List.mem_cons.mp hx with rfl | hx
    · cases hq : q x
      · have h1 : (if p x = true then 1 else 0) = 1 := by simp [hp]
        have h2 : (if q x = true then 1 else 0) = 0 := by simp [hq]
        omega
      · rfl
    · exact countP_imp_of_le hqp (S := S) (by omega) x hx hp

/-- **A full phase has every slot handed in at it.** -/
theorem BarAcct.full_all {S : List (Tid × Nat × Bool)} {b : Tid} {o : Bar} (h : BarAcct S b o)
    (hf : o.full = true) : ∀ x ∈ S, x.1 = b → x = (b, o.phase, true) := by
  replace hf := ((Bar.full_iff o).1 hf).2
  simp only [Bar.counted_of_need h.2.2.2, decide_eq_true_eq] at hf
  obtain ⟨-, h2, h3, -⟩ := h
  intro x hx hb
  have := countP_imp_of_le (p := fun x => decide (x.1 = b))
    (q := fun x => decide (x = (b, o.phase, true)))
    (fun x hx => by simp only [decide_eq_true_eq] at hx ⊢; rw [hx]) (by omega) x hx
    (by simpa using hb)
  simpa using this

/-- **A full phase with no arrival has no slot left**: every slot has gone. -/
theorem BarAcct.full_gone {S : List (Tid × Nat × Bool)} {b : Tid} {o : Bar} (h : BarAcct S b o)
    (hf : o.full = true) (ha : o.arrived = []) : ∀ x ∈ S, x.1 ≠ b := by
  intro x hx hb
  have hpos : 0 < S.countP (fun x => decide (x.1 = b)) :=
    List.countP_pos_iff.2 ⟨x, hx, by simpa using hb⟩
  have h2 := h.2.1
  replace hf := ((Bar.full_iff o).1 hf).2
  simp only [Bar.counted_of_need h.2.2.2, ha, List.length_nil, decide_eq_true_eq] at hf
  omega

/-- **A phase completes only when every slot is handed in at it**; then the barrier's slots are
those handed in at the phase before, and the agreement holds of the next phase. -/
theorem BarAcct.settle {S : List (Tid × Nat × Bool)} {b : Tid} {o : Bar} (h : BarAcct S b o) :
    BarAcct S b o.settle := by
  unfold Bar.settle
  split
  · rename_i hf
    have hall := h.full_all hf
    refine ⟨fun x hx hb => ?_, h.2.1, ?_, rfl⟩
    · rw [hall x hx hb]; simp
    · simp only [List.length_nil]
      symm; refine List.countP_eq_zero.mpr fun x hx => ?_
      simp only [decide_eq_true_eq]
      intro he
      have := hall x hx (by rw [he])
      rw [he] at this; simp at this
  · exact h

/-- **An arrival recorded**, before its phase closes: the slot it hands in is at the phase, and
the agreement holds with the slot handed in. -/
theorem BarAcct.record_arrive {Rs : List (Tid × Nat × Bool)} {b i : Tid} {n : Nat} {a : BarArr}
    {o : Bar} (h : BarAcct ((b, n, false) :: Rs) b o) :
    n = o.phase ∧
      BarAcct ((b, o.phase, true) :: Rs) b { o with arrived := o.arrived ++ [(i, a)] } := by
  have hn : n = o.phase := by simpa using h.1 _ List.mem_cons_self rfl
  refine ⟨hn, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx hb => ?_, ?_, ?_, h4⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · exact h1 x (List.mem_cons_of_mem _ hx) hb
  · rw [List.countP_cons] at h2 ⊢; simpa using h2
  · rw [List.countP_cons] at h3 ⊢
    simp only [List.length_append, List.length_singleton, h3]
    simp [hn]

/-- **An arrival** that names no count, whatever it changes the pending count by: the slot it hands
in is at the phase, and the agreement holds after it, the slot handed in. -/
theorem BarAcct.arrive {Rs : List (Tid × Nat × Bool)} {b i : Tid} {n : Nat} {a : BarArr}
    {o o' : Bar} (h : BarAcct ((b, n, false) :: Rs) b o) (hnd : a.need = none)
    (har : a.arrives = true) (ha : o.arrive i a = .ok o') :
    n = o.phase ∧ BarAcct ((b, o.phase, true) :: Rs) b o' := by
  obtain ⟨hn, h'⟩ := h.record_arrive (i := i) (a := a)
  refine ⟨hn, ?_⟩
  rw [Bar.arrive_ok' ha, Bar.record_of_arrives o i hnd har]
  exact BarAcct.settle (o := { o with arrived := o.arrived ++ [(i, a)], tx := o.tx + a.tx }) h'

/-- **A leave**: the slot handed in at a phase that has completed comes back at the phase after. -/
theorem BarAcct.leave {Rs : List (Tid × Nat × Bool)} {b : Tid} {n : Nat} {o : Bar}
    (h : BarAcct ((b, n, true) :: Rs) b o) (hn : n < o.phase) :
    n + 1 = o.phase ∧ BarAcct ((b, n + 1, false) :: Rs) b o := by
  have hn' : n + 1 = o.phase := by
    have := h.1 _ List.mem_cons_self rfl
    simp only [↓reduceIte] at this; omega
  refine ⟨hn', ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx hb => ?_, ?_, ?_, h4⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · simpa using hn'
    · exact h1 x (List.mem_cons_of_mem _ hx) hb
  · rw [List.countP_cons] at h2 ⊢; simpa using h2
  · rw [List.countP_cons] at h3 ⊢
    have : ((b, n, true) : Tid × Nat × Bool) ≠ (b, o.phase, true) := by simp; omega
    simpa [this] using h3

/-- **A drop recorded**, before its phase closes: the slot leaves for good, counted among the
members gone. -/
theorem BarAcct.record_drop {Rs : List (Tid × Nat × Bool)} {b i : Tid} {n : Nat} {o : Bar}
    (h : BarAcct ((b, n, false) :: Rs) b o) :
    BarAcct Rs b (o.recordDrop i) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x hx hb => h1 x (List.mem_cons_of_mem _ hx) hb, ?_, ?_, h4⟩
  · rw [List.countP_cons] at h2
    simp only [Bar.recordDrop_expected, Bar.recordDrop_exited, List.length_append,
      List.length_singleton]
    simp at h2; omega
  · rw [List.countP_cons] at h3; simp at h3; exact h3

/-- **A drop**: the slot leaves for good, counted among the members gone. -/
theorem BarAcct.drop {Rs : List (Tid × Nat × Bool)} {b i : Tid} {n : Nat} {o o' : Bar}
    (h : BarAcct ((b, n, false) :: Rs) b o) (hd : o.drop i = .ok o') : BarAcct Rs b o' := by
  rw [Bar.drop_ok' hd]; exact h.record_drop.settle

/-- **A creation**: the creator holds every slot of the new barrier, at phase `0`. -/
theorem BarAcct.create {Rs : List (Tid × Nat × Bool)} {b : Tid} {n : Nat} {st eo : Bool}
    (hR : ∀ x ∈ Rs, x.1 ≠ b) :
    BarAcct (List.replicate n (b, 0, false) ++ Rs) b (Bar.mk' b n st eo) := by
  have h0 : Rs.countP (fun x => decide (x.1 = b)) = 0 :=
    List.countP_eq_zero.mpr fun x hx => by simpa using hR x hx
  have h0' : Rs.countP (fun x => decide (x = (b, 0, true))) = 0 :=
    List.countP_eq_zero.mpr fun x hx => by
      simp only [decide_eq_true_eq]; intro he; exact hR x hx (by rw [he])
  refine ⟨fun x hx hb => ?_, ?_, ?_, rfl⟩
  · rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]; simp [Bar.mk']
    · exact absurd hb (hR x hx)
  · simp [Bar.mk', List.countP_append, h0, List.countP_replicate]
  · simp only [Bar.mk', List.countP_append, List.countP_replicate]; simp only [Prod.mk.injEq,
      and_false, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.length_nil]
    exact h0'.symm

/-! ### The slots of a configuration -/

/-- Moving the middle of three lists to the front is a permutation. -/
private theorem perm_mid {α : Type} (A X B : List α) : (A ++ (X ++ B)).Perm (X ++ (A ++ B)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right B

/-- With distinct ids, the thread found by id `i` is one entry, every other entry another id. -/
private theorem idsOk_split {k : Cfg σ μ E C R} (hk : k.IdsOk) {i : Tid} {th : Thr σ μ E C R}
    (hth : k.get i = some th) : ∃ A B, k.thr = A ++ th :: B ∧ ∀ u ∈ A ++ B, u.id ≠ i := by
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (Cfg.get_mem hth)
  refine ⟨A, B, hAB, fun u hu he => ?_⟩
  have hnd := hk.nodup
  rw [hAB, List.map_append, List.map_cons, List.perm_middle.nodup_iff, List.nodup_cons] at hnd
  apply hnd.1
  rw [Cfg.get_id hth, ← he, ← List.map_append]
  exact List.mem_map_of_mem hu

/-- **The slots after an update of one thread**: its own slots replaced, the others' kept, under a
slot assignment that agrees with the old one on the other threads. -/
theorem cfgSlots_upd {k : Cfg σ μ E C R} {vw vw' : Tid → Slots} {i : Tid}
    {th th' : Thr σ μ E C R} (hk : k.IdsOk) (hth : k.get i = some th)
    (hvw : ∀ u ∈ k.thr, u.id ≠ i → vw' u.id = vw u.id) :
    ∃ Rs, (cfgSlots k vw).Perm (thrSlots vw th ++ Rs) ∧
      ((k.upd i th').thr.flatMap (thrSlots vw')).Perm (thrSlots vw' th' ++ Rs) ∧
      ∀ x ∈ Rs, x ∈ cfgSlots k vw := by
  obtain ⟨A, B, hAB, hne⟩ := idsOk_split hk hth
  have hmem : ∀ u ∈ A ++ B, u ∈ k.thr := fun u hu => by
    rw [hAB]; rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ hu
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hu)
  have hsl : ∀ u ∈ A ++ B, thrSlots vw' u = thrSlots vw u := fun u hu => by
    simp only [thrSlots, hvw u (hmem u hu) (hne u hu)]
  have hmap : ∀ L : List (Thr σ μ E C R), (∀ u ∈ L, u.id ≠ i) →
      (L.map fun u => if u.id = i then th' else u) = L := fun L hL => by
    induction L with
    | nil => rfl
    | cons u L ih =>
      simp only [List.map_cons, hL u List.mem_cons_self, ↓reduceIte,
        ih fun v hv => hL v (List.mem_cons_of_mem _ hv)]
  have hfl : ∀ L : List (Thr σ μ E C R), (∀ u ∈ L, u ∈ A ++ B) →
      L.flatMap (thrSlots vw') = L.flatMap (thrSlots vw) := fun L hL => by
    simp only [List.flatMap]
    rw [List.map_congr_left fun u hu => hsl u (hL u hu)]
  have hupd : (k.upd i th').thr = A ++ th' :: B := by
    simp only [Cfg.upd, hAB, List.map_append, List.map_cons, Cfg.get_id hth, ↓reduceIte]
    rw [hmap A fun u hu => hne u (List.mem_append_left _ hu),
      hmap B fun u hu => hne u (List.mem_append_right _ hu)]
  refine ⟨A.flatMap (thrSlots vw) ++ B.flatMap (thrSlots vw), ?_, ?_, fun x hx => ?_⟩
  · rw [cfgSlots, hAB, List.flatMap_append, List.flatMap_cons]
    exact perm_mid _ _ _
  · rw [hupd, List.flatMap_append, List.flatMap_cons,
      hfl A fun u hu => List.mem_append_left _ hu, hfl B fun u hu => List.mem_append_right _ hu]
    exact perm_mid _ _ _
  · rw [cfgSlots, hAB, List.flatMap_append, List.flatMap_cons]
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (List.mem_append_right _ hx)

/-- **An update that keeps a thread's slots keeps every slot.** -/
theorem cfgSlots_upd_eq {k : Cfg σ μ E C R} {vw : Tid → Slots} {i : Tid}
    {th th' : Thr σ μ E C R} (hk : k.IdsOk) (hth : k.get i = some th)
    (h : thrSlots vw th' = thrSlots vw th) :
    ((k.upd i th').thr.flatMap (thrSlots vw)).Perm (cfgSlots k vw) := by
  obtain ⟨Rs, h1, h2, -⟩ := cfgSlots_upd (vw' := vw) (th' := th') hk hth fun _ _ _ => rfl
  rw [h] at h2
  exact h2.trans h1.symm

/-- The threads' statuses after an update of thread `i`, under a slot assignment that agrees with
the old one on the other threads. -/
theorem phThr_upd {G : Slots → σ → C → Prop} {K : Tid → Nat → BKey} {k : Cfg σ μ E C R}
    {vw vw' : Tid → Slots} {i : Tid} {th' : Thr σ μ E C R}
    (h : ∀ th ∈ k.thr, PhStatus G K (vw th.id) th.st th.status) (hid : th'.id = i)
    (h' : PhStatus G K (vw' i) th'.st th'.status)
    (hvw : ∀ u ∈ k.thr, u.id ≠ i → vw' u.id = vw u.id) :
    ∀ u ∈ (k.upd i th').thr, PhStatus G K (vw' u.id) u.st u.status := by
  intro u hu
  simp only [Cfg.upd, List.mem_map] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  split
  · rw [hid]; exact h'
  · rename_i hne; rw [hvw v hv hne]; exact h v hv

/-- An update of a thread that does not decrease its count of creations decreases no thread's. -/
theorem kidsOf_upd_le {k : Cfg σ μ E C R} {i : Tid} {th th' : Thr σ μ E C R}
    (hth : k.get i = some th) (hid : th'.id = i) (hk : th.kids ≤ th'.kids) (t : Tid) :
    k.kidsOf t ≤ (k.upd i th').kidsOf t := by
  simp only [Cfg.kidsOf, Cfg.get_upd k hid t]
  split
  · subst t; simp [hth, hk]
  · exact Nat.le_refl _

/-- No thread of a configuration has an id that finds no thread. -/
private theorem get_none_ne {k : Cfg σ μ E C R} {t : Tid} (h : k.get t = none) :
    ∀ u ∈ k.thr, u.id ≠ t := by
  intro u hu he
  have := List.find?_eq_none.mp h u hu
  simp [he] at this

/-! ### The invariant -/

/-- **The slots agree with the barriers**, under the slot assignment `vw` (each thread's slots): the
ids form a spawn tree; every thread's status is in `G` at its slots (`PhStatus`); every barrier's id
is that of a creation already counted (so the next creation's id is fresh); every slot is of a
barrier that exists, and agrees with it (`BarAcct`). -/
structure PhInv (G : Slots → σ → C → Prop) (K : Tid → Nat → BKey) (k : Cfg σ μ E C R)
    (vw : Tid → Slots) : Prop where
  /-- the ids form a spawn tree -/
  ids : k.IdsOk
  /-- each thread's status is in `G` at its slots -/
  thr : ∀ th ∈ k.thr, PhStatus G K (vw th.id) th.st th.status
  /-- each barrier's id is that of a creation already counted -/
  made : ∀ o ∈ k.bars, ∃ t j, j < k.kidsOf t ∧ o.id = t.child j
  /-- each slot is of a barrier that exists -/
  has : ∀ x ∈ cfgSlots k vw, (k.bar? x.1).isSome
  /-- each barrier agrees with the slots -/
  acct : ∀ b o, k.bar? b = some o → BarAcct (cfgSlots k vw) b o

variable {G : Slots → σ → C → Prop} {K : Tid → Nat → BKey}

/-- **The next creation's id is fresh**: no barrier has it. -/
theorem PhInv.fresh {k : Cfg σ μ E C R} {vw : Tid → Slots} (h : PhInv G K k vw) {i : Tid}
    {th : Thr σ μ E C R} (hth : k.get i = some th) : k.bar? th.next = none := by
  unfold Cfg.bar?; rw [List.find?_eq_none]
  intro o ho e
  simp only [beq_iff_eq] at e
  obtain ⟨t, j, hj, e'⟩ := h.made o ho
  rw [e, Thr.next, Cfg.get_id hth, Tid.child_inj] at e'
  obtain ⟨rfl, rfl⟩ := e'
  simp [Cfg.kidsOf, hth] at hj

/-- **A move that keeps the barriers and every slot** keeps the invariant. -/
theorem PhInv.frame {k k' : Cfg σ μ E C R} {vw vw' : Tid → Slots} (h : PhInv G K k vw)
    (hids : k'.IdsOk) (hthr : ∀ th ∈ k'.thr, PhStatus G K (vw' th.id) th.st th.status)
    (hbars : k'.bars = k.bars) (hkids : ∀ t, k.kidsOf t ≤ k'.kidsOf t)
    (hsl : (cfgSlots k' vw').Perm (cfgSlots k vw)) : PhInv G K k' vw' where
  ids := hids
  thr := hthr
  made o ho := by
    obtain ⟨t, j, hj, e⟩ := h.made o (hbars ▸ ho)
    exact ⟨t, j, Nat.lt_of_lt_of_le hj (hkids t), e⟩
  has x hx := by rw [Cfg.bar?_of_bars hbars]; exact h.has x (hsl.mem_iff.mp hx)
  acct b o ho := (h.acct b o (by rwa [Cfg.bar?_of_bars hbars] at ho)).perm hsl.symm

/-- **A move that updates thread `i` alone**, its slots now `v'`, keeps the invariant when the
barriers agree with the slots after it, whatever the other threads' slots `Rs` that agreed
before. -/
theorem PhInv.upd1 {k k' : Cfg σ μ E C R} {vw : Tid → Slots} {i : Tid} {th th' : Thr σ μ E C R}
    {v' : Slots} (h : PhInv G K k vw) (hth : k.get i = some th) (hid : th'.id = i)
    (hthr : k'.thr = (k.upd i th').thr) (hids : k'.IdsOk)
    (hkids : ∀ t, k.kidsOf t ≤ k'.kidsOf t)
    (hmade : ∀ o ∈ k'.bars, o ∈ k.bars ∨ ∃ t j, j < k'.kidsOf t ∧ o.id = t.child j)
    (hst : PhStatus G K v' th'.st th'.status)
    (hhas : ∀ b, (k.bar? b).isSome → (k'.bar? b).isSome)
    (hacct : ∀ Rs, (∀ x ∈ thrSlots vw th ++ Rs, (k.bar? x.1).isSome) →
      (∀ b o, k.bar? b = some o → BarAcct (thrSlots vw th ++ Rs) b o) →
      (∀ x ∈ thrSlots (fun t => if t = i then v' else vw t) th', (k'.bar? x.1).isSome) ∧
      ∀ b o, k'.bar? b = some o →
        BarAcct (thrSlots (fun t => if t = i then v' else vw t) th' ++ Rs) b o) :
    PhInv G K k' (fun t => if t = i then v' else vw t) := by
  obtain ⟨Rs, h1, h2, h3⟩ := cfgSlots_upd (vw := vw) (vw' := fun t => if t = i then v' else vw t)
    (th' := th') h.ids hth fun u _ hne => by simp [hne]
  have hRs : ∀ x ∈ Rs, (k.bar? x.1).isSome := fun x hx => h.has x (h3 x hx)
  obtain ⟨hX', hA'⟩ := hacct Rs (fun x hx => h.has x (h1.mem_iff.mpr hx))
    fun b o ho => (h.acct b o ho).perm h1
  have hsl : (cfgSlots k' fun t => if t = i then v' else vw t).Perm
      (thrSlots (fun t => if t = i then v' else vw t) th' ++ Rs) := by
    unfold cfgSlots; rw [hthr]; exact h2
  refine ⟨hids, ?_, fun o ho => ?_, fun x hx => ?_, fun b o ho => (hA' b o ho).perm hsl.symm⟩
  · rw [hthr]
    refine phThr_upd (vw := vw) (vw' := fun t => if t = i then v' else vw t) h.thr hid ?_
      fun u _ hne => by simp [hne]
    simp only [↓reduceIte]; exact hst
  · rcases hmade o ho with ho | ho
    · obtain ⟨t, j, hj, e⟩ := h.made o ho
      exact ⟨t, j, Nat.lt_of_lt_of_le hj (hkids t), e⟩
    · exact ho
  · rcases List.mem_append.mp (hsl.mem_iff.mp hx) with hx | hx
    · exact hX' x hx
    · exact hhas _ (hRs x hx)

/-- **A step's end other than a spawn** has its status in `G` and hands in no slot. -/
theorem PhNext.status {v : Slots} {s : σ} {nx : Next σ μ C R} (h : PhNext G K v s nx)
    (hsp : ∀ c₀ s₀ f kd, nx ≠ .spawn c₀ s₀ f kd) (n : Tid) :
    PhStatus G K v s (nx.status n) ∧ phSlot (nx.status n) = [] := by
  cases nx with
  | cont c => exact ⟨h, rfl⟩
  | done r => exact ⟨trivial, rfl⟩
  | spawn c₀ s₀ f kd => exact absurd rfl (hsp c₀ s₀ f kd)
  | block w =>
    cases w with
    | join t f => exact ⟨h, rfl⟩
    | cond q c => exact ⟨h, rfl⟩
    | detach t c => exact ⟨h, rfl⟩
    | bar r =>
      cases r with
      | new n st f => exact ⟨h, rfl⟩
      | arrive b key c opt => exact ⟨h, rfl⟩
      | phase b n c => exact h.elim
      | drop b kd c => exact ⟨h, rfl⟩
      | test b sel f => exact h.elim
      | free b c => exact h.elim
      | rdv q => exact h.elim

/-- Appending threads decreases no thread's count of creations. -/
private theorem kidsOf_append_le (k : Cfg σ μ E C R) (L : List (Thr σ μ E C R)) (t : Tid) :
    k.kidsOf t ≤ ({ k with thr := k.thr ++ L } : Cfg σ μ E C R).kidsOf t := by
  simp only [Cfg.kidsOf, Cfg.get_append]
  cases k.get t <;> simp

/-- **A step that ends otherwise than by a spawn** keeps the invariant, at the same slots. -/
theorem PhInv.after_ns {p : Prog σ μ ε E C R M} {k : Cfg σ μ E C R} {vw : Tid → Slots} {i : Tid}
    {th : Thr σ μ E C R} {c : C} {l₁ : List E} {s' : σ} {nx : Next σ μ C R}
    (h : PhInv G K k vw) (hth : k.get i = some th) (hst : th.status = .run c)
    (hnx : PhNext G K (vw i) s' nx) (hsp : ∀ c₀ s₀ f kd, nx ≠ .spawn c₀ s₀ f kd)
    (hids' : (k.after p i th l₁ s' nx).IdsOk) : PhInv G K (k.after p i th l₁ s' nx) vw := by
  have hid := Cfg.get_id hth
  obtain ⟨hS, hP⟩ := hnx.status hsp th.next
  have hch : nx.child (E := E) th.next = [] := by
    cases nx <;> first | rfl | exact absurd rfl (hsp _ _ _ _)
  have hkd : nx.kids th.kids = th.kids := by
    cases nx <;> first | rfl | exact absurd rfl (hsp _ _ _ _)
  let th₁ : Thr σ μ E C R := { th with
    kids := nx.kids th.kids, st := s', hist := th.hist ++ l₁, status := nx.status th.next }
  have hthr : (k.after p i th l₁ s' nx).thr = (k.upd i th₁).thr := by
    simp only [Cfg.after, Cfg.save, hch, List.append_nil]; rfl
  refine PhInv.frame h hids' ?_ rfl ?_ ?_
  · rw [hthr]
    exact phThr_upd (th' := th₁) h.thr hid hS fun _ _ _ => rfl
  · intro t
    have : (k.after p i th l₁ s' nx).kidsOf t = (k.upd i th₁).kidsOf t := by
      simp only [Cfg.kidsOf, Cfg.get, hthr]
    rw [this]; exact kidsOf_upd_le (th' := th₁) hth hid (by simp [th₁, hkd]) t
  · unfold cfgSlots; rw [hthr]
    exact cfgSlots_upd_eq (th' := th₁) h.ids hth (by simp only [thrSlots, th₁, hP, hst]; rfl)

/-- **A spawn** keeps the invariant, the parent's slots split between it and its child. -/
theorem PhInv.after_spawn {p : Prog σ μ ε E C R M} {k : Cfg σ μ E C R} {vw : Tid → Slots}
    {i : Tid} {th : Thr σ μ E C R} {c : C} {l₁ : List E} {s' : σ} {c₀ : C} {s₀ : σ} {f : Tid → C}
    {kd : DropKind} (h : PhInv G K k vw) (hth : k.get i = some th) (hst : th.status = .run c)
    (hnx : PhNext (μ := μ) (R := R) G K (vw i) s' (.spawn c₀ s₀ f kd))
    (hids' : (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)).IdsOk) :
    ∃ vw', PhInv G K (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)) vw' := by
  obtain ⟨v₁, v₂, hv, hG₂, hG₁⟩ := hnx
  have hid := Cfg.get_id hth
  have hfr : k.get th.next = none := h.ids.fresh (Cfg.get_mem hth)
  have hne : i ≠ th.next := fun e => by rw [← e, hth] at hfr; cases hfr
  have hnone := get_none_ne hfr
  let vw' : Tid → Slots := fun t => if t = th.next then v₂ else if t = i then v₁ else vw t
  let th₁ : Thr σ μ E C R := { th with
    kids := th.kids + 1, st := s', hist := th.hist ++ l₁, status := .run (f th.next) }
  let ch : Thr σ μ E C R := { id := th.next, st := s₀, status := .run c₀ }
  have hthr : (k.after p i th l₁ s' (.spawn c₀ s₀ f kd)).thr = (k.upd i th₁).thr ++ [ch] := rfl
  have hvw : ∀ u ∈ k.thr, u.id ≠ i → vw' u.id = vw u.id := fun u hu hui => by
    simp [vw', hnone u hu, hui]
  refine ⟨vw', PhInv.frame h hids' ?_ rfl ?_ ?_⟩
  · rw [hthr]
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · refine phThr_upd (th' := th₁) h.thr hid ?_ hvw u hu
      show G (vw' i) s' (f th.next)
      simp only [vw', hne, ↓reduceIte]; exact hG₁ th.next
    · rw [List.mem_singleton.mp hu]
      show G (vw' th.next) s₀ c₀
      simp only [vw', ↓reduceIte]; exact hG₂
  · intro t
    exact Nat.le_trans (kidsOf_upd_le (th' := th₁) hth hid (Nat.le_succ _) t)
      (kidsOf_append_le (k.upd i th₁) [ch] t)
  · obtain ⟨Rs, h1, h2, -⟩ := cfgSlots_upd (th' := th₁) h.ids hth hvw
    unfold cfgSlots; rw [hthr, List.flatMap_append]
    unfold cfgSlots at h1
    refine (h2.append_right _).trans (List.Perm.trans ?_ h1.symm)
    simp only [thrSlots, th₁, ch, vw', hne, hid, ↓reduceIte, phSlot, hst, List.append_nil,
      List.flatMap_cons, List.flatMap_nil, hv, List.map_append]
    exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega

/-- **A wake-up on a join** keeps the invariant: no slot moves. -/
theorem PhInv.join {k : Cfg σ μ E C R} {vw : Tid → Slots} {i t : Tid} {th u : Thr σ μ E C R}
    {f : R → C} {r : R} (h : PhInv G K k vw) (hth : k.get i = some th)
    (hst : th.status = .blocked (.join t f)) (hu : k.get t = some u) (hus : u.status = .done r)
    (hids' : (k.wake i t th u (f r)).IdsOk) : PhInv G K (k.wake i t th u (f r)) vw := by
  have hid := Cfg.get_id hth
  have hidu := Cfg.get_id hu
  have hti : i ≠ t := fun e => by
    subst e; rw [hth] at hu; cases hu; rw [hst] at hus; cases hus
  let u' : Thr σ μ E C R := { u with joined := true }
  let th' : Thr σ μ E C R := { th with status := .run (f r) }
  have hids₁ : (k.upd t u').IdsOk := Cfg.IdsOk.of_map_eq (k.map_idk_upd hu h.ids hidu rfl) h.ids
  have hth₁ : (k.upd t u').get i = some th := by
    rw [Cfg.get_upd_ne k (th := u') hidu hti]; exact hth
  have hthr₁ := phThr_upd (th' := u') (vw' := vw) h.thr hidu
    (by have := h.thr u (Cfg.get_mem hu); rw [hidu] at this; exact this) fun _ _ _ => rfl
  refine PhInv.frame h hids' ?_ rfl ?_ ?_
  · refine phThr_upd (k := k.upd t u') (th' := th') hthr₁ hid ?_ fun _ _ _ => rfl
    have := h.thr th (Cfg.get_mem hth); rw [hst, hid] at this; exact this r
  · intro t'
    exact Nat.le_trans (kidsOf_upd_le (th' := u') hu hidu (Nat.le_refl _) t')
      (kidsOf_upd_le (th' := th') hth₁ hid (Nat.le_refl _) t')
  · refine (cfgSlots_upd_eq (k := k.upd t u') (th' := th') hids₁ hth₁ ?_).trans
      (cfgSlots_upd_eq (th' := u') h.ids hu rfl)
    simp only [thrSlots, th', hst]; rfl

/-- **A wake-up on a condition** keeps the invariant: no slot moves. -/
theorem PhInv.wake {k : Cfg σ μ E C R} {vw : Tid → Slots} {i : Tid} {th : Thr σ μ E C R}
    {q : μ → Bool} {c : C} (h : PhInv G K k vw) (hth : k.get i = some th)
    (hst : th.status = .blocked (.cond q c)) (hids' : (k.unblock i th c).IdsOk) :
    PhInv G K (k.unblock i th c) vw := by
  have hid := Cfg.get_id hth
  let th' : Thr σ μ E C R := { th with status := .run c }
  refine PhInv.frame h hids' ?_ rfl (kidsOf_upd_le (th' := th') hth hid (Nat.le_refl _)) ?_
  · refine phThr_upd (th' := th') h.thr hid ?_ fun _ _ _ => rfl
    have := h.thr th (Cfg.get_mem hth); rw [hst, hid] at this; exact this
  · exact cfgSlots_upd_eq (th' := th') h.ids hth (by simp only [thrSlots, th', hst]; rfl)

/-- **A detach** keeps the invariant: no slot moves. -/
theorem PhInv.detach {k : Cfg σ μ E C R} {vw : Tid → Slots} {i t : Tid} {th u : Thr σ μ E C R}
    {c : C} (h : PhInv G K k vw) (hth : k.get i = some th)
    (hst : th.status = .blocked (.detach t c)) (hu : k.get t = some u)
    (hids' : (k.detachT i t th u c).IdsOk) : PhInv G K (k.detachT i t th u c) vw := by
  have hid := Cfg.get_id hth
  have hidu := Cfg.get_id hu
  have hG : PhStatus G K (vw i) th.st (.run c : Status μ C R) := by
    have := h.thr th (Cfg.get_mem hth); rw [hst, hid] at this; exact this
  by_cases hti : t = i
  · rw [Cfg.detachT, ite_eq_left hti] at hids' ⊢
    let th' : Thr σ μ E C R := { th with detached := true, status := .run c }
    refine PhInv.frame h hids' ?_ rfl (kidsOf_upd_le (th' := th') hth hid (Nat.le_refl _)) ?_
    · exact phThr_upd (th' := th') h.thr hid hG fun _ _ _ => rfl
    · exact cfgSlots_upd_eq (th' := th') h.ids hth (by simp only [thrSlots, th', hst]; rfl)
  · rw [Cfg.detachT, ite_eq_right hti] at hids' ⊢
    let u' : Thr σ μ E C R := { u with detached := true }
    let th' : Thr σ μ E C R := { th with status := .run c }
    have hids₁ : (k.upd t u').IdsOk :=
      Cfg.IdsOk.of_map_eq (k.map_idk_upd hu h.ids hidu rfl) h.ids
    have hth₁ : (k.upd t u').get i = some th := by
      rw [Cfg.get_upd_ne k (th := u') hidu (Ne.symm hti)]; exact hth
    have hthr₁ := phThr_upd (th' := u') (vw' := vw) h.thr hidu
      (by have := h.thr u (Cfg.get_mem hu); rw [hidu] at this; exact this) fun _ _ _ => rfl
    refine PhInv.frame h hids' ?_ rfl ?_ ?_
    · exact phThr_upd (k := k.upd t u') (th' := th') hthr₁ hid hG fun _ _ _ => rfl
    · intro t'
      exact Nat.le_trans (kidsOf_upd_le (th' := u') hu hidu (Nat.le_refl _) t')
        (kidsOf_upd_le (th' := th') hth₁ hid (Nat.le_refl _) t')
    · refine (cfgSlots_upd_eq (k := k.upd t u') (th' := th') hids₁ hth₁ ?_).trans
        (cfgSlots_upd_eq (th' := u') h.ids hu rfl)
      simp only [thrSlots, th', hst]; rfl

/-- The slots a thread holds, as held. -/
abbrev heldSlots (v : Slots) : List (Tid × Nat × Bool) := v.map fun x => (x.1, x.2, false)

/-- **A barrier's creation** keeps the invariant: its creator holds every slot of it. -/
theorem PhInv.create {k : Cfg σ μ E C R} {vw : Tid → Slots} {i : Tid} {th : Thr σ μ E C R}
    {n : Nat} {st eo : Bool} {f : Tid → C} (h : PhInv G K k vw) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.new n st f eo)))
    (hids' : (k.create i th n st (f th.next) eo).IdsOk) :
    ∃ vw', PhInv G K (k.create i th n st (f th.next) eo) vw' := by
  have hid := Cfg.get_id hth
  have hfr := h.fresh hth
  have hS : ∀ b, G (vw i ++ List.replicate n (b, 0)) th.st (f b) := by
    have := h.thr th (Cfg.get_mem hth); rw [hst, hid] at this; exact this
  let th' : Thr σ μ E C R := { th with kids := th.kids + 1, status := .run (f th.next) }
  have hkid : ∀ t, (k.create i th n st (f th.next) eo).kidsOf t = (k.upd i th').kidsOf t :=
    fun _ => rfl
  refine ⟨_, PhInv.upd1 (th' := th') (v' := vw i ++ List.replicate n (th.next, 0)) h hth hid rfl
    hids' (fun t => by rw [hkid]; exact kidsOf_upd_le (th' := th') hth hid (Nat.le_succ _) t) ?_
    (hS th.next) ?_
    ?_⟩
  · intro o ho
    rcases List.mem_append.mp ho with ho | ho
    · exact .inl ho
    · rw [List.mem_singleton.mp ho]
      refine .inr ⟨i, th.kids, ?_, by simp [Bar.mk', Thr.next, hid]⟩
      rw [hkid]; simp [Cfg.kidsOf, Cfg.get_upd k (th := th') hid, hth, th']
  · intro b hb
    rw [Cfg.bar?_create_of hfr]; split <;> simp [hb]
  · intro Rs hRs hA
    have hX0 : thrSlots vw th = heldSlots (vw i) := by simp [thrSlots, hst, hid, phSlot]
    have hX :
        thrSlots (fun t => if t = i then vw i ++ List.replicate n (th.next, 0) else vw t) th' =
        heldSlots (vw i) ++ List.replicate n (th.next, 0, false) := by
      simp [thrSlots, th', hid, phSlot, List.map_replicate]
    rw [hX0] at hRs hA
    have hne : ∀ x ∈ heldSlots (vw i) ++ Rs, x.1 ≠ th.next := fun x hx e => by
      have := hRs x hx; rw [e, hfr] at this; cases this
    rw [hX]
    refine ⟨fun x hx => ?_, fun b o ho => ?_⟩
    · rw [Cfg.bar?_create_of hfr]
      rcases List.mem_append.mp hx with hx | hx
      · simp [hne x (List.mem_append_left _ hx), hRs x (List.mem_append_left _ hx)]
      · rw [List.eq_of_mem_replicate hx]; simp
    · rw [Cfg.bar?_create_of hfr] at ho
      split at ho
      · rename_i hb
        cases ho; subst hb
        refine (BarAcct.create hne).perm ?_
        exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega
      · rename_i hb
        refine (BarAcct.frame (X := []) (X' := List.replicate n (th.next, 0, false))
          (R := heldSlots (vw i) ++ Rs) (by simp)
          (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact fun e => hb e.symm)
          (by simpa using hA b o ho)).perm ?_
        exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega

/-- After `o'` replaced a barrier of its id, every barrier is an old one or `o'`, whose id is an
old one's. -/
theorem made_setBar {k : Cfg σ μ E C R} {vw : Tid → Slots} (h : PhInv G K k vw) {o' : Bar}
    {k' : Cfg σ μ E C R} (hbars : k'.bars = (k.setBar o').bars)
    (hkids : ∀ t, k.kidsOf t ≤ k'.kidsOf t) :
    ∀ o ∈ k'.bars, o ∈ k.bars ∨ ∃ t j, j < k'.kidsOf t ∧ o.id = t.child j := by
  intro o ho
  rw [hbars] at ho
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ho
  split
  · rename_i hu'
    obtain ⟨t, j, hj, e⟩ := h.made u hu
    exact .inr ⟨t, j, Nat.lt_of_lt_of_le hj (hkids t), by rw [← hu', e]⟩
  · exact .inl hu

/-- **An arrival** keeps the invariant: the slot it hands in was at the phase (`PhStatus` admits
only an arrival that waits and names no count). -/
theorem PhInv.arrive {k : Cfg σ μ E C R} {vw : Tid → Slots} {i : Tid} {th : Thr σ μ E C R}
    {b : Tid} {key : BKey} {c : C} {opt : ArrOpt} {o o' : Bar} (h : PhInv G K k vw)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar (.arrive b key c opt)))
    (ho : k.bar? b = some o) (ha : o.arrive i (opt.arr key) = .ok o')
    (hids' : ((k.setBar o').upd i { th with status := opt.after b o.phase c }).IdsOk) :
    ∃ vw', PhInv G K ((k.setBar o').upd i { th with status := opt.after b o.phase c }) vw' := by
  have hid := Cfg.get_id hth
  obtain ⟨hw, hnd, har, n, v', hv, -, hG⟩ : opt.wait = true ∧ opt.need = none ∧
      opt.arrives = true ∧
      ∃ n v', vw i = (b, n) :: v' ∧ key = K b n ∧ G ((b, n + 1) :: v') th.st c := by
    have := h.thr th (Cfg.get_mem hth); rw [hst, hid] at this; exact this
  rw [ArrOpt.arr, hnd, har] at ha
  rw [ArrOpt.after_wait hw] at hids' ⊢
  have hmem : (b, n, false) ∈ cfgSlots k vw :=
    List.mem_flatMap.mpr ⟨th, Cfg.get_mem hth, by simp [thrSlots, hid, hv]⟩
  have hn : n = o.phase := by simpa using (h.acct b o ho).1 _ hmem rfl
  have hob : o'.id = b := by rw [Bar.arrive_id ha, Cfg.bar?_id ho]
  let th' : Thr σ μ E C R := { th with status := .blocked (.bar (.phase b o.phase c)) }
  have hbar : ∀ b', ((k.setBar o').upd i th').bar? b' = if b' = b then some o' else k.bar? b' :=
    Cfg.bar?_setBar_of ho hob
  have hkids : ∀ t, k.kidsOf t ≤ ((k.setBar o').upd i th').kidsOf t :=
    kidsOf_upd_le (th' := th') hth hid (Nat.le_refl _)
  refine ⟨_, PhInv.upd1 (th' := th') (v' := v') h hth hid rfl hids' hkids
    (made_setBar h rfl hkids) (by show G _ _ _; rw [← hn]; exact hG) ?_ ?_⟩
  · intro b' hb'; rw [hbar]; split <;> simp [hb']
  · intro Rs hRs hA
    have hX0 : thrSlots vw th = (b, n, false) :: heldSlots v' := by
      simp [thrSlots, hst, hid, phSlot, hv]
    have hX : thrSlots (fun t => if t = i then v' else vw t) th' =
        heldSlots v' ++ [(b, o.phase, true)] := by
      simp [thrSlots, th', hid, phSlot]
    rw [hX0] at hRs hA
    rw [hX]
    refine ⟨fun x hx => ?_, fun b' o'' ho'' => ?_⟩
    · rw [hbar]
      rcases List.mem_append.mp hx with hx | hx
      · have := hRs x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
        split <;> simp [this]
      · rw [List.mem_singleton.mp hx]; simp
    · rw [hbar] at ho''
      split at ho''
      · rename_i hb'; subst b'; cases ho''
        have := (BarAcct.arrive (Rs := heldSlots v' ++ Rs) (by simpa using hA b o ho) rfl rfl ha).2
        exact this.perm (by simp [List.perm_middle.symm])
      · rename_i hb'
        refine (BarAcct.frame (X := [(b, n, false)]) (X' := [(b, o.phase, true)])
          (R := heldSlots v' ++ Rs) (by simpa using fun e => hb' e.symm)
          (by simpa using fun e => hb' e.symm) (by simpa using hA b' o'' ho'')).perm ?_
        simp [List.perm_middle.symm]

/-- **A leave** keeps the invariant: the slot comes back at the phase after the one it was handed in
at. -/
theorem PhInv.leave {k : Cfg σ μ E C R} {vw : Tid → Slots} {i : Tid} {th : Thr σ μ E C R}
    {b : Tid} {n : Nat} {c : C} {o : Bar} (h : PhInv G K k vw) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.phase b n c))) (ho : k.bar? b = some o)
    (hn : n < o.phase) (hids' : (k.unblock i th c).IdsOk) :
    ∃ vw', PhInv G K (k.unblock i th c) vw' := by
  have hid := Cfg.get_id hth
  have hG : G ((b, n + 1) :: vw i) th.st c := by
    have := h.thr th (Cfg.get_mem hth); rw [hst, hid] at this; exact this
  let th' : Thr σ μ E C R := { th with status := .run c }
  refine ⟨_, PhInv.upd1 (th' := th') (v' := (b, n + 1) :: vw i) h hth hid rfl hids'
    (kidsOf_upd_le (th' := th') hth hid (Nat.le_refl _)) (fun o ho => .inl ho) hG
    (fun _ h => h) ?_⟩
  intro Rs hRs hA
  have hX0 : thrSlots vw th = heldSlots (vw i) ++ [(b, n, true)] := by
    simp [thrSlots, hst, hid, phSlot]
  have hX : thrSlots (fun t => if t = i then (b, n + 1) :: vw i else vw t) th' =
      (b, n + 1, false) :: heldSlots (vw i) := by
    simp [thrSlots, th', hid, phSlot]
  rw [hX0] at hRs hA
  rw [hX]
  have hp : (heldSlots (vw i) ++ [(b, n, true)] ++ Rs).Perm
      ((b, n, true) :: (heldSlots (vw i) ++ Rs)) := by simp [List.perm_middle]
  refine ⟨fun x hx => ?_, fun b' o' ho' => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · show ((k.unblock i th c).bar? b).isSome = true
      have : (k.unblock i th c).bar? b = k.bar? b := rfl
      rw [this, ho]; rfl
    · exact hRs x (hp.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
  · have ho'' : k.bar? b' = some o' := ho'
    by_cases hb : b' = b
    · subst hb; rw [ho] at ho''; cases ho''
      exact (BarAcct.leave ((hA b' o ho).perm hp) hn).2
    · exact BarAcct.frame (X := [(b, n, true)]) (X' := [(b, n + 1, false)])
        (R := heldSlots (vw i) ++ Rs) (by simpa using fun e => hb e.symm)
        (by simpa using fun e => hb e.symm) ((hA b' o' ho'').perm hp)

/-- **A drop** keeps the invariant: the slot leaves for good, among the members gone. -/
theorem PhInv.drop {k : Cfg σ μ E C R} {vw : Tid → Slots} {i : Tid} {th : Thr σ μ E C R}
    {b : Tid} {kd : DropKind} {c : C} {o o' : Bar} (h : PhInv G K k vw) (hth : k.get i = some th)
    (hst : th.status = .blocked (.bar (.drop b kd c))) (ho : k.bar? b = some o)
    (hd : o.drop i = .ok o') (hids' : ((k.setBar o').unblock i th c).IdsOk) :
    ∃ vw', PhInv G K ((k.setBar o').unblock i th c) vw' := by
  have hid := Cfg.get_id hth
  obtain ⟨n, v', hv, hG⟩ : ∃ n v', vw i = (b, n) :: v' ∧ G v' th.st c := by
    have := h.thr th (Cfg.get_mem hth); rw [hst, hid] at this; exact this
  have hob : o'.id = b := by rw [Bar.drop_id hd, Cfg.bar?_id ho]
  let th' : Thr σ μ E C R := { th with status := .run c }
  have hbar : ∀ b', ((k.setBar o').unblock i th c).bar? b' =
      if b' = b then some o' else k.bar? b' := Cfg.bar?_setBar_of ho hob
  have hkids : ∀ t, k.kidsOf t ≤ ((k.setBar o').unblock i th c).kidsOf t :=
    kidsOf_upd_le (th' := th') hth hid (Nat.le_refl _)
  refine ⟨_, PhInv.upd1 (th' := th') (v' := v') h hth hid rfl hids' hkids
    (made_setBar h rfl hkids) hG ?_ ?_⟩
  · intro b' hb'; rw [hbar]; split <;> simp [hb']
  · intro Rs hRs hA
    have hX0 : thrSlots vw th = (b, n, false) :: heldSlots v' := by
      simp [thrSlots, hst, hid, phSlot, hv]
    have hX : thrSlots (fun t => if t = i then v' else vw t) th' = heldSlots v' := by
      simp [thrSlots, th', hid, phSlot]
    rw [hX0] at hRs hA
    rw [hX]
    refine ⟨fun x hx => ?_, fun b' o'' ho'' => ?_⟩
    · rw [hbar]
      have := hRs x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
      split <;> simp [this]
    · rw [hbar] at ho''
      split at ho''
      · rename_i hb'; subst b'; cases ho''
        exact BarAcct.drop (by simpa using hA b o ho) hd
      · rename_i hb'
        simpa using BarAcct.frame (X := [(b, n, false)]) (X' := []) (R := heldSlots v' ++ Rs)
          (by simpa using fun e => hb' e.symm) (by simp) (by simpa using hA b' o'' ho'')

/-- **Every move keeps the invariant**, for some slot assignment, when the program's steps keep `G`
(`PhSteps`). -/
theorem PhInv.step {p : Prog σ μ ε E C R M} {po : POrc} {k k' : Cfg σ μ E C R} {i : Tid}
    {l : List (Ev E M)} {vw : Tid → Slots} (hp : PhSteps p G K) (h : PhInv G K k vw)
    (hs : MoveOk p po k i l k') : ∃ vw', PhInv G K k' vw' := by
  have hids' : k'.IdsOk := hs.cases.idsOk h.ids
  cases hs.cases with
  | @step th c l₁ nx s' hth hst hrun _ =>
    have hc : G (vw i) th.st c := by
      have := h.thr th (Cfg.get_mem hth); rw [hst, Cfg.get_id hth] at this; exact this
    have hnx := hp i (vw i) c th.st k.mem (po.thr i) l₁ nx s' hc hrun
    cases nx with
    | spawn c₀ s₀ f kd => exact PhInv.after_spawn h hth hst hnx hids'
    | cont c' => exact ⟨vw, PhInv.after_ns h hth hst hnx (fun _ _ _ _ e => by cases e) hids'⟩
    | done r => exact ⟨vw, PhInv.after_ns h hth hst hnx (fun _ _ _ _ e => by cases e) hids'⟩
    | block w => exact ⟨vw, PhInv.after_ns h hth hst hnx (fun _ _ _ _ e => by cases e) hids'⟩
  | @join th u t f r hth hst hu hus _ => exact ⟨vw, PhInv.join h hth hst hu hus hids'⟩
  | @wake th q c hth hst _ => exact ⟨vw, PhInv.wake h hth hst hids'⟩
  | @detach th u t c hth hst hu _ _ => exact ⟨vw, PhInv.detach h hth hst hu hids'⟩
  | @bar th r _ _ hth hst hm =>
    cases r with
    | new n st f eo =>
      simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl⟩ := hm
      exact PhInv.create h hth hst hids'
    | arrive b key c opt =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · rename_i o ho
        split at hm
        · cases hm
        · rename_i o' ha
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨-, -, rfl⟩ := hm
          exact PhInv.arrive h hth hst ho ha hids'
    | phase b n c =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · rename_i o ho
        split at hm
        · rename_i hn
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨-, -, rfl⟩ := hm
          exact PhInv.leave h hth hst ho hn hids'
        · split at hm <;> cases hm
    | test b sel f =>
      exfalso
      have := h.thr th (Cfg.get_mem hth); rw [hst] at this; exact this
    | free b c =>
      exfalso
      have := h.thr th (Cfg.get_mem hth); rw [hst] at this; exact this
    | drop b kd c =>
      simp only [Cfg.barMove] at hm
      split at hm
      · cases hm
      · rename_i o ho
        split at hm
        · cases hm
        · rename_i o' hd
          simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hm
          obtain ⟨-, -, rfl⟩ := hm
          exact PhInv.drop h hth hst ho hd hids'
    | rdv q =>
      have := h.thr th (Cfg.get_mem hth)
      rw [hst] at this
      exact this.elim

/-- **Every reachable configuration keeps the invariant**, for some slot assignment. -/
theorem phInv_reach {p : Prog σ μ ε E C R M} {po : POrc} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} {vw₀ : Tid → Slots} (hp : PhSteps p G K) (h₀ : PhInv G K k₀ vw₀)
    (hr : Reach p po k₀ l k) : ∃ vw, PhInv G K k vw := by
  induction hr with
  | refl => exact ⟨vw₀, h₀⟩
  | tail _ hs ih =>
    obtain ⟨vw, h⟩ := ih
    exact PhInv.step hp h hs

/-- **The pool's start**: one thread, holding no slot, at a control in `G`. -/
theorem PhInv.init {m : μ} {s₀ : σ} {c₀ : C} (h : G [] s₀ c₀) :
    PhInv (R := R) (E := E) G K (Cfg.init m s₀ c₀) fun _ => [] where
  ids := Cfg.init_idsOk m s₀ c₀
  thr th hth := by
    simp only [Cfg.init, List.mem_singleton] at hth
    subst hth; exact h
  made o ho := by simp [Cfg.init] at ho
  has x hx := by simp [cfgSlots, Cfg.init, thrSlots, phSlot] at hx
  acct b o ho := by simp [Cfg.bar?, Cfg.init] at ho

/-- **The invariant gives uniform arrivals under `K`**: a thread about to arrive at `b` holds a
slot of `b` at count `n`, which is `b`'s phase, and carries the key `K b n`. -/
theorem PhInv.arrUniform {k : Cfg σ μ E C R} {vw : Tid → Slots} (h : PhInv G K k vw) :
    ArrUniform K k := by
  refine ⟨fun i th b key c opt hth hst o ho => ?_, fun i th hth r key ms v kd f hst => ?_⟩
  · have := h.thr th (Cfg.get_mem hth)
    rw [hst] at this
    obtain ⟨-, -, -, n, v', hv, hkey, -⟩ := this
    have hmem : (b, n, false) ∈ cfgSlots k vw :=
      List.mem_flatMap.mpr ⟨th, Cfg.get_mem hth, by simp [thrSlots, hv]⟩
    have hn : n = o.phase := by simpa using (h.acct b o ho).1 _ hmem rfl
    rw [hkey, hn]
  · have := h.thr th (Cfg.get_mem hth)
    rw [hst] at this
    exact this.elim

/-- **A program whose steps keep `G` has uniform arrivals under `K` in every reachable
configuration**, from one thread at a control in `G` holding no slot: each thread's `n`-th arrival
at a barrier carries `K b n` (`PhSteps`), and every member of a barrier arrives once per phase,
since the barrier expects exactly the slots its creator was given (`PhInv`), so the `n`-th arrival
is at phase `n`. -/
theorem arrUniform_of_phSteps {p : Prog σ μ ε E C R M} {po : POrc} {m : μ} {s₀ : σ} {c₀ : C}
    {k : Cfg σ μ E C R} {l : List (Ev E M)} (hp : PhSteps p G K) (h₀ : G [] s₀ c₀)
    (hr : Reach p po (Cfg.init m s₀ c₀) l k) : ArrUniform K k := by
  obtain ⟨vw, h⟩ := phInv_reach hp (PhInv.init (K := K) h₀) hr
  exact h.arrUniform

/-- **A program whose steps keep `G` never faults with a key mismatch**: `no_diverge`, its
uniformity discharged by `arrUniform_of_phSteps`. -/
theorem no_diverge_of_phSteps {p : Prog σ μ ε E C R M} {po : POrc} {m : μ} {s₀ : σ} {c₀ : C}
    {k k' : Cfg σ μ E C R} {l l' : List (Ev E M)} {i b : Tid} (hp : PhSteps p G K)
    (h₀ : G [] s₀ c₀) (hr : Reach p po (Cfg.init m s₀ c₀) l k)
    (he : MoveFault p po k i l' (.bar b .diverge) k') : False :=
  no_diverge (KeysOk.of_nil rfl) (fun _ _ h => arrUniform_of_phSteps hp h₀ h) hr he

end Phase

end FVM.Concurrency
