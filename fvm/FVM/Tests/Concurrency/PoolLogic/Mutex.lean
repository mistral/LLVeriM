import FVM.Tests.Concurrency.PoolLogic.Logic

/-!
# The pool's program logic on a mutex: a thread blocked on a condition

The pool logic with the blocking reason `Wait.cond` (docs: pool logic, "The pool specification"):
two threads take a lock over the toy memory (`FVM.Tests.Concurrency.Pool.Toy`), the lock word
at (0,0), the data it protects at (0,1). The lock is taken in one pool step that reads the word and,
if it is `0`, writes `1` (a step is atomic, so no other thread's access comes between the read and
the write); if the word is `1`, the thread blocks until it changes (`Wait.cond`) and retries.
Unlocking stores `0`.

**The mutex's resource is the shared resource**: the shared resource `Sh` owns the
lock word in full, and the data cell with it while the word is `0`. Taking the lock moves the data
cell to the thread, releasing it moves it back. A thread blocked on the lock has its assertion at
the retry (`Wt'` on `.cond`), so its wake-up (`PSpec.wake`) is the identity; stability holds because
no thread's assertion reads the memory. Main spawns `A`; each takes the lock, stores into the data
cell (main `10`, `A` `20`) and releases it; main joins `A` and finishes with `A`'s result.

The logic shows, in every interleaving: a finished main returns `1` (`main_result`), no thread
error of a disallowed kind is reached and no join fault (`no_ub`, `run_ok`), and **mutual
exclusion**: the two threads are never in their critical sections at once (`excl`), since each
would own the data cell in full.
-/

namespace FVM.Tests.Concurrency.PoolLogic.Mutex

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr load_fr triple_of_false
  mem₀_wf own_ownPt)

/-- The lock word and the data cell. -/
def lk : Nat × Nat := (0, 0)
def dc : Nat × Nat := (0, 1)

/-- Main: `m0` spawns `A`, `m1 a` takes the lock, `m2 a` stores `10` into the data cell, `m3 a`
releases the lock, `m4 a` joins `A`, `m5 r` finishes with `r`. `A`: `a0` takes the lock, `a1`
stores `20`, `a2` releases, `a3` finishes with `1`. -/
inductive K where
  | m0
  | m1 (a : Tid)
  | m2 (a : Tid)
  | m3 (a : Tid)
  | m4 (a : Tid)
  | m5 (r : Nat)
  | a0
  | a1
  | a2
  | a3

/-- Whether the lock word is no longer `v`: the condition a blocked thread waits for. -/
def changed (v : Nat) (m : TM) : Bool := TM.cell m lk != some v

/-- **Take the lock**, then go on at `next`; or block until the word changes and retry at `c`. -/
def lock (c next : K) : SemM TErr TM Nat (Next TM TM K Nat) :=
  acc (.load lk) >>= fun v =>
    if v = 0 then acc (.store lk 1) >>= fun _ => pure (.cont next)
    else pure (.block (.cond (changed v) c))

/-- **Release the lock**, then go on at `next`. -/
def unlock (next : K) : SemM TErr TM Nat (Next TM TM K Nat) :=
  acc (.store lk 0) >>= fun _ => pure (.cont next)

def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.spawn .a0 mem₀ fun a => .m1 a)
  | _, .m1 a => lock (.m1 a) (.m2 a)
  | _, .m2 a => acc (.store dc 10) >>= fun _ => pure (.cont (.m3 a))
  | _, .m3 a => unlock (.m4 a)
  | _, .m4 a => pure (.block (.join a fun r => .m5 r))
  | _, .m5 r => pure (.done r)
  | _, .a0 => lock .a0 .a1
  | _, .a1 => acc (.store dc 20) >>= fun _ => pure (.cont .a2)
  | _, .a2 => unlock .a3
  | _, .a3 => pure (.done 1)

def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

/-! ## The specification -/

inductive Role where
  | main
  | wa

/-- The data cell, holding anything. -/
def anyD : MP := fun r => ∃ x, cellPt dc Perm.full x r

/-- **The shared resource**: the lock word in full; with the data cell while it is `0`. -/
def Sh : TM → MP := fun _ r => (cellPt lk Perm.full 0 ∗ anyD) r ∨ cellPt lk Perm.full 1 r

def Iv : Tid → Role → Perms Role → K → SA
  | _, .main, _, .m0 => fun _ _ _ r => emp r
  | _, .main, P, .m1 a => fun _ _ _ r => P a = some .wa ∧ emp r
  | _, .main, P, .m2 a => fun _ _ _ r => P a = some .wa ∧ anyD r
  | _, .main, P, .m3 a => fun _ _ _ r => P a = some .wa ∧ cellPt dc Perm.full 10 r
  | _, .main, P, .m4 a => fun _ _ _ r => P a = some .wa ∧ emp r
  | _, .main, _, .m5 v => fun _ _ _ r => v = 1 ∧ emp r
  | _, .wa, _, .a0 => fun _ _ _ r => emp r
  | _, .wa, _, .a1 => fun _ _ _ r => anyD r
  | _, .wa, _, .a2 => fun _ _ _ r => cellPt dc Perm.full 20 r
  | _, .wa, _, .a3 => fun _ _ _ r => emp r
  | _, _, _, _ => fun _ _ _ _ => False

def Po : Tid → Role → Nat → SA
  | _, _, v => fun _ _ _ r => v = 1 ∧ emp r

/-- Main waits for `A` holding its permission; a thread blocked on the lock has its assertion at
the retry. -/
def Wt' : Tid → Role → Perms Role → Wait TM K Nat → SA
  | _, .main, P, .join t f => fun _ _ _ r => P t = some .wa ∧ (∀ v, f v = .m5 v) ∧ emp r
  | i, x, P, .cond _ c => Iv i x P c
  | _, _, _, _ => fun _ _ _ _ => False

/-! ## Resources -/

theorem sep_emp_iff {P : MP} {r : Res Nat (Nat × Nat) Nat Nat} : (P ∗ emp) r ↔ P r := by
  rw [sep_comm, emp_sep]

/-- Two full owners of one cell exclude each other. -/
theorem cell_excl {A B : MP} {l : Nat × Nat} (hA : ∀ a, A a → ∃ x, a.cells l = some (Perm.full, x))
    (hB : ∀ b, B b → ∃ y, b.cells l = some (Perm.full, y)) {r : Res Nat (Nat × Nat) Nat Nat}
    (h : (A ∗ B) r) : False := by
  obtain ⟨a, b, hj, ha, hb⟩ := h
  obtain ⟨x, hx⟩ := hA a ha
  obtain ⟨y, hy⟩ := hB b hb
  have := hj.1 l
  rw [hx, hy] at this
  exact EJoin.full_excl this

theorem anyD_cell : ∀ a, anyD a → ∃ x, a.cells dc = some (Perm.full, x) :=
  fun _ ⟨x, h⟩ => ⟨x, h.1⟩

/-- The data cell sits in a separating conjunction's left part when the left part owns it. -/
theorem sep_left_cell {A B : MP} {l : Nat × Nat}
    (hA : ∀ a, A a → ∃ x, a.cells l = some (Perm.full, x)) :
    ∀ r, (A ∗ B) r → ∃ x, r.cells l = some (Perm.full, x) := by
  rintro r ⟨a, b, hj, ha, -⟩
  obtain ⟨x, hx⟩ := hA a ha
  have := hj.1 l
  rw [hx] at this
  cases hb : b.cells l with
  | none => rw [hb] at this; exact ⟨x, this⟩
  | some e =>
    obtain ⟨q, w⟩ := e
    rw [hb] at this
    exact (EJoin.full_excl this).elim

/-! ## The lock's triples -/

/-- **Taking the lock**, framed by the thread's resources `F`: from the shared resource, either the
lock was free, and the thread goes on at `next` with the data cell, the word now `1`; or it was
held, and the thread blocks on `changed 1`, retrying at `c`, everything as it was. -/
theorem triple_lock (c next : K) (F : MP) (i : Tid) :
    LTriple L (lock c next) (fun _ s _ r => (Sh (L.get s) ∗ F) r)
      (fun nx _ _ _ r => (nx = .cont next ∧ (cellPt lk Perm.full 1 ∗ (anyD ∗ F)) r) ∨
        (nx = .block (.cond (changed 1) c) ∧ (cellPt lk Perm.full 1 ∗ F) r)) (QEk i)
      (fun _ => True) := by
  -- the shared resource, by case
  have e : ∀ (o : Orc) (s : TM) (hi : List Nat) r, (Sh (L.get s) ∗ F) r →
      ∃ b : Bool, (if b then (cellPt lk Perm.full 0 ∗ (anyD ∗ F)) r
        else (cellPt lk Perm.full 1 ∗ F) r) := by
    rintro _ _ _ r ⟨a, b, hj, (hS | hS), hF⟩
    · refine ⟨true, ?_⟩
      have : ((cellPt lk Perm.full 0 ∗ anyD) ∗ F) r := ⟨a, b, hj, hS, hF⟩
      rw [sep_assoc] at this
      exact this
    · exact ⟨false, a, b, hj, hS, hF⟩
  refine (LTriple.exists (P := fun (b : Bool) _ _ _ r =>
    if b then (cellPt lk Perm.full 0 ∗ (anyD ∗ F)) r
    else (cellPt lk Perm.full 1 ∗ F) r) fun b => ?_).conseq (fun o s hi r h => e o s hi r h)
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  cases b with
  | true =>
    refine LTriple.bind
      (Q := fun v _ _ _ r => v = 0 ∧ (cellPt lk Perm.full 0 ∗ (anyD ∗ F)) r)
      ((load_fr lk 0 (anyD ∗ F) _ _).conseq (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h)) fun v => ?_
    by_cases hv : v = 0
    · subst hv
      simp only [ite_true]
      refine LTriple.bind (Q := fun _ _ _ _ r => (cellPt lk Perm.full 1 ∗ (anyD ∗ F)) r)
        ((store_fr lk 1 (anyD ∗ F) _ _).conseq (fun _ _ _ r h => ⟨0, h.2⟩)
          (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
      exact (LTriple.pure (Q := fun nx _ _ _ r => (nx = .cont next ∧
        (cellPt lk Perm.full 1 ∗ (anyD ∗ F)) r) ∨ (nx = .block (.cond (changed 1) c) ∧
        (cellPt lk Perm.full 1 ∗ F) r)) (Next.cont next)).conseq
        (fun _ _ _ _ h => .inl ⟨rfl, h⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · simp only [hv, ite_false]
      exact triple_of_false fun _ _ _ _ h => h.1
  | false =>
    refine LTriple.bind
      (Q := fun v _ _ _ r => v = 1 ∧ (cellPt lk Perm.full 1 ∗ F) r)
      ((load_fr lk 1 F _ _).conseq (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h)) fun v => ?_
    by_cases hv : v = 1
    · subst hv
      simp only [Nat.one_ne_zero, ite_false]
      exact (LTriple.pure (Q := fun nx _ _ _ r => (nx = .cont next ∧
        (cellPt lk Perm.full 1 ∗ (anyD ∗ F)) r) ∨ (nx = .block (.cond (changed 1) c) ∧
        (cellPt lk Perm.full 1 ∗ F) r)) (Next.block (.cond (changed 1) c))).conseq
        (fun _ _ _ _ h => .inr ⟨rfl, h.2⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact triple_of_false fun _ _ _ _ h => hv h.1

/-- **Releasing the lock**, by a thread that owns the data cell at `x` beside `F`: the word goes
back to `0` and the data cell to the shared resource. The shared resource cannot hold the data
cell too (`cell_excl`), so the word was `1`. -/
theorem triple_unlock (next : K) (x : Nat) (F : MP) (i : Tid) :
    LTriple L (unlock next) (fun _ s _ r => (Sh (L.get s) ∗ (cellPt dc Perm.full x ∗ F)) r)
      (fun nx _ _ _ r => nx = .cont next ∧ ((cellPt lk Perm.full 0 ∗ anyD) ∗ F) r) (QEk i)
      (fun _ => True) := by
  refine LTriple.bind
    (Q := fun _ _ _ _ r => (cellPt lk Perm.full 0 ∗ (cellPt dc Perm.full x ∗ F)) r)
    ((store_fr lk 0 (cellPt dc Perm.full x ∗ F) _ _).conseq ?_ (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ h => h)) fun _ => ?_
  · rintro _ _ _ r ⟨a, b, hj, (hS | hS), hF⟩
    · exact (cell_excl (sep_right_cell anyD_cell) (sep_left_cell fun _ h => ⟨x, h.1⟩)
        ⟨a, b, hj, hS, hF⟩).elim
    · exact ⟨1, a, b, hj, hS, hF⟩
  · refine (LTriple.pure (Q := fun nx _ _ _ r => nx = .cont next ∧
      ((cellPt lk Perm.full 0 ∗ anyD) ∗ F) r) (Next.cont next)).conseq ?_ (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ h => h)
    intro _ _ _ r h
    rw [← sep_assoc] at h
    obtain ⟨a, b, hj, ⟨a₁, a₂, hj₂, h₁, h₂⟩, hF⟩ := h
    exact ⟨rfl, a, b, hj, ⟨a₁, a₂, hj₂, h₁, x, h₂⟩, hF⟩
where
  /-- The right part of a separating conjunction owns the data cell when it does. -/
  sep_right_cell {A B : MP} {l : Nat × Nat} (hB : ∀ b, B b → ∃ x, b.cells l = some (Perm.full, x)) :
      ∀ r, (A ∗ B) r → ∃ x, r.cells l = some (Perm.full, x) := fun r h => by
    rw [sep_comm] at h
    exact sep_left_cell hB r h

/-! ## The threads' steps -/

/-- The triple each step must have (`PSpec.triple`). -/
abbrev StepT (i : Tid) (x : Role) (P : Perms Role) (c : K) : Prop :=
  LTriple prog.L (prog.step i c) (withS prog.L Sh (Iv i x P c))
    (fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i x P nx)) (QEk i) (fun _ => True)

/-- A step that ends at once, where the precondition gives the assertion after it. -/
theorem triple_pure {i : Tid} {x : Role} {P : Perms Role} {c : K} (nx : Next TM TM K Nat)
    (hs : prog.step i c = pure nx)
    (h : ∀ o s hi r, Iv i x P c o s hi r → nxA prog.L Iv Po Wt' i x P nx o s hi r) :
    StepT i x P c := by
  unfold StepT
  rw [hs]
  exact (LTriple.pure (Q := fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i x P nx)) nx).conseq
    (fun o s hi r hp => sep_mono (fun _ hb => h o s hi _ hb) r hp) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)

theorem triple_m0 (i : Tid) (P : Perms Role) : StepT i .main P .m0 :=
  triple_pure (.spawn .a0 mem₀ fun a => .m1 a) rfl fun _ _ _ r hr _ _ _ _ =>
    ⟨.wa, Perms.empty, Perms.empty_sub _, r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm,
      ⟨Perms.add_self _ _ _, hr⟩, rfl⟩

/-- Main takes the lock: with the data cell, or blocked with its assertion at the retry. -/
theorem triple_m1 (i a : Tid) (P : Perms Role) : StepT i .main P (.m1 a) := by
  by_cases hP : P a = some .wa
  · refine (triple_lock (.m1 a) (.m2 a) emp i).conseq ?_ ?_ (fun _ _ _ _ h => h)
    · rintro o s hi r ⟨b, c, hj, hS, -, hc⟩
      exact ⟨b, c, hj, hS, hc⟩
    · rintro nx o s hi r (⟨rfl, b, c, hj, hS, hc⟩ | ⟨rfl, b, c, hj, hS, hc⟩)
      · exact ⟨b, c, hj, .inr hS, hP, sep_emp_iff.1 hc⟩
      · exact ⟨b, c, hj, .inr hS, hP, hc⟩
  · exact triple_of_false fun _ _ _ _ hr => sep_elim_right hr fun _ hb => hP hb.1

/-- Main's critical section: a store into the data cell it owns. -/
theorem triple_m2 (i a : Tid) (P : Perms Role) : StepT i .main P (.m2 a) := by
  by_cases hP : P a = some .wa
  · refine LTriple.bind (Q := fun _ _ _ _ r => (cellPt dc Perm.full 10 ∗ Sh mem₀) r)
      ((store_fr dc 10 (Sh mem₀) _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
      fun _ => (LTriple.pure (Q := fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i .main P nx))
        (Next.cont (K.m3 a))).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · rintro o s h r ⟨b, c, hj, hS, -, x, hc⟩
      exact ⟨x, c, b, hj.comm, hc, hS⟩
    · rintro o s h r ⟨b, c, hj, hb, hc⟩
      exact ⟨c, b, hj.comm, hc, hP, hb⟩
  · exact triple_of_false fun _ _ _ _ hr => sep_elim_right hr fun _ hb => hP hb.1

/-- Main releases the lock, the data cell back to the shared resource. -/
theorem triple_m3 (i a : Tid) (P : Perms Role) : StepT i .main P (.m3 a) := by
  by_cases hP : P a = some .wa
  · refine (triple_unlock (.m4 a) 10 emp i).conseq ?_ ?_ (fun _ _ _ _ h => h)
    · rintro o s hi r ⟨b, c, hj, hS, -, hc⟩
      exact ⟨b, c, hj, hS, sep_emp_iff.2 hc⟩
    · rintro nx o s hi r ⟨rfl, b, c, hj, hb, hc⟩
      exact ⟨b, c, hj, .inl hb, hP, hc⟩
  · exact triple_of_false fun _ _ _ _ hr => sep_elim_right hr fun _ hb => hP hb.1

theorem triple_m4 (i a : Tid) (P : Perms Role) : StepT i .main P (.m4 a) :=
  triple_pure (.block (.join a fun r => .m5 r)) rfl fun _ _ _ _ ⟨hP, he⟩ =>
    ⟨⟨_, hP⟩, hP, fun _ => rfl, he⟩

theorem triple_m5 (i : Tid) (v : Nat) (P : Perms Role) : StepT i .main P (.m5 v) :=
  triple_pure (.done v) rfl fun _ _ _ _ h => h

theorem triple_a0 (i : Tid) (P : Perms Role) : StepT i .wa P .a0 := by
  refine (triple_lock .a0 .a1 emp i).conseq (fun _ _ _ _ h => h) ?_ (fun _ _ _ _ h => h)
  rintro nx o s hi r (⟨rfl, b, c, hj, hS, hc⟩ | ⟨rfl, b, c, hj, hS, hc⟩)
  · exact ⟨b, c, hj, .inr hS, sep_emp_iff.1 hc⟩
  · exact ⟨b, c, hj, .inr hS, hc⟩

theorem triple_a1 (i : Tid) (P : Perms Role) : StepT i .wa P .a1 := by
  refine LTriple.bind (Q := fun _ _ _ _ r => (cellPt dc Perm.full 20 ∗ Sh mem₀) r)
    ((store_fr dc 20 (Sh mem₀) _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
    fun _ => (LTriple.pure (Q := fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i .wa P nx))
      (Next.cont K.a2)).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · rintro o s h r ⟨b, c, hj, hS, x, hc⟩
    exact ⟨x, c, b, hj.comm, hc, hS⟩
  · rintro o s h r ⟨b, c, hj, hb, hc⟩
    exact ⟨c, b, hj.comm, hc, hb⟩

theorem triple_a2 (i : Tid) (P : Perms Role) : StepT i .wa P .a2 := by
  refine (triple_unlock .a3 20 emp i).conseq ?_ ?_ (fun _ _ _ _ h => h)
  · rintro o s hi r ⟨b, c, hj, hS, hc⟩
    exact ⟨b, c, hj, hS, sep_emp_iff.2 hc⟩
  · rintro nx o s hi r ⟨rfl, b, c, hj, hb, hc⟩
    exact ⟨b, c, hj, .inl hb, hc⟩

theorem triple_a3 (i : Tid) (P : Perms Role) : StepT i .wa P .a3 :=
  triple_pure (.done 1) rfl fun _ _ _ _ h => ⟨rfl, h⟩

/-! ## The specification and its consequences -/

def spec : PSpec prog Role where
  S := Sh
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x P c := by
    cases x <;> cases c
    case main.m0 => exact triple_m0 i P
    case main.m1 a => exact triple_m1 i a P
    case main.m2 a => exact triple_m2 i a P
    case main.m3 a => exact triple_m3 i a P
    case main.m4 a => exact triple_m4 i a P
    case main.m5 v => exact triple_m5 i v P
    case wa.a0 => exact triple_a0 i P
    case wa.a1 => exact triple_a1 i P
    case wa.a2 => exact triple_a2 i P
    case wa.a3 => exact triple_a3 i P
    all_goals exact triple_of_false fun _ _ _ _ hr => sep_elim_right hr fun _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  wake _ x _ _ _ _ _ _ _ _ h := by cases x <;> exact h
  stable _ _ _ x _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | b | ⟨t, c⟩) <;> cases x <;> (try cases c) <;>
      exact h
  join _ x _ _ f _ v _ _ _ _ _ _ a hxt ha := by
    cases x with
    | wa => exact (sep_elim_left ha fun _ h => h).elim
    | main =>
      obtain ⟨b, c, hj, ⟨-, hf, hb⟩, hv, hc⟩ := ha
      rw [hf v]
      subst hb hc
      exact ⟨hv, Res.Join.emp_left_iff.1 hj⟩

def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

def g₀ : Ghost Role := Ghost.start fun _ => .main

/-- `mem₀`: the lock free, the data cell beside it. -/
theorem own_free : own (cellPt lk Perm.full 0 ∗ anyD : MP) mem₀ := by
  have hun := ownPt_union (Blk := Nat) (Info := Nat) (S₁ := (· = lk)) (S₂ := (· = dc))
    (by intro l e1 e2; exact absurd (e1.symm.trans e2) (by decide)) (fun _ => Perm.full)
    (fun _ => 0)
  have ho := own_ownPt mem₀ (fun l => l = lk ∨ l = dc) (fun _ => 0) (by
    rintro l (rfl | rfl) <;> rfl)
  rw [← hun, ← cellPt_eq_ownPt, ← cellPt_eq_ownPt] at ho
  exact own_mono (fun r ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj, ha, ⟨0, hb⟩⟩) ho

theorem start_inv (po : POrc) : PInv spec po g₀ k₀ :=
  PInv.init spec po .main mem₀_wf
    (own_mono (fun r hr => ⟨r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, .inl hr, rfl⟩) own_free)

/-- **Main finishes with `A`'s result** in every interleaving. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {v : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) : v = 1 := by
  obtain ⟨x, hx, hown⟩ := adequacy_done spec (start_inv po) hr hth hd hj
  obtain rfl : x = .main := hx (by decide)
  exact own_elim hown fun _ h => h.1

/-- The critical sections: main's store and release, `A`'s. -/
def crit : Status TM K Nat → Prop
  | .run (.m2 _) | .run (.m3 _) | .run .a1 | .run .a2 => True
  | _ => False

/-- A thread in its critical section owns the data cell, whatever its index and permissions. -/
theorem crit_owns {st : Status TM K Nat} (hc : crit st) (j : Tid) (x : Role) (P : Perms Role)
    (o : Orc) (s : TM) (hi : List Nat) :
    ∀ a, stA Iv Po Wt' j x P st o s hi a → ∃ v, a.cells dc = some (Perm.full, v) := by
  intro a h
  rcases st with c | _ | _
  · cases c <;> cases x <;> simp only [crit] at hc <;> simp only [stA, Iv] at h
    · exact anyD_cell a h.2
    · exact ⟨10, h.2.1⟩
    · exact anyD_cell a h
    · exact ⟨20, h.1⟩
  · exact hc.elim
  · exact hc.elim

theorem crit_run {st : Status TM K Nat} (hc : crit st) : ∀ r, st ≠ .done r := by
  rintro r rfl; exact hc

/-- **Mutual exclusion**: in every interleaving, no two threads are in their critical sections
at once; each would own the data cell in full. -/
theorem excl (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {i j : Tid} (hij : j ≠ i) {th u : Thr TM TM Nat K Nat}
    (hi : k.get i = some th) (hj : k.get j = some u) (hc : crit th.status)
    (hc' : crit u.status) : False := by
  obtain ⟨g, ⟨-, hjd, -, hown, hok⟩, -⟩ := adequacy spec (start_inv po) hr
  have hil := Cfg.mem_ids_of_get hi
  have hjl := Cfg.mem_ids_of_get hj
  rw [sepAll_pick _ hil hok.nodup, sepAll_pick (upd _ i emp) hjl hok.nodup, upd_ne _ _ hij,
    threadAssn_of hi (joined_false hjd hi (crit_run hc)),
    threadAssn_of hj (joined_false hjd hj (crit_run hc'))]
    at hown
  exact own_elim hown fun _ hr => sep_elim_right hr fun _ hb => sep_elim_left hb fun _ hb =>
    cell_excl (crit_owns hc _ _ _ _ _ _) (sep_left_cell (crit_owns hc' _ _ _ _ _ _)) hb

/-- **No disallowed error** in any interleaving. -/
theorem no_ub (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat} {i : Tid}
    {e : TErr} (hr : Reach prog po k₀ l k) (he : MoveFault prog po k i l' (.err e) k') :
    (TErr.kind e).allowed = true :=
  safety_kind spec (fun _ _ _ _ => rfl) (start_inv po) hr he

/-- **The scheduler-driven run ends in no join fault and no disallowed error**, at every pool
oracle. -/
theorem run_ok (po : POrc) {l : List (Ev Nat Unit)} {k' : Cfg TM TM Nat K Nat} {i : Tid}
    {f : Fault TErr} (h : run prog po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (TErr.kind e).allowed = true :=
  run_safe spec (fun _ _ _ _ => rfl) po (start_inv po) h

/-! ## The runs: the waiting thread blocks and wakes -/

/-- Main's result when the run stops within `n` pool steps under schedule `sch`. -/
def mainOut (n : Nat) (sch : Nat → Nat) : Option Nat :=
  match runN prog ⟨fun _ => Orc.zero, sch⟩ n (0, k₀) with
  | .ret _ (.inr (.ok (), k)) => (k.get .root).bind fun th => match th.status with
    | .done v => some v
    | _ => none
  | _ => none

-- main first (`A` blocks on the held lock, then wakes), `A` first, alternation, pseudo-random
#guard mainOut 40 (fun _ => 0) = some 1
#guard mainOut 40 (fun _ => 1) = some 1
#guard mainOut 40 (fun n => n) = some 1
#guard (List.range 16).all fun s => mainOut 60 (fun n => (n * 7 + s * 13) / 3 % 5) = some 1

end FVM.Tests.Concurrency.PoolLogic.Mutex
