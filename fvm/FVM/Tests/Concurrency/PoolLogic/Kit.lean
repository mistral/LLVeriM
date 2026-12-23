import FVM.Tests.Concurrency.PoolLogic.Mutex
import FVM.Libraries.Concurrency.PoolLogic.Kit
import FVM.Libraries.Concurrency.PoolLogic.VCGen

/-!
# Tests of the pool logic's kit

The kit's consequences of adequacy, instantiated on the mutex of
`FVM.Tests.Concurrency.PoolLogic.Mutex` (two threads, a lock taken by a read and a write in one
step over the toy memory): mutual exclusion from the data cell owned in full (`adequacy_excl`), the
two threads' assertions on separate resources (`adequacy_pair`), every fault reached an allowed
error (`fault_err`, `run_fault_err`). The separation facts and the triple helpers on small examples.
The executor `lvcgen` (`FVM.Core.Memory.VCGen`, with the pool's `PoolLogic.VCGen`) on the mutex's
steps, with the toy's store and load and the mutex's lock and unlock as its specifications: the
critical sections, the lock taken or blocked, the release, the returns.
-/

namespace FVM.Tests.Concurrency.PoolLogic.Kit

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MProp
open FVM.Tests.Concurrency.PoolLogic.Mutex
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA)

/-- **Mutual exclusion** on the mutex, from the kit: the statement of `Mutex.excl`, proved by
`adequacy_excl` from the critical sections' ownership of the data cell. -/
theorem excl' (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {i j : Tid} (hij : j ≠ i) {th u : Thr TM TM Nat K Nat}
    (hi : k.get i = some th) (hj : k.get j = some u) (hc : crit th.status)
    (hc' : crit u.status) : False :=
  adequacy_excl spec (start_inv po) hr crit dc (fun _ => crit_run) (fun _ hc => crit_owns hc)
    hij hi hj hc hc'

/-- Two running threads' assertions on separate resources: `main` before the spawn is alone, so
take `main` and `A` in their critical sections. -/
example (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {i j : Tid} (hij : j ≠ i) {th u : Thr TM TM Nat K Nat}
    (hi : k.get i = some th) (hj : k.get j = some u) (hc : crit th.status)
    (hc' : crit u.status) : ∃ (x y : Role) (P Q : Perms Role) (a : Res Nat (Nat × Nat) Nat Nat),
      (stA spec.Inv spec.Post spec.Wt i x P th.status (po.thr i) (k.stateOf prog th) th.hist ∗
        stA spec.Inv spec.Post spec.Wt j y Q u.status (po.thr j) (k.stateOf prog u) u.hist) a :=
  adequacy_pair spec (start_inv po) hr hij hi hj (crit_run hc) (crit_run hc')

/-- **Every fault reached is an allowed error** (`Mutex.no_ub`, from `fault_err`). -/
example (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat} {i : Tid}
    {f : Fault TErr} (hr : Reach prog po k₀ l k) (he : MoveFault prog po k i l' f k') :
    ∃ e, f = .err e ∧ ∃ (g : Ghost Role) (th : Thr TM TM Nat K Nat) (c : K) (lt : List Nat)
      (s : TM) (b : Res Nat (Nat × Nat) Nat Nat), PInv spec po g k ∧ k.get i = some th ∧
      th.status = .run c ∧
      (prog.step i c).run (po.thr i) (k.stateOf prog th) = .ret lt (.error e, s) ∧
      spec.QE i (g.ix i) (g.perms i) c e s (th.hist ++ lt) b :=
  fault_err spec (start_inv po) hr he

example (po : POrc) {l : List (Ev Nat Unit)} {k' : Cfg TM TM Nat K Nat} {i : Tid}
    {f : Fault TErr} (h : run prog po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ ∃ (k : Cfg TM TM Nat K Nat) (g : Ghost Role) (th : Thr TM TM Nat K Nat)
      (c : K) (lt : List Nat) (s : TM) (b : Res Nat (Nat × Nat) Nat Nat), PInv spec po g k ∧
      k.get i = some th ∧ th.status = .run c ∧
      (prog.step i c).run (po.thr i) (k.stateOf prog th) = .ret lt (.error e, s) ∧
      spec.QE i (g.ix i) (g.perms i) c e s (th.hist ++ lt) b :=
  run_fault_err spec (start_inv po) h

/-! ## Separation facts -/

/-- A cell in full on each side: impossible. -/
example (r : Res Nat (Nat × Nat) Nat Nat) (x y : Nat)
    (h : (cellPt (0, 1) Perm.full x ∗ cellPt (0, 1) Perm.full y : MP) r) : False :=
  sep_full_full (fun _ h => ⟨x, h.1⟩) (fun _ h => ⟨y, h.1⟩) h

/-- Two owners agree on the value. -/
example (r : Res Nat (Nat × Nat) Nat Nat) (x y : Nat) (A : MP)
    (h : ((cellPt (0, 1) Perm.half x ∗ A) ∗ cellPt (0, 1) Perm.half y : MP) r) : x = y :=
  hasCell_agree (hasCell_sep_l (fun _ h => hasCell_sep_l (fun _ h => ⟨_, h.1⟩) h) h)
    (hasCell_sep_r (fun _ h => ⟨_, h.1⟩) h)

/-- Rearranging by `ac_rfl`. -/
example (A B C : MP) (r : Res Nat (Nat × Nat) Nat Nat) (h : ((A ∗ B) ∗ C) r) : (C ∗ (B ∗ A)) r :=
  sep_ac (by ac_rfl) h

/-! ## Triple helpers -/

/-- A pure step through the kit's `retS`, and a pure fact of the precondition. -/
example (S : TM → MP) (A : MP) (φ : Prop) :
    LTriple L (pure 3 : SemM TErr TM Nat Nat) (withS L S fun _ _ _ r => φ ∧ A r)
      (fun v => withS L S fun _ _ _ r => v = 3 ∧ A r) (fun _ _ _ _ => False) (fun _ => True) :=
  LTriple.pure_preS fun _ => LTriple.retS fun _ _ _ _ h => ⟨rfl, h⟩

example (S : TM → MP) (x : SemM TErr TM Nat Nat) :
    LTriple L x (withS L S fun _ _ _ _ => False) (fun _ _ _ _ _ => False) (fun _ _ _ _ => False)
      (fun _ => True) :=
  LTriple.of_falseS fun _ _ _ _ h => h

/-! ## The executor -/

attribute [lspec] Logic.store_fr Logic.load_fr triple_lock triple_unlock

/-- The shared resource, the lock held. -/
theorem sh_held (m : TM) : ∀ r, cellPt lk Perm.full 1 r → Sh m r := fun _ h => .inr h

/-- The shared resource, the lock free. -/
theorem sh_free (m : TM) : ∀ r, (cellPt lk Perm.full 0 ∗ anyD) r → Sh m r := fun _ h => .inl h

/-- The critical sections: a store into the data cell, then on. -/
example (i a : Tid) (P : Perms Role) : StepT i .main P (.m2 a) := by
  lvcgen [Iv, anyD] using sh_held, sh_free
example (i : Tid) (P : Perms Role) : StepT i .wa P .a1 := by
  lvcgen [Iv, anyD] using sh_held, sh_free

/-- The lock, taken or blocked (a disjunction in the specification's postcondition). -/
example (i a : Tid) (P : Perms Role) : StepT i .main P (.m1 a) := by lvcgen [Iv, Wt'] using sh_held
example (i : Tid) (P : Perms Role) : StepT i .wa P .a0 := by lvcgen [Iv, Wt'] using sh_held

/-- The release, the data cell back to the shared resource. -/
example (i a : Tid) (P : Perms Role) : StepT i .main P (.m3 a) := by lvcgen [Iv] using sh_free
example (i : Tid) (P : Perms Role) : StepT i .wa P .a2 := by lvcgen [Iv] using sh_free

/-- The returns: a join, the end. -/
example (i a : Tid) (P : Perms Role) : StepT i .main P (.m4 a) := by lvcgen [Iv, Wt']
example (i : Tid) (v : Nat) (P : Perms Role) : StepT i .main P (.m5 v) := by lvcgen [Iv, Po]
example (i : Tid) (P : Perms Role) : StepT i .wa P .a3 := by lvcgen [Iv, Po]

/-- The permissions after a spawn and a join, at other threads. -/
example (P : Perms Role) (i n t : Tid) (hn : n ≠ i) (ht : i ≠ t) :
    ((P.add n .wa).erase t) i = P i := by
  ghost_simp
example (P : Perms Role) (n : Tid) : (P.without Perms.empty).add n .main n = some .main := by
  ghost_simp

end FVM.Tests.Concurrency.PoolLogic.Kit
