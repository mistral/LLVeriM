import FVM.Tests.Concurrency.Pool.Toy
import FVM.Tests.Core.Memory.Bridge
import FVM.Libraries.Concurrency.PoolLogic.Logic

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.Logic`

Programs over the memory layer's toy (`TM`, block 0 of four cells), each with a specification
whose threads have roles as specification indices:

1. **Hand-over** (`HandOver`): main spawns a child that stores 2 into its own cell (0,1) and 7
   into the shared cell (0,2); main stores 3 into the shared cell, joins the child, loads (0,1)
   and finishes with it. The shared cell is the shared resource, owned by no thread; (0,1) goes
   to the child at the spawn and back to main at the join. The logic proves that main finishes
   with 2 in every interleaving (`main_result`): the child's postcondition is the one main chose
   at the spawn, not one fixed by the child's id. Its error assertions are `kindQE` for the
   program's classifier (`TErr.kind`), so no UB is reported for any model (`no_report`) and
   `arb_sound` applies. Every interleaving is also run (`explore`, which reports those its bound on
   moves cuts): each ends with 2, and none is cut.
2. **Fork/join with two workers** (`ForkJoin`): main spawns `A`, which stores 10 into (0,0) and
   finishes with 1, then `B`, which stores 20 into (0,1) and finishes with 2; main joins `A`, then
   `B`, loads both cells and finishes with `100 * a + 1000 * b + x + y`. Each join hands back that
   worker's own cell and result: main finishes with 2130 (`main_result`).
3. **A sibling join** (`Sibling`): main spawns `A`, which finishes with 7, then `B`, passing it
   the permission to join `A`; `B` joins `A` and finishes with its result plus one; main joins `B`
   and finishes with 8 (`main_result`).
4. **Bad joins** (`BadJoin`), on the toy language: a self-join, a join of a thread not created
   yet, a second join, a join of a detached thread and a second detach each reach a join fault, so
   no specification's invariant holds at their start (`no_spec`).
5. **A detach** (`Detach`): main spawns `A`, which finishes with 7, detaches it, consuming the
   permission to join it, and finishes with 1; nobody joins `A`. The logic proves that main
   finishes with 1 in every interleaving (`main_result`), and that the run ends in no join fault
   (`run_ok`).
6. **A child started by an unordered spawn** (`Agent`): main spawns `A`, which finishes with 7,
   then spawns `B` with a spawn that orders nothing, passing it the permission to join `A`; `B`
   joins `A` and finishes with its result plus one; main joins `B` and finishes with 8 in every
   interleaving (`main_result`). `B` receives a permission and pure facts at its spawn, no
   resource; what it learns comes through the join.
7. **An unordered spawn passes no cell** (`noCell`): when the child's assertion at its start owns
   a cell, the assertion after an unordered spawn does not hold, whatever the parent's.
8. **The detach at its defaults** (`joinAtDefaults`): a component that leaves `PGhost`'s fields
   `detached` and `detach` at their defaults, the join's `joined` and `join`, proves the detach's
   laws by the join's proofs; at those defaults `stK`, `wtK`, `ok_detach` and `bar_step` read the
   join's data, and the detach's laws are laws of the join, from which `view_join` follows.
-/

namespace FVM.Tests.Concurrency.PoolLogic.Logic

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc Runs)

abbrev L : Lens TM TM := Lens.self TM
abbrev MP := MProp Nat (Nat × Nat) Nat Nat
abbrev SA := SAssn Nat (Nat × Nat) Nat Nat TM Nat
abbrev QEk : Tid → SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat :=
  fun _ => kindQE TErr.kind fun _ _ _ _ => True

/-! ## Rules on the toy's operations, framed -/

/-- A store into a fully owned cell, with a frame `F`. -/
theorem store_fr (l : Nat × Nat) (w : Nat) (F : MP)
    (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat)
    (D : DivPost Nat) :
    LTriple L (acc (.store l w)) (fun _ _ _ r => ∃ x, (cellPt l Perm.full x ∗ F) r)
      (fun _ _ _ _ r => (cellPt l Perm.full w ∗ F) r) QE D := by
  refine LTriple.exists fun x => ?_
  have h := (LTriple.memOp (L := L) (ι := id) (E := Nat) (D := D)
    (QE := fun _ _ _ _ => False) (store_localG l x w) (fun _ _ _ => True) (fun _ _ _ _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (fun _ h => h.elim)).frame F
  refine h.conseq ?_ ?_ (fun _ _ _ _ h => ?_)
  · intro _ _ _ r h
    rw [sep_comm] at h
    exact sep_mono (fun _ hc => ⟨trivial, hc⟩) r h
  · intro _ _ _ _ r h
    have := sep_mono (fun _ (hc : True ∧ _) => hc.2) r h
    rwa [sep_comm] at this
  · obtain ⟨_, _, _, _, h⟩ := h; exact h.elim

/-- A load of a fully owned cell, with a frame `F`. -/
theorem load_fr (l : Nat × Nat) (x : Nat) (F : MP) (QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat)
    (D : DivPost Nat) :
    LTriple L (acc (.load l)) (fun _ _ _ r => (cellPt l Perm.full x ∗ F) r)
      (fun v _ _ _ r => v = x ∧ (cellPt l Perm.full x ∗ F) r) QE D := by
  have h := (LTriple.memOp (L := L) (ι := id) (E := Nat) (D := D)
    (QE := fun _ _ _ _ => False) (load_localG l Perm.full x) (fun _ _ _ => True)
    (fun _ _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ h => h.elim)).frame F
  refine h.conseq ?_ ?_ (fun _ _ _ _ h => ?_)
  · intro _ _ _ r h
    rw [sep_comm] at h
    exact sep_mono (fun _ hc => ⟨trivial, hc⟩) r h
  · rintro v _ _ _ r ⟨a, b, hab, hF, -, hv, hc⟩
    exact ⟨hv, b, a, hab.comm, hc, hF⟩
  · obtain ⟨_, _, _, _, h⟩ := h; exact h.elim

/-- A triple whose precondition never holds. -/
theorem triple_of_false {α : Type} {x : SemM TErr TM Nat α} {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat} {D : DivPost Nat}
    (h : ∀ o s hi r, P o s hi r → False) : LTriple L x P Q QE D :=
  fun _ => ⟨fun o s hi ⟨_, hown⟩ => (own_elim hown fun _ hr => sep_elim_right hr (h o s hi)).elim⟩

/-- Owning exactly the cells `S` of a memory, at their values, in full. -/
theorem own_ownPt (m : TM) (S : Nat × Nat → Prop) [DecidablePred S] (f : Nat × Nat → Nat)
    (h : ∀ l, S l → TM.cell m l = some (f l)) :
    own (ownPt S (fun _ => Perm.full) f : MP) m := by
  refine ⟨⟨fun l => if S l then some (Perm.full, f l) else none, fun _ => none⟩,
    ⟨fun l => if S l then none else (view (μ := TM) m).cells l, (view (μ := TM) m).recs⟩,
    ⟨fun l => ?_, fun k => ?_⟩, fun l hl => ?_, fun l hl => ?_, fun _ => rfl⟩
  · by_cases hs : S l
    · simp only [hs, ↓reduceIte]
      show EJoin none _ _
      rw [EJoin.none_left]
      show (TM.cell m l).map (Perm.full, ·) = _
      rw [h l hs]; rfl
    · simp only [hs, ↓reduceIte]; exact EJoin.none_right.2 rfl
  · exact EJoin.none_right.2 rfl
  · simp only [hl, ↓reduceIte]
  · simp only [hl, ↓reduceIte]

/-- Owning the two cells `l₁ ≠ l₂` of `mem₀`, each at some value. -/
theorem own_two (l₁ l₂ : Nat × Nat) (h₁ : l₁.1 = 0 ∧ l₁.2 < 4) (h₂ : l₂.1 = 0 ∧ l₂.2 < 4)
    (hne : l₁ ≠ l₂) :
    own ((fun r => ∃ x, cellPt l₁ Perm.full x r) ∗ (fun r => ∃ y, cellPt l₂ Perm.full y r) : MP)
      mem₀ := by
  have hun := ownPt_union (Blk := Nat) (Info := Nat) (S₁ := (· = l₁)) (S₂ := (· = l₂))
    (by intro l e1 e2; exact hne (e1.symm.trans e2)) (fun _ => Perm.full) (fun _ => 0)
  have hin : ∀ l : Nat × Nat, l.1 = 0 ∧ l.2 < 4 → TM.cell mem₀ l = some 0 := by
    rintro ⟨b, i⟩ ⟨rfl, hi⟩
    show (if i < 4 then some 0 else none) = some 0
    simp [hi]
  have ho := own_ownPt mem₀ (fun l => l = l₁ ∨ l = l₂) (fun _ => 0) (by
    rintro l (rfl | rfl)
    · exact hin _ h₁
    · exact hin _ h₂)
  rw [← hun, ← cellPt_eq_ownPt, ← cellPt_eq_ownPt] at ho
  exact own_mono (fun r ⟨a, b, hj, ha, hb⟩ => ⟨a, b, hj, ⟨0, ha⟩, ⟨0, hb⟩⟩) ho

theorem mem₀_wf : Wf mem₀ := fun b hb => by
  show (if b = 0 then some 4 else none) = none
  have : 1 ≤ b := hb
  split
  · omega
  · rfl

/-- The value of a cell owned inside a resource of the view. -/
theorem cell_of_viewPart {m : TM} {a : Res Nat (Nat × Nat) Nat Nat} (ha : ViewPart a m)
    {l : Nat × Nat} {v : Nat} (hc : cellPt l Perm.full v a) : TM.cell m l = some v := by
  obtain ⟨d, hd⟩ := ha
  exact Res.cell_of_join hd hc.1

/-! ## Hand-over: main gets back the result of the child it spawned -/

namespace HandOver

/-- Main: `m0` spawns, `m1 n` stores into the shared cell and joins `n`, `m2` loads (0,1) and
finishes; the child: `c0` stores 2 into (0,1) and 7 into the shared cell, `c1` finishes with 0. -/
inductive K where
  | m0
  | m1 (n : Tid)
  | m2
  | c0
  | c1

def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.spawn .c0 mem₀ fun n => .m1 n)
  | _, .m1 n => acc (.store (0, 2) 3) >>= fun _ => pure (.block (.join n fun _ => .m2))
  | _, .m2 => acc (.load (0, 1)) >>= fun v => pure (.done v)
  | _, .c0 => acc (.store (0, 1) 2) >>= fun _ => acc (.store (0, 2) 7) >>= fun _ =>
      pure (.cont .c1)
  | _, .c1 => pure (.done 0)

def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

/-- The specification indices: the threads' roles. -/
inductive Role where
  | main
  | child

/-- The shared resource: the cell (0,2), any value. -/
def Sh : TM → MP := fun _ r => ∃ v, cellPt (0, 2) Perm.full v r

def Iv : Tid → Role → Perms Role → K → SA
  | _, .main, _, .m0 => fun _ _ _ r => ∃ x, cellPt (0, 1) Perm.full x r
  | _, .main, P, .m1 n => fun _ _ _ r => P n = some .child ∧ emp r
  | _, .main, _, .m2 => fun _ _ _ => cellPt (0, 1) Perm.full 2
  | _, .child, _, .c0 => fun _ _ _ r => ∃ x, cellPt (0, 1) Perm.full x r
  | _, .child, _, .c1 => fun _ _ _ => cellPt (0, 1) Perm.full 2
  | _, _, _, _ => fun _ _ _ _ => False

/-- Main finishes with 2, the child with 0; both own (0,1) holding 2. -/
def Po : Tid → Role → Nat → SA
  | _, .main, v => fun _ _ _ r => v = 2 ∧ cellPt (0, 1) Perm.full 2 r
  | _, .child, v => fun _ _ _ r => v = 0 ∧ cellPt (0, 1) Perm.full 2 r

/-- Main waits for a child it may join, to resume at `m2`. -/
def Wt' : Tid → Role → Perms Role → Wait TM K Nat → SA
  | _, .main, P, .join t f => fun _ _ _ r => P t = some .child ∧ emp r ∧ ∀ v, f v = .m2
  | _, .child, _, _ => fun _ _ _ _ => False
  | _, .main, _, .cond _ _ => fun _ _ _ _ => False
  | _, .main, _, .bar _ => fun _ _ _ _ => False
  | _, .main, _, .detach _ _ => fun _ _ _ _ => False

theorem triple_m0 (i : Tid) (P : Perms Role) :
    LTriple prog.L (prog.step i .m0) (withS prog.L Sh (Iv i .main P .m0))
      (fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i .main P nx)) (QEk i) (fun _ => True) := by
  refine (LTriple.pure (Q := fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i .main P nx))
    (Next.spawn K.c0 mem₀ fun n => K.m1 n)).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  intro o s h r hr
  simp only [withS, nxA] at hr ⊢
  refine sep_mono (fun b hb => ?_) r hr
  intro n o' _ _
  exact ⟨.child, Perms.empty, Perms.empty_sub _, Res.emp, b, Res.Join.emp_left_iff.2 rfl,
    ⟨Perms.add_self _ _ _, rfl⟩, hb⟩

theorem triple_m1 (i n : Tid) (P : Perms Role) :
    LTriple prog.L (prog.step i (.m1 n)) (withS prog.L Sh (Iv i .main P (.m1 n)))
      (fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i .main P nx)) (QEk i) (fun _ => True) := by
  by_cases hP : P n = some .child
  · refine LTriple.bind (Q := fun _ _ _ _ r => (cellPt (0, 2) Perm.full 3 ∗ emp) r)
      ((store_fr (0, 2) 3 emp _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
      fun _ => (LTriple.pure (Q := fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i .main P nx))
        (Next.block (.join n fun _ => K.m2))).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · rintro o s h r ⟨a, b, hj, ⟨v, ha⟩, -, hb⟩
      exact ⟨v, a, b, hj, ha, hb⟩
    · rintro o s h r ⟨a, b, hj, ha, hb⟩
      exact ⟨a, b, hj, ⟨3, ha⟩, ⟨_, hP⟩, hP, hb, fun _ => rfl⟩
  · exact triple_of_false fun _ _ _ _ hr => sep_elim_right hr fun _ hb => hP hb.1

theorem triple_m2 (i : Tid) (P : Perms Role) :
    LTriple prog.L (prog.step i .m2) (withS prog.L Sh (Iv i .main P .m2))
      (fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i .main P nx)) (QEk i) (fun _ => True) := by
  refine LTriple.bind (Q := fun v _ _ _ r => v = 2 ∧ (cellPt (0, 1) Perm.full 2 ∗ Sh mem₀) r)
    ((load_fr (0, 1) 2 (Sh mem₀) _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
    fun v => (LTriple.pure (Q := fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i .main P nx))
      (Next.done v)).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · intro o s h r hr
    simp only [withS, Iv] at hr
    rw [sep_comm] at hr; exact hr
  · rintro o s h r ⟨rfl, hr⟩
    simp only [withS, nxA]
    rw [sep_comm] at hr
    exact sep_mono (fun b hb => ⟨rfl, hb⟩) r hr

theorem triple_c0 (i : Tid) (P : Perms Role) :
    LTriple prog.L (prog.step i .c0) (withS prog.L Sh (Iv i .child P .c0))
      (fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i .child P nx)) (QEk i) (fun _ => True) := by
  refine LTriple.bind (Q := fun _ _ _ _ r => (cellPt (0, 1) Perm.full 2 ∗ Sh mem₀) r)
    ((store_fr (0, 1) 2 (Sh mem₀) _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
    fun _ => LTriple.bind
      (Q := fun _ _ _ _ r => (cellPt (0, 2) Perm.full 7 ∗ cellPt (0, 1) Perm.full 2) r)
      ((store_fr (0, 2) 7 (cellPt (0, 1) Perm.full 2) _ _).conseq ?_ (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h))
      fun _ => (LTriple.pure (Q := fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i .child P nx))
        (Next.cont K.c1)).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · rintro o s h r ⟨a, b, hj, hS, x, hb⟩
    exact ⟨x, b, a, hj.comm, hb, hS⟩
  · rintro o s h r ⟨a, b, hj, ha, ⟨v, hb⟩⟩
    exact ⟨v, b, a, hj.comm, hb, ha⟩
  · rintro o s h r ⟨a, b, hj, ha, hb⟩
    exact ⟨a, b, hj, ⟨7, ha⟩, hb⟩

theorem triple_c1 (i : Tid) (P : Perms Role) :
    LTriple prog.L (prog.step i .c1) (withS prog.L Sh (Iv i .child P .c1))
      (fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i .child P nx)) (QEk i) (fun _ => True) := by
  refine (LTriple.pure (Q := fun nx => withS prog.L Sh (nxA prog.L Iv Po Wt' i .child P nx))
    (Next.done 0)).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  intro o s h r hr
  exact sep_mono (fun b hb => ⟨rfl, hb⟩) r hr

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
    case main.m1 n => exact triple_m1 i n P
    case main.m2 => exact triple_m2 i P
    case child.c0 => exact triple_c0 i P
    case child.c1 => exact triple_c1 i P
    all_goals exact triple_of_false fun _ _ _ _ hr => sep_elim_right hr fun _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  wake _ x _ _ _ _ _ _ _ _ h := by cases x <;> exact (h : False).elim
  stable _ _ _ x _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | b | ⟨t, c⟩) <;> cases x <;> (try cases c) <;>
      exact h
  join _ x _ _ f _ v _ _ _ _ _ _ a hxt ha := by
    cases x with
    | child => exact (sep_elim_left ha fun _ h => h).elim
    | main =>
      obtain ⟨b, c, hj, ⟨hc, hb, hf⟩, hpost⟩ := ha
      rw [joinGhost_joins, hc] at hxt; cases hxt
      rw [hf v]
      have : a = c := by subst hb; exact Res.Join.emp_left_iff.1 hj
      subst this
      exact hpost.2

def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- Main is the one thread of the start. -/
def g₀ : Ghost Role := Ghost.start fun _ => .main

theorem start_inv (po : POrc) : PInv spec po g₀ k₀ := by
  refine PInv.init spec po .main mem₀_wf ?_
  exact own_two (0, 2) (0, 1) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (by decide)

/-- **Main finishes with the child's value, by the postcondition chosen at the spawn**: in every
reachable configuration where main has finished (and is not joined), main's result is 2 and the
memory holds 2 at (0,1). -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {v : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) :
    v = 2 ∧ TM.cell k.mem (0, 1) = some 2 := by
  obtain ⟨x, hx, hown⟩ := adequacy_done spec (start_inv po) hr hth hd hj
  obtain rfl : x = .main := hx (by decide)
  obtain ⟨b, c, hjn, hv, hb⟩ := hown
  exact ⟨hv, Res.cell_of_join hjn hb.1⟩

/-- **No `ub` in any interleaving.** -/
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

/-- **No UB is reported, for any model of runs** (`safe_no_report`): the specification's error
assertion is `kindQE` for the program's own classifier, so the hypothesis of `arb_sound` holds. -/
theorem no_report (po : POrc) (Mdl : RunModel (Ev Nat Unit)) : ¬ PostUB.Reports .arb Mdl prog po k₀ :=
  safe_no_report spec (fun _ _ _ _ => rfl) (start_inv po) Mdl

/-- So every consistent run of a replacement of the program's UB steps that ends in a fault is the
program's, of an allowed kind (`arb_sound`). -/
example (po : POrc) (Mdl : RunModel (Ev Nat Unit))
    (step' : Tid → K → SemM TErr TM Nat (Next TM TM K Nat))
    (hR : prog.Repl step') (L : List (Ev Nat Unit)) (i : Tid) (f : Fault TErr)
    (h : PostUB.FaultRun .stop { prog with step := step' } po k₀ L i f) (hm : Mdl (.fin L)) :
    f.kind prog.kind prog.poolKinds ≠ .ub ∧ PostUB.FaultRun .stop prog po k₀ L i f :=
  (arb_sound hR (fun _ => rfl) (no_report po Mdl)).2 L i f h hm

/-- Every interleaving within `fuel` moves (`Runs`): the outcome of each one that ended, main's
result if it finished and whether a fault happened; and the number of those that `fuel` moves did
not bring to their end. -/
def explore (fuel : Nat) (k : Cfg TM TM Nat K Nat) : Runs (Option Nat × Bool) :=
  match fuel, k.readyList with
  | _, [] => ⟨[((k.get .root).bind fun th => match th.status with | .done r => some r | _ => none,
      false)], 0⟩
  | 0, _ => ⟨[], 1⟩
  | n + 1, rs => Runs.join <| rs.map fun i =>
    match move prog ⟨fun _ => Orc.zero, fun _ => 0⟩ k i with
    | some (.ret _ (.ok (), k')) => explore n k'
    | some (.ret _ (.error _, _)) => ⟨[(none, true)], 0⟩
    | _ => ⟨[], 1⟩

-- every interleaving ends within the bound, none cut, with main's result 2, without a fault
#guard (explore 20 k₀).ended.length = 3
#guard (explore 20 k₀).all fun o => o = (some 2, false)

end HandOver

/-! ## Fork/join: each worker hands back its own resources -/

namespace ForkJoin

/-- Main: `m0` spawns `A`, `m1 a` spawns `B`, `m2 a b` joins `A`, `m3 b ra` joins `B`, `m4 ra rb`
loads both cells and finishes. `wa`: `A` stores 10 into (0,0), finishes with 1; `wb`: `B` stores
20 into (0,1), finishes with 2. -/
inductive K where
  | m0
  | m1 (a : Tid)
  | m2 (a b : Tid)
  | m3 (b : Tid) (ra : Nat)
  | m4 (ra rb : Nat)
  | wa
  | wb

def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.spawn .wa mem₀ fun a => .m1 a)
  | _, .m1 a => pure (.spawn .wb mem₀ fun b => .m2 a b)
  | _, .m2 a b => pure (.block (.join a fun ra => .m3 b ra))
  | _, .m3 b ra => pure (.block (.join b fun rb => .m4 ra rb))
  | _, .m4 ra rb => acc (.load (0, 0)) >>= fun x => acc (.load (0, 1)) >>= fun y =>
      pure (.done (100 * ra + 1000 * rb + x + y))
  | _, .wa => acc (.store (0, 0) 10) >>= fun _ => pure (.done 1)
  | _, .wb => acc (.store (0, 1) 20) >>= fun _ => pure (.done 2)

def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

inductive Role where
  | main
  | wa
  | wb

abbrev cA (x : Nat) : MP := cellPt (0, 0) Perm.full x
abbrev cB (y : Nat) : MP := cellPt (0, 1) Perm.full y

/-- No shared resource. -/
def S0 : TM → MP := fun _ => emp

def Iv : Tid → Role → Perms Role → K → SA
  | _, .main, _, .m0 => fun _ _ _ => (fun r => ∃ x, cA x r) ∗ (fun r => ∃ y, cB y r)
  | _, .main, P, .m1 a => fun _ _ _ r => P a = some .wa ∧ ∃ y, cB y r
  | _, .main, P, .m2 a b => fun _ _ _ r => P a = some .wa ∧ P b = some .wb ∧ emp r
  | _, .main, P, .m3 b ra => fun _ _ _ r => P b = some .wb ∧ ra = 1 ∧ cA 10 r
  | _, .main, _, .m4 ra rb => fun _ _ _ r => ra = 1 ∧ rb = 2 ∧ (cA 10 ∗ cB 20) r
  | _, .wa, _, .wa => fun _ _ _ r => ∃ x, cA x r
  | _, .wb, _, .wb => fun _ _ _ r => ∃ y, cB y r
  | _, _, _, _ => fun _ _ _ _ => False

/-- Each worker's postcondition is its own cell and result; main's is both. -/
def Po : Tid → Role → Nat → SA
  | _, .main, v => fun _ _ _ r => v = 2130 ∧ (cA 10 ∗ cB 20) r
  | _, .wa, v => fun _ _ _ r => v = 1 ∧ cA 10 r
  | _, .wb, v => fun _ _ _ r => v = 2 ∧ cB 20 r

/-- Main waits for `A` (holding the permissions of both) or for `B` (holding `A`'s cell). -/
def Wt' : Tid → Role → Perms Role → Wait TM K Nat → SA
  | _, .main, P, .join t f => fun _ _ _ r =>
    (∃ b, P t = some .wa ∧ P b = some .wb ∧ (∀ v, f v = .m3 b v) ∧ emp r) ∨
      (P t = some .wb ∧ (∀ v, f v = .m4 1 v) ∧ cA 10 r)
  | _, _, _, _ => fun _ _ _ _ => False

theorem withS_S0 (L' : Lens TM TM) (P : SA) : withS L' S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

theorem triple_m0 (i : Tid) (P : Perms Role) :
    LTriple prog.L (prog.step i .m0) (Iv i .main P .m0) (nxA prog.L Iv Po Wt' i .main P)
      (QEk i) (fun _ => True) := by
  refine (LTriple.pure (Q := nxA prog.L Iv Po Wt' i .main P)
    (Next.spawn K.wa mem₀ fun a => K.m1 a)).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  rintro o s h r ⟨a₁, a₂, h12, hA, hB⟩ n o' _ _
  exact ⟨.wa, Perms.empty, Perms.empty_sub _, a₂, a₁, h12.comm, ⟨Perms.add_self _ _ _, hB⟩, hA⟩

theorem triple_m1 (i a : Tid) (P : Perms Role) :
    LTriple prog.L (prog.step i (.m1 a)) (Iv i .main P (.m1 a)) (nxA prog.L Iv Po Wt' i .main P)
      (QEk i) (fun _ => True) := by
  refine (LTriple.pure (Q := nxA prog.L Iv Po Wt' i .main P)
    (Next.spawn K.wb mem₀ fun b => K.m2 a b)).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  rintro o s h r ⟨ha, hB⟩ n o' _ hn
  have hna : a ≠ n := by rintro rfl; rw [hn] at ha; cases ha
  refine ⟨.wb, Perms.empty, Perms.empty_sub _, Res.emp, r, Res.Join.emp_left_iff.2 rfl,
    ⟨?_, Perms.add_self _ _ _, rfl⟩, hB⟩
  simp [Perms.add, hna, ha]

theorem triple_m2 (i a b : Tid) (P : Perms Role) :
    LTriple prog.L (prog.step i (.m2 a b)) (Iv i .main P (.m2 a b))
      (nxA prog.L Iv Po Wt' i .main P) (QEk i) (fun _ => True) := by
  refine (LTriple.pure (Q := nxA prog.L Iv Po Wt' i .main P)
    (Next.block (.join a fun ra => K.m3 b ra))).conseq ?_ (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)
  rintro o s h r ⟨ha, hb, he⟩
  exact ⟨⟨_, ha⟩, .inl ⟨b, ha, hb, fun _ => rfl, he⟩⟩

theorem triple_m3 (i b : Tid) (ra : Nat) (P : Perms Role) :
    LTriple prog.L (prog.step i (.m3 b ra)) (Iv i .main P (.m3 b ra))
      (nxA prog.L Iv Po Wt' i .main P) (QEk i) (fun _ => True) := by
  by_cases hra : ra = 1
  · subst hra
    refine (LTriple.pure (Q := nxA prog.L Iv Po Wt' i .main P)
      (Next.block (.join b fun rb => K.m4 1 rb))).conseq ?_ (fun _ _ _ _ _ h => h)
      (fun _ _ _ _ h => h)
    rintro o s h r ⟨hb, -, hc⟩
    exact ⟨⟨_, hb⟩, .inr ⟨hb, fun _ => rfl, hc⟩⟩
  · exact triple_of_false fun _ _ _ _ h => hra h.2.1

theorem triple_m4 (i : Tid) (ra rb : Nat) (P : Perms Role) :
    LTriple prog.L (prog.step i (.m4 ra rb)) (Iv i .main P (.m4 ra rb))
      (nxA prog.L Iv Po Wt' i .main P) (QEk i) (fun _ => True) := by
  by_cases hr : ra = 1 ∧ rb = 2
  · obtain ⟨rfl, rfl⟩ := hr
    refine LTriple.bind (Q := fun x _ _ _ r => x = 10 ∧ (cA 10 ∗ cB 20) r)
      ((load_fr (0, 0) 10 (cB 20) _ _).conseq (fun _ _ _ _ h => h.2.2) (fun _ _ _ _ _ h => h)
        (fun _ _ _ _ h => h)) fun x => ?_
    by_cases hx : x = 10
    · subst hx
      refine LTriple.bind (Q := fun y _ _ _ r => y = 20 ∧ (cA 10 ∗ cB 20) r)
        ((load_fr (0, 1) 20 (cA 10) _ _).conseq (fun _ _ _ _ h => ?_) (fun _ _ _ _ _ h => ?_)
          (fun _ _ _ _ h => h)) fun y => ?_
      · rw [sep_comm]; exact h.2
      · exact ⟨h.1, by rw [sep_comm]; exact h.2⟩
      · refine (LTriple.pure (Q := nxA prog.L Iv Po Wt' i .main P) _).conseq ?_
          (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
        rintro o s h r ⟨rfl, hc⟩
        exact ⟨rfl, hc⟩
    · exact triple_of_false fun _ _ _ _ h => hx h.1
  · exact triple_of_false fun _ _ _ _ h => hr ⟨h.1, h.2.1⟩

theorem triple_wa (i : Tid) (P : Perms Role) :
    LTriple prog.L (prog.step i .wa) (Iv i .wa P .wa) (nxA prog.L Iv Po Wt' i .wa P) (QEk i)
      (fun _ => True) := by
  refine LTriple.bind (Q := fun _ _ _ _ r => (cA 10 ∗ emp) r)
    ((store_fr (0, 0) 10 emp _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
    fun _ => (LTriple.pure (Q := nxA prog.L Iv Po Wt' i .wa P) (Next.done 1)).conseq ?_
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · rintro o s h r ⟨x, hx⟩
    exact ⟨x, by simpa only [sep_emp] using hx⟩
  · intro o s h r hr
    simp only [sep_emp] at hr
    exact ⟨rfl, hr⟩

theorem triple_wb (i : Tid) (P : Perms Role) :
    LTriple prog.L (prog.step i .wb) (Iv i .wb P .wb) (nxA prog.L Iv Po Wt' i .wb P) (QEk i)
      (fun _ => True) := by
  refine LTriple.bind (Q := fun _ _ _ _ r => (cB 20 ∗ emp) r)
    ((store_fr (0, 1) 20 emp _ _).conseq ?_ (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))
    fun _ => (LTriple.pure (Q := nxA prog.L Iv Po Wt' i .wb P) (Next.done 2)).conseq ?_
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  · rintro o s h r ⟨x, hx⟩
    exact ⟨x, by simpa only [sep_emp] using hx⟩
  · intro o s h r hr
    simp only [sep_emp] at hr
    exact ⟨rfl, hr⟩

def spec : PSpec prog Role where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x P c := by
    simp only [withS_S0]
    cases x <;> cases c
    case main.m0 => exact triple_m0 i P
    case main.m1 a => exact triple_m1 i a P
    case main.m2 a b => exact triple_m2 i a b P
    case main.m3 b ra => exact triple_m3 i b ra P
    case main.m4 ra rb => exact triple_m4 i ra rb P
    case wa.wa => exact triple_wa i P
    case wb.wb => exact triple_wb i P
    all_goals exact triple_of_false fun _ _ _ _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  wake _ x _ _ _ _ _ _ _ _ h := by cases x <;> exact (h : False).elim
  stable _ _ _ x _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | b | ⟨t, c⟩) <;> cases x <;> (try cases c) <;>
      exact h
  join _ x P t f _ v _ _ _ _ _ _ a hxt ha := by
    cases x with
    | wa => exact (sep_elim_left ha fun _ h => h).elim
    | wb => exact (sep_elim_left ha fun _ h => h).elim
    | main =>
      obtain ⟨c, d, hj, hW, hpost⟩ := ha
      rcases hW with ⟨b, hta, hb, hf, hc⟩ | ⟨htb, hf, hc⟩
      · rw [joinGhost_joins, hta] at hxt; cases hxt
        rw [hf v]
        have hbt : b ≠ t := by rintro rfl; rw [hta] at hb; cases hb
        have : a = d := by subst hc; exact Res.Join.emp_left_iff.1 hj
        subst this
        exact ⟨by simp [Perms.erase, hbt, hb], hpost.1, hpost.2⟩
      · rw [joinGhost_joins, htb] at hxt; cases hxt
        rw [hf v]
        exact ⟨rfl, hpost.1, c, d, hj, hc, hpost.2⟩

def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

def g₀ : Ghost Role := Ghost.start fun _ => .main

theorem start_inv (po : POrc) : PInv spec po g₀ k₀ := by
  refine PInv.init spec po .main mem₀_wf ?_
  show own (emp ∗ _) mem₀
  rw [emp_sep]
  exact own_two (0, 0) (0, 1) ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (by decide)

/-- **Each join hands back the joined worker's own resources and result**: in every reachable
configuration where main has finished, its result is `100 * 1 + 1000 * 2 + 10 + 20`, and the
memory holds `A`'s 10 at (0,0) and `B`'s 20 at (0,1). -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {v : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) :
    v = 2130 ∧ TM.cell k.mem (0, 0) = some 10 ∧ TM.cell k.mem (0, 1) = some 20 := by
  obtain ⟨x, hx, hown⟩ := adequacy_done spec (start_inv po) hr hth hd hj
  obtain rfl : x = .main := hx (by decide)
  obtain ⟨b, c, hjn, hv, a₁, a₂, h12, h₁, h₂⟩ := hown
  have hin := ViewPart.split h12 ⟨c, hjn⟩
  exact ⟨hv, cell_of_viewPart hin.1 h₁, cell_of_viewPart hin.2 h₂⟩

/-- The scheduler-driven run ends in no join fault and no disallowed error. -/
theorem run_ok (po : POrc) {l : List (Ev Nat Unit)} {k' : Cfg TM TM Nat K Nat} {i : Tid}
    {f : Fault TErr} (h : run prog po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (TErr.kind e).allowed = true :=
  run_safe spec (fun _ _ _ _ => rfl) po (start_inv po) h

/-- Main's result, if the run stops with main finished. -/
def mainOut (sch : List Nat) : Option Nat :=
  match run prog ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩ k₀ with
  | .ret _ (.ok (), k) => (k.get .root).bind fun th => match th.status with
    | .done r => some r
    | _ => none
  | _ => none

-- under several schedules, main finishes with 2130
#guard mainOut [] = some 2130
#guard mainOut [1, 1, 1, 1, 1, 1] = some 2130
#guard mainOut [2, 0, 1, 2, 0, 1, 2] = some 2130

end ForkJoin

/-! ## A sibling join: a permission passed at a spawn -/

namespace Sibling

/-- Main: `m0` spawns `A`, `m1 a` spawns `B` (to join `a`), `m2 b` joins `B`, `m3 v` finishes with
`v`. `A` (`a0`) finishes with 7; `B` (`b0 a`) joins `a`, then (`b1 v`) finishes with `v + 1`. -/
inductive K where
  | m0
  | m1 (a : Tid)
  | m2 (b : Tid)
  | m3 (v : Nat)
  | a0
  | b0 (a : Tid)
  | b1 (v : Nat)

def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.spawn .a0 mem₀ fun a => .m1 a)
  | _, .m1 a => pure (.spawn (.b0 a) mem₀ fun b => .m2 b)
  | _, .m2 b => pure (.block (.join b fun v => .m3 v))
  | _, .m3 v => pure (.done v)
  | _, .a0 => pure (.done 7)
  | _, .b0 a => pure (.block (.join a fun v => .b1 v))
  | _, .b1 v => pure (.done (v + 1))

def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

inductive Role where
  | main
  | wa
  | wb

/-- A pure fact, owning nothing. -/
abbrev pf (φ : Prop) : MP := fun r => φ ∧ emp r

def Iv : Tid → Role → Perms Role → K → SA
  | _, .main, _, .m0 => fun _ _ _ => emp
  | _, .main, P, .m1 a => fun _ _ _ => pf (P a = some .wa)
  | _, .main, P, .m2 b => fun _ _ _ => pf (P b = some .wb)
  | _, .main, _, .m3 v => fun _ _ _ => pf (v = 8)
  | _, .wa, _, .a0 => fun _ _ _ => emp
  | _, .wb, P, .b0 a => fun _ _ _ => pf (P a = some .wa)
  | _, .wb, _, .b1 v => fun _ _ _ => pf (v = 7)
  | _, _, _, _ => fun _ _ _ _ => False

def Po : Tid → Role → Nat → SA
  | _, .main, v => fun _ _ _ => pf (v = 8)
  | _, .wa, v => fun _ _ _ => pf (v = 7)
  | _, .wb, v => fun _ _ _ => pf (v = 8)

def Wt' : Tid → Role → Perms Role → Wait TM K Nat → SA
  | _, .main, P, .join t f => fun _ _ _ => pf (P t = some .wb ∧ ∀ v, f v = .m3 v)
  | _, .wb, P, .join t f => fun _ _ _ => pf (P t = some .wa ∧ ∀ v, f v = .b1 v)
  | _, .wa, _, _ => fun _ _ _ _ => False
  | _, _, _, .cond _ _ => fun _ _ _ _ => False
  | _, _, _, .bar _ => fun _ _ _ _ => False
  | _, _, _, .detach _ _ => fun _ _ _ _ => False

/-- No shared resource. -/
def S0 : TM → MP := fun _ => emp

theorem withS_S0 (L' : Lens TM TM) (P : SA) : withS L' S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (i : Tid) (x : Role) (P : Perms Role) (c : K) (nx : Next TM TM K Nat)
    (hs : prog.step i c = pure nx)
    (h : ∀ o s hi r, Iv i x P c o s hi r → nxA prog.L Iv Po Wt' i x P nx o s hi r) :
    LTriple prog.L (prog.step i c) (Iv i x P c) (nxA prog.L Iv Po Wt' i x P) (QEk i)
      (fun _ => True) := by
  rw [hs]
  exact (LTriple.pure (Q := nxA prog.L Iv Po Wt' i x P) nx).conseq h (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)

def spec : PSpec prog Role where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x P c := by
    simp only [withS_S0]
    cases x <;> cases c
    case main.m0 =>
      refine triple_pure i _ P _ _ rfl fun o s h r hr n o' _ _ => ?_
      exact ⟨.wa, Perms.empty, Perms.empty_sub _, r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm,
        ⟨Perms.add_self _ _ _, hr⟩, rfl⟩
    case main.m1 a =>
      refine triple_pure i _ P _ _ rfl fun o s h r ⟨ha, hr⟩ n o' _ hn => ?_
      have hna : a ≠ n := by rintro rfl; rw [hn] at ha; cases ha
      refine ⟨.wb, Perms.empty.add a .wa, fun t y ht => ?_, r, Res.emp,
        (Res.Join.emp_left_iff.2 rfl).comm, ⟨Perms.add_self _ _ _, hr⟩, by simp [Perms.add], rfl⟩
      simp only [Perms.add, Perms.empty] at ht
      split at ht
      · cases ht; subst t; exact ha
      · cases ht
    case main.m2 b =>
      exact triple_pure i _ P _ _ rfl fun o s h r ⟨hb, hr⟩ => ⟨⟨_, hb⟩, ⟨hb, fun _ => rfl⟩, hr⟩
    case main.m3 v => exact triple_pure i _ P _ _ rfl fun o s h r hr => hr
    case wa.a0 => exact triple_pure i _ P _ _ rfl fun o s h r hr => ⟨rfl, hr⟩
    case wb.b0 a =>
      exact triple_pure i _ P _ _ rfl fun o s h r ⟨ha, hr⟩ => ⟨⟨_, ha⟩, ⟨ha, fun _ => rfl⟩, hr⟩
    case wb.b1 v =>
      exact triple_pure i _ P _ _ rfl fun o s h r ⟨hv, hr⟩ => ⟨by rw [hv], hr⟩
    all_goals exact triple_of_false fun _ _ _ _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  wake _ x _ _ _ _ _ _ _ _ h := by cases x <;> exact (h : False).elim
  stable _ _ _ x _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | b | ⟨t, c⟩) <;> cases x <;> (try cases c) <;>
      exact h
  join _ x P t f _ v _ _ _ _ _ _ a hxt ha := by
    cases x with
    | wa => exact (sep_elim_left ha fun _ h => h).elim
    | main =>
      obtain ⟨b, c, hj, ⟨⟨ht, hf⟩, hb⟩, hpost⟩ := ha
      rw [joinGhost_joins, ht] at hxt; cases hxt
      obtain ⟨hv, hc⟩ := hpost
      rw [hf v]
      subst hb hc
      exact ⟨hv, Res.Join.emp_left_iff.1 hj⟩
    | wb =>
      obtain ⟨b, c, hj, ⟨⟨ht, hf⟩, hb⟩, hpost⟩ := ha
      rw [joinGhost_joins, ht] at hxt; cases hxt
      obtain ⟨hv, hc⟩ := hpost
      rw [hf v]
      subst hb hc
      exact ⟨hv, Res.Join.emp_left_iff.1 hj⟩

def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

def g₀ : Ghost Role := Ghost.start fun _ => .main

theorem start_inv (po : POrc) : PInv spec po g₀ k₀ := by
  refine PInv.init spec po .main mem₀_wf ?_
  show own (emp ∗ emp) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

/-- **`B` joins `A` with the permission main passed it**: main finishes with `A`'s 7 plus one. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {v : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) : v = 8 := by
  obtain ⟨x, hx, hown⟩ := adequacy_done spec (start_inv po) hr hth hd hj
  obtain rfl : x = .main := hx (by decide)
  exact own_elim hown fun _ h => h.1

/-- No join fault and no disallowed error in the scheduler-driven run. -/
theorem run_ok (po : POrc) {l : List (Ev Nat Unit)} {k' : Cfg TM TM Nat K Nat} {i : Tid}
    {f : Fault TErr} (h : run prog po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (TErr.kind e).allowed = true :=
  run_safe spec (fun _ _ _ _ => rfl) po (start_inv po) h

/-- Main's result, if the run stops with main finished. -/
def mainOut (sch : List Nat) : Option Nat :=
  match run prog ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩ k₀ with
  | .ret _ (.ok (), k) => (k.get .root).bind fun th => match th.status with
    | .done r => some r
    | _ => none
  | _ => none

#guard mainOut [] = some 8
#guard mainOut [1, 2, 1, 0, 2, 1, 0] = some 8

end Sibling

/-! ## A detach: the permission consumed, the postcondition to no one -/

namespace Detach

/-- Main: `m0` spawns `A`, `m1 a` detaches `a`, `m2` finishes with 1. `A` (`a0`) finishes with 7. -/
inductive K where
  | m0
  | m1 (a : Tid)
  | m2
  | a0

def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.spawn .a0 mem₀ fun a => .m1 a)
  | _, .m1 a => pure (.block (.detach a .m2))
  | _, .m2 => pure (.done 1)
  | _, .a0 => pure (.done 7)

def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

inductive Role where
  | main
  | wa

open Sibling (pf S0 withS_S0)

def Iv : Tid → Role → Perms Role → K → SA
  | _, .main, _, .m0 => fun _ _ _ => emp
  | _, .main, P, .m1 a => fun _ _ _ => pf (P a = some .wa)
  | _, .main, _, .m2 => fun _ _ _ => emp
  | _, .wa, _, .a0 => fun _ _ _ => emp
  | _, _, _, _ => fun _ _ _ _ => False

def Po : Tid → Role → Nat → SA
  | _, .main, v => fun _ _ _ => pf (v = 1)
  | _, .wa, v => fun _ _ _ => pf (v = 7)

/-- No thread joins or waits on a condition. -/
def Wt' : Tid → Role → Perms Role → Wait TM K Nat → SA := fun _ _ _ _ _ _ _ _ => False

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (i : Tid) (x : Role) (P : Perms Role) (c : K) (nx : Next TM TM K Nat)
    (hs : prog.step i c = pure nx)
    (h : ∀ o s hi r, Iv i x P c o s hi r → nxA prog.L Iv Po Wt' i x P nx o s hi r) :
    LTriple prog.L (prog.step i c) (Iv i x P c) (nxA prog.L Iv Po Wt' i x P) (QEk i)
      (fun _ => True) := by
  rw [hs]
  exact (LTriple.pure (Q := nxA prog.L Iv Po Wt' i x P) nx).conseq h (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)

def spec : PSpec prog Role where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x P c := by
    simp only [withS_S0]
    cases x <;> cases c
    case main.m0 =>
      refine triple_pure i _ P _ _ rfl fun o s h r hr n o' _ _ => ?_
      exact ⟨.wa, Perms.empty, Perms.empty_sub _, r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm,
        ⟨Perms.add_self _ _ _, hr⟩, rfl⟩
    case main.m1 a =>
      -- the detach: the permission to join `a`, and main's assertion at `m2` without it
      exact triple_pure i _ P _ _ rfl fun o s h r ⟨ha, hr⟩ => ⟨⟨_, ha⟩, hr⟩
    case main.m2 => exact triple_pure i _ P _ _ rfl fun o s h r hr => ⟨rfl, hr⟩
    case wa.a0 => exact triple_pure i _ P _ _ rfl fun o s h r hr => ⟨rfl, hr⟩
    all_goals exact triple_of_false fun _ _ _ _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  wake _ _ _ _ _ _ _ _ _ _ h := (h : False).elim
  stable _ _ _ x _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | b | ⟨t, c⟩) <;> cases x <;> (try cases c) <;>
      exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := (sep_elim_left ha fun _ h => h).elim

def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

def g₀ : Ghost Role := Ghost.start fun _ => .main

theorem start_inv (po : POrc) : PInv spec po g₀ k₀ := by
  refine PInv.init spec po .main mem₀_wf ?_
  show own (emp ∗ emp) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

/-- **Main finishes with 1**, having detached `A`, in every interleaving. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {v : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) : v = 1 := by
  obtain ⟨x, hx, hown⟩ := adequacy_done spec (start_inv po) hr hth hd hj
  obtain rfl : x = .main := hx (by decide)
  exact own_elim hown fun _ h => h.1

/-- **No join fault**, a failed detach included, in any interleaving. -/
theorem no_join_fault' (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i t : Tid} (hr : Reach prog po k₀ l k) {why : JoinFail}
    (he : MoveFault prog po k i l' (.join t why) k') : False :=
  no_join_fault spec (start_inv po) hr he

/-- No join fault and no disallowed error in the scheduler-driven run. -/
theorem run_ok (po : POrc) {l : List (Ev Nat Unit)} {k' : Cfg TM TM Nat K Nat} {i : Tid}
    {f : Fault TErr} (h : run prog po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (TErr.kind e).allowed = true :=
  run_safe spec (fun _ _ _ _ => rfl) po (start_inv po) h

/-- Main's result, and whether `A` is detached, if the run stops with main finished. -/
def mainOut (sch : List Nat) : Option (Nat × Bool) :=
  match run prog ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩ k₀ with
  | .ret _ (.ok (), k) => (k.get .root).bind fun th => match th.status with
    | .done r => (k.get (Tid.root.child 0)).map fun u => (r, u.detached)
    | _ => none
  | _ => none

#guard mainOut [] = some (1, true)
#guard mainOut [1, 0, 1, 0] = some (1, true)

end Detach

/-! ## Bad joins: the logic excludes them -/

namespace BadJoin

open FVM.Tests.Concurrency.Pool.Toy

/-- A configuration from which some interleaving reaches a join fault has no specification whose
invariant holds there. -/
theorem no_spec {X : Type} {k₀ : Cfg TM TM Nat Ctl Nat} {po : POrc} {t : Tid} {why : JoinFail}
    (h : ∃ l k l' k', Reach prog po k₀ l k ∧ MoveFault prog po k .root l' (.join t why) k')
    (sp : PSpec prog X) (g : Ghost X) (h₀ : PInv sp po g k₀) : False :=
  let ⟨_, _, _, _, hr, he⟩ := h
  no_join_fault sp h₀ hr he

/-- A self-join: main joins the thread of code `0`, itself. -/
def selfJoin : Cfg TM TM Nat Ctl Nat := start [[.join 0 0]]

/-- A join of a thread not created yet: main joins `[0]` (register 2 loads its code `1` from cell
1). -/
def early : Cfg TM TM Nat Ctl Nat := start [[.st 1 1, .ld 2 1, .join 0 2]]

/-- A second join: main spawns a child, joins it twice. -/
def twice : Cfg TM TM Nat Ctl Nat := start [[.spawn 2 [], .join 0 2, .join 1 2]]

/-- A join of a detached thread: main spawns a child, detaches it, then joins it. -/
def detachJoin : Cfg TM TM Nat Ctl Nat := start [[.spawn 2 [], .detach 2, .join 0 2]]

/-- A second detach: main spawns a child and detaches it twice. -/
def detachTwice : Cfg TM TM Nat Ctl Nat := start [[.spawn 2 [], .detach 2, .detach 2]]

-- each ends in a join fault under the default schedule
#guard match run prog (orc []) selfJoin with
  | .ret _ (.error ([], .join [] _), _) => true
  | _ => false
#guard match run prog (orc []) early with
  | .ret _ (.error ([], .join [0] _), _) => true
  | _ => false
#guard match run prog (orc []) twice with
  | .ret _ (.error ([], .join [0] _), _) => true
  | _ => false
#guard match run prog (orc []) detachJoin with
  | .ret _ (.error ([], .join [0] _), _) => true
  | _ => false
#guard match run prog (orc []) detachTwice with
  | .ret _ (.error ([], .join [0] _), _) => true
  | _ => false

/-- The self-join faults at the step that blocks. -/
theorem selfJoin_fault : ∃ l k l' k', Reach prog (orc []) selfJoin l k ∧
    MoveFault prog (orc []) k .root l' (.join .root .self) k' :=
  ⟨_, _, _, _, .refl _, rfl⟩

/-- The join of `[0]`, not created, blocks, and faults at its wake-up. -/
theorem early_fault : ∃ l k l' k', Reach prog (orc []) early l k ∧
    MoveFault prog (orc []) k .root l' (.join [0] .absent) k' :=
  ⟨_, _, _, _, (((Reach.refl (p := prog) (po := orc []) early).tail (i := .root) rfl).tail
    (i := .root) rfl).tail (i := .root) rfl, rfl⟩

/-- The second join faults at the wake-up: spawn, the child finishes, join, block again. -/
theorem twice_fault : ∃ l k l' k', Reach prog (orc []) twice l k ∧
    MoveFault prog (orc []) k .root l' (.join [0] .joined) k' :=
  ⟨_, _, _, _, (((((Reach.refl (p := prog) (po := orc []) twice).tail (i := .root) rfl).tail
    (i := [0]) rfl).tail (i := .root) rfl).tail (i := .root) rfl).tail (i := .root) rfl, rfl⟩

/-- The join of the detached child faults at its wake-up, once the child has finished: spawn,
detach, the child finishes, join. -/
theorem detachJoin_fault : ∃ l k l' k', Reach prog (orc []) detachJoin l k ∧
    MoveFault prog (orc []) k .root l' (.join [0] .detached) k' :=
  ⟨_, _, _, _, (((((Reach.refl (p := prog) (po := orc []) detachJoin).tail (i := .root)
    rfl).tail (i := .root) rfl).tail (i := .root) rfl).tail (i := [0]) rfl).tail (i := .root) rfl,
    rfl⟩

/-- The second detach faults at its answer: spawn, detach, its answer, detach again. -/
theorem detachTwice_fault : ∃ l k l' k', Reach prog (orc []) detachTwice l k ∧
    MoveFault prog (orc []) k .root l' (.join [0] .detached) k' :=
  ⟨_, _, _, _, ((((Reach.refl (p := prog) (po := orc []) detachTwice).tail (i := .root)
    rfl).tail (i := .root) rfl).tail (i := .root) rfl).tail (i := .root) rfl, rfl⟩

/-- **No specification proves a self-join, an early join, a second join, a join of a detached
thread or a second detach safe.** -/
example (X : Type) (sp : PSpec prog X) (g : Ghost X) :
    ¬ PInv sp (orc []) g selfJoin ∧ ¬ PInv sp (orc []) g early ∧ ¬ PInv sp (orc []) g twice ∧
      ¬ PInv sp (orc []) g detachJoin ∧ ¬ PInv sp (orc []) g detachTwice :=
  ⟨no_spec selfJoin_fault sp g, no_spec early_fault sp g, no_spec twice_fault sp g,
    no_spec detachJoin_fault sp g, no_spec detachTwice_fault sp g⟩

end BadJoin

/-! ## A child started by a spawn that orders nothing -/

namespace Agent

/-- Main: `m0` spawns `A`, `m1 a` spawns the agent `B` with a spawn that orders nothing (to join
`a`), `m2 b` joins `B`, `m3 v` finishes with `v`. `A` (`a0`) finishes with 7; `B` (`b0 a`) joins
`a`, then (`b1 v`) finishes with `v + 1`. -/
inductive K where
  | m0
  | m1 (a : Tid)
  | m2 (b : Tid)
  | m3 (v : Nat)
  | a0
  | b0 (a : Tid)
  | b1 (v : Nat)

def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.spawn .a0 mem₀ fun a => .m1 a)
  | _, .m1 a => pure (.spawn (.b0 a) mem₀ (fun b => .m2 b) .unsync)
  | _, .m2 b => pure (.block (.join b fun v => .m3 v))
  | _, .m3 v => pure (.done v)
  | _, .a0 => pure (.done 7)
  | _, .b0 a => pure (.block (.join a fun v => .b1 v))
  | _, .b1 v => pure (.done (v + 1))

def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

open Sibling (Role pf S0 withS_S0)

def Iv : Tid → Role → Perms Role → K → SA
  | _, .main, _, .m0 => fun _ _ _ => emp
  | _, .main, P, .m1 a => fun _ _ _ => pf (P a = some .wa)
  | _, .main, P, .m2 b => fun _ _ _ => pf (P b = some .wb)
  | _, .main, _, .m3 v => fun _ _ _ => pf (v = 8)
  | _, .wa, _, .a0 => fun _ _ _ => emp
  | _, .wb, P, .b0 a => fun _ _ _ => pf (P a = some .wa)
  | _, .wb, _, .b1 v => fun _ _ _ => pf (v = 7)
  | _, _, _, _ => fun _ _ _ _ => False

def Po : Tid → Role → Nat → SA
  | _, .main, v => fun _ _ _ => pf (v = 8)
  | _, .wa, v => fun _ _ _ => pf (v = 7)
  | _, .wb, v => fun _ _ _ => pf (v = 8)

def Wt' : Tid → Role → Perms Role → Wait TM K Nat → SA
  | _, .main, P, .join t f => fun _ _ _ => pf (P t = some .wb ∧ ∀ v, f v = .m3 v)
  | _, .wb, P, .join t f => fun _ _ _ => pf (P t = some .wa ∧ ∀ v, f v = .b1 v)
  | _, _, _, _ => fun _ _ _ _ => False

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (i : Tid) (x : Role) (P : Perms Role) (c : K) (nx : Next TM TM K Nat)
    (hs : prog.step i c = pure nx)
    (h : ∀ o s hi r, Iv i x P c o s hi r → nxA prog.L Iv Po Wt' i x P nx o s hi r) :
    LTriple prog.L (prog.step i c) (Iv i x P c) (nxA prog.L Iv Po Wt' i x P) (QEk i)
      (fun _ => True) := by
  rw [hs]
  exact (LTriple.pure (Q := nxA prog.L Iv Po Wt' i x P) nx).conseq h (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)

def spec : PSpec prog Role where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x P c := by
    simp only [withS_S0]
    cases x <;> cases c
    case main.m0 =>
      refine triple_pure i _ P _ _ rfl fun o s h r hr n o' _ _ => ?_
      exact ⟨.wa, Perms.empty, Perms.empty_sub _, r, Res.emp, (Res.Join.emp_left_iff.2 rfl).comm,
        ⟨Perms.add_self _ _ _, hr⟩, rfl⟩
    case main.m1 a =>
      -- the agent: main keeps its whole resource, the agent's assertion holds of the empty one
      refine triple_pure i _ P _ _ rfl fun o s h r ⟨ha, hr⟩ n o' _ hn => ?_
      have hna : a ≠ n := by rintro rfl; rw [hn] at ha; cases ha
      refine ⟨.wb, Perms.empty.add a .wa, fun t y ht => ?_, ⟨Perms.add_self _ _ _, hr⟩,
        by simp [Perms.add], rfl⟩
      simp only [Perms.add, Perms.empty] at ht
      split at ht
      · cases ht; subst t; exact ha
      · cases ht
    case main.m2 b =>
      exact triple_pure i _ P _ _ rfl fun o s h r ⟨hb, hr⟩ => ⟨⟨_, hb⟩, ⟨hb, fun _ => rfl⟩, hr⟩
    case main.m3 v => exact triple_pure i _ P _ _ rfl fun o s h r hr => hr
    case wa.a0 => exact triple_pure i _ P _ _ rfl fun o s h r hr => ⟨rfl, hr⟩
    case wb.b0 a =>
      exact triple_pure i _ P _ _ rfl fun o s h r ⟨ha, hr⟩ => ⟨⟨_, ha⟩, ⟨ha, fun _ => rfl⟩, hr⟩
    case wb.b1 v =>
      exact triple_pure i _ P _ _ rfl fun o s h r ⟨hv, hr⟩ => ⟨by rw [hv], hr⟩
    all_goals exact triple_of_false fun _ _ _ _ h => h
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  wake _ x _ _ _ _ _ _ _ _ h := by cases x <;> exact (h : False).elim
  stable _ _ _ x _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | b | ⟨t, c⟩) <;> cases x <;> (try cases c) <;>
      exact h
  join _ x P t f _ v _ _ _ _ _ _ a hxt ha := by
    cases x with
    | wa => exact (sep_elim_left ha fun _ h => h).elim
    | main =>
      obtain ⟨b, c, hj, ⟨⟨ht, hf⟩, hb⟩, hpost⟩ := ha
      rw [joinGhost_joins, ht] at hxt; cases hxt
      obtain ⟨hv, hc⟩ := hpost
      rw [hf v]
      subst hb hc
      exact ⟨hv, Res.Join.emp_left_iff.1 hj⟩
    | wb =>
      obtain ⟨b, c, hj, ⟨⟨ht, hf⟩, hb⟩, hpost⟩ := ha
      rw [joinGhost_joins, ht] at hxt; cases hxt
      obtain ⟨hv, hc⟩ := hpost
      rw [hf v]
      subst hb hc
      exact ⟨hv, Res.Join.emp_left_iff.1 hj⟩

def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

def g₀ : Ghost Role := Ghost.start fun _ => .main

theorem start_inv (po : POrc) : PInv spec po g₀ k₀ := by
  refine PInv.init spec po .main mem₀_wf ?_
  show own (emp ∗ emp) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

/-- **The agent joins `A` with the permission main passed it**, and main joins the agent: main
finishes with `A`'s 7 plus one, in every interleaving. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {v : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) : v = 8 := by
  obtain ⟨x, hx, hown⟩ := adequacy_done spec (start_inv po) hr hth hd hj
  obtain rfl : x = .main := hx (by decide)
  exact own_elim hown fun _ h => h.1

/-- No join fault and no disallowed error in the scheduler-driven run. -/
theorem run_ok (po : POrc) {l : List (Ev Nat Unit)} {k' : Cfg TM TM Nat K Nat} {i : Tid}
    {f : Fault TErr} (h : run prog po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (TErr.kind e).allowed = true :=
  run_safe spec (fun _ _ _ _ => rfl) po (start_inv po) h

/-- Main's result, if the run stops with main finished. -/
def mainOut (sch : List Nat) : Option Nat :=
  match run prog ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩ k₀ with
  | .ret _ (.ok (), k) => (k.get .root).bind fun th => match th.status with
    | .done r => some r
    | _ => none
  | _ => none

#guard mainOut [] = some 8
#guard mainOut [1, 2, 1, 0, 2, 1, 0] = some 8

end Agent

/-- **An unordered spawn passes no cell**: when every start of the child owns a cell in full, the
assertion after a spawn that orders nothing does not hold, for a fresh id, whatever the parent's
assertion. -/
theorem noCell {X C R : Type} (Inv : Tid → X → Perms X → C → SA) (Post : Tid → X → R → SA)
    (Wt : Tid → X → Perms X → Wait TM C R → SA) (i : Tid) (x : X) (P : Perms X) (c₀ : C)
    (k : Tid → C) (o : Orc) (s : TM) (h : List Nat) (a : Res Nat (Nat × Nat) Nat Nat)
    (l : Nat × Nat) (hc : ∀ n x' Q o' s' r, Inv n x' Q c₀ o' s' [] r → ∃ v, cellPt l Perm.full v r)
    {n : Tid} (hn : n ≠ i) (hP : P n = none) :
    ¬ nxA L Inv Post Wt i x P (.spawn c₀ s k .unsync) o s h a := fun ha => by
  obtain ⟨x', Q, -, -, hIc⟩ := ha n Orc.zero hn hP
  obtain ⟨v, hv⟩ := hc n x' Q _ _ _ hIc
  exact absurd hv.1 (by simp [Res.emp, Frag.emp])

/-! ## The detach at its defaults

`PGhost`'s fields `detached` and `detach` default to the join's `joined` and `join`. -/

section AtDefaults

variable {σ μ E C R Blk Loc Cell Info : Type}

/-- **A component that leaves the detach's data out**: `joinGhost` without `detached` and
`detach`, whose detach's laws are proved as the join's, with every view but the joiner's kept. -/
@[reducible] def joinAtDefaults (X : Type) : PGhost X σ μ E C R Blk Loc Cell Info where
  St := Ghost X
  V := Perms X
  Gift := Perms X
  ix := Ghost.ix
  view := Ghost.perms
  start x₀ := Ghost.start fun _ => x₀
  empty := Perms.empty
  Ok := HoldOk
  Hold _ _ := emp
  Fresh _ P n := P n = none
  GiftOk P Q := Q.Sub P
  parent P n x Q := (P.without Q).add n x
  child Q := Q
  spawn g i n x Q := g.spawn i n x Q
  Joins P t xt := P t = some xt
  joined := Perms.erase
  join g _ t := g.join t
  EndOk _ _ _ := True
  ReqA _ _ _ _ _ _ := fun _ _ _ _ => False
  Ob _ _ := True
  start_ok _ _ _ _ t i ht := by simp [Ghost.start] at ht
  start_ix _ _ := rfl
  start_view _ := Ghost.start_perms _ _
  start_hold _ _ _ _ := rfl
  hold_bars _ _ _ _ := rfl
  fresh g k i th _ hok _ _ hn := by simp [Ghost.perms, hok.hold_none hn]
  ok_step p po g k i th c l nx s' hok _ _ hth hst hr hf _ _ :=
    hok.of_live (fun _ ht => (StepCase.step hth hst hr hf).has_mono ht)
      fun _ _ hu huj => after_live p l s' nx hth hu huj
  ok_spawn p po g k i th c l c₀ s₀ f s' x Q kd hok _ hids hth hst hr hQ := by
    have hcase := StepCase.step (po := po) hth hst hr rfl
    have hfresh : k.get th.next = none := hids.fresh (Cfg.get_mem hth)
    have hni : th.next ≠ i := by rw [← Cfg.get_id hth]; exact Tid.child_ne_self _ _
    refine hok.spawn hQ (Cfg.has_of_get hth) hni (fun _ ht => hcase.has_mono ht)
      (fun _ _ hu huj => after_live p l s' _ hth hu huj)
      ⟨{ id := th.next, st := s₀, status := .run c₀ }, ?_, rfl, rfl⟩
    rw [Cfg.get_after p k hth, ite_eq_right hni, hfresh]
    simp [Next.child]
  view_spawn g k i th _ x Q hok hth _ hn hQ := by
    have hni : th.next ≠ i := fun e => by rw [e, hth] at hn; cases hn
    exact ⟨Ghost.spawn_perms_self (Ne.symm hni),
      Ghost.spawn_perms_child (Ne.symm hni) (hok.hold_none hn) (hok.not_holder hn) hQ,
      fun j hji hjn => Ghost.spawn_perms_other (hok.hold_none hn) hQ hjn hji⟩
  ix_spawn _ _ _ _ _ _ := rfl
  hold_spawn _ _ _ _ _ _ := rfl
  join_ix _ _ _ _ _ _ hJ := (Ghost.perms_eq_some hJ).2
  join_live _ _ i t _ hok _ hJ :=
    let ⟨_, hti, u, hu, huj⟩ := hok t i (Ghost.perms_eq_some hJ).1
    ⟨hti, u, hu, huj⟩
  join_one _ _ _ _ _ _ _ _ hi hj :=
    Option.some.inj ((Ghost.perms_eq_some hi).1.symm.trans (Ghost.perms_eq_some hj).1)
  ok_join _ _ _ _ _ _ _ _ _ hok _ _ hth hst hu hus _ _ := hok.join hth hst hu hus
  view_join _ _ _ _ _ _ _ _ _ _ _ hJ :=
    ⟨Ghost.join_perms_self, fun _ hji _ => Ghost.join_perms_other (Ghost.perms_eq_some hJ).1 hji⟩
  ix_join _ _ _ := rfl
  hold_join _ _ _ _ := rfl
  ok_wake _ _ _ _ _ _ hok hjd _ hth hst _ :=
    hok.unblock hth (joined_false hjd hth (by rw [hst]; intro r h; cases h))
  ok_detach _ _ _ _ _ _ _ _ hok _ _ hth _ hu _ _ hJ := hok.detach hth hu (Ghost.perms_eq_some hJ).1
  view_detach _ _ _ _ _ _ hJ :=
    ⟨Ghost.join_perms_self, fun _ hji => Ghost.join_perms_other (Ghost.perms_eq_some hJ).1 hji⟩
  ix_detach _ _ _ := rfl
  hold_detach _ _ _ _ := rfl
  bar_step := by
    intros
    rename_i ha
    obtain ⟨_, _, _, h, _⟩ := ha
    exact (h : False).elim
  bar_fault := by
    intros
    rename_i ha _
    obtain ⟨_, h⟩ := ha
    exact (h : False).elim

variable {X : Type}

/-- The fields left out are the join's, by `rfl`. -/
example : (joinAtDefaults X : PGhost X σ μ E C R Blk Loc Cell Info).detached =
    (joinAtDefaults X : PGhost X σ μ E C R Blk Loc Cell Info).joined := rfl

example : (joinAtDefaults X : PGhost X σ μ E C R Blk Loc Cell Info).detach =
    (joinAtDefaults X : PGhost X σ μ E C R Blk Loc Cell Info).join := rfl

/-- **`stK` at the default `detached := joined`** reads the join's view. -/
example (K : PGhost X σ μ E C R Blk Loc Cell Info) (hd : K.detached = K.joined)
    (Inv : Tid → X → K.V → C → SAssn Blk Loc Cell Info σ E)
    (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → K.V → Wait μ C R → SAssn Blk Loc Cell Info σ E) (j : Tid) (x : X) (v : K.V) :
    stK K Inv Post Wt j x v = stOf K.Joins K.joined K.ReqA Inv Post Wt j x v := by
  rw [stK, hd]

/-- **`wtK` at the default `detached := joined`** reads the join's view. -/
example (K : PGhost X σ μ E C R Blk Loc Cell Info) (hd : K.detached = K.joined)
    (Inv : Tid → X → K.V → C → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → K.V → Wait μ C R → SAssn Blk Loc Cell Info σ E) (i : Tid) (x : X) (v : K.V) :
    wtK K Inv Wt i x v = wtOf K.Joins K.joined K.ReqA Inv Wt i x v := by
  rw [wtK, hd]

/-- **`ok_detach` at the default `detach := join`**: the agreement after a detach, at the state
after the join. -/
example (K : PGhost X σ μ E C R Blk Loc Cell Info) (hdt : K.detach = K.join) (g : K.St)
    (k : Cfg σ μ E C R) (i : Tid) (th u : Thr σ μ E C R) (t : Tid) (c : C) (xt : X)
    (hok : K.Ok g k) (hjd : JoinedDone k) (hids : k.IdsOk) (hth : k.get i = some th)
    (hst : th.status = .blocked (.detach t c)) (hu : k.get t = some u) (huj : u.joined = false)
    (hud : u.detached = false) (hJ : K.Joins (K.view g i) t xt) :
    K.Ok (K.join g i t) (k.detachT i t th u c) :=
  hdt ▸ K.ok_detach g k i th u t c xt hok hjd hids hth hst hu huj hud hJ

/-- **`bar_step` at the default `detached := joined`**: the thread's assertion at its new status
reads the join's view. -/
example (K : PGhost X σ μ E C R Blk Loc Cell Info) (hd : K.detached = K.joined) {ε M : Type}
    (Inv : Tid → X → K.V → C → SAssn Blk Loc Cell Info σ E)
    (Post : Tid → X → R → SAssn Blk Loc Cell Info σ E)
    (Wt : Tid → X → K.V → Wait μ C R → SAssn Blk Loc Cell Info σ E) (hob : K.Ob Inv Wt)
    (g : K.St) (k k' : Cfg σ μ E C R) (i : Tid) (th : Thr σ μ E C R) (r : BarReq C)
    (l : List (Ev E M)) (hok : K.Ok g k) (hjd : JoinedDone k) (hids : k.IdsOk)
    (hth : k.get i = some th) (hst : th.status = .blocked (.bar r))
    (hb : k.barMove (ε := ε) i th r = some (.ret l (.ok (), k'))) (th' : Thr σ μ E C R)
    (hth' : k'.get i = some th') (o : Orc) (s : σ) (h : List E) (a : Res Blk Loc Cell Info)
    (ha : (K.ReqA Inv Wt i (K.ix g i) (K.view g i) r o s h ∗ K.Hold g k) a) :
    ∃ g', K.Ok g' k' ∧ K.ix g' = K.ix g ∧ (∀ j, j ≠ i → K.view g' j = K.view g j) ∧
      (stOf K.Joins K.joined K.ReqA Inv Post Wt i (K.ix g i) (K.view g' i) th'.status o s h ∗
        K.Hold g' k') a := by
  rw [← hd]
  exact K.bar_step Inv Post Wt hob g k k' i th r l hok hjd hids hth hst hb th' hth' o s h a ha

/-- **The detach's laws at the defaults are the join's**: `view_detach` gives the views after a
join with every view but the joiner's kept, `ix_detach` and `hold_detach` give `ix_join` and
`hold_join`. -/
example (K : PGhost X σ μ E C R Blk Loc Cell Info) (hd : K.detached = K.joined)
    (hdt : K.detach = K.join) (g : K.St) (k : Cfg σ μ E C R) (i t : Tid) (xt : X)
    (hok : K.Ok g k) (hJ : K.Joins (K.view g i) t xt) :
    (K.view (K.join g i t) i = K.joined (K.view g i) t ∧
      ∀ j, j ≠ i → K.view (K.join g i t) j = K.view g j) ∧
    K.ix (K.join g i t) = K.ix g ∧ K.Hold (K.join g i t) k = K.Hold g k := by
  have hv := K.view_detach g k i t xt hok hJ
  rw [hd, hdt] at hv
  exact ⟨hv, hdt ▸ K.ix_detach g i t, hdt ▸ K.hold_detach g i t k⟩

/-- **The views after a join with every view but the joiner's kept give `view_join`**, over plain
functions: a component's proof of the first fills `view_join`. -/
example {St V : Type} (Ok : St → Cfg σ μ E C R → Prop) (view : St → Tid → V)
    (Joins : V → Tid → X → Prop) (joined : V → Tid → V) (join : St → Tid → Tid → St)
    (hv : ∀ (g : St) (k : Cfg σ μ E C R) (i t : Tid) (xt : X), Ok g k → Joins (view g i) t xt →
      view (join g i t) i = joined (view g i) t ∧ ∀ j, j ≠ i → view (join g i t) j = view g j) :
    ∀ (g : St) (k : Cfg σ μ E C R) (i t : Tid) (xt : X) (u : Thr σ μ E C R) (r : R),
      Ok g k → k.get t = some u → u.status = .done r → u.joined = false →
      Joins (view g i) t xt →
      view (join g i t) i = joined (view g i) t ∧
        ∀ j, j ≠ i → j ≠ t → view (join g i t) j = view g j :=
  fun g k i t xt _ _ hok _ _ _ hJ =>
    ⟨(hv g k i t xt hok hJ).1, fun j hji _ => (hv g k i t xt hok hJ).2 j hji⟩

end AtDefaults

end FVM.Tests.Concurrency.PoolLogic.Logic
