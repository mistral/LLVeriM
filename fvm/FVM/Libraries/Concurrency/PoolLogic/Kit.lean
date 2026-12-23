import FVM.Core.Memory.SepTactic
import FVM.Libraries.Concurrency.PoolLogic.Logic

/-!
# The pool logic's kit: what every specification would otherwise re-prove

A client of `PSpec` proves one local triple per step of its program and four side conditions, then
reads its results off `adequacy`. The same small facts recur in every client; this module states
them once, for any memory model and lens (docs: pool logic, "The client kit").

* **Separation facts** are the memory layer's: monotonicity on either side
  (`MProp.sep_mono_l`, `sep_mono`), rearranging by `ac_rfl` (`MProp.sep_ac`), an existential
  beside a resource (`MProp.sep_exists_l`), and separating conjunctions over a list
  (`MProp.sepAll`, `FVM.Core.Memory.Sep`). A pure fact beside a resource comes out by the separation
  tactics' lemmas (`SepTactic.pure_sep`, `SepTactic.sep_pure`, `FVM.Core.Memory.SepTactic`).
* **Exclusion** (`HasCell`, `hasCell_sep_l`, `hasCell_agree`, `full_sep_l`, `sep_full_excl`): an
  owner of a cell makes every resource containing it an owner, at the same value; two owners
  agree on the value; a cell owned in full on one side of a separating conjunction is owned on no
  other. This is what mutual exclusion and "the holder knows the lock's value" rest on.
* **Triple helpers** (`LTriple.ret`, `LTriple.of_false`, `LTriple.pure_pre`, `LTriple.pre`,
  `LTriple.post`, `LTriple.bind_ret`) live in the memory layer (`FVM.Core.Memory.Prog`), so a
  sequential instance has them without importing the pool.
* **The shared resource beside an assertion** (`withS_mono`, `withS_pure`, `withS_guard`,
  `withS_emp`, `LTriple.retS`, `LTriple.of_falseS`, `LTriple.pure_preS`, `LTriple.withS`):
  the forms in which `PSpec.triple` states a step, with a shared resource made of a fact on the
  memory (a guard) beside an owned part.
* **Consequences of adequacy** (`fault_err`, `run_fault_err`, `adequacy_pair`, `adequacy_excl`):
  every fault reached is a thread error its error assertion allows; two distinct running threads'
  assertions hold of separate resources, so two threads that both own a cell in full are never
  both where they do.
-/

namespace FVM.Concurrency

open Lean.Order Std.WP
open FVM FVM.Memory FVM.SemM MemModel MProp

/-! ## Separation facts -/

section Sep

variable {Blk Loc Cell Info : Type} {A A' B B' : MProp Blk Loc Cell Info}
  {r : Res Blk Loc Cell Info}

/-- Owning cell `l` with value `v`, at some permission. -/
def HasCell (l : Loc) (v : Cell) : MProp Blk Loc Cell Info := fun r => ∃ p, r.cells l = some (p, v)

/-- **An owner of a cell, inside a resource**, makes the resource an owner of it, at the same
value (the permissions add, the values agree). -/
theorem hasCell_sep_l {l : Loc} {v : Cell} (hA : ∀ a, A a → HasCell l v a) (h : (A ∗ B) r) :
    HasCell l v r := by
  obtain ⟨a, b, hj, ha, -⟩ := h
  obtain ⟨p, hp⟩ := hA a ha
  have := hj.1 l
  rw [hp] at this
  cases hb : b.cells l with
  | none => rw [hb] at this; exact ⟨p, this⟩
  | some e =>
    obtain ⟨q, w⟩ := e
    rw [hb] at this
    obtain ⟨-, s, -, hr⟩ := this
    exact ⟨s, hr⟩

theorem hasCell_sep_r {l : Loc} {v : Cell} (hB : ∀ b, B b → HasCell l v b) (h : (A ∗ B) r) :
    HasCell l v r :=
  hasCell_sep_l hB (sep_swap h)

/-- **Two owners of a cell agree on its value.** -/
theorem hasCell_agree {l : Loc} {v v' : Cell} (h : HasCell (Blk := Blk) (Info := Info) l v r)
    (h' : HasCell l v' r) : v = v' := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  rw [hs] at hs'
  cases hs'; rfl

/-- A full owner of `l`, inside a resource, makes the resource a full owner of `l`. -/
theorem full_sep_l {l : Loc} (hA : ∀ a, A a → Full (a.cells l)) (h : (A ∗ B) r) :
    Full (r.cells l) := by
  obtain ⟨a, b, hj, ha, -⟩ := h
  obtain ⟨v, hv⟩ := hA a ha
  have := hj.1 l
  rw [hv] at this
  cases hb : b.cells l with
  | none => rw [hb] at this; exact ⟨v, this⟩
  | some e => rw [hb] at this; exact (EJoin.full_excl this).elim

theorem full_sep_r {l : Loc} (hB : ∀ b, B b → Full (b.cells l)) (h : (A ∗ B) r) :
    Full (r.cells l) :=
  full_sep_l hB (sep_swap h)

/-- **A full owner of cell `l` beside any owner of it: impossible.** -/
theorem sep_full_excl {l : Loc} (hA : ∀ a, A a → Full (a.cells l))
    (hB : ∀ b, B b → ∃ v, HasCell l v b) (h : (A ∗ B) r) : False := by
  obtain ⟨a, b, hj, ha, hb⟩ := h
  obtain ⟨v, hv⟩ := hA a ha
  obtain ⟨v', s, hs⟩ := hB b hb
  have := hj.1 l
  rw [hv, hs] at this
  exact EJoin.full_excl this

/-- A full owner owns. -/
theorem Full.hasCell {l : Loc} {a : Res Blk Loc Cell Info} (h : Full (a.cells l)) :
    ∃ v, HasCell l v a :=
  let ⟨v, hv⟩ := h; ⟨v, Perm.full, hv⟩

/-- **Two full owners of cell `l` beside each other: impossible.** -/
theorem sep_full_full {l : Loc} (hA : ∀ a, A a → Full (a.cells l))
    (hB : ∀ b, B b → Full (b.cells l)) (h : (A ∗ B) r) : False :=
  sep_full_excl hA (fun b hb => Full.hasCell (hB b hb)) h

end Sep

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R M X : Type}

/-! ## The shared resource beside an assertion -/

section WithS

variable {L : Lens σ μ} {S : μ → MProp Blk Loc Cell Info} {P P' : SAssn Blk Loc Cell Info σ E}
  {o : Orc} {s : σ} {h : List E} {r : Res Blk Loc Cell Info}

theorem withS_mono (hP : ∀ r, P o s h r → P' o s h r) (hr : withS L S P o s h r) :
    withS L S P' o s h r :=
  sep_mono hP _ hr

/-- A pure fact of the assertion comes out. -/
theorem withS_pure {φ : Prop} :
    withS L S (fun o s h r => φ ∧ P o s h r) o s h r ↔ φ ∧ withS L S P o s h r :=
  SepTactic.sep_pure

/-- **A shared resource made of a fact `g` on the memory beside an owned part `T`.** -/
theorem withS_guard {g : μ → Prop} {T : MProp Blk Loc Cell Info} :
    withS L (fun m r => g m ∧ T r) P o s h r ↔ g (L.get s) ∧ (T ∗ P o s h) r :=
  SepTactic.pure_sep

/-- **A shared resource that owns nothing**: only the fact `g` on the memory. -/
theorem withS_emp {g : μ → Prop} :
    withS L (fun m r => g m ∧ emp r) P o s h r ↔ g (L.get s) ∧ P o s h r := by
  rw [withS_guard]
  exact and_congr_right fun _ => by
    show (emp ∗ P o s h) r ↔ _
    rw [emp_sep]

variable {α : Type} {x : SemM ε σ E α} {Q : α → SAssn Blk Loc Cell Info σ E}
  {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}

/-- **A step that returns at once**, the shared resource around it: the precondition gives the
postcondition beside the same shared resource. -/
theorem _root_.FVM.Memory.LTriple.retS {a : α} (hP : ∀ o s hi r, P o s hi r → Q a o s hi r) :
    LTriple L (pure a : SemM ε σ E α) (withS L S P) (fun v => withS L S (Q v)) QE D :=
  LTriple.ret fun o s hi _ hr => sep_mono (hP o s hi) _ hr

/-- **A step from an assertion that never holds**, the shared resource around it. -/
theorem _root_.FVM.Memory.LTriple.of_falseS (hP : ∀ o s hi r, P o s hi r → False) :
    LTriple L x (withS L S P) Q QE D :=
  LTriple.of_false fun o s hi _ hr => sep_elim_right hr (hP o s hi)

/-- **A pure fact of the assertion beside the shared resource becomes a hypothesis.** -/
theorem _root_.FVM.Memory.LTriple.pure_preS {φ : Prop}
    (hx : φ → LTriple L x (withS L S P) Q QE D) :
    LTriple L x (withS L S fun o s h r => φ ∧ P o s h r) Q QE D :=
  LTriple.pre (LTriple.pure_pre hx) fun _ _ _ _ hr => withS_pure.1 hr

/-- **A step proved on the unfolded shared resource**: the guard `g` beside the owned part `T`. -/
theorem _root_.FVM.Memory.LTriple.withS {g : μ → Prop} {T : MProp Blk Loc Cell Info}
    {Q' : α → SAssn Blk Loc Cell Info σ E}
    (hx : LTriple L x (fun o s h r => g (L.get s) ∧ (T ∗ P o s h) r)
      (fun v o s h r => g (L.get s) ∧ (T ∗ Q' v o s h) r) QE D) :
    LTriple L x (withS L (fun m r => g m ∧ T r) P) (fun v => withS L (fun m r => g m ∧ T r) (Q' v))
      QE D :=
  hx.conseq (fun _ _ _ _ hr => withS_guard.1 hr) (fun _ _ _ _ _ hr => withS_guard.2 hr)
    (fun _ _ _ _ h => h)

end WithS

/-! ## Consequences of adequacy -/

section Adequacy

variable {p : Prog σ μ ε E C R M} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-- **Every fault reached is a thread error that the erring thread's error assertion allows**,
for the step it took (`safety`): no join fault, no barrier fault. -/
theorem fault_err (sp : PSpec p X K) {po : POrc} {g₀ : K.St} {k₀ k k' : Cfg σ μ E C R}
    {l l' : List (Ev E M)} (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ l k) {i : Tid}
    {f : Fault ε} (he : MoveFault p po k i l' f k') :
    ∃ e, f = .err e ∧ ∃ (g : K.St) (th : Thr σ μ E C R) (c : C) (lt : List E) (s : σ)
      (b : Res Blk Loc Cell Info), PInv sp po g k ∧ k.get i = some th ∧ th.status = .run c ∧
      (p.step i c).run (po.thr i) (k.stateOf p th) = .ret lt (.error e, s) ∧
      sp.QE i (K.ix g i) (K.view g i) c e s (th.hist ++ lt) b := by
  cases f with
  | err e => exact ⟨e, rfl, safety sp h₀ hr he⟩
  | join t => exact (no_join_fault sp h₀ hr he).elim
  | bar b why => exact (no_bar_fault sp h₀ hr he).elim

/-- **The scheduler-driven run ends in no fault but a thread error its assertion allows**, for
the step it took, from a configuration `k` the run reached. -/
theorem run_fault_err (sp : PSpec p X K) {po : POrc} {g₀ : K.St} {k₀ k' : Cfg σ μ E C R}
    {l : List (Ev E M)} (h₀ : PInv sp po g₀ k₀) {i : Tid} {f : Fault ε}
    (h : run p po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ ∃ (k : Cfg σ μ E C R) (g : K.St) (th : Thr σ μ E C R) (c : C) (lt : List E)
      (s : σ) (b : Res Blk Loc Cell Info), PInv sp po g k ∧ k.get i = some th ∧
      th.status = .run c ∧ (p.step i c).run (po.thr i) (k.stateOf p th) = .ret lt (.error e, s) ∧
      sp.QE i (K.ix g i) (K.view g i) c e s (th.hist ++ lt) b := by
  obtain ⟨k, l₁, l₂, hr, he, -⟩ := run_sound p po k₀ h
  obtain ⟨e, rfl, hq⟩ := fault_err sp h₀ hr he
  exact ⟨e, rfl, k, hq⟩

/-- **Two distinct threads that have not finished have their assertions on separate resources**,
in every configuration reached, at some indices and views. -/
theorem adequacy_pair (sp : PSpec p X K) {po : POrc} {g₀ : K.St} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ l k) {i j : Tid} (hij : j ≠ i)
    {th u : Thr σ μ E C R} (hi : k.get i = some th) (hj : k.get j = some u)
    (hdi : ∀ v, th.status ≠ .done v) (hdj : ∀ v, u.status ≠ .done v) :
    ∃ (x y : X) (v w : K.V) (a : Res Blk Loc Cell Info),
      (stK K sp.Inv sp.Post sp.Wt i x v th.status (po.thr i) (k.stateOf p th) th.hist ∗
        stK K sp.Inv sp.Post sp.Wt j y w u.status (po.thr j) (k.stateOf p u) u.hist) a := by
  obtain ⟨g, ⟨-, hjd, -, hown, hok⟩, -⟩ := adequacy sp h₀ hr
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hi) hok.nodup,
    sepAll_pick (upd _ i emp) (Cfg.mem_ids_of_get hj) hok.nodup, upd_ne _ _ hij,
    threadAssn_of hi (joined_false hjd hi hdi), threadAssn_of hj (joined_false hjd hj hdj)] at hown
  exact own_elim hown fun _ hr => sep_elim_right hr fun b hb => sep_elim_left hb fun c hc => by
    rw [← sep_assoc] at hc
    exact sep_elim_left hc fun a ha => ⟨_, _, _, _, a, ha⟩

/-- **Mutual exclusion from a cell owned in full**: if every thread's assertion at a status `crit`
holds owns the cell `loc` in full, two distinct threads are never both at such a status. -/
theorem adequacy_excl (sp : PSpec p X K) {po : POrc} {g₀ : K.St} {k₀ k : Cfg σ μ E C R}
    {l : List (Ev E M)} (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ l k)
    (crit : Status μ C R → Prop) (loc : Loc) (hrun : ∀ st, crit st → ∀ v, st ≠ .done v)
    (hfull : ∀ st, crit st → ∀ j x v o s h a,
      stK K sp.Inv sp.Post sp.Wt j x v st o s h a → Full (a.cells loc))
    {i j : Tid} (hij : j ≠ i) {th u : Thr σ μ E C R} (hi : k.get i = some th)
    (hj : k.get j = some u) (hc : crit th.status) (hc' : crit u.status) : False := by
  obtain ⟨_, _, _, _, a, ha⟩ := adequacy_pair sp h₀ hr hij hi hj (hrun _ hc) (hrun _ hc')
  exact sep_full_full (hfull _ hc _ _ _ _ _ _) (hfull _ hc' _ _ _ _ _ _) ha

end Adequacy

end FVM.Concurrency
