import FVM.Libraries.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolGraph.Logged
import FVM.Libraries.Concurrency.Model.Modes
import FVM.Libraries.Memory.WeakModels.RC11
import FVM.Libraries.Concurrency.Model.SC
import FVM.Libraries.Memory.Binding.Behave
import FVM.Libraries.Memory.Binding.DRF.Basic

/-!
# Ownership gives race freedom

A program proved with the pool's program logic (`PSpec`,
`FVM.Libraries.Concurrency.PoolLogic.Logic`) whose steps access only what their thread owns, or the
shared resource atomically, is race-free, in two senses.

**Configuration level** (`PSpec.race_free`, `PSpec.race_free_reach`; with barriers, the same
theorems at the barriers' component `barGhost`, since `BarPSpec` is `PSpec` there,
`FVM.Libraries.Concurrency.PoolLogic.PhaseRule`): no reachable configuration has two running threads
whose next steps make conflicting accesses (`RacyCfg`: one cell, at least one write, not both
atomic, `Access.Conflict`), under the **ownership condition** `PSpec.Owns`: from a step's
precondition, with the shared resource's part `as` and the thread's part `a` making `r`, every
access the step logs (the hook `ext`, whatever its result) is allowed by `r`, and by `a` alone when
it is not atomic (`Allows`: the cell held at some permission, in full for a write). This is the race
freedom of concurrent separation logic (Brookes, "A semantics for concurrent separation logic",
2007). `changed_full` discharges it for a hook that logs the cells a step changes: the rest of the
view is the frame of the step's triple, which the triple keeps.

**Graph level** (`PSpec.race_free_graph_modes`): every graph of a run whose events are the
run's (`labsOf`, the pool's graph's labels, `labelRun_proj_numLog`) and whose updates read the
last write before them (`RfLast`, what a sequentially consistent memory gives) has no data race
under RC11's happens-before (for a release sequence that goes on through chains of synchronising
updates, `RsChain`: `rs11_chain`, `rs20_chain`) nor under SC's, under **the guard discipline**
`PSpec.Guarded Sh gd`, `NoReuse`, and **the guards' modes** `PSpec.GuardModes Sh gd ms`: every
write to a guard has a mode of the guard's class `ms`, no two of which are apart
(`ModeClass.apart`; one extent for every write to a lock word, say). A reads-from step between
apart modes synchronises nothing (`RE.rfS`), so a synchronisation needs its chain of updates to
act together (`WritesNapart`), which the guards' classes give; an instance with no apart modes
has them for free (`GuardModes.of_noApart`, `PSpec.race_free_graph`). With the atomic accesses to
each cell of one class (`PSpec.AtomIn`), the graphs have no apart race either
(`PSpec.race_free_graph_atom`). The guard discipline is:
* the cells `Sh` are accessed only atomically; every other cell only when the thread owns it
  (`Allows`);
* a cell `y` outside `Sh` moves through the shared resource only at its guard `gd y ∈ Sh`, a
  location every write of which is an update: a thread **takes** it with an acquiring update of
  the guard, and **deposits** it with a releasing update after its last access to it in the step;
* wake-ups transfer nothing: `PSpec.wake` keeps the waiting thread's resource, so a fact learned by
  waiting gives no access;
* `NoReuse`: no step creates a cell an earlier access touched (source languages order a
  deallocation before the next allocation of the same storage; the graph has no such edge).
A lock word is a guard (lock: acquiring compare-and-swap, unlock: releasing exchange; the mutex
of `FVM.Tests.Memory.Binding.LogicRace`, `Mutex.race_free_graph`); a program with no
shared resource has nothing to guard (`PSpec.Guarded.of_emp`). A step's parts (`PrePart`) include
a fresh id for a child it may spawn, so that the assertion after a spawn (`nxA`) is not vacuous
in `take` and `dep`.

**The proof.**
1. `PInvX`, the pool invariant with each thread's part, the shared part and the unowned remainder
   of the view named. A step applies its triple with the others' parts and the remainder,
   exactly, as the frame, so they stay as they were (`PInvX.step_run`, `step_join`,
   `step_wake`, `step_detach`). The child of a spawn that orders nothing holds the empty part.
2. A run-level happens-before `RunHB` on the log's positions: program order, spawn edges (for a
   spawn that orders, `RunStep.spawn`; the child of one that does not holds nothing) and join edges,
   and a releasing update read through updates by an acquiring update, each write in between
   acting together with the one before it (`RunStep.sw`, `WritesNapart`).
3. Along the run, the race invariant (`RaceInv`, `Need`): for each access to `y`, the threads that
   do not know it (`Knows`: it happens before all their later events), with the shared part
   unless `y`'s guard publishes it (`Publishes`), hold less than all of `y`, and none of it after a
   write; a step's accesses are then ordered after the conflicting ones before them
   (`race_step_run`, `race_step_join`, `race_inv`, `PSpec.race_order`). At a running thread's
   step, what the thread, its child and the shared part hold of an earlier access's cell, among
   those that do not know the access, does not grow (`need_step_thread`, `need_step_run_le`), and a
   thread whose part allows an access knows the earlier ones that conflict with it
   (`knows_of_need`).
4. `RunHB` is happens-before in the graph (`hb_of_runHB`): program order directly, and a
   synchronisation as the chain of synchronising updates from the release to the acquire
   (`rf_chain`, `rfS_last`).

**Relabelling** (`PSpec.mapAcc`, `PSpec.Guarded.mapAcc`, `PSpec.GuardModes.mapAcc`,
`PSpec.AtomIn.mapAcc`): a proof carries over to the same program logging its accesses at other
modes and values, so a proof over one instance's labels gives one over another's.

**DRF-SC** (`FVM.Libraries.Memory.Binding.Sim`): the race freedom of the run's graph is the
hypothesis of DRF-SC for the SC graphs the proved program's runs realize (`PSpec.scRaceFree`,
`PSpec.drf_sc`), and of DRF-SC under the race rule for the SC executions that are graphs of its runs
(`PSpec.scRuleFree`).

**What fails without the guard discipline.** The logic is sequentially consistent: its shared
resource is a predicate of the memory, and a step may take from it whatever the memory says it
holds. Three runs it proves race-free in that sense have racy graphs:
* *re-publication*: thread `t` writes `y` then stores `flag := 1` releasing, putting `y` into the
  shared resource; `v` loads `flag = 1` relaxed (the fact is stable: `flag` only rises) and stores
  `flag := 1` releasing, moving nothing; `u` loads `flag` acquiring, reading `v`'s store, takes
  `y` and reads it. Every transfer is at a synchronising access, but `u` synchronises with `v`
  only, and `t`'s write races with `u`'s read under RC11. A condition on each step cannot see
  which write the acquire reads; the guard discipline excludes `v`'s plain store (every write to a
  guard is an update). In general this needs release views in the logic. The test
  `Repub.local_not_enough` (`FVM.Tests.Memory.Binding.LogicRace`) proves it for a
  variant (`v` stores `2`, `u` takes with a compare-and-swap from `2`): the local condition holds,
  the run's graph is racy.
* *knowledge without an event*: a wake-up on `Wait.cond` learns that a condition holds and emits
  nothing; a later plain store re-publishes as above, even when every atomic access is
  sequentially consistent.
* *reuse*: `t` frees a cell, `u` allocates the same one and writes it; nothing orders the two.
-/

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

/-! ## Accesses -/

namespace Access

variable {Loc V Md : Type}

/-- The cell an access touches; a fence touches none. -/
def cell? : Access Loc V Md → Option Loc
  | .read l _ _ | .write l _ _ | .update l _ _ _ => some l
  | .fence _ => none

/-- Whether an access writes: a write, or a read-modify-write. -/
def isWrite : Access Loc V Md → Bool
  | .write .. | .update .. => true
  | .read .. | .fence _ => false

/-- An access's mode. -/
def mode : Access Loc V Md → Md
  | .read _ _ m | .write _ _ m | .update _ _ _ m | .fence m => m

/-- Whether an access is atomic, as its mode is classified. -/
def isAtomic [ModeClass Md] (a : Access Loc V Md) : Bool := ModeClass.atomic a.mode

/-- **Two accesses conflict**: they touch one cell, at least one of them writes, and they are not
both atomic. A data race is two conflicting accesses that nothing orders. -/
def Conflict [ModeClass Md] (a b : Access Loc V Md) : Prop :=
  ∃ y, a.cell? = some y ∧ b.cell? = some y ∧ (a.isWrite = true ∨ b.isWrite = true) ∧
    ¬ (a.isAtomic = true ∧ b.isAtomic = true)

theorem Conflict.symm [ModeClass Md] {a b : Access Loc V Md} (h : a.Conflict b) : b.Conflict a :=
  let ⟨y, ha, hb, hw, hat⟩ := h
  ⟨y, hb, ha, hw.symm, fun ⟨h1, h2⟩ => hat ⟨h2, h1⟩⟩

/-- An access with its values mapped by `fv` and its mode by `fm`; its cell is kept. -/
def map {V' Md' : Type} (fv : V → V') (fm : Md → Md') : Access Loc V Md → Access Loc V' Md'
  | .read l v m => .read l (fv v) (fm m)
  | .write l v m => .write l (fv v) (fm m)
  | .update l vr vw m => .update l (fv vr) (fv vw) (fm m)
  | .fence m => .fence (fm m)

@[simp] theorem cell?_map {V' Md' : Type} (fv : V → V') (fm : Md → Md') (a : Access Loc V Md) :
    (a.map fv fm).cell? = a.cell? := by
  cases a <;> rfl

@[simp] theorem isWrite_map {V' Md' : Type} (fv : V → V') (fm : Md → Md')
    (a : Access Loc V Md) : (a.map fv fm).isWrite = a.isWrite := by
  cases a <;> rfl

@[simp] theorem mode_map {V' Md' : Type} (fv : V → V') (fm : Md → Md') (a : Access Loc V Md) :
    (a.map fv fm).mode = fm a.mode := by
  cases a <;> rfl

end Access

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

/-! ## Resources that allow an access -/

section Allows

variable {Blk Loc Cell Info V Md : Type}

/-- **A resource allows an access**: it holds the cell the access touches, in full when the access
writes. -/
def Allows (r : Res Blk Loc Cell Info) (a : Access Loc V Md) : Prop :=
  ∀ y, a.cell? = some y → (r.cells y).isSome = true ∧ (a.isWrite = true → Full (r.cells y))

theorem EJoin.isSome_left {W : Type} {a b r : Option (Perm × W)} (h : EJoin a b r)
    (ha : a.isSome = true) : r.isSome = true := by
  cases a with
  | none => cases ha
  | some x =>
    cases b with
    | none => rw [(EJoin.none_right).1 h]; rfl
    | some y => obtain ⟨-, s, -, hr⟩ := h; rw [hr]; rfl

theorem EJoin.full_left {W : Type} {a b r : Option (Perm × W)} (h : EJoin a b r) (ha : Full a) :
    Full r := by
  obtain ⟨v, rfl⟩ := ha
  cases b with
  | none => exact ⟨v, (EJoin.none_right).1 h⟩
  | some y => obtain ⟨q, w⟩ := y; exact (EJoin.full_excl h).elim

/-- A part of a resource that allows an access makes the resource allow it. -/
theorem Allows.of_join {a b r : Res Blk Loc Cell Info} {x : Access Loc V Md} (hj : Res.Join a b r)
    (h : Allows a x) : Allows r x := fun y hy =>
  ⟨EJoin.isSome_left (hj.1 y) (h y hy).1, fun hw => EJoin.full_left (hj.1 y) ((h y hy).2 hw)⟩

/-- **Two separate resources never allow two accesses to one cell, one of them a write.** -/
theorem Allows.excl {a b r : Res Blk Loc Cell Info} {x x' : Access Loc V Md} (hj : Res.Join a b r)
    (ha : Allows a x) (hb : Allows b x') {y : Loc} (hx : x.cell? = some y) (hx' : x'.cell? = some y)
    (hw : x.isWrite = true ∨ x'.isWrite = true) : False := by
  have hjy := hj.1 y
  rcases hw with hw | hw
  · obtain ⟨v, hv⟩ := (ha y hx).2 hw
    have hs := (hb y hx').1
    rw [hv] at hjy
    cases hby : b.cells y with
    | none => rw [hby] at hs; cases hs
    | some e => rw [hby] at hjy; obtain ⟨q, w⟩ := e; exact EJoin.full_excl hjy
  · obtain ⟨v, hv⟩ := (hb y hx').2 hw
    have hs := (ha y hx).1
    rw [hv] at hjy
    cases hay : a.cells y with
    | none => rw [hay] at hs; cases hs
    | some e => rw [hay] at hjy; obtain ⟨q, w⟩ := e; exact EJoin.full_excl hjy.comm

/-- `Res.Join.assoc` read the other way: `a ∗ (b ∗ c)` regroups as `(a ∗ b) ∗ c`. -/
theorem Res.Join.assoc' {a b c bc r : Res Blk Loc Cell Info} (h₁ : Res.Join b c bc)
    (h₂ : Res.Join a bc r) : ∃ ab, Res.Join a b ab ∧ Res.Join ab c r := by
  obtain ⟨ba, h₃, h₄⟩ := Res.Join.assoc h₁.comm h₂.comm
  exact ⟨ba, h₃.comm, h₄.comm⟩

end Allows

/-! ## Three separate parts of the view -/

section Split

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err]

/-- **The shared resource and two threads' parts, out of an owned assertion**: the parts `s`, `a`,
`b`; the shared part with each thread's (`sa`, `sb`), both in the view; and each of `a`, `sa`
separate from each of `b`, `sb`. -/
theorem own_split3 {S A B Q : MProp Blk Loc Cell Info} {m : μ} (h : own (S ∗ (A ∗ (B ∗ Q))) m) :
    ∃ s a b sa sb : Res Blk Loc Cell Info, S s ∧ A a ∧ B b ∧ Res.Join s a sa ∧ Res.Join s b sb ∧
      ViewPart sa m ∧ ViewPart sb m ∧ (∃ w, Res.Join a b w) ∧ (∃ w, Res.Join sa b w) ∧
      (∃ w, Res.Join a sb w) := by
  obtain ⟨r, c, hview, s, r₁, hj₁, hS, a, r₂, hj₂, hA, b, q, hj₃, hB, -⟩ := h
  have hr : ViewPart r m := ⟨c, hview⟩
  -- `r = s ∗ (a ∗ (b ∗ q))`, regrouped as `((s ∗ a) ∗ b) ∗ q`
  obtain ⟨ab, hab, hab₂⟩ := Res.Join.assoc' hj₃ hj₂
  obtain ⟨sab, hsab, hsab₂⟩ := Res.Join.assoc' hab₂ hj₁
  obtain ⟨sa, hsa, hsa₂⟩ := Res.Join.assoc' hab hsab
  -- `s ∗ a ∗ b` regrouped as `a ∗ (s ∗ b)`
  obtain ⟨sb, hsb, hsb₂⟩ := Res.Join.assoc hsa.comm hsa₂
  have hsabV := (ViewPart.split hsab₂ hr).1
  exact ⟨s, a, b, sa, sb, hS, hA, hB, hsa, hsb, (ViewPart.split hsa₂ hsabV).1,
    (ViewPart.split hsb₂ hsabV).2, ⟨ab, hab⟩, ⟨sab, hsa₂⟩, ⟨sab, hsb₂⟩⟩

end Split

/-! ## Configurations about to race -/

section Racy

variable {σ μ ε E C R V Md : Type} {Loc : Type}

/-- **Thread `t` is about to make access `x`** at configuration `k`: it is running, and its next
step, run from `k` with its oracle, logs `x` (whatever the step's result). -/
def NextAccess (p : Prog σ μ ε E C R (Access Loc V Md)) (po : POrc) (k : Cfg σ μ E C R) (t : Tid)
    (x : Access Loc V Md) : Prop :=
  ∃ (th : Thr σ μ E C R) (c : C) (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
    k.get t = some th ∧ th.status = .run c ∧
      (p.step t c).run (po.thr t) (k.stateOf p th) = .ret l (res, s') ∧
      x ∈ p.ext k.mem (p.L.get s')

/-- **A configuration about to race**: two distinct threads are about to make conflicting
accesses. -/
def RacyCfg [ModeClass Md] (p : Prog σ μ ε E C R (Access Loc V Md)) (po : POrc)
    (k : Cfg σ μ E C R) : Prop :=
  ∃ t u x y, t ≠ u ∧ NextAccess p po k t x ∧ NextAccess p po k u y ∧ x.Conflict y

end Racy

/-! ## The ownership condition and race freedom -/

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-- **The ownership condition** of a pool specification: from the precondition of thread `i`'s
step at a state whose memory satisfies `Wf`, with the shared resource's part `as` and the thread's
part `a`, which make `r` together, a part of the memory's view, every access the step logs (the
hook `ext` around it, whatever its result) is allowed by `r` (`Allows`), and by `a` alone when it
is not atomic. Which accesses are atomic is the mode's classification (`ModeClass.atomic`). -/
def PSpec.Owns (sp : PSpec p X K) : Prop :=
  ∀ i x v c o s h (as a r : Res Blk Loc Cell Info), Wf (p.L.get s) → ViewPart r (p.L.get s) →
    Res.Join as a r → sp.S (p.L.get s) as → sp.Inv i x v c o s h a →
    ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
      (p.step i c).run o s = .ret l (res, s') →
      ∀ acc ∈ p.ext (p.L.get s) (p.L.get s'),
        Allows r acc ∧ (acc.isAtomic = false → Allows a acc)

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-- Two accesses allowed, the first by `a` or `sa` and the second by `b` or `sb` as the ownership
condition says, given the separations `own_split3` gives, do not conflict. -/
theorem no_conflict_of_allows {a b sa sb : Res Blk Loc Cell Info} {x y : Access Loc V Md}
    (hab : ∃ w, Res.Join a b w) (hsab : ∃ w, Res.Join sa b w) (hasb : ∃ w, Res.Join a sb w)
    (hx : Allows sa x ∧ (x.isAtomic = false → Allows a x))
    (hy : Allows sb y ∧ (y.isAtomic = false → Allows b y)) : ¬ x.Conflict y := by
  rintro ⟨z, hxz, hyz, hw, hat⟩
  cases hxa : x.isAtomic <;> cases hya : y.isAtomic
  · obtain ⟨w, hj⟩ := hab; exact Allows.excl hj (hx.2 hxa) (hy.2 hya) hxz hyz hw
  · obtain ⟨w, hj⟩ := hasb; exact Allows.excl hj (hx.2 hxa) hy.1 hxz hyz hw
  · obtain ⟨w, hj⟩ := hsab; exact Allows.excl hj hx.1 (hy.2 hya) hxz hyz hw
  · exact hat ⟨hxa, hya⟩

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-- **A configuration satisfying the pool invariant is not about to race**, under the ownership
condition: the two threads' resources and the shared resource are separate parts of the view, a
non-atomic access needs its cell in the thread's part (in full for a write), an atomic one in the
thread's part with the shared one. -/
theorem PSpec.race_free (sp : PSpec p X K) (hown : sp.Owns) {po : POrc} {g : K.St}
    {k : Cfg σ μ E C R} (hk : PInv sp po g k) : ¬ RacyCfg p po k := by
  rintro ⟨t, u, x, y, htu, ⟨tht, ct, lt, rt, st, ht, hst, hrt, hx⟩,
    ⟨thu, cu, lu, ru, su, hu, hsu, hru, hy⟩, hc⟩
  obtain ⟨hwf, hjd, -, hres, hok⟩ := hk
  rw [← sep_assoc] at hres
  replace hres := own_weaken hres
  have hjt := joined_false hjd ht (by rw [hst]; intro r h; cases h)
  have hju := joined_false hjd hu (by rw [hsu]; intro r h; cases h)
  rw [sepAll_pick _ (Cfg.mem_ids_of_get ht) hok.nodup,
    sepAll_pick (upd _ t emp) (Cfg.mem_ids_of_get hu) hok.nodup, upd_ne _ _ (Ne.symm htu),
    threadAssn_of ht hjt, threadAssn_of hu hju, hst, hsu] at hres
  obtain ⟨s₁, a, b, sa, sb, hS, hA, hB, hsa, hsb, hsaV, hsbV, hab, hsab, hasb⟩ := own_split3 hres
  have hgt : p.L.get (k.stateOf p tht) = k.mem := p.L.get_set _ _
  have hgu : p.L.get (k.stateOf p thu) = k.mem := p.L.get_set _ _
  have hx' := hown t (K.ix g t) (K.view g t) ct (po.thr t) (k.stateOf p tht) tht.hist s₁ a sa
    (by rw [hgt]; exact hwf) (by rw [hgt]; exact hsaV) hsa (by rw [hgt]; exact hS) hA lt rt st hrt
    x (by rw [hgt]; exact hx)
  have hy' := hown u (K.ix g u) (K.view g u) cu (po.thr u) (k.stateOf p thu) thu.hist s₁ b sb
    (by rw [hgu]; exact hwf) (by rw [hgu]; exact hsbV) hsb (by rw [hgu]; exact hS) hB lu ru su hru
    y (by rw [hgu]; exact hy)
  exact no_conflict_of_allows hab hsab hasb hx' hy' hc

/-- **No configuration a run reaches is about to race**, from a configuration satisfying the pool
invariant, under the ownership condition. -/
theorem PSpec.race_free_reach (sp : PSpec p X K) (hown : sp.Owns) {po : POrc} {g₀ : K.St}
    {k₀ k : Cfg σ μ E C R} {l : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀)
    (hr : Reach p po k₀ l k) : ¬ RacyCfg p po k :=
  let ⟨_, hk, _⟩ := adequacy sp h₀ hr
  sp.race_free hown hk

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-! ## Named parts: iterated joins and permission sums -/

section Named

variable {Blk Loc Cell Info : Type} {α : Type}

/-- `ρ` with the part of `i` replaced by `x`. -/
def setR [DecidableEq α] (ρ : α → Res Blk Loc Cell Info) (i : α) (x : Res Blk Loc Cell Info) :
    α → Res Blk Loc Cell Info := fun j => if j = i then x else ρ j

@[simp] theorem setR_same [DecidableEq α] (ρ : α → Res Blk Loc Cell Info) (i : α)
    (x : Res Blk Loc Cell Info) : setR ρ i x i = x := by simp [setR]

theorem setR_ne [DecidableEq α] (ρ : α → Res Blk Loc Cell Info) {i j : α}
    (x : Res Blk Loc Cell Info) (h : j ≠ i) : setR ρ i x j = ρ j := by simp [setR, h]

theorem ne_of_mem_not_mem {t j : α} {ts : List α} (ht : t ∉ ts) (hj : j ∈ ts) : j ≠ t :=
  fun h => ht (h ▸ hj)

/-- **The iterated join** of the parts `ρ t` of the items `ts`: `r` is `ρ t₁ ⊎ … ⊎ ρ tₙ`, as
`sepAll` puts them together. -/
def JoinAll (ρ : α → Res Blk Loc Cell Info) : List α → Res Blk Loc Cell Info → Prop
  | [], r => r = Res.emp
  | t :: ts, r => ∃ b, Res.Join (ρ t) b r ∧ JoinAll ρ ts b

theorem JoinAll.congr {ρ ρ' : α → Res Blk Loc Cell Info} :
    ∀ {ts : List α}, (∀ j ∈ ts, ρ j = ρ' j) → ∀ {r : Res Blk Loc Cell Info}, JoinAll ρ ts r →
      JoinAll ρ' ts r
  | [], _, _, h => h
  | t :: _, he, _, ⟨b, hj, hr⟩ =>
    ⟨b, he t (List.mem_cons_self ..) ▸ hj,
      JoinAll.congr (fun j hj => he j (List.mem_cons_of_mem _ hj)) hr⟩

/-- Named parts satisfying the items' assertions make their separating conjunction. -/
theorem sepAll_of_joinAll {A : α → MProp Blk Loc Cell Info} {ρ : α → Res Blk Loc Cell Info} :
    ∀ {ts : List α} {r : Res Blk Loc Cell Info}, JoinAll ρ ts r → (∀ j ∈ ts, A j (ρ j)) →
      sepAll ts A r
  | [], _, h, _ => h
  | t :: _, _, ⟨b, hj, hr⟩, hA =>
    ⟨ρ t, b, hj, hA t (List.mem_cons_self ..),
      sepAll_of_joinAll hr fun j hj => hA j (List.mem_cons_of_mem _ hj)⟩

/-- A separating conjunction over distinct items has named parts. -/
theorem joinAll_of_sepAll [DecidableEq α] {A : α → MProp Blk Loc Cell Info} :
    ∀ {ts : List α}, ts.Nodup → ∀ {r : Res Blk Loc Cell Info}, sepAll ts A r →
      ∃ ρ : α → Res Blk Loc Cell Info, JoinAll ρ ts r ∧ ∀ j ∈ ts, A j (ρ j)
  | [], _, _, h => ⟨fun _ => Res.emp, h, fun _ h => by cases h⟩
  | t :: ts, hnd, _, ⟨a, b, hj, hA, hs⟩ => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ρ, hρ, hρA⟩ := joinAll_of_sepAll hnd.2 hs
    refine ⟨setR ρ t a, ⟨b, by simpa using hj, JoinAll.congr (fun j hj => ?_) hρ⟩, fun j hj => ?_⟩
    · exact (setR_ne ρ a (ne_of_mem_not_mem hnd.1 hj)).symm
    · rcases List.mem_cons.mp hj with rfl | hj
      · simpa using hA
      · rw [setR_ne ρ a (ne_of_mem_not_mem hnd.1 hj)]; exact hρA j hj

/-- **One item's part out of an iterated join**, the others' join with it emptied. -/
theorem JoinAll.pick [DecidableEq α] {ρ : α → Res Blk Loc Cell Info} {i : α} :
    ∀ {ts : List α}, i ∈ ts → ts.Nodup → ∀ {r : Res Blk Loc Cell Info}, JoinAll ρ ts r →
      ∃ o, Res.Join (ρ i) o r ∧ JoinAll (setR ρ i Res.emp) ts o
  | [], h, _, _, _ => by cases h
  | t :: ts, hi, hnd, r, ⟨b, hj, hr⟩ => by
    rw [List.nodup_cons] at hnd
    by_cases hit : i = t
    · subst hit
      exact ⟨b, hj, ⟨b, by simpa using Res.Join.emp_left_iff.mpr rfl,
        JoinAll.congr (fun j hj => (setR_ne ρ _ (ne_of_mem_not_mem hnd.1 hj)).symm) hr⟩⟩
    · obtain ⟨o', ho', hr'⟩ := JoinAll.pick (List.mem_of_ne_of_mem hit hi) hnd.2 hr
      obtain ⟨o, h₁, h₂⟩ := Res.Join.assoc ho' hj.comm
      exact ⟨o, h₂, ⟨o', by rw [setR_ne ρ _ (Ne.symm hit)]; exact h₁.comm, hr'⟩⟩

/-- **An item's part put back**: the others' join, with `x` as that item's part. -/
theorem JoinAll.unpick [DecidableEq α] {ρ : α → Res Blk Loc Cell Info} {i : α}
    {x : Res Blk Loc Cell Info} :
    ∀ {ts : List α}, i ∈ ts → ts.Nodup → ∀ {o r : Res Blk Loc Cell Info},
      JoinAll (setR ρ i Res.emp) ts o → Res.Join x o r → JoinAll (setR ρ i x) ts r
  | [], h, _, _, _, _, _ => by cases h
  | t :: ts, hi, hnd, o, r, ⟨b, hj, ho⟩, hx => by
    rw [List.nodup_cons] at hnd
    by_cases hit : i = t
    · subst hit
      rw [setR_same, Res.Join.emp_left_iff] at hj
      subst hj
      refine ⟨o, by simpa using hx, JoinAll.congr (ρ := setR ρ i Res.emp) (fun j hj => ?_) ho⟩
      rw [setR_ne ρ _ (ne_of_mem_not_mem hnd.1 hj), setR_ne ρ _ (ne_of_mem_not_mem hnd.1 hj)]
    · rw [setR_ne ρ _ (Ne.symm hit)] at hj
      obtain ⟨m, h₁, h₂⟩ := Res.Join.assoc hj hx.comm
      exact ⟨m, by rw [setR_ne ρ _ (Ne.symm hit)]; exact h₂,
        JoinAll.unpick (List.mem_of_ne_of_mem hit hi) hnd.2 ho h₁.comm⟩

/-- A part appended last. -/
theorem JoinAll.snoc {ρ : α → Res Blk Loc Cell Info} {n : α} :
    ∀ {ts : List α} {b r : Res Blk Loc Cell Info}, JoinAll ρ ts b → Res.Join b (ρ n) r →
      JoinAll ρ (ts ++ [n]) r
  | [], b, r, h, hj => by
    simp only [JoinAll] at h; subst h
    exact ⟨Res.emp, by rw [Res.Join.emp_left_iff] at hj; subst hj; exact
      (Res.Join.emp_left_iff.mpr rfl).comm, rfl⟩
  | t :: ts, b, r, ⟨b', hj', hb'⟩, hj => by
    obtain ⟨m, h₁, h₂⟩ := Res.Join.assoc hj' hj
    exact ⟨m, h₂, JoinAll.snoc hb' h₁⟩

/-- **The permission held at a cell**, `0` when the cell is not held. -/
def pm (r : Res Blk Loc Cell Info) (y : Loc) : Rat :=
  match r.cells y with
  | some (q, _) => q.val
  | none => 0

theorem pm_join {a b r : Res Blk Loc Cell Info} (h : Res.Join a b r) (y : Loc) :
    pm r y = pm a y + pm b y := by
  have hy := h.1 y
  unfold pm
  cases ha : a.cells y with
  | none => rw [ha] at hy; rw [(EJoin.none_left).1 hy]; exact (Rat.zero_add _).symm
  | some x =>
    cases hb : b.cells y with
    | none => rw [ha, hb] at hy; rw [(EJoin.none_right).1 hy]; exact (Rat.add_zero _).symm
    | some z =>
      obtain ⟨q, v⟩ := x; obtain ⟨q', w⟩ := z
      rw [ha, hb] at hy
      obtain ⟨-, s, hs, hr⟩ := hy
      rw [hr]; exact hs

theorem pm_nonneg (r : Res Blk Loc Cell Info) (y : Loc) : 0 ≤ pm r y := by
  unfold pm; split
  · rename_i q _ _; exact Rat.le_of_lt q.pos
  · exact Rat.le_refl

theorem pm_le_one (r : Res Blk Loc Cell Info) (y : Loc) : pm r y ≤ 1 := by
  unfold pm; split
  · rename_i q _ _; exact q.le_one
  · decide

theorem pm_emp (y : Loc) : pm (Res.emp : Res Blk Loc Cell Info) y = 0 := rfl

theorem pm_pos_iff {r : Res Blk Loc Cell Info} {y : Loc} : 0 < pm r y ↔ (r.cells y).isSome := by
  unfold pm; split
  · rename_i q _ h; simp [h, q.pos]
  · rename_i h; simp [h]

theorem pm_eq_one_iff {r : Res Blk Loc Cell Info} {y : Loc} : pm r y = 1 ↔ Full (r.cells y) := by
  unfold pm; split
  · rename_i q v h
    rw [h]
    constructor
    · intro hq; exact ⟨v, by rw [show q = Perm.full from Perm.ext hq]⟩
    · rintro ⟨w, hw⟩; cases hw; rfl
  · rename_i h; rw [h]; simp [Full]

/-- The permission an iterated join holds at a cell is the sum of the parts'. -/
theorem JoinAll.pm {ρ : α → Res Blk Loc Cell Info} :
    ∀ {ts : List α} {r : Res Blk Loc Cell Info}, JoinAll ρ ts r → ∀ y,
      FVM.Memory.Binding.pm r y = (ts.map fun j => FVM.Memory.Binding.pm (ρ j) y).sum
  | [], _, h, y => by simp only [JoinAll] at h; subst h; rfl
  | t :: ts, _, ⟨b, hj, hr⟩, y => by
    rw [pm_join hj, JoinAll.pm hr y]; simp

end Named

/-! ## The pool invariant with named parts -/

section NamedInv

open Lean.Order Std.WP

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type} {p : Prog σ μ ε E C R M}

theorem JoinAll.part {α : Type} {ρ : α → Res Blk Loc Cell Info} {j : α} :
    ∀ {ts : List α} {r : Res Blk Loc Cell Info}, JoinAll ρ ts r → j ∈ ts →
      ∃ o, Res.Join (ρ j) o r
  | [], _, _, h => by cases h
  | t :: ts, r, ⟨b, hj, hr⟩, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨b, hj⟩
    · obtain ⟨o, ho⟩ := JoinAll.part hr hm
      obtain ⟨bc, h₁, h₂⟩ := Res.Join.assoc ho hj.comm
      exact ⟨bc, h₂⟩

theorem pm_view (m : μ) (y : Loc) :
    pm (view m : Res Blk Loc Cell Info) y = if (cell? m y).isSome then 1 else 0 := by
  unfold pm
  simp only [view, Frag.view]
  cases cell? m y <;> rfl

theorem pm_le_view {a : Res Blk Loc Cell Info} {m : μ} (h : ViewPart a m) (y : Loc) :
    pm a y ≤ pm (view m : Res Blk Loc Cell Info) y := by
  obtain ⟨d, hd⟩ := h
  rw [pm_join hd y]
  have := pm_nonneg d y
  grind

theorem pm_zero_of_viewPart {a : Res Blk Loc Cell Info} {m : μ} (h : ViewPart a m) {y : Loc}
    (hy : cell? m y = none) : pm a y = 0 := by
  have h1 := pm_le_view h y
  rw [pm_view, hy] at h1
  have h2 := pm_nonneg a y
  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at h1
  grind

/-- **The pool invariant with named parts**: `PInv`'s clauses, with the shared resource's part
`rS`, each thread's part `ρ j` and the unowned remainder `c` of the memory's view named. A step
keeps the parts of the threads it does not move exactly, and takes nothing from the remainder:
both are the frame of its triple (`PInvX.step_run`). -/
structure PInvX (sp : PSpec p X) (po : POrc) (g : Ghost X) (k : Cfg σ μ E C R)
    (rS c : Res Blk Loc Cell Info) (ρ : Tid → Res Blk Loc Cell Info) : Prop where
  /-- the memory is well formed -/
  wf : Wf k.mem
  /-- only finished threads have been joined -/
  jd : JoinedDone k
  /-- join permissions are held as `HoldOk` says -/
  ho : HoldOk g k
  /-- the ids form a spawn tree -/
  ids : k.IdsOk
  /-- the shared resource's part -/
  sh : sp.S k.mem rS
  /-- each thread's part satisfies its assertion -/
  ta : ∀ j ∈ k.thr.map Thr.id, threadAssn sp po g k j (ρ j)
  /-- the remainder, the shared part and the threads' parts make the view -/
  sum : ∃ b w, JoinAll ρ (k.thr.map Thr.id) b ∧ Res.Join rS b w ∧ Res.Join c w (view k.mem)

theorem PInvX.pinv {sp : PSpec p X} {po : POrc} {g : Ghost X} {k : Cfg σ μ E C R}
    {rS c : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (h : PInvX sp po g k rS c ρ) : PInv sp po g k := by
  obtain ⟨b, w, hb, hw, hc⟩ := h.sum
  refine ⟨h.wf, h.jd, h.ho, ⟨w, c, hc, rS, b, hw, h.sh, ?_⟩, h.ids⟩
  rw [joinGhost_hold, sep_emp]
  exact sepAll_of_joinAll hb h.ta

end NamedInv

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section NamedInv

open Lean.Order Std.WP

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type} {p : Prog σ μ ε E C R M}

/-- **The pool invariant has named parts.** -/
theorem PInv.named {sp : PSpec p X} {po : POrc} {g : Ghost X} {k : Cfg σ μ E C R}
    (h : PInv sp po g k) : ∃ rS c ρ, PInvX sp po g k rS c ρ := by
  obtain ⟨hwf, hjd, hho, ⟨w, c, hc, rS, b, hw, hS, hs⟩, hok⟩ := h
  rw [joinGhost_hold, sep_emp] at hs
  obtain ⟨ρ, hb, hρ⟩ := joinAll_of_sepAll hok.nodup hs
  exact ⟨rS, c, ρ, hwf, hjd, hho, hok, hS, hρ, b, w, hb, hw, hc⟩

end NamedInv

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section NamedInv

open Lean.Order Std.WP

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X M : Type} {p : Prog σ μ ε E C R M}

theorem PInvX.part {sp : PSpec p X} {po : POrc} {g : Ghost X} {k : Cfg σ μ E C R}
    {rS c : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (h : PInvX sp po g k rS c ρ) {j : Tid} (hj : j ∈ k.thr.map Thr.id) : ViewPart (ρ j) k.mem := by
  obtain ⟨b, w, hb, hw, hc⟩ := h.sum
  obtain ⟨o, ho⟩ := hb.part hj
  exact ((ViewPart.of_join hw.comm ⟨c, hc⟩).elim fun d hd => ⟨d, hd⟩) |> ViewPart.of_join ho

/-- A thread's assertion carried by stability to the memory after another thread's step, at a
ghost state that agrees with the old one on it. -/
theorem TA_conv1 {K : PGhost X σ μ E C R Blk Loc Cell Info} (sp : PSpec p X K) (po : POrc)
    {g g' : K.St} {k k' : Cfg σ μ E C R} {i j : Tid} (hg : sp.G i k.mem k'.mem) (hwf : Wf k'.mem)
    (hji : j ≠ i) (hsame : k'.get j = k.get j) (hx : K.ix g' j = K.ix g j)
    (hP : K.view g' j = K.view g j)
    {a : Res Blk Loc Cell Info} (ha : ViewPart a k'.mem) (hA : threadAssn sp po g k j a) :
    threadAssn sp po g' k' j a := by
  unfold threadAssn at hA ⊢
  rw [hsame, hx, hP]
  cases hth : k.get j with
  | none => rw [hth] at hA; exact hA
  | some th =>
    rw [hth] at hA
    dsimp only at hA ⊢
    by_cases hjt : th.joined = true
    · simpa [hjt] using hA
    · simp only [hjt, ite_false, Bool.false_eq_true] at hA ⊢
      have := sp.stable i j (Ne.symm hji) (K.ix g j) (K.view g j) th.status (po.thr j)
        (k.stateOf p th) th.hist a k'.mem (by simp only [Cfg.stateOf, p.L.get_set]; exact hg) hwf
        ha hA
      simpa only [Cfg.stateOf, p.L.set_set] using this

/-- **A running thread's step keeps the named invariant**: the triple is applied with the others'
parts and the remainder, exactly, as its frame, so they are kept; the step's post parts `rS'`
(shared) and `a'` (the thread's, its child's included) come out of what the step's thread and the
shared resource held, and of cells the step creates. The child of a spawn that orders nothing
holds the empty resource (`nxA`). -/
theorem PInvX.step_run (sp : PSpec p X) {po : POrc} {g : Ghost X} {k : Cfg σ μ E C R}
    {rS c : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvX sp po g k rS c ρ) {i : Tid} {th : Thr σ μ E C R} {cc : C} {l₁ : List E}
    {nx : Next σ μ C R} {s' : σ} (hth : k.get i = some th) (hst : th.status = .run cc)
    (hr : (p.step i cc).run (po.thr i) (k.stateOf p th) = .ret l₁ (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) :
    ∃ (g' : Ghost X) (rS' c' a' : Res Blk Loc Cell Info) (ρ' : Tid → Res Blk Loc Cell Info),
      PInvX sp po g' (k.after p i th l₁ s' nx) rS' c' ρ' ∧ sp.S (p.L.get s') rS' ∧
      nxA p.L sp.Inv sp.Post sp.Wt i (g.ix i) (g.perms i) nx (po.thr i) s' (th.hist ++ l₁) a' ∧
      (∀ j ∈ k.thr.map Thr.id, j ≠ i → ρ' j = ρ j) ∧
      (nx.child (E := E) th.next = [] → ρ' i = a') ∧
      (∀ c₀ s₀ f kd, nx = .spawn c₀ s₀ f kd → Res.Join (ρ' i) (ρ' th.next) a') ∧
      (∀ c₀ s₀ f, nx = .spawn c₀ s₀ f .unsync → ρ' th.next = Res.emp) ∧
      (∀ y, (cell? k.mem y).isSome → pm rS' y + pm a' y ≤ pm rS y + pm (ρ i) y) ∧
      (∀ y, cell? (p.L.get s') y = none → pm rS' y + pm a' y = 0) := by
  have hcase : StepCase p po k i _ (k.after p i th l₁ s' nx) := StepCase.step hth hst hr hf
  have hmono : ∀ {j : Tid}, k.has j = true → (k.after p i th l₁ s' nx).has j = true :=
    fun h => hcase.has_mono h
  have hok' := hcase.idsOk hk.ids
  obtain ⟨b, w, hb, hw, hcw⟩ := hk.sum
  have hid := Cfg.get_id hth
  have hi := Cfg.mem_ids_of_get hth
  have hthm := Cfg.get_mem hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hget : p.L.get (k.stateOf p th) = k.mem := p.L.get_set _ _
  obtain ⟨O, hO, hOs⟩ := hb.pick hi hk.ids.nodup
  obtain ⟨Q0, hQ0, hQ0O⟩ := Res.Join.assoc' hO hw
  obtain ⟨F, hF, hFv⟩ := Res.Join.assoc' hQ0O.comm hcw
  have hIi : sp.Inv i (g.ix i) (g.perms i) cc (po.thr i) (k.stateOf p th) th.hist (ρ i) := by
    have := hk.ta i hi; rw [threadAssn_of hth hthj, hst] at this; exact this
  have hpre : Wf (p.L.get (k.stateOf p th)) ∧ own ((fun r => r = F) ∗
      withS p.L sp.S (sp.Inv i (g.ix i) (g.perms i) cc) (po.thr i) (k.stateOf p th) th.hist)
      (p.L.get (k.stateOf p th)) := by
    rw [hget]
    exact ⟨hk.wf, view k.mem, Res.emp, Res.Join.emp_left_iff.mpr rfl, F, Q0, hFv, rfl, rS, ρ i,
      hQ0, by rw [hget]; exact hk.sh, hIi⟩
  have hwp := (sp.triple i (g.ix i) (g.perms i) cc (fun r => r = F)).le_wp (po.thr i)
    (k.stateOf p th) th.hist hpre
  rw [SemM.wp_eq, hr] at hwp
  obtain ⟨hwf', hown⟩ := hwp
  dsimp only at hown
  simp only [withS] at hown
  obtain ⟨b', c'', hv', f', q, hfq, hfF, rS', a', hq, hS', hA'⟩ := hown
  subst hfF
  -- the new view: the remainder `c'' ∗ c`, the others `O`, the shared part and the thread's
  obtain ⟨Oq, h1, h2⟩ := Res.Join.assoc hF hfq
  obtain ⟨aO, h3, h4⟩ := Res.Join.assoc hq h1.comm
  obtain ⟨cn, h5, h6⟩ := Res.Join.assoc' h2 hv'
  have hg : sp.G i k.mem (p.L.get s') := by
    have := sp.guar i (g.ix i) (g.perms i) cc (po.thr i) (k.stateOf p th) th.hist l₁ nx s' hpre.1
      (own_weaken (own_congr (sep_comm _ _) hpre.2)) hr
    rwa [hget] at this
  have hmem : (k.after p i th l₁ s' nx).mem = p.L.get s' := rfl
  have hself : (k.after p i th l₁ s' nx).get i =
      some { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l₁,
                     status := nx.status th.next } := by
    rw [Cfg.get_after p k hth, ite_eq_left rfl]
  have hview : (k.after p i th l₁ s' nx).stateOf p
      { th with kids := nx.kids th.kids, st := s', hist := th.hist ++ l₁,
                status := nx.status th.next } = s' := by
    simp only [Cfg.stateOf, hmem, p.L.set_get]
  have hjd' := after_joinedDone p l₁ s' nx hk.jd hth hthj
  have hother : ∀ j ∈ k.thr.map Thr.id, j ≠ i → (k.after p i th l₁ s' nx).get j = k.get j := by
    intro j hj hji
    rw [Cfg.get_after p k hth, ite_eq_right hji]
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨w, hw'⟩ := Cfg.has_iff.mp (Cfg.get_isSome_of_mem hv)
    rw [hw']; rfl
  have hOqV : ViewPart Oq (p.L.get s') := ⟨cn, h6⟩
  have hρV : ∀ j ∈ k.thr.map Thr.id, j ≠ i → ViewPart (ρ j) (p.L.get s') := by
    intro j hj hji
    obtain ⟨o, ho⟩ := hOs.part hj
    rw [setR_ne ρ _ hji] at ho
    exact ViewPart.of_join ho (ViewPart.of_join h3.comm (ViewPart.of_join h4.comm hOqV))
  -- the permission bounds
  have hbound : ∀ y, (cell? k.mem y).isSome → pm rS' y + pm a' y ≤ pm rS y + pm (ρ i) y := by
    intro y hy
    have e1 := pm_join hFv y; have e2 := pm_join hF y; have e3 := pm_join hQ0 y
    have e4 := pm_join h6 y; have e5 := pm_join h5 y; have e6 := pm_join h4 y
    have e7 := pm_join h3 y
    have hv1 := pm_view k.mem y; rw [hy] at hv1
    have hle := pm_le_one (view (p.L.get s') : Res Blk Loc Cell Info) y
    have := pm_nonneg c'' y
    simp only [ite_true] at hv1
    grind
  have hnone : ∀ y, cell? (p.L.get s') y = none → pm rS' y + pm a' y = 0 := by
    intro y hy
    have e4 := pm_join h6 y; have e5 := pm_join h5 y; have e6 := pm_join h4 y
    have e7 := pm_join h3 y
    have hv1 := pm_view (p.L.get s') y; rw [hy] at hv1
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hv1
    have := pm_nonneg c'' y; have := pm_nonneg c y; have := pm_nonneg O y
    have := pm_nonneg rS' y; have := pm_nonneg a' y
    grind
  by_cases hch : nx.child (E := E) th.next = []
  · -- no spawn: the thread's part is `a'`
    have hids : (k.after p i th l₁ s' nx).thr.map Thr.id = k.thr.map Thr.id := by
      simp only [Cfg.after, Cfg.save, hch, List.append_nil]
      exact Cfg.ids_upd _ (by simpa using hid)
    have hTi : threadAssn sp po g (k.after p i th l₁ s' nx) i = stA sp.Inv sp.Post sp.Wt i (g.ix i)
        (g.perms i) (nx.status th.next) (po.thr i) s' (th.hist ++ l₁) := by
      rw [threadAssn_of hself hthj, hview]
      rfl
    refine ⟨g, rS', cn, a', setR ρ i a', ⟨hwf', hjd', fun t j ht => ?_, hok', hS', ?_,
      aO, Oq, ?_, h4, h6⟩, hS', hA', fun j _ hji => setR_ne ρ _ hji, fun _ => setR_same ρ i a',
      fun c₀ s₀ f0 _ hnx => by subst hnx; simp [Next.child] at hch,
      fun c₀ s₀ f0 hnx => by subst hnx; simp [Next.child] at hch, hbound, hnone⟩
    · obtain ⟨hj, htj, u, hu, huj⟩ := hk.ho t j ht
      exact ⟨hmono hj, htj, after_live p l₁ s' nx hth hu huj⟩
    · rw [hids]
      intro j hj
      by_cases hji : j = i
      · subst hji
        rw [setR_same, hTi, ← nxA_eq_stA th.next hch]
        exact hA'
      · rw [setR_ne ρ _ hji]
        exact TA_conv1 sp po hg hwf' hji (hother j hj hji) rfl rfl (hρV j hj hji) (hk.ta j hj)
    · rw [hids]; exact hOs.unpick hi hk.ids.nodup h3
  · -- a spawn: the parent's and the child's parts
    cases nx with
    | cont _ => simp [Next.child] at hch
    | done _ => simp [Next.child] at hch
    | block _ => simp [Next.child] at hch
    | spawn c₀ s₀ f0 kd =>
      clear hch
      have hfresh : k.get th.next = none := hk.ids.fresh hthm
      have hni : th.next ≠ i := by rw [← hid]; exact Tid.child_ne_self _ _
      have hfree : g.hold th.next = none := hk.ho.hold_none hfresh
      have hfreeP : g.perms i th.next = none := by simp [Ghost.perms, hfree]
      -- the parent's and the child's parts; at a spawn that orders nothing, the child's is empty
      obtain ⟨x', Q, hQ, ap, ac, hpc, hIp, hIc, hac⟩ : ∃ (x' : X) (Q : Perms X),
          Q.Sub (g.perms i) ∧ ∃ ap ac, Res.Join ap ac a' ∧
            sp.Inv i (g.ix i) (((g.perms i).without Q).add th.next x') (f0 th.next) (po.thr i)
              s' (th.hist ++ l₁) ap ∧
            sp.Inv th.next x' Q c₀ (po.thr th.next) (p.L.set (p.L.get s') s₀) [] ac ∧
            (kd = .unsync → ac = Res.emp) := by
        cases kd
        · obtain ⟨x', Q, hQ, ap, ac, hpc, hIp, hIc⟩ := hA' th.next (po.thr th.next) hni hfreeP
          exact ⟨x', Q, hQ, ap, ac, hpc, hIp, hIc, fun h => by cases h⟩
        · obtain ⟨x', Q, hQ, hIp, hIc⟩ := hA' th.next (po.thr th.next) hni hfreeP
          exact ⟨x', Q, hQ, a', Res.emp, (Res.Join.emp_left_iff.2 rfl).comm, hIp, hIc,
            fun _ => rfl⟩
      have hnh : ∀ t, g.hold t ≠ some th.next := hk.ho.not_holder hfresh
      have hnotin : th.next ∉ k.thr.map Thr.id := fun h => by
        obtain ⟨v, hv, hvn⟩ := List.mem_map.mp h
        have := Cfg.get_isSome_of_mem hv
        rw [hvn] at this
        simp [Cfg.has, hfresh] at this
      have hids : (k.after p i th l₁ s' (.spawn c₀ s₀ f0 kd)).thr.map Thr.id =
          k.thr.map Thr.id ++ [th.next] := by
        simp only [Cfg.after, Cfg.save, Next.child, List.map_append, List.map_cons, List.map_nil]
        rw [Cfg.ids_upd _ (by simpa using hid)]
      have hgh : ∀ j ∈ k.thr.map Thr.id, j ≠ i →
          (g.spawn i th.next x' Q).ix j = g.ix j ∧ (g.spawn i th.next x' Q).perms j = g.perms j :=
        fun j hj hji =>
          have hjn : j ≠ th.next := fun h => hnotin (h ▸ hj)
          ⟨Ghost.spawn_ix hjn, Ghost.spawn_perms_other hfree hQ hjn hji⟩
      have hTi : threadAssn sp po (g.spawn i th.next x' Q)
          (k.after p i th l₁ s' (.spawn c₀ s₀ f0 kd)) i =
          sp.Inv i (g.ix i) (((g.perms i).without Q).add th.next x') (f0 th.next) (po.thr i) s'
            (th.hist ++ l₁) := by
        rw [threadAssn_of hself hthj, hview, joinGhost_ix, joinGhost_view,
          Ghost.spawn_perms_self (Ne.symm hni), Ghost.spawn_ix (Ne.symm hni)]
        rfl
      have hnget : (k.after p i th l₁ s' (.spawn c₀ s₀ f0 kd)).get th.next =
          some { id := th.next, st := s₀, status := .run c₀ } := by
        rw [Cfg.get_after p k hth, ite_eq_right hni, hfresh]
        simp [Next.child]
      have hTn : threadAssn sp po (g.spawn i th.next x' Q)
          (k.after p i th l₁ s' (.spawn c₀ s₀ f0 kd)) th.next =
            sp.Inv th.next x' Q c₀ (po.thr th.next) (p.L.set (p.L.get s') s₀) [] := by
        rw [threadAssn_of hnget rfl, joinGhost_view, Ghost.spawn_perms_child (Ne.symm hni) hfree hnh hQ]
        simp [Ghost.spawn, stK, stOf, Cfg.stateOf, hmem]
      obtain ⟨acO, h7, h8⟩ := Res.Join.assoc hpc h3
      obtain ⟨apO, h9, h10⟩ := Res.Join.assoc' h7.comm h8
      have hρ'i : setR (setR ρ i ap) th.next ac i = ap := by
        rw [setR_ne _ _ (Ne.symm hni), setR_same]
      have hρ'n : setR (setR ρ i ap) th.next ac th.next = ac := setR_same _ _ _
      refine ⟨g.spawn i th.next x' Q, rS', cn, a', setR (setR ρ i ap) th.next ac,
        ⟨hwf', hjd', fun t j ht => ?_, hok', hS', ?_, aO, Oq, ?_, h4, h6⟩, hS',
        hA', fun j hj hji => ?_,
        fun h => by simp [Next.child] at h, fun _ _ _ _ _ => by rw [hρ'i, hρ'n]; exact hpc,
        fun _ _ _ e => by rw [hρ'n]; cases e; exact hac rfl, hbound, hnone⟩
      · simp only [Ghost.spawn] at ht
        by_cases htn : t = th.next
        · simp only [htn, ite_true, Option.some.injEq] at ht
          subst ht htn
          exact ⟨hmono (Cfg.has_of_get hth), hni, _, hnget, rfl, rfl⟩
        · simp only [htn, ite_false] at ht
          cases hq' : Q t with
          | some y =>
            simp only [hq', Option.isSome_some, ite_true, Option.some.injEq] at ht
            subst ht
            obtain ⟨-, htn', u, hu, huj⟩ := hk.ho t i (Ghost.perms_eq_some (hQ t y hq')).1
            exact ⟨Cfg.has_of_get hnget, htn, after_live p l₁ s' _ hth hu huj⟩
          | none =>
            simp only [hq', Option.isSome_none, Bool.false_eq_true, ite_false] at ht
            obtain ⟨hj, htj, u, hu, huj⟩ := hk.ho t j ht
            exact ⟨hmono hj, htj, after_live p l₁ s' _ hth hu huj⟩
      · rw [hids]
        intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · by_cases hji : j = i
          · subst hji; rw [hρ'i, hTi]; exact hIp
          · have hjn : j ≠ th.next := fun h => hnotin (h ▸ hj)
            rw [setR_ne _ _ hjn, setR_ne ρ _ hji]
            exact TA_conv1 sp po hg hwf' hji (hother j hj hji) (hgh j hj hji).1 (hgh j hj hji).2
              (hρV j hj hji) (hk.ta j hj)
        · rw [List.mem_singleton] at hj; subst hj
          rw [hρ'n, hTn]; exact hIc
      · rw [hids]
        refine JoinAll.snoc (JoinAll.congr (fun j hj => ?_) (hOs.unpick hi hk.ids.nodup h9)) ?_
        · exact (setR_ne _ _ (ne_of_mem_not_mem hnotin hj)).symm
        · rw [hρ'n]; exact h10
      · have hjn : j ≠ th.next := fun h => hnotin (h ▸ hj)
        rw [setR_ne _ _ hjn, setR_ne ρ _ hji]

/-- **A join keeps the named invariant**: the joiner's part becomes its own with the joined
thread's, the joined thread holds nothing, the others, the shared part and the remainder stay. -/
theorem PInvX.step_join (sp : PSpec p X) {po : POrc} {g : Ghost X} {k : Cfg σ μ E C R}
    {rS c : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvX sp po g k rS c ρ) {i t : Tid} {th u : Thr σ μ E C R} {f : R → C} {v : R}
    (hth : k.get i = some th) (hst : th.status = .blocked (.join t f)) (hu : k.get t = some u)
    (hus : u.status = .done v) (huj : u.joined = false) :
    ∃ (g' : Ghost X) (ρ' : Tid → Res Blk Loc Cell Info),
      PInvX sp po g' (k.wake i t th u (f v)) rS c ρ' ∧ Res.Join (ρ i) (ρ t) (ρ' i) ∧
      ρ' t = Res.emp ∧ ∀ j, j ≠ i → j ≠ t → ρ' j = ρ j := by
  have hcase : StepCase p po k i _ (k.wake i t th u (f v)) := StepCase.join hth hst hu hus huj
  have hmono : ∀ {j : Tid}, k.has j = true → (k.wake i t th u (f v)).has j = true :=
    fun h => hcase.has_mono h
  have hok' := hcase.idsOk hk.ids
  obtain ⟨b, w, hb, hw, hcw⟩ := hk.sum
  have hit := join_ne hth hst hu hus
  have hti : t ≠ i := Ne.symm hit
  have hi := Cfg.mem_ids_of_get hth
  have ht := Cfg.mem_ids_of_get hu
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hWi := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hWi
  have hPt := hk.ta t ht
  rw [threadAssn_of hu huj, hus] at hPt
  obtain ⟨⟨xt, hxt⟩, hWi'⟩ := hWi
  have hperm : g.perms i t = some (g.ix t) := by
    obtain ⟨-, rfl⟩ := Ghost.perms_eq_some hxt; exact hxt
  have hhold : g.hold t = some i := (Ghost.perms_eq_some hperm).1
  have hw' := Cfg.get_wake k (f v) hth hu hit
  have hids : (k.wake i t th u (f v)).thr.map Thr.id = k.thr.map Thr.id := by
    unfold Cfg.wake
    rw [Cfg.ids_upd _ (by simpa using Cfg.get_id hth), Cfg.ids_upd _ (by simpa using Cfg.get_id hu)]
  have hpi : (g.join t).perms i = (g.perms i).erase t := by
    funext w
    simp only [Ghost.perms, Ghost.join, Perms.erase]
    by_cases hwt : w = t <;> simp [hwt]
  have hpj : ∀ j, j ≠ i → (g.join t).perms j = g.perms j := by
    intro j hji
    funext w
    simp only [Ghost.perms, Ghost.join]
    by_cases hwt : w = t
    · subst hwt; simp [hhold, Ne.symm hji]
    · simp [hwt]
  -- the parts: `ρ i ∗ ρ t` for the joiner
  obtain ⟨O, hO, hOs⟩ := hb.pick hi hk.ids.nodup
  obtain ⟨O₂, hO₂, hO₂s⟩ := hOs.pick ht hk.ids.nodup
  rw [setR_ne ρ _ hti] at hO₂
  obtain ⟨it, hit₁, hit₂⟩ := Res.Join.assoc' hO₂ hO
  have hρ'i : setR (setR ρ i it) t Res.emp i = it := by rw [setR_ne _ _ hit, setR_same]
  have hJ : JoinAll (setR (setR ρ i it) t Res.emp) (k.thr.map Thr.id) b := by
    have h1 : JoinAll (setR (setR (setR ρ i it) t Res.emp) i Res.emp) (k.thr.map Thr.id) O₂ :=
      JoinAll.congr (fun j _ => by
        simp only [setR]; by_cases hji : j = i <;> by_cases hjt : j = t <;> simp_all) hO₂s
    have h2 := h1.unpick (x := it) hi hk.ids.nodup hit₂
    exact JoinAll.congr (fun j _ => by
      simp only [setR]; by_cases hji : j = i <;> by_cases hjt : j = t <;> simp_all) h2
  refine ⟨g.join t, setR (setR ρ i it) t Res.emp, ⟨hk.wf, ?_, fun w j hw'' => ?_, hok', hk.sh,
    ?_, b, w, by rw [hids]; exact hJ, hw, hcw⟩, by rw [hρ'i]; exact hit₁, setR_same _ _ _,
    fun j hji hjt => by rw [setR_ne _ _ hjt, setR_ne _ _ hji]⟩
  · intro j w' hw'' hwj
    rw [hw'] at hw''
    split at hw''
    · cases hw''; simp [hthj] at hwj
    · split at hw''
      · cases hw''; exact ⟨v, hus⟩
      · exact hk.jd j w' hw'' hwj
  · simp only [Ghost.join] at hw''
    by_cases hwt : w = t
    · simp [hwt] at hw''
    · simp only [hwt, ite_false] at hw''
      obtain ⟨hj, hwj, u', hu', hu'j⟩ := hk.ho w j hw''
      refine ⟨hmono hj, hwj, ?_⟩
      rw [hw']
      by_cases hwi : w = i
      · subst hwi; rw [hth] at hu'; cases hu'
        exact ⟨{ th with status := .run (f v) }, by simp, hu'j⟩
      · simp only [hwi, hwt, ite_false]; exact ⟨u', hu', hu'j⟩
  · rw [hids]
    intro j hj
    by_cases hji : j = i
    · subst hji
      rw [hρ'i]
      simp only [threadAssn, hw', ite_true, hthj, Bool.false_eq_true, ite_false, stK, stOf, Cfg.stateOf,
        wake_mem, hpi]
      exact sp.join j (g.ix j) (g.perms j) t f (g.ix t) v _ _ _ _ _ _ it hperm
        ⟨ρ j, ρ t, hit₁, hWi', hPt⟩
    · by_cases hjt : j = t
      · subst hjt
        rw [setR_same]
        simp [threadAssn, hw', hji]
        rfl
      · rw [setR_ne _ _ hjt, setR_ne _ _ hji]
        have := hk.ta j hj
        simp only [threadAssn, hw', hji, hjt, ite_false, Cfg.stateOf, wake_mem, hpj j hji] at this ⊢
        exact this

/-- **A wake-up keeps the named invariant**, every part as it was: the waiting thread's assertion
turns into its assertion at its resumption on the same part (`PSpec.wake`), so a wake-up
transfers no resource. -/
theorem PInvX.step_wake (sp : PSpec p X) {po : POrc} {g : Ghost X} {k : Cfg σ μ E C R}
    {rS c : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvX sp po g k rS c ρ) {i : Tid} {th : Thr σ μ E C R} {q : μ → Bool} {cc : C}
    (hth : k.get i = some th) (hst : th.status = .blocked (.cond q cc)) (hq : q k.mem = true) :
    PInvX sp po g (k.unblock i th cc) rS c ρ := by
  have hcase : StepCase p po k i _ (k.unblock i th cc) := StepCase.wake hth hst hq
  have hmono : ∀ {j : Tid}, k.has j = true → (k.unblock i th cc).has j = true :=
    fun h => hcase.has_mono h
  have hok' := hcase.idsOk hk.ids
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hu := Cfg.get_unblock k cc hth
  have hids : (k.unblock i th cc).thr.map Thr.id = k.thr.map Thr.id :=
    Cfg.ids_upd _ (by simpa using Cfg.get_id hth)
  obtain ⟨b, w, hb, hw, hcw⟩ := hk.sum
  refine ⟨hk.wf, fun j u hu' huj => ?_, fun t j ht => ?_, hok', hk.sh, ?_, b, w,
    by rw [hids]; exact hb, hw, hcw⟩
  · rw [hu] at hu'
    split at hu'
    · cases hu'; simp [hthj] at huj
    · exact hk.jd j u hu' huj
  · obtain ⟨hj, htj, u, hu', huj⟩ := hk.ho t j ht
    refine ⟨hmono hj, htj, ?_⟩
    rw [hu]
    split
    · rename_i h; subst h; rw [hth] at hu'; cases hu'; exact ⟨_, rfl, huj⟩
    · exact ⟨u, hu', huj⟩
  · rw [hids]
    intro j hj
    by_cases hji : j = i
    · subst hji
      have := hk.ta j hj
      rw [threadAssn_of hth hthj, hst] at this
      simp only [threadAssn, hu, ite_true, hthj, Bool.false_eq_true, ite_false, stK, stOf]
      exact sp.wake j (g.ix j) (g.perms j) q cc _ _ _ _
        (by simp only [Cfg.stateOf, p.L.get_set]; exact hq) this
    · have := hk.ta j hj
      simp only [threadAssn, hu, hji, ite_false] at this ⊢
      exact this

/-- **A detach keeps the named invariant**, every part as it was: the detacher's blocked assertion
carries its assertion at its resumption, without the permission it consumes, on the same part
(`wtA`), so a detach transfers no resource. -/
theorem PInvX.step_detach (sp : PSpec p X) {po : POrc} {g : Ghost X} {k : Cfg σ μ E C R}
    {rS c : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvX sp po g k rS c ρ) {i t : Tid} {th u : Thr σ μ E C R} {cc : C}
    (hth : k.get i = some th) (hst : th.status = .blocked (.detach t cc))
    (hu : k.get t = some u) (huj : u.joined = false) (hud : u.detached = false) :
    PInvX sp po (g.join t) (k.detachT i t th u cc) rS c ρ := by
  have hcase : StepCase p po k i _ (k.detachT i t th u cc) := StepCase.detach hth hst hu huj hud
  have hok' := hcase.idsOk hk.ids
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  have hWi := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hWi
  obtain ⟨⟨xt, hxt⟩, hWi'⟩ := hWi
  have hhold : g.hold t = some i := (Ghost.perms_eq_some hxt).1
  have hti : t ≠ i := (hk.ho t i hhold).2.1
  have hget := Cfg.get_detachT_ne k cc hth hu hti
  have hids : (k.detachT i t th u cc).thr.map Thr.id = k.thr.map Thr.id :=
    Cfg.ids_detachT _ _ hth hu
  obtain ⟨b, w, hb, hw, hcw⟩ := hk.sum
  refine ⟨by rw [Cfg.detachT_mem]; exact hk.wf, ?_, hk.ho.detach hth hu hhold, hok',
    by rw [Cfg.detachT_mem]; exact hk.sh, ?_, b, w, by rw [hids]; exact hb, hw,
    by rw [Cfg.detachT_mem]; exact hcw⟩
  · intro j w' hw' hwj
    rw [hget] at hw'
    split at hw'
    · cases hw'; simp [hthj] at hwj
    · split at hw'
      · cases hw'; exact hk.jd t u hu hwj
      · exact hk.jd j w' hw' hwj
  · rw [hids]
    intro j hj
    by_cases hji : j = i
    · subst hji
      simp only [threadAssn, hget, ite_true, hthj, Bool.false_eq_true, ite_false, stK, stOf,
        Cfg.stateOf, Cfg.detachT_mem, Ghost.join_perms_self]
      exact hWi'
    · have := hk.ta j hj
      have hpj := Ghost.join_perms_other hhold hji
      by_cases hjt : j = t
      · subst hjt
        simp only [threadAssn, hget, hji, ite_true, ite_false, hu, Cfg.stateOf, Cfg.detachT_mem,
          hpj] at this ⊢
        exact this
      · simp only [threadAssn, hget, hji, hjt, ite_false, Cfg.stateOf, Cfg.detachT_mem,
          hpj] at this ⊢
        exact this

end NamedInv

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-! ## A run-level happens-before -/

section Run

variable {E Loc V Md : Type} [ModeClass Md] {M : Type}

/-- The pool events the run-level order relates, whatever the observable labelling: memory events,
spawns that order and joins (all labelled in the run's graph, `PoolEv.lab`). -/
def PoolEv.isCore : PoolEv E M → Bool
  | .mem _ | .spawn _ .sync | .join _ => true
  | _ => false

/-- Whether an access is a read-modify-write. -/
def Access.isUpdate {Loc V Md : Type} : Access Loc V Md → Bool
  | .update .. => true
  | _ => false

end Run

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section Run

variable {E Loc V Md : Type} [ModeClass Md] {M : Type}

/-- A position writes location `l`. -/
def WriteAt (Lf : List (Ev E (Access Loc V Md))) (w : Nat) (l : Loc) : Prop :=
  ∃ (x : Tid) (a : Access Loc V Md), Lf[w]? = some (x, PoolEv.mem a) ∧ a.cell? = some l ∧
    a.isWrite = true

/-- **Each write of `l` from position `a` to `b` acts together with the one before it**: the last
write of `l` before a write of `l` after `a`, up to `b`, has a mode not apart from the later
write's (`ModeClass.apart`, the earlier write's mode first), when that last write is at `a` or
after. In a sequentially consistent memory a read-modify-write reads that write, so this is what a
chain of updates from `a` to `b` needs for each of its reads-from steps to synchronise
(`RE.rfS`). It holds when no two modes are apart (`WritesNapart.of_noApart`), and when every write
of `l` has a mode of one class of modes no two of which are apart (`WritesNapart.of_modes`: one
extent for every access to a lock word, say). -/
def WritesNapart (Lf : List (Ev E (Access Loc V Md))) (l : Loc) (a b : Nat) : Prop :=
  ∀ (w r : Nat) (z z' : Tid) (aw ar : Access Loc V Md), a ≤ w → w < r → r ≤ b →
    Lf[w]? = some (z, PoolEv.mem aw) → Lf[r]? = some (z', PoolEv.mem ar) →
    aw.cell? = some l → ar.cell? = some l → aw.isWrite = true → ar.isWrite = true →
    (∀ q, w < q → q < r → ¬ WriteAt Lf q l) → ModeClass.apart aw.mode ar.mode = false

theorem WritesNapart.mono {Lf : List (Ev E (Access Loc V Md))} {l : Loc} {a b b' : Nat}
    (h : WritesNapart Lf l a b) (hb : b' ≤ b) : WritesNapart Lf l a b' :=
  fun w r z z' aw ar h1 h2 h3 => h w r z z' aw ar h1 h2 (Nat.le_trans h3 hb)

/-- With no apart modes, every chain of writes acts together. -/
theorem WritesNapart.of_noApart (hnap : ∀ m m' : Md, ModeClass.apart m m' = false)
    (Lf : List (Ev E (Access Loc V Md))) (l : Loc) (a b : Nat) : WritesNapart Lf l a b :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hnap _ _

/-- **Writes of `l` whose modes are of one class act together**: when every write of `l` in the
log has a mode in `ms`, and no two modes in `ms` are apart. -/
theorem WritesNapart.of_modes {ms : Md → Prop}
    (hms : ∀ m m', ms m → ms m' → ModeClass.apart m m' = false)
    {Lf : List (Ev E (Access Loc V Md))} {l : Loc}
    (hw : ∀ (r : Nat) (z : Tid) (w : Access Loc V Md), Lf[r]? = some (z, PoolEv.mem w) →
      w.cell? = some l → w.isWrite = true → ms w.mode) (a b : Nat) :
    WritesNapart Lf l a b :=
  fun w r z z' aw ar _ _ _ hw' hr' hcw hcr hWw hWr _ =>
    hms _ _ (hw w z aw hw' hcw hWw) (hw r z' ar hr' hcr hWr)

/-- **One edge of the run-level happens-before** between positions `a < b` of a log: program
order (two events of one thread), a spawn before its child's events and its join, a thread's
events before its join, and **synchronisation at an update**: a releasing atomic update of a
location read, through updates only, by an acquiring atomic update of it, each write in the chain
acting together with the one before it (`WritesNapart`), as only such reads-from steps
synchronise in the graph (`RE.rfS`). -/
inductive RunStep (Lf : List (Ev E (Access Loc V Md))) : Nat → Nat → Prop where
  /-- two events of one thread, in run order -/
  | sb {a b : Nat} {x : Tid} {ea eb : PoolEv E (Access Loc V Md)} : a < b →
      Lf[a]? = some (x, ea) → Lf[b]? = some (x, eb) → ea.isCore = true → eb.isCore = true →
      RunStep Lf a b
  /-- a spawn of `t` before `t`'s events -/
  | spawn {a b : Nat} {x t : Tid} {eb : PoolEv E (Access Loc V Md)} : a < b →
      Lf[a]? = some (x, .spawn t) → Lf[b]? = some (t, eb) → eb.isCore = true → RunStep Lf a b
  /-- a spawn of `t` before a join of `t` -/
  | sj {a b : Nat} {x y t : Tid} : a < b → Lf[a]? = some (x, .spawn t) →
      Lf[b]? = some (y, .join t) → RunStep Lf a b
  /-- `t`'s events before a join of `t` -/
  | join {a b : Nat} {y t : Tid} {ea : PoolEv E (Access Loc V Md)} : a < b →
      Lf[a]? = some (t, ea) → ea.isCore = true → Lf[b]? = some (y, .join t) → RunStep Lf a b
  /-- a releasing atomic update of `l`, then an acquiring atomic update of `l`, every write to
  `l` between them an update, each acting together with the write before it -/
  | sw {a b : Nat} {x y : Tid} {l : Loc} {vr vw vr' vw' : V} {m m' : Md} : a < b →
      Lf[a]? = some (x, .mem (.update l vr vw m)) → ModeClass.rel m = true →
      ModeClass.atomic m = true →
      Lf[b]? = some (y, .mem (.update l vr' vw' m')) → ModeClass.acq m' = true →
      ModeClass.atomic m' = true →
      (∀ r z (w : Access Loc V Md), a < r → r < b → Lf[r]? = some (z, .mem w) →
        w.cell? = some l → w.isWrite = true → w.isUpdate = true) →
      WritesNapart Lf l a b →
      RunStep Lf a b

/-- **The run-level happens-before**: the transitive closure of `RunStep`. -/
def RunHB (Lf : List (Ev E (Access Loc V Md))) : Nat → Nat → Prop :=
  Relation.TransGen (RunStep Lf)

/-- Position `q` is about thread `j`: one of `j`'s core events, or a join of `j`. -/
def AboutAt (Lf : List (Ev E (Access Loc V Md))) (q : Nat) (j : Tid) : Prop :=
  (∃ e, Lf[q]? = some (j, e) ∧ e.isCore = true) ∨ ∃ y, Lf[q]? = some (y, .join j)

/-- **Thread `j` knows position `a` from `n` on**: `a` happens before every event about `j` from
position `n` on. -/
def Knows (Lf : List (Ev E (Access Loc V Md))) (n : Nat) (j : Tid) (a : Nat) : Prop :=
  ∀ q, n ≤ q → AboutAt Lf q j → RunHB Lf a q

/-- Position `q` is an acquiring atomic update of `l`. -/
def AcqAt (Lf : List (Ev E (Access Loc V Md))) (q : Nat) (l : Loc) : Prop :=
  ∃ y vr vw m, Lf[q]? = some (y, .mem (.update l vr vw m)) ∧ ModeClass.acq m = true

/-- **Location `l` publishes position `a` from `n` on**: `a` happens before every acquiring update
of `l` from position `n` on. -/
def Publishes (Lf : List (Ev E (Access Loc V Md))) (n : Nat) (l : Loc) (a : Nat) : Prop :=
  ∀ q, n ≤ q → AcqAt Lf q l → RunHB Lf a q

theorem Knows.mono {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat} {j : Tid} {a : Nat}
    (h : Knows Lf n j a) (hn : n ≤ n') : Knows Lf n' j a :=
  fun q hq ha => h q (Nat.le_trans hn hq) ha

theorem Publishes.mono {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat} {l : Loc} {a : Nat}
    (h : Publishes Lf n l a) (hn : n ≤ n') : Publishes Lf n' l a :=
  fun q hq ha => h q (Nat.le_trans hn hq) ha

/-- **A thread knows what happens before one of its core events below `n`.** -/
theorem knows_of_anchor {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {j : Tid} {a u : Nat}
    {e : PoolEv E (Access Loc V Md)} (hu : Lf[u]? = some (j, e)) (he : e.isCore = true)
    (hun : u < n) (hau : a = u ∨ RunHB Lf a u) : Knows Lf n j a := by
  intro q hq hab
  have huq : RunHB Lf u q := by
    rcases hab with ⟨e', hq', he'⟩ | ⟨y, hq'⟩
    · exact .single (.sb (Nat.lt_of_lt_of_le hun hq) hu hq' he he')
    · exact .single (.join (Nat.lt_of_lt_of_le hun hq) hu he hq')
  rcases hau with rfl | hau
  · exact huq
  · exact .trans hau huq

/-- **A spawned thread knows what happens before its spawn.** -/
theorem knows_of_spawn {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {x t : Tid} {a s : Nat}
    (hs : Lf[s]? = some (x, .spawn t)) (hsn : s < n) (has : a = s ∨ RunHB Lf a s) :
    Knows Lf n t a := by
  intro q hq hab
  have hsq : RunHB Lf s q := by
    rcases hab with ⟨e', hq', he'⟩ | ⟨y, hq'⟩
    · exact .single (.spawn (Nat.lt_of_lt_of_le hsn hq) hs hq' he')
    · exact .single (.sj (Nat.lt_of_lt_of_le hsn hq) hs hq')
  rcases has with rfl | has
  · exact hsq
  · exact .trans has hsq

/-- **Every write to a location is an update** in the log. -/
def UpdOnly (Lf : List (Ev E (Access Loc V Md))) (l : Loc) : Prop :=
  ∀ (r : Nat) (z : Tid) (w : Access Loc V Md), Lf[r]? = some (z, PoolEv.mem w) →
    w.cell? = some l → w.isWrite = true →
    w.isUpdate = true

/-- **Every access to a location is atomic** in the log. -/
def AtomOnly (Lf : List (Ev E (Access Loc V Md))) (l : Loc) : Prop :=
  ∀ (r : Nat) (z : Tid) (w : Access Loc V Md), Lf[r]? = some (z, PoolEv.mem w) →
    w.cell? = some l → w.isAtomic = true

/-- **A releasing update publishes what happens before it**, at a location whose writes are all
updates, each acting together with the one before it, and whose accesses are all atomic. -/
theorem publishes_of_rel {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {l : Loc} {a w : Nat}
    {x : Tid} {vr vw : V} {m : Md} (hw : Lf[w]? = some (x, .mem (.update l vr vw m)))
    (hrel : ModeClass.rel m = true) (hwn : w < n) (hU : UpdOnly Lf l) (hA : AtomOnly Lf l)
    (hN : ∀ a b, WritesNapart Lf l a b) (haw : a = w ∨ RunHB Lf a w) : Publishes Lf n l a := by
  intro q hq ⟨y, vr', vw', m', hq', hacq⟩
  have hwq : RunHB Lf w q :=
    .single (.sw (Nat.lt_of_lt_of_le hwn hq) hw hrel (hA w x _ hw rfl) hq' hacq
      (hA q y _ hq' rfl) (fun r z w' _ _ hr hc hW => hU r z w' hr hc hW) (hN w q))
  rcases haw with rfl | haw
  · exact hwq
  · exact .trans haw hwq

end Run

/-! ## The guard discipline -/

section Guard

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

/-- **The parts before a step**: at a state whose memory satisfies `Wf`, the shared resource's
part `as` and thread `i`'s part `a`, which make a part of the memory's view together, satisfy the
shared resource and the thread's assertion, and some id other than `i`'s has no permission in
`P` (the id of a child the step may spawn, so that `nxA` of a spawn is not vacuous). -/
def PrePart (sp : PSpec p X) (i : Tid) (x : X) (P : Perms X) (c : C) (o : Orc) (s : σ)
    (h : List E) (as a : Res Blk Loc Cell Info) : Prop :=
  Wf (p.L.get s) ∧ (∃ r, Res.Join as a r ∧ ViewPart r (p.L.get s)) ∧ sp.S (p.L.get s) as ∧
    sp.Inv i x P c o s h a ∧ ∃ n, n ≠ i ∧ P n = none

end Guard

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section Guard

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

/-- Access `w` is an update of `l` whose mode passes `f`. -/
def Access.UpdAt (w : Access Loc V Md) (l : Loc) (f : Md → Bool) : Prop :=
  ∃ vr vw m, w = .update l vr vw m ∧ f m = true

/-- **The guard discipline** of a pool specification, for the cells `Sh` that are only accessed
atomically and a guard `gd y ∈ Sh` for every other cell `y`:
* a step's access to a cell of `Sh` is atomic, its access to another cell is allowed by what the
  thread owns before the step (`Allows`, in full for a write);
* every write to a guard is an update;
* **take**: a step after which the thread (with its child, at a spawn) holds more of a cell `y`
  outside `Sh` than before makes an acquiring update of `gd y`;
* **deposit**: a step after which the shared resource holds more of `y` makes a releasing update
  of `gd y`, after which the step accesses `y` no more.
The post parts range over every pair the shared resource and the step's postcondition accept that
hold no more of the cell than the pre parts did, for a cell that existed before the step (a cell
the step creates is no one's yet, and `NoReuse` covers it).
Wake-ups transfer nothing (`PSpec.wake` keeps the waiting thread's part): a fact a waiting
thread learns gives it no resource, and a resource it takes from the shared one comes with an
acquiring update. -/
structure PSpec.Guarded (sp : PSpec p X) (Sh : Loc → Prop) (gd : Loc → Loc) : Prop where
  /-- a step's access to `Sh` is atomic, to another cell allowed by the thread's part -/
  acc : ∀ i x P c o s h (as a : Res Blk Loc Cell Info), PrePart sp i x P c o s h as a →
    ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
      (p.step i c).run o s = .ret l (res, s') →
      ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), ∀ y, w.cell? = some y →
        (Sh y → w.isAtomic = true) ∧ (¬ Sh y → Allows a w)
  /-- the guard of a cell outside `Sh` is in `Sh` -/
  gsh : ∀ y, ¬ Sh y → Sh (gd y)
  /-- every write to a guard is an update -/
  upd : ∀ i x P c o s h (as a : Res Blk Loc Cell Info), PrePart sp i x P c o s h as a →
    ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
      (p.step i c).run o s = .ret l (res, s') →
      ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), ∀ y, ¬ Sh y → w.cell? = some (gd y) →
        w.isWrite = true → w.isUpdate = true
  /-- a resource taken from the shared one comes with an acquiring update of its guard -/
  take : ∀ i x P c o s h (as a : Res Blk Loc Cell Info), PrePart sp i x P c o s h as a →
    ∀ (l : List E) (nx : Next σ μ C R) (s' : σ), (p.step i c).run o s = .ret l (.ok nx, s') →
      ∀ as' a' : Res Blk Loc Cell Info, sp.S (p.L.get s') as' →
        nxA p.L sp.Inv sp.Post sp.Wt i x P nx o s' (h ++ l) a' →
        ∀ y, ¬ Sh y → (cell? (p.L.get s) y).isSome → pm as' y + pm a' y ≤ pm as y + pm a y →
          pm a y < pm a' y → ∃ w ∈ p.ext (p.L.get s) (p.L.get s'), w.UpdAt (gd y) ModeClass.acq
  /-- a resource put into the shared one comes with a releasing update of its guard, after the
  step's accesses to it -/
  dep : ∀ i x P c o s h (as a : Res Blk Loc Cell Info), PrePart sp i x P c o s h as a →
    ∀ (l : List E) (nx : Next σ μ C R) (s' : σ), (p.step i c).run o s = .ret l (.ok nx, s') →
      ∀ as' a' : Res Blk Loc Cell Info, sp.S (p.L.get s') as' →
        nxA p.L sp.Inv sp.Post sp.Wt i x P nx o s' (h ++ l) a' →
        ∀ y, ¬ Sh y → (cell? (p.L.get s) y).isSome → pm as' y + pm a' y ≤ pm as y + pm a y →
          pm as y < pm as' y → ∃ A w B, p.ext (p.L.get s) (p.L.get s') = A ++ w :: B ∧
            w.UpdAt (gd y) ModeClass.rel ∧
            ∀ b ∈ B, b.cell? ≠ some y

/-- **The guards are written in modes that act together**: every write a step makes to the guard
`gd y` of a cell `y` outside `Sh` has a mode of the guard's class `ms (gd y)`, and no two modes of
one class are apart (`ModeClass.apart`). A synchronisation at a guard then goes through
reads-from steps between modes that are not apart, which are the ones that synchronise in the
graph (`RE.rfS`). A protocol whose writes to each guard all have one extent (a lock word written
in one size) has it with `ms l` the modes of `l`'s extent; an instance with no apart modes has it
for every specification (`GuardModes.of_noApart`). -/
structure PSpec.GuardModes (sp : PSpec p X) (Sh : Loc → Prop) (gd : Loc → Loc)
    (ms : Loc → Md → Prop) : Prop where
  /-- no two modes of one location's class are apart -/
  nap : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false
  /-- a step's write to a guard has a mode of the guard's class -/
  wr : ∀ i x P c o s h (as a : Res Blk Loc Cell Info), PrePart sp i x P c o s h as a →
    ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
      (p.step i c).run o s = .ret l (res, s') →
      ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), ∀ y, ¬ Sh y → w.cell? = some (gd y) →
        w.isWrite = true → ms (gd y) w.mode

/-- **With no apart modes, every specification writes its guards in modes that act together**,
with every mode in every class. -/
theorem PSpec.GuardModes.of_noApart (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hnap : ∀ m m' : Md, ModeClass.apart m m' = false) :
    sp.GuardModes Sh gd fun _ _ => True :=
  ⟨fun _ _ _ _ _ => hnap _ _, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩

/-- **Every atomic access a step makes to a cell has a mode of the cell's class** `ms y`: with
classes of modes no two of which are apart, the atomic accesses to each cell act together (one
extent for every atomic access to a cell, say). This bounds every atomic access, where
`PSpec.GuardModes` bounds only the writes to the guards; with the guard discipline it implies it
(`AtomIn.guardModes`), and it gives the run's graphs no two atomic accesses to one location with
apart modes (`Graph.NoApartAtomics`, `PSpec.race_free_graph_atom`). -/
def PSpec.AtomIn (sp : PSpec p X) (ms : Loc → Md → Prop) : Prop :=
  ∀ i x P c o s h (as a : Res Blk Loc Cell Info), PrePart sp i x P c o s h as a →
    ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
      (p.step i c).run o s = .ret l (res, s') →
      ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), ∀ y, w.cell? = some y → w.isAtomic = true →
        ms y w.mode

theorem PSpec.AtomIn.mono {sp : PSpec p X} {ms ms' : Loc → Md → Prop} (h : sp.AtomIn ms)
    (hm : ∀ l m, ms l m → ms' l m) : sp.AtomIn ms' :=
  fun i x P c o s hh as a hpre l res s' hrun w hw y hy hat =>
    hm _ _ (h i x P c o s hh as a hpre l res s' hrun w hw y hy hat)

/-- **Atomic accesses of one class per cell bound the writes to the guards**, which the guard
discipline makes atomic (a guard is in `Sh`). -/
theorem PSpec.AtomIn.guardModes {sp : PSpec p X} {Sh : Loc → Prop} {gd : Loc → Loc}
    {ms : Loc → Md → Prop} (hG : sp.Guarded Sh gd)
    (hms : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false) (h : sp.AtomIn ms) :
    sp.GuardModes Sh gd ms :=
  ⟨hms, fun i x P c o s hh as a hpre l res s' hrun w hw y hy hc _ =>
    h i x P c o s hh as a hpre l res s' hrun w hw (gd y) hc
      ((hG.acc i x P c o s hh as a hpre l res s' hrun w hw (gd y) hc).1 (hG.gsh y hy))⟩

end Guard

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section Guard

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

/-- **No reuse**: a step never creates a cell that an earlier access of the run touched. Source
languages order a deallocation before the next allocation of the same storage; the run's graph
has no such edge, so a run that reuses storage is outside this theorem. -/
def NoReuse (p : Prog σ μ ε E C R (Access Loc V Md)) (po : POrc) (k₀ : Cfg σ μ E C R) : Prop :=
  ∀ (L : List (Ev E (Access Loc V Md))) (k : Cfg σ μ E C R) (i : Tid)
    (l' : List (Ev E (Access Loc V Md))) (k' : Cfg σ μ E C R), Reach p po k₀ L k →
    MoveOk p po k i l' k' → ∀ y, cell? k.mem y = none → (cell? k'.mem y).isSome →
      ∀ (x : Tid) (w : Access Loc V Md), (x, PoolEv.mem w) ∈ L → w.cell? ≠ some y

open Lean.Order Std.WP in
/-- **A cell a step changes is held in full by the step's pre parts**: the rest of the memory's
view is the frame of the step's triple, which the triple keeps, values included. This discharges
the ownership condition of a program whose hook logs the cells a step changes as writes. -/
theorem changed_full {L : Lens σ μ} {α : Type} {x : SemM ε σ E α}
    {S : μ → MProp Blk Loc Cell Info} {P : SAssn Blk Loc Cell Info σ E}
    {Q : α → SAssn Blk Loc Cell Info σ E} {QE : SEAssn Blk Loc Cell Info ε σ E} {D : DivPost E}
    (ht : LTriple L x (withS L S P) Q QE D) {o : Orc} {s : σ} {h : List E}
    {as a r F : Res Blk Loc Cell Info} (hwf : Wf (L.get s)) (hasr : Res.Join as a r)
    (hF : Res.Join F r (view (L.get s))) (hS : S (L.get s) as) (hP : P o s h a) {l : List E}
    {res : Except ε α} {s' : σ} (hrun : x.run o s = .ret l (res, s')) {y : Loc} {v : Cell}
    (hy : cell? (L.get s) y = some v) (hne : cell? (L.get s') y ≠ some v) : Full (r.cells y) := by
  have hpre : Wf (L.get s) ∧ own ((fun r' => r' = F) ∗ withS L S P o s h) (L.get s) :=
    ⟨hwf, view (L.get s), Res.emp, Res.Join.emp_left_iff.mpr rfl, F, r, hF, rfl, as, a, hasr, hS,
      hP⟩
  have hw := (ht (fun r' => r' = F)).le_wp o s h hpre
  rw [SemM.wp_eq, hrun] at hw
  have hF' : ∃ b c', Res.Join c' b (view (L.get s')) ∧ ∃ q, Res.Join F q b := by
    cases res with
    | ok nx => obtain ⟨-, b, c', hj, f, q, hfq, hfF, -⟩ := hw; subst hfF; exact ⟨b, c', hj, q, hfq⟩
    | error e =>
      obtain ⟨-, b, c', hj, f, q, hfq, hfF, -⟩ := hw; subst hfF; exact ⟨b, c', hj, q, hfq⟩
  obtain ⟨b, c', hj, q, hFq⟩ := hF'
  have hvy : (view (L.get s) : Res Blk Loc Cell Info).cells y = some (Perm.full, v) := by
    simp [view, Frag.view, hy]
  have h1 := hF.1 y
  rw [hvy] at h1
  cases hFy : F.cells y with
  | none => rw [hFy] at h1; exact ⟨v, ((EJoin.none_left).mp h1).symm⟩
  | some e =>
    exfalso
    obtain ⟨pq, w⟩ := e
    rw [hFy] at h1
    obtain ⟨s1, hs1⟩ := EJoin.val_right h1.comm
    simp only [Option.some.injEq, Prod.mk.injEq] at hs1
    have h2 := hFq.1 y
    rw [hFy] at h2
    obtain ⟨s2, hs2⟩ := EJoin.val_right h2.comm
    have h3 := hj.1 y
    rw [hs2] at h3
    obtain ⟨s3, hs3⟩ := EJoin.val_right h3
    apply hne
    simp only [view, Frag.view] at hs3
    cases hc : cell? (L.get s') y with
    | none => rw [hc] at hs3; cases hs3
    | some u => rw [hc] at hs3; simp only [Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hs3; rw [hs3.2, ← hs1.2]

end Guard

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section Guard

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

/-- **The guard discipline without a shared resource**: when the shared resource is always
empty, nothing is taken from it or put into it, so only the access conditions remain. -/
theorem PSpec.Guarded.of_emp (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hS : ∀ m r, sp.S m r → r = Res.emp)
    (hacc : ∀ i x P c o s h (as a : Res Blk Loc Cell Info), PrePart sp i x P c o s h as a →
      ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
        (p.step i c).run o s = .ret l (res, s') →
        ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), ∀ y, w.cell? = some y →
          (Sh y → w.isAtomic = true) ∧ (¬ Sh y → Allows a w))
    (hgsh : ∀ y, ¬ Sh y → Sh (gd y))
    (hupd : ∀ i x P c o s h (as a : Res Blk Loc Cell Info), PrePart sp i x P c o s h as a →
      ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
        (p.step i c).run o s = .ret l (res, s') →
        ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), ∀ y, ¬ Sh y → w.cell? = some (gd y) →
          w.isWrite = true → w.isUpdate = true) :
    sp.Guarded Sh gd where
  acc := hacc
  gsh := hgsh
  upd := hupd
  take := fun _ _ _ _ _ _ _ _ _ hpre _ _ _ _ _ _ hS' _ y _ _ hle hlt => by
    have h1 := hS _ _ hpre.2.2.1; have h2 := hS _ _ hS'
    subst h1 h2
    simp only [pm_emp] at hle
    grind
  dep := fun _ _ _ _ _ _ _ as _ _ _ _ _ _ _ _ hS' _ y _ _ _ hlt => by
    have h2 := hS _ _ hS'
    subst h2
    have := pm_nonneg as y
    simp only [pm_emp] at hlt
    grind

end Guard

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section Guard

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

omit [ModeClass Md] in
/-- A running thread's parts before its step. -/
theorem PInvX.prePart {sp : PSpec p X} {po : POrc} {g : Ghost X} {k : Cfg σ μ E C R}
    {rS c : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvX sp po g k rS c ρ) {i : Tid} {th : Thr σ μ E C R} {cc : C}
    (hth : k.get i = some th) (hst : th.status = .run cc) :
    PrePart sp i (g.ix i) (g.perms i) cc (po.thr i) (k.stateOf p th) th.hist rS (ρ i) := by
  have hget : p.L.get (k.stateOf p th) = k.mem := p.L.get_set _ _
  have hi := Cfg.mem_ids_of_get hth
  have hthj : th.joined = false := joined_false hk.jd hth (by rw [hst]; intro r h; cases h)
  obtain ⟨b, w, hb, hw, hcw⟩ := hk.sum
  obtain ⟨O, hO, -⟩ := hb.pick hi hk.ids.nodup
  obtain ⟨Q0, hQ0, hQ0O⟩ := Res.Join.assoc' hO hw
  have hI := hk.ta i hi
  rw [threadAssn_of hth hthj, hst] at hI
  have hfresh : k.get th.next = none := hk.ids.fresh (Cfg.get_mem hth)
  have hni : th.next ≠ i := by rw [← Cfg.get_id hth]; exact Tid.child_ne_self _ _
  have hfreeP : g.perms i th.next = none := by simp [Ghost.perms, hk.ho.hold_none hfresh]
  refine ⟨by rw [hget]; exact hk.wf, ⟨Q0, hQ0, by rw [hget]; exact ViewPart.of_join hQ0O ⟨c, hcw⟩⟩,
    by rw [hget]; exact hk.sh, hI, th.next, hni, hfreeP⟩

end Guard

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section Guard

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

omit [ModeClass Md] in
/-- **Every access of a run satisfies what every step's accesses do** from a configuration
satisfying the pool invariant. -/
theorem Reach.mem_access (sp : PSpec p X) {Φ : Access Loc V Md → Prop}
    (hΦ : ∀ i x P c o s h (as a : Res Blk Loc Cell Info), PrePart sp i x P c o s h as a →
      ∀ (l : List E) (res : Except ε (Next σ μ C R)) (s' : σ),
        (p.step i c).run o s = .ret l (res, s') → ∀ w ∈ p.ext (p.L.get s) (p.L.get s'), Φ w)
    {po : POrc} {g₀ : Ghost X} {k₀ k : Cfg σ μ E C R} {L : List (Ev E (Access Loc V Md))}
    (h₀ : PInv sp po g₀ k₀) (hr : Reach p po k₀ L k) :
    ∀ (x : Tid) (w : Access Loc V Md), (x, PoolEv.mem w) ∈ L → Φ w := by
  induction hr with
  | refl => intro x w h; cases h
  | @tail k k' L l' i hr' hs ih =>
    intro x w hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ih x w hm
    obtain ⟨g, hg, -⟩ := adequacy sp h₀ hr'
    obtain ⟨rS, c, ρ, hk⟩ := hg.named
    cases hs.cases with
    | @step th cc l₁ nx s' hth hst hr hf =>
      have hpre := hk.prePart hth hst
      have hget : p.L.get (k.stateOf p th) = k.mem := p.L.get_set _ _
      simp only [List.mem_append, tagEv, tagMem, tagAccs, List.mem_map] at hm
      rcases hm with (⟨e, -, he⟩ | ⟨a, ha, he⟩) | hm
      · cases he
      · cases he
        exact hΦ i _ _ cc _ _ _ _ _ hpre l₁ (.ok nx) s' hr w (by rw [hget]; exact ha)
      · cases nx <;> simp [Next.evs] at hm
    | join hth hst hu hus huj => simp at hm
    | wake hth hst hq => simp at hm
    | bar hth hst _ => exact (hg.no_bar_wait' hth hst).elim
    | detach hth hst hu _ _ => simp at hm

end Guard

/-! ## Relabelling the logged accesses

A program's specification reads neither its hook nor the accesses it logs, so a proof of a
program carries over to the same program logging relabelled accesses (`PSpec.mapAcc`): another
instance's modes and values, say. The guard discipline reads of an access its cell, whether it
writes or is an update, and whether its mode is atomic, releases or acquires, so it carries over
along a relabelling that keeps the three classifications (`PSpec.Guarded.mapAcc`); the guards'
mode classes carry over along one that keeps each class's modes not apart
(`PSpec.GuardModes.mapAcc`). -/

section Map

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X : Type}

omit [MemModel μ Blk Loc Cell Info Γ Op Err] in
/-- The program logging its accesses relabelled by `f`: the same lens and steps. -/
def Prog.mapAcc {M M' : Type} (p : Prog σ μ ε E C R M) (f : M → M') : Prog σ μ ε E C R M' :=
  { L := p.L, step := p.step, ext := fun m m' => (p.ext m m').map f, kind := p.kind,
    poolKinds := p.poolKinds }

/-- **A specification of a program specifies it logging relabelled accesses**: no part of a
specification reads the hook. -/
def PSpec.mapAcc {M M' : Type} {p : Prog σ μ ε E C R M} {K : PGhost X σ μ E C R Blk Loc Cell Info}
    (sp : PSpec p X K) (f : M → M') : PSpec (p.mapAcc f) X K where
  S := sp.S
  Inv := sp.Inv
  Post := sp.Post
  Wt := sp.Wt
  QE := sp.QE
  D := sp.D
  G := sp.G
  triple := sp.triple
  guar := sp.guar
  stable := sp.stable
  join := sp.join
  wake := sp.wake
  ends := sp.ends
  ob := sp.ob

/-- The pool invariant of a specification is that of the specification of the relabelled
program. -/
theorem PInv.mapAcc {M M' : Type} {p : Prog σ μ ε E C R M}
    {K : PGhost X σ μ E C R Blk Loc Cell Info} {sp : PSpec p X K} (f : M → M')
    {po : POrc} {g : K.St} {k : Cfg σ μ E C R} (h : PInv sp po g k) :
    PInv (sp.mapAcc f) po g k :=
  h

variable {V Md V' Md' : Type} [ModeClass Md] [ModeClass Md']
  {p : Prog σ μ ε E C R (Access Loc V Md)}

omit [MemModel μ Blk Loc Cell Info Γ Op Err] [ModeClass Md] [ModeClass Md'] in
@[simp] theorem Access.isUpdate_map (fv : V → V') (fm : Md → Md') (a : Access Loc V Md) :
    (a.map fv fm).isUpdate = a.isUpdate := by
  cases a <;> rfl

/-- **The guard discipline carries over to relabelled accesses**, along a relabelling of modes
that keeps atomic modes atomic, releasing ones releasing and acquiring ones acquiring. -/
theorem PSpec.Guarded.mapAcc {sp : PSpec p X} {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.Guarded Sh gd) (fv : V → V') {fm : Md → Md'}
    (hat : ∀ m, ModeClass.atomic m = true → ModeClass.atomic (fm m) = true)
    (hrel : ∀ m, ModeClass.rel m = true → ModeClass.rel (fm m) = true)
    (hacq : ∀ m, ModeClass.acq m = true → ModeClass.acq (fm m) = true) :
    (sp.mapAcc (Access.map fv fm)).Guarded Sh gd where
  acc i x P c o s h as a hpre l res s' hrun w hw y hy := by
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    rw [Access.cell?_map] at hy
    obtain ⟨h1, h2⟩ := hG.acc i x P c o s h as a hpre l res s' hrun w₀ hw₀ y hy
    refine ⟨fun hS => ?_, fun hS z hz => ?_⟩
    · simp only [Access.isAtomic, Access.mode_map]; exact hat _ (h1 hS)
    · rw [Access.cell?_map] at hz; rw [Access.isWrite_map]; exact h2 hS z hz
  gsh := hG.gsh
  upd i x P c o s h as a hpre l res s' hrun w hw y hy hc hW := by
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    rw [Access.isUpdate_map]
    exact hG.upd i x P c o s h as a hpre l res s' hrun w₀ hw₀ y hy
      (by rwa [Access.cell?_map] at hc) (by rwa [Access.isWrite_map] at hW)
  take i x P c o s h as a hpre l nx s' hrun as' a' hS hA y hy hc hle hlt := by
    obtain ⟨w₀, hw₀, vr, vw, m, rfl, hm⟩ :=
      hG.take i x P c o s h as a hpre l nx s' hrun as' a' hS hA y hy hc hle hlt
    exact ⟨_, List.mem_map_of_mem hw₀, fv vr, fv vw, fm m, rfl, hacq m hm⟩
  dep i x P c o s h as a hpre l nx s' hrun as' a' hS hA y hy hc hle hlt := by
    obtain ⟨A, w, B, he, ⟨vr, vw, m, rfl, hm⟩, hB⟩ :=
      hG.dep i x P c o s h as a hpre l nx s' hrun as' a' hS hA y hy hc hle hlt
    refine ⟨A.map (Access.map fv fm), _, B.map (Access.map fv fm), ?_,
      ⟨fv vr, fv vw, fm m, rfl, hrel m hm⟩, fun b hb => ?_⟩
    · show List.map _ (p.ext (p.L.get s) (p.L.get s')) = _
      rw [he, List.map_append, List.map_cons]; rfl
    · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
      rw [Access.cell?_map]; exact hB b₀ hb₀

/-- **The guards' mode classes carry over to relabelled accesses**: the images of a guard's class,
along a relabelling that keeps the modes of each class not apart. -/
theorem PSpec.GuardModes.mapAcc {sp : PSpec p X} {Sh : Loc → Prop} {gd : Loc → Loc}
    {ms : Loc → Md → Prop} (hM : sp.GuardModes Sh gd ms) (fv : V → V') {fm : Md → Md'}
    (hfm : ∀ l m m', ms l m → ms l m' → ModeClass.apart (fm m) (fm m') = false) :
    (sp.mapAcc (Access.map fv fm)).GuardModes Sh gd fun l m' => ∃ m, ms l m ∧ fm m = m' where
  nap l _ _ := by
    rintro ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩
    exact hfm l m m' hm hm'
  wr i x P c o s h as a hpre l res s' hrun w hw y hy hc hW := by
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    exact ⟨_, hM.wr i x P c o s h as a hpre l res s' hrun w₀ hw₀ y hy
      (by rwa [Access.cell?_map] at hc) (by rwa [Access.isWrite_map] at hW),
      (Access.mode_map fv fm w₀).symm⟩

/-- **Atomic accesses of one class per cell carry over to relabelled accesses**: the images of a
cell's class, along a relabelling under which only atomic modes become atomic. -/
theorem PSpec.AtomIn.mapAcc {sp : PSpec p X} {ms : Loc → Md → Prop} (h : sp.AtomIn ms)
    (fv : V → V') {fm : Md → Md'}
    (hat : ∀ m, ModeClass.atomic (fm m) = true → ModeClass.atomic m = true) :
    (sp.mapAcc (Access.map fv fm)).AtomIn fun l m' => ∃ m, ms l m ∧ fm m = m' :=
  fun i x P c o s hh as a hpre l res s' hrun w hw y hy hA => by
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
    rw [Access.cell?_map] at hy
    exact ⟨_, h i x P c o s hh as a hpre l res s' hrun w₀ hw₀ y hy
      (hat w₀.mode (by simpa [Access.isAtomic] using hA)), (Access.mode_map fv fm w₀).symm⟩

end Map

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-! ## Sums over the threads -/

section Sums

variable {α : Type}

theorem sum_nonneg {ids : List α} {f : α → Rat} (h : ∀ j ∈ ids, 0 ≤ f j) :
    0 ≤ (ids.map f).sum := by
  induction ids with
  | nil => exact Rat.le_refl
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h t (List.mem_cons_self ..)
    have h2 := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    grind

theorem sum_mono {ids : List α} {f g : α → Rat} (h : ∀ j ∈ ids, f j ≤ g j) :
    (ids.map f).sum ≤ (ids.map g).sum := by
  induction ids with
  | nil => exact Rat.le_refl
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h t (List.mem_cons_self ..)
    have h2 := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    grind

theorem le_sum {ids : List α} {f : α → Rat} {i : α} (hi : i ∈ ids) (h : ∀ j ∈ ids, 0 ≤ f j) :
    f i ≤ (ids.map f).sum := by
  induction ids with
  | nil => cases hi
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons]
    have h0 := sum_nonneg fun j hj => h j (List.mem_cons_of_mem _ hj)
    rcases List.mem_cons.mp hi with rfl | hi
    · grind
    · have := ih hi fun j hj => h j (List.mem_cons_of_mem _ hj)
      have := h t (List.mem_cons_self ..)
      grind

theorem sum_split [DecidableEq α] {ids : List α} {i : α} (hi : i ∈ ids) (hnd : ids.Nodup)
    (f : α → Rat) : (ids.map f).sum = f i + (ids.map fun j => if j = i then 0 else f j).sum := by
  induction ids with
  | nil => cases hi
  | cons t ts ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · simp only [ite_true]
      have : (ts.map fun j => if j = i then 0 else f j) = ts.map f :=
        List.map_congr_left fun j hj => by simp [ne_of_mem_not_mem hnd.1 hj]
      rw [this]; grind
    · rw [ih hi hnd.2]
      have : t ≠ i := fun h => hnd.1 (h ▸ hi)
      simp only [this, ite_false]
      grind

theorem sum_append' (l₁ l₂ : List α) (f : α → Rat) :
    ((l₁ ++ l₂).map f).sum = (l₁.map f).sum + (l₂.map f).sum := by
  induction l₁ with
  | nil => simp; grind
  | cons t ts ih => simp only [List.cons_append, List.map_cons, List.sum_cons, ih]; grind

theorem sum_le_pair [DecidableEq α] {ids : List α} {i t : α} (hi : i ∈ ids) (ht : t ∈ ids)
    (hit : i ≠ t) (hnd : ids.Nodup) {f f' : α → Rat}
    (hrest : ∀ j ∈ ids, j ≠ i → j ≠ t → f' j ≤ f j) (hpair : f' i + f' t ≤ f i + f t) :
    (ids.map f').sum ≤ (ids.map f).sum := by
  rw [sum_split hi hnd f', sum_split hi hnd f,
    sum_split ht hnd (fun j => if j = i then 0 else f' j),
    sum_split ht hnd (fun j => if j = i then 0 else f j)]
  have hti : t ≠ i := Ne.symm hit
  simp only [hti, ite_false]
  have := sum_mono (ids := ids) (f := fun j => if j = t then 0 else if j = i then 0 else f' j)
    (g := fun j => if j = t then 0 else if j = i then 0 else f j) fun j hj => by
      by_cases h1 : j = t
      · simp [h1]
      · by_cases h2 : j = i
        · simp [h2]
        · simp only [h1, h2, ite_false]; exact hrest j hj h2 h1
  grind

theorem sum_snoc (ids : List α) (c : α) (f : α → Rat) :
    ((ids ++ [c]).map f).sum = (ids.map f).sum + f c := by
  induction ids with
  | nil => simp; grind
  | cons t ts ih => simp only [List.cons_append, List.map_cons, List.sum_cons, ih]; grind

end Sums

/-! ## A step's events in the run -/

section StepLog

theorem getElem?_mid {α : Type} {L l' t Lf : List α} (h : L ++ l' ++ t = Lf) {q : Nat}
    (hq₁ : L.length ≤ q) (hq₂ : q < L.length + l'.length) : Lf[q]? = l'[q - L.length]? := by
  subst h
  rw [List.append_assoc, List.getElem?_append_right hq₁, List.getElem?_append_left (by omega)]

theorem getElem?_pre {α : Type} {L t Lf : List α} (h : L ++ t = Lf) {q : Nat}
    (hq : q < L.length) : Lf[q]? = L[q]? := by
  subst h; rw [List.getElem?_append_left hq]

theorem mem_of_getElem? {α : Type} {l : List α} {j : Nat} {z : α} (h : l[j]? = some z) : z ∈ l :=
  List.mem_of_getElem? h

/-- An element past `e` in `P ++ e :: S` is in `S`. -/
theorem mem_suffix_of_getElem? {α : Type} {P S : List α} {e z : α} {j : Nat}
    (hj : P.length < j) (h : (P ++ e :: S)[j]? = some z) : z ∈ S := by
  rw [List.getElem?_append_right (by omega)] at h
  obtain ⟨d, hd⟩ : ∃ d : Nat, j - P.length = d + 1 := ⟨j - P.length - 1, by omega⟩
  rw [hd, List.getElem?_cons_succ] at h
  exact List.mem_of_getElem? h

variable {σ μ ε E C R V Md Loc : Type}

/-- The events of a running thread's step are its own. -/
theorem stepLog_tid {p : Prog σ μ ε E C R (Access Loc V Md)} {i t : Tid} {l₁ : List E}
    {m m' : μ} {nx : Next σ μ C R} {e : Ev E (Access Loc V Md)}
    (he : e ∈ tagEv i l₁ ++ tagMem p i m m' ++ nx.evs i t) : e.1 = i := by
  simp only [List.mem_append, tagEv, tagMem, tagAccs, List.mem_map] at he
  rcases he with (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | he
  · rfl
  · rfl
  · cases nx <;> simp [Next.evs] at he; subst he; rfl

/-- The memory events of a running thread's step are the hook's accesses. -/
theorem stepLog_mem {p : Prog σ μ ε E C R (Access Loc V Md)} {i t x : Tid} {l₁ : List E}
    {m m' : μ} {nx : Next σ μ C R} {w : Access Loc V Md}
    (he : (x, PoolEv.mem w) ∈ tagEv i l₁ ++ tagMem p i m m' ++ nx.evs i t) : w ∈ p.ext m m' := by
  simp only [List.mem_append, tagEv, tagMem, tagAccs, List.mem_map] at he
  rcases he with (⟨_, -, he⟩ | ⟨a, ha, he⟩) | he
  · cases he
  · cases he; exact ha
  · cases nx <;> simp [Next.evs] at he

theorem stepLog_acc {p : Prog σ μ ε E C R (Access Loc V Md)} {i t : Tid} {l₁ : List E}
    {m m' : μ} {nx : Next σ μ C R} {w : Access Loc V Md} (hw : w ∈ p.ext m m') :
    (i, PoolEv.mem w) ∈ tagEv i l₁ ++ tagMem p i m m' ++ nx.evs i t := by
  simp only [List.mem_append, tagMem, tagAccs, List.mem_map]
  exact .inl (.inr ⟨w, hw, rfl⟩)

/-- The accesses after a step's access `w`, where the hook's list is `A ++ w :: B`, are in `B`. -/
theorem stepLog_after {p : Prog σ μ ε E C R (Access Loc V Md)} {i t : Tid} {l₁ : List E}
    {m m' : μ} {nx : Next σ μ C R} {A B : List (Access Loc V Md)} {w : Access Loc V Md}
    (hext : p.ext m m' = A ++ w :: B) :
    ∃ j : Nat, (tagEv i l₁ ++ tagMem p i m m' ++ nx.evs i t)[j]? = some (i, PoolEv.mem w) ∧
      ∀ (j' : Nat) (x : Tid) (w' : Access Loc V Md), j < j' →
        (tagEv i l₁ ++ tagMem p i m m' ++ nx.evs i t)[j']? = some (x, PoolEv.mem w') → w' ∈ B := by
  have hl : tagEv i l₁ ++ tagMem p i m m' ++ nx.evs (E := E) (M := Access Loc V Md) i t =
      (tagEv i l₁ ++ tagAccs i A) ++ (i, PoolEv.mem w) :: (tagAccs i B ++ nx.evs i t) := by
    simp [tagMem, hext, tagAccs]
  refine ⟨(tagEv (M := Access Loc V Md) i l₁ ++ tagAccs i A).length, ?_, fun j' x w' hj h => ?_⟩
  · rw [hl]; simp
  · rw [hl] at h
    have hz := mem_suffix_of_getElem? hj h
    simp only [List.mem_append, tagAccs, List.mem_map] at hz
    rcases hz with ⟨a, ha, he⟩ | hz
    · cases he; exact ha
    · cases nx <;> simp [Next.evs] at hz

/-- A spawning step's last event is the spawn. -/
theorem stepLog_spawn {p : Prog σ μ ε E C R (Access Loc V Md)} {i t : Tid} {l₁ : List E}
    {m m' : μ} {c₀ : C} {s₀ : σ} {f : Tid → C} :
    (tagEv i l₁ ++ tagMem p i m m' ++ (Next.spawn (μ := μ) (R := R) c₀ s₀ f).evs (E := E) i t) =
      (tagEv i l₁ ++ tagMem p i m m') ++ [(i, PoolEv.spawn t)] := by
  simp [Next.evs]

end StepLog

/-! ## The race invariant -/

section RaceInv

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

open Classical in
/-- **What the threads that do not know access `a` hold of cell `y`**, from position `n` on, with
the shared resource's part when location `l` does not publish `a`. -/
noncomputable def Need (Lf : List (Ev E (Access Loc V Md))) (n : Nat) (ids : List Tid)
    (ρ : Tid → Res Blk Loc Cell Info) (rS : Res Blk Loc Cell Info) (l : Loc) (a : Nat)
    (y : Loc) : Rat :=
  (ids.map fun j => if Knows Lf n j a then 0 else pm (ρ j) y).sum +
    if Publishes Lf n l a then 0 else pm rS y

/-- **The race invariant** at position `n`: for every access `a` before `n` to a cell `y` outside
`Sh`, the threads that do not know `a`, with the shared resource unless `y`'s guard publishes
`a`, hold less than all of `y`, and nothing of it when `a` writes. -/
def RaceInv (Sh : Loc → Prop) (gd : Loc → Loc) (Lf : List (Ev E (Access Loc V Md))) (n : Nat)
    (ids : List Tid) (ρ : Tid → Res Blk Loc Cell Info) (rS : Res Blk Loc Cell Info) : Prop :=
  ∀ (a : Nat) (x : Tid) (w : Access Loc V Md) (y : Loc), a < n → Lf[a]? = some (x, PoolEv.mem w) →
    w.cell? = some y → ¬ Sh y →
      Need Lf n ids ρ rS (gd y) a y < 1 ∧ (w.isWrite = true → Need Lf n ids ρ rS (gd y) a y = 0)

/-- **Conflicting accesses below `n` are ordered** by the run-level happens-before. -/
def Ordered (Lf : List (Ev E (Access Loc V Md))) (n : Nat) : Prop :=
  ∀ (a b : Nat) (x y : Tid) (w w' : Access Loc V Md), a < b → b < n →
    Lf[a]? = some (x, PoolEv.mem w) → Lf[b]? = some (y, PoolEv.mem w') → w.Conflict w' →
      RunHB Lf a b

open Classical in
theorem need_terms_nonneg (Lf : List (Ev E (Access Loc V Md))) (n : Nat)
    (ρ : Tid → Res Blk Loc Cell Info)
    (a : Nat) (y : Loc) (j : Tid) :
    0 ≤ (if Knows Lf n j a then 0 else pm (ρ j) y) := by
  split
  · exact Rat.le_refl
  · exact pm_nonneg _ _

open Classical in
theorem need_nonneg {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {ids : List Tid}
    {ρ : Tid → Res Blk Loc Cell Info} {rS : Res Blk Loc Cell Info} {l : Loc} {a : Nat} {y : Loc} :
    0 ≤ Need Lf n ids ρ rS l a y := by
  unfold Need
  have h1 := sum_nonneg (ids := ids) fun j _ => need_terms_nonneg Lf n ρ a y j
  have h2 : 0 ≤ (if Publishes Lf n l a then 0 else pm rS y) := by
    split
    · exact Rat.le_refl
    · exact pm_nonneg _ _
  grind

open Classical in
/-- A thread that does not know `a` counts in full. -/
theorem need_ge {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {ids : List Tid}
    {ρ : Tid → Res Blk Loc Cell Info} {rS : Res Blk Loc Cell Info} {l : Loc} {a : Nat} {y : Loc}
    {j : Tid} (hj : j ∈ ids) (hK : ¬ Knows Lf n j a) : pm (ρ j) y ≤ Need Lf n ids ρ rS l a y := by
  unfold Need
  have h1 := le_sum (f := fun j => if Knows Lf n j a then 0 else pm (ρ j) y) hj
    fun j _ => need_terms_nonneg Lf n ρ a y j
  simp only [hK, ite_false] at h1
  have h2 : 0 ≤ (if Publishes Lf n l a then 0 else pm rS y) := by
    split
    · exact Rat.le_refl
    · exact pm_nonneg _ _
  grind

open Classical in
/-- **A thread whose part allows an access to `z` knows an earlier access `a` to `z` that conflicts
with it**, where the threads that do not know `a` hold less than all of `z`, and nothing of it when
`a` writes: the thread holds `z`, in full when its own access writes. -/
theorem knows_of_need {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {ids : List Tid}
    {ρ : Tid → Res Blk Loc Cell Info} {rS : Res Blk Loc Cell Info} {l z : Loc} {a : Nat}
    {i : Tid} {w w' : Access Loc V Md} (hi : i ∈ ids)
    (hR : Need Lf n ids ρ rS l a z < 1 ∧ (w.isWrite = true → Need Lf n ids ρ rS l a z = 0))
    (hAl : Allows (ρ i) w') (hz : w'.cell? = some z)
    (hwr : w.isWrite = true ∨ w'.isWrite = true) : Knows Lf n i a := by
  refine Classical.byContradiction fun hK => ?_
  have hge := need_ge (ρ := ρ) (rS := rS) (l := l) (y := z) hi hK
  rcases hwr with hwW | hw'W
  · have h0 := hR.2 hwW
    have hpos := pm_pos_iff.mpr (hAl z hz).1
    grind
  · have h1 := pm_eq_one_iff.mpr ((hAl z hz).2 hw'W)
    have := hR.1
    grind

open Classical in
/-- **What the threads that do not know an access hold does not grow along the run**: knowing and
publishing only grow with the position. -/
theorem need_succ_le {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {ids : List Tid}
    {ρ : Tid → Res Blk Loc Cell Info} {rS : Res Blk Loc Cell Info} {l : Loc} {a : Nat}
    {y : Loc} : Need Lf (n + 1) ids ρ rS l a y ≤ Need Lf n ids ρ rS l a y := by
  unfold Need
  have h1 := sum_mono (ids := ids)
    (f := fun j => if Knows Lf (n + 1) j a then 0 else pm (ρ j) y)
    (g := fun j => if Knows Lf n j a then 0 else pm (ρ j) y) fun j _ => by
      by_cases hK : Knows Lf n j a
      · simp only [hK, hK.mono (Nat.le_succ _), ite_true]; exact Rat.le_refl
      · simp only [hK, ite_false]
        split
        · exact pm_nonneg _ _
        · exact Rat.le_refl
  have h2 : (if Publishes Lf (n + 1) l a then 0 else pm rS y) ≤
      (if Publishes Lf n l a then 0 else pm rS y) := by
    by_cases hP : Publishes Lf n l a
    · simp only [hP, hP.mono (Nat.le_succ _), ite_true]; exact Rat.le_refl
    · simp only [hP, ite_false]
      split
      · exact pm_nonneg _ _
      · exact Rat.le_refl
  grind

/-- **The race invariant one entry later**, past an entry that is no memory access, for the same
threads and parts. -/
theorem RaceInv.succ {Sh : Loc → Prop} {gd : Loc → Loc} {Lf : List (Ev E (Access Loc V Md))}
    {n : Nat} {ids : List Tid} {ρ : Tid → Res Blk Loc Cell Info} {rS : Res Blk Loc Cell Info}
    (h : RaceInv Sh gd Lf n ids ρ rS) (hn : ∀ x w, Lf[n]? ≠ some (x, PoolEv.mem w)) :
    RaceInv Sh gd Lf (n + 1) ids ρ rS := by
  intro a x w y ha hw hy hSy
  have han : a < n := by
    rcases Nat.lt_or_ge a n with h' | h'
    · exact h'
    · have : a = n := by omega
      subst this; exact absurd hw (hn x w)
  obtain ⟨h1, h2⟩ := h a x w y han hw hy hSy
  have hle := need_succ_le (Lf := Lf) (n := n) (ids := ids) (ρ := ρ) (rS := rS) (l := gd y)
    (a := a) (y := y)
  have h0 := need_nonneg (Lf := Lf) (n := n + 1) (ids := ids) (ρ := ρ) (rS := rS) (l := gd y)
    (a := a) (y := y)
  exact ⟨by grind, fun hW => by have := h2 hW; grind⟩

/-- **Conflicting accesses stay ordered** one entry later, past an entry that is no memory
access. -/
theorem Ordered.succ {Lf : List (Ev E (Access Loc V Md))} {n : Nat} (h : Ordered Lf n)
    (hn : ∀ x w, Lf[n]? ≠ some (x, PoolEv.mem w)) : Ordered Lf (n + 1) := by
  intro a b x₁ x₂ w w' hab hb ha hb' hc
  have hbn : b < n := by
    rcases Nat.lt_or_ge b n with h' | h'
    · exact h'
    · have : b = n := by omega
      subst this; exact absurd hb' (hn x₂ w')
  exact h a b x₁ x₂ w w' hab hbn ha hb' hc

open Classical in
/-- **What a running thread's step leaves to the thread and its child**, among those that do not
know position `a`: at most the thread's post part `a'`, which they share at a spawn, and nothing
once the thread knows `a`, and the child too at a spawn that orders the parent's earlier events
before the child's (the child of one that does not holds nothing). -/
theorem need_step_thread {Lf : List (Ev E (Access Loc V Md))} {n : Nat} {i t : Tid}
    {nx : Next σ μ C R} {ρ' : Tid → Res Blk Loc Cell Info} {a' : Res Blk Loc Cell Info}
    (hρnc : nx.child (E := E) t = [] → ρ' i = a')
    (hρsp : ∀ c₀ s₀ f kd, nx = .spawn c₀ s₀ f kd → Res.Join (ρ' i) (ρ' t) a')
    (hρu : ∀ c₀ s₀ f, nx = .spawn c₀ s₀ f .unsync → ρ' t = Res.emp) (a : Nat) (y : Loc) :
    (((nx.child (E := E) t).map Thr.id).map fun j =>
          if Knows Lf n j a then 0 else pm (ρ' j) y).sum +
        (if Knows Lf n i a then 0 else pm (ρ' i) y) ≤ pm a' y ∧
      ((Knows Lf n i a ∧ ∀ c₀ s₀ f, nx = .spawn c₀ s₀ f → Knows Lf n t a) →
        (((nx.child (E := E) t).map Thr.id).map fun j =>
          if Knows Lf n j a then 0 else pm (ρ' j) y).sum +
        (if Knows Lf n i a then 0 else pm (ρ' i) y) = 0) := by
  by_cases hch : nx.child (E := E) t = []
  · rw [hch, hρnc hch]
    simp only [List.map_nil, List.sum_nil]
    refine ⟨?_, fun ⟨h1, _⟩ => by simp only [h1, ite_true]; grind⟩
    split
    · have := pm_nonneg a' y; grind
    · grind
  · cases nx with
    | cont _ => simp [Next.child] at hch
    | done _ => simp [Next.child] at hch
    | block _ => simp [Next.child] at hch
    | spawn c₀ s₀ f0 kd =>
      cases kd
      case unsync =>
        -- the child of a spawn that orders nothing knows nothing, and holds nothing
        have hJ := hρsp c₀ s₀ f0 .unsync rfl
        have hp0 : pm (ρ' t) y = 0 := by rw [hρu c₀ s₀ f0 rfl]; exact pm_emp y
        have e1 : (if Knows Lf n t a then 0 else pm (ρ' t) y) = 0 := by
          split <;> first | rfl | exact hp0
        have e2 : (if Knows Lf n i a then 0 else pm (ρ' i) y) ≤ pm (ρ' i) y := by
          split <;> first | exact pm_nonneg _ _ | exact Rat.le_refl
        simp only [Next.child, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1]
        refine ⟨?_, fun ⟨h1, _⟩ => by simp only [h1, ite_true]; grind⟩
        rw [pm_join hJ, hp0]
        grind
      have hJ := hρsp c₀ s₀ f0 .sync rfl
      simp only [Next.child, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      refine ⟨?_, fun ⟨h1, h2⟩ => by simp only [h1, h2 c₀ s₀ f0 rfl, ite_true]; grind⟩
      rw [pm_join hJ]
      have := need_terms_nonneg Lf n ρ' a y t
      have := need_terms_nonneg Lf n ρ' a y i
      have e1 : (if Knows Lf n t a then 0 else pm (ρ' t) y) ≤ pm (ρ' t) y := by
        split <;> first | exact pm_nonneg _ _ | exact Rat.le_refl
      have e2 : (if Knows Lf n i a then 0 else pm (ρ' i) y) ≤ pm (ρ' i) y := by
        split <;> first | exact pm_nonneg _ _ | exact Rat.le_refl
      grind

open Classical in
/-- **What a running thread's step leaves to the thread, its child and the shared resource of a
cell `y` is no more than what the thread and the shared resource held, among those that do not
know an access `a` to `y` before the step**, whose events are at the positions from `n` to `n'`.
`s` is what the thread and its child hold of `y` after the step among those that do not know `a`:
at most the thread's post part `a'`, and nothing once they know `a` (`K`). The thread gains of `y`
only by an acquiring update of `y`'s guard `l` in the step, after which it knows `a` if `l`
published `a`; the shared resource gains only by a releasing update of `l` in the step, which
publishes `a` if the thread knew it. A cell that did not exist before the step does not exist after
it, since an earlier access touched it (`NoReuse`), so no one holds it. -/
theorem need_step_run_le {Lf : List (Ev E (Access Loc V Md))} {n n' : Nat} {i : Tid} {l y : Loc}
    {a : Nat} {m m' : μ} {ρ : Tid → Res Blk Loc Cell Info} {rS rS' a' : Res Blk Loc Cell Info}
    {K : Prop} {s : Rat} (hn : n ≤ n') (hU : UpdOnly Lf l) (hA : AtomOnly Lf l)
    (hN : ∀ a b, WritesNapart Lf l a b) (hs : s ≤ pm a' y) (hs0 : K → s = 0)
    (hK : Knows Lf n i a → K)
    (hq : ∀ q e, n ≤ q → q < n' → Lf[q]? = some (i, e) → e.isCore = true → RunHB Lf a q → K)
    (hbound : (cell? m y).isSome = true → pm rS' y + pm a' y ≤ pm rS y + pm (ρ i) y)
    (hnone : cell? m' y = none → pm rS' y + pm a' y = 0)
    (hnr : cell? m y = none → (cell? m' y).isSome = true → False)
    (hdep : (cell? m y).isSome = true → pm rS y < pm rS' y → ∃ q vr vw md, n ≤ q ∧ q < n' ∧
      Lf[q]? = some (i, PoolEv.mem (.update l vr vw md)) ∧ ModeClass.rel md = true)
    (htake : (cell? m y).isSome = true → pm (ρ i) y < pm a' y → ∃ q vr vw md, n ≤ q ∧ q < n' ∧
      Lf[q]? = some (i, PoolEv.mem (.update l vr vw md)) ∧ ModeClass.acq md = true) :
    s + (if Publishes Lf n' l a then 0 else pm rS' y) ≤
      (if Knows Lf n i a then 0 else pm (ρ i) y) + (if Publishes Lf n l a then 0 else pm rS y) := by
  have := pm_nonneg rS y; have := pm_nonneg rS' y; have := pm_nonneg (ρ i) y
  have := pm_nonneg a' y
  have hex : pm rS y < pm rS' y ∨ pm (ρ i) y < pm a' y → (cell? m y).isSome = true := by
    intro hlt
    cases hcy : cell? m y with
    | some _ => rfl
    | none =>
      exfalso
      cases hcy' : cell? m' y with
      | none =>
        have := hnone hcy'
        grind
      | some _ => exact hnr hcy (by rw [hcy']; rfl)
  by_cases hKn : Knows Lf n i a
  · -- the thread knew it: the shared part only gains what the step deposits after it
    have h0 := hs0 (hK hKn)
    by_cases hdp : pm rS y < pm rS' y
    · obtain ⟨q, vr, vw, md, hq1, hq2, hqw, hrel⟩ := hdep (hex (.inl hdp)) hdp
      have hP : Publishes Lf n' l a :=
        publishes_of_rel hqw hrel hq2 hU hA hN (.inr (hKn q hq1 (.inl ⟨_, hqw, rfl⟩)))
      simp only [hP, ite_true]
      grind
    · have hle1 : pm rS' y ≤ pm rS y := by grind
      by_cases hP : Publishes Lf n l a
      · simp only [hP, hP.mono hn, ite_true]
        grind
      · simp only [hP, ite_false]
        grind
  · by_cases hP : Publishes Lf n l a
    · -- the guard published it: a take synchronises with it
      simp only [hKn, hP, hP.mono hn, ite_true, ite_false]
      by_cases htk : pm (ρ i) y < pm a' y
      · obtain ⟨q, vr, vw, md, hq1, hq2, hqw, hacq⟩ := htake (hex (.inr htk)) htk
        have hRun : RunHB Lf a q := hP q hq1 ⟨i, vr, vw, md, hqw, hacq⟩
        have := hs0 (hq q _ hq1 hq2 hqw rfl hRun)
        grind
      · grind
    · -- neither: the step keeps or loses what the thread and the shared part held
      simp only [hKn, hP, ite_false]
      cases hcy : cell? m y with
      | some v =>
        have := hbound (by rw [hcy]; rfl)
        grind
      | none =>
        cases hcy' : cell? m' y with
        | none =>
          have := hnone hcy'
          grind
        | some v' => exact (hnr hcy (by rw [hcy']; rfl)).elim

open Classical in
/-- **A running thread's step keeps the race invariant**, and orders its accesses after the
conflicting ones before it. -/
theorem race_step_run (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.Guarded Sh gd) {po : POrc} {k₀ : Cfg σ μ E C R} (hNR : NoReuse p po k₀)
    {Lf : List (Ev E (Access Loc V Md))} (hU : ∀ y, ¬ Sh y → UpdOnly Lf (gd y))
    (hA : ∀ y, ¬ Sh y → AtomOnly Lf (gd y)) (hSh : ∀ y, Sh y → AtomOnly Lf y)
    (hN : ∀ y, ¬ Sh y → ∀ a b, WritesNapart Lf (gd y) a b)
    {L : List (Ev E (Access Loc V Md))} {k : Cfg σ μ E C R} (hr : Reach p po k₀ L k)
    {g : Ghost X} {rS c : Res Blk Loc Cell Info} {ρ : Tid → Res Blk Loc Cell Info}
    (hk : PInvX sp po g k rS c ρ) (hinv : RaceInv Sh gd Lf L.length (k.thr.map Thr.id) ρ rS)
    (hord : Ordered Lf L.length)
    {i : Tid} {th : Thr σ μ E C R} {cc : C} {l₁ : List E} {nx : Next σ μ C R} {s' : σ}
    (hth : k.get i = some th) (hst : th.status = .run cc)
    (hr1 : (p.step i cc).run (po.thr i) (k.stateOf p th) = .ret l₁ (.ok nx, s'))
    (hf : nx.fault (ε := ε) i = none) {l' t : List (Ev E (Access Loc V Md))}
    (hl' : l' = tagEv i l₁ ++ tagMem p i k.mem (p.L.get s') ++ nx.evs i th.next)
    (hps : MoveOk p po k i l' (k.after p i th l₁ s' nx)) (ht : L ++ l' ++ t = Lf) :
    ∃ (g' : Ghost X) (rS' c' : Res Blk Loc Cell Info) (ρ' : Tid → Res Blk Loc Cell Info),
      PInvX sp po g' (k.after p i th l₁ s' nx) rS' c' ρ' ∧
      RaceInv Sh gd Lf (L ++ l').length ((k.after p i th l₁ s' nx).thr.map Thr.id) ρ' rS' ∧
      Ordered Lf (L ++ l').length := by
  obtain ⟨g', rS', c', a', ρ', hk', hS', hA', hρo, hρnc, hρsp, hρu, hbound, hnone⟩ :=
    hk.step_run sp hth hst hr1 hf
  have hpre := hk.prePart hth hst
  have hget : p.L.get (k.stateOf p th) = k.mem := p.L.get_set _ _
  have hid := Cfg.get_id hth
  have hi := Cfg.mem_ids_of_get hth
  have hnd := hk.ids.nodup
  have hlen : (L ++ l').length = L.length + l'.length := List.length_append
  have hmid : ∀ q, L.length ≤ q → q < L.length + l'.length → Lf[q]? = l'[q - L.length]? :=
    fun q h1 h2 => getElem?_mid ht h1 h2
  have hall : ∀ e ∈ l', e.1 = i := by rw [hl']; intro e he; exact stepLog_tid he
  have hext : ∀ q (x : Tid) (w : Access Loc V Md), L.length ≤ q → q < L.length + l'.length →
      Lf[q]? = some (x, PoolEv.mem w) → w ∈ p.ext k.mem (p.L.get s') ∧ x = i := by
    intro q x w h1 h2 hq
    rw [hmid q h1 h2] at hq
    have hm := mem_of_getElem? hq
    refine ⟨?_, hall _ hm⟩
    rw [hl'] at hm; exact stepLog_mem hm
  have hpos : ∀ w ∈ p.ext k.mem (p.L.get s'), ∃ q, L.length ≤ q ∧ q < L.length + l'.length ∧
      Lf[q]? = some (i, PoolEv.mem w) := by
    intro w hw
    have hm : (i, PoolEv.mem w) ∈ l' := by rw [hl']; exact stepLog_acc hw
    obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hm
    refine ⟨L.length + j, by omega, by omega, ?_⟩
    rw [hmid _ (by omega) (by omega), show L.length + j - L.length = j by omega,
      List.getElem?_eq_getElem hj, hjw]
  have hspawn : ∀ c₀ s₀ f0, nx = .spawn c₀ s₀ f0 → 0 < l'.length ∧
      Lf[L.length + l'.length - 1]? = some (i, PoolEv.spawn th.next) := by
    intro c₀ s₀ f0 hnx
    have hl2 : l' = (tagEv i l₁ ++ tagMem p i k.mem (p.L.get s')) ++
        [(i, PoolEv.spawn th.next)] := by rw [hl', hnx, stepLog_spawn]
    have hlen' : 0 < l'.length := by
      rw [hl2]; simp only [List.length_append, List.length_singleton]; omega
    refine ⟨hlen', ?_⟩
    rw [hmid _ (by omega) (by omega), show L.length + l'.length - 1 - L.length = l'.length - 1 by
      omega]
    rw [hl2]; simp
  have hanchor : ∀ a q, L.length ≤ q → q < L.length + l'.length →
      (∃ e, Lf[q]? = some (i, e) ∧ e.isCore = true) → (a = q ∨ RunHB Lf a q) →
      Knows Lf (L.length + l'.length) i a ∧
        ∀ c₀ s₀ f0, nx = .spawn c₀ s₀ f0 → Knows Lf (L.length + l'.length) th.next a := by
    intro a q h1 h2 ⟨e, hq, he⟩ haq
    refine ⟨knows_of_anchor hq he h2 haq, fun c₀ s₀ f0 hnx => ?_⟩
    obtain ⟨-, hs⟩ := hspawn c₀ s₀ f0 hnx
    apply knows_of_spawn hs (by omega)
    rcases Nat.lt_or_ge q (L.length + l'.length - 1) with hlt | hge
    · have hqs : RunHB Lf q (L.length + l'.length - 1) := .single (.sb hlt hq hs he rfl)
      rcases haq with rfl | haq
      · exact .inr hqs
      · exact .inr (.trans haq hqs)
    · have : q = L.length + l'.length - 1 := by omega
      subst this; exact haq
  have hKmono : ∀ a, Knows Lf L.length i a → Knows Lf (L.length + l'.length) i a ∧
      ∀ c₀ s₀ f0, nx = .spawn c₀ s₀ f0 → Knows Lf (L.length + l'.length) th.next a := by
    intro a hK
    refine ⟨hK.mono (by omega), fun c₀ s₀ f0 hnx => ?_⟩
    obtain ⟨hl0, hs⟩ := hspawn c₀ s₀ f0 hnx
    exact knows_of_spawn hs (by omega) (.inr (hK _ (by omega) (.inl ⟨_, hs, rfl⟩)))
  have hids' : (k.after p i th l₁ s' nx).thr.map Thr.id =
      k.thr.map Thr.id ++ (nx.child (E := E) th.next).map Thr.id := by
    simp only [Cfg.after, Cfg.save, List.map_append]
    rw [Cfg.ids_upd _ (by simpa using hid)]
  -- the step's thread and child, after
  have hCT := need_step_thread (Lf := Lf) (n := L.length + l'.length) hρnc hρsp hρu
  -- the parts of a cell held before the step
  obtain ⟨b, w0, hb, hw0, hcw0⟩ := hk.sum
  have htot : ∀ y, pm c y + pm rS y + (k.thr.map Thr.id |>.map fun j => pm (ρ j) y).sum ≤ 1 := by
    intro y
    have e1 := pm_join hcw0 y; have e2 := pm_join hw0 y
    have e3 := hb.pm y
    have := pm_le_one (view k.mem : Res Blk Loc Cell Info) y
    grind
  refine ⟨g', rS', c', ρ', hk', ?_, ?_⟩
  · -- the race invariant after the step
    intro a x w y ha hw hy hSy
    rw [hlen] at ha
    have hNeed : Need Lf (L ++ l').length ((k.after p i th l₁ s' nx).thr.map Thr.id) ρ' rS' (gd y)
        a y = ((k.thr.map Thr.id).map fun j =>
          if Knows Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y).sum +
        (((nx.child (E := E) th.next).map Thr.id).map fun j =>
          if Knows Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y).sum +
        (if Publishes Lf (L.length + l'.length) (gd y) a then 0 else pm rS' y) := by
      unfold Need; rw [hids', sum_append', hlen]
    rw [hNeed]
    have hsplit' := sum_split hi hnd
      (fun j => if Knows Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y)
    obtain ⟨hCT1, hCT2⟩ := hCT a y
    have hTi' := need_terms_nonneg Lf (L.length + l'.length) ρ' a y i
    have hCTn : 0 ≤ (((nx.child (E := E) th.next).map Thr.id).map fun j =>
        if Knows Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y).sum :=
      sum_nonneg fun j _ => need_terms_nonneg Lf _ ρ' a y j
    have hS'n : 0 ≤ (if Publishes Lf (L.length + l'.length) (gd y) a then 0 else pm rS' y) := by
      split
      · exact Rat.le_refl
      · exact pm_nonneg _ _
    have hS'le : (if Publishes Lf (L.length + l'.length) (gd y) a then 0 else pm rS' y) ≤
        pm rS' y := by
      split
      · exact pm_nonneg _ _
      · exact Rat.le_refl
    have hrest'n : 0 ≤ ((k.thr.map Thr.id).map fun j => if j = i then 0 else
        if Knows Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y).sum :=
      sum_nonneg fun j _ => by
        split
        · exact Rat.le_refl
        · exact need_terms_nonneg Lf _ ρ' a y j
    by_cases han : a < L.length
    · -- an access before the step: what does not know it holds no more than before
      have hR := hinv a x w y han hw hy hSy
      unfold Need at hR
      have hnr : cell? k.mem y = none → (cell? (p.L.get s') y).isSome = true → False := by
        intro hcy hiss
        have hwL : (x, PoolEv.mem w) ∈ L := by
          have := getElem?_pre (Lf := Lf) (t := l' ++ t) (by rw [← ht, List.append_assoc]) han
          rw [this] at hw; exact mem_of_getElem? hw
        exact hNR L k i l' _ hr hps y hcy hiss x w hwL hy
      have hsplit := sum_split hi hnd
        (fun j => if Knows Lf L.length j a then 0 else pm (ρ j) y)
      have hmono : ((k.thr.map Thr.id).map fun j => if j = i then 0 else
            if Knows Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y).sum ≤
          ((k.thr.map Thr.id).map fun j => if j = i then 0 else
            if Knows Lf L.length j a then 0 else pm (ρ j) y).sum := by
        apply sum_mono; intro j hj
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ite_false, hρo j hj hji]
          by_cases hK : Knows Lf L.length j a
          · simp [hK, hK.mono (show L.length ≤ L.length + l'.length by omega)]
          · simp only [hK, ite_false]
            split
            · exact pm_nonneg _ _
            · exact Rat.le_refl
      have hTin := need_terms_nonneg Lf L.length ρ a y i
      have hSn : 0 ≤ (if Publishes Lf L.length (gd y) a then 0 else pm rS y) := by
        split
        · exact Rat.le_refl
        · exact pm_nonneg _ _
      have hdepW : (cell? k.mem y).isSome = true → pm rS y < pm rS' y → ∃ q vr vw md,
          L.length ≤ q ∧ q < L.length + l'.length ∧
          Lf[q]? = some (i, PoolEv.mem (.update (gd y) vr vw md)) ∧ ModeClass.rel md = true := by
        intro hex hdep
        obtain ⟨A, wd, B, hextd, ⟨vr, vw, md, rfl, hrel⟩, -⟩ :=
          hG.dep _ _ _ _ _ _ _ _ _ hpre l₁ nx s' hr1 rS' a' hS' hA' y hSy
            (by rw [hget]; exact hex) (hbound y hex) hdep
        rw [hget] at hextd
        obtain ⟨j, hj1, -⟩ := stepLog_after (p := p) (i := i) (l₁ := l₁) (nx := nx)
          (t := th.next) hextd
        rw [← hl'] at hj1
        have hjl : j < l'.length := by
          rcases Nat.lt_or_ge j l'.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hj1; cases hj1
        refine ⟨L.length + j, vr, vw, md, by omega, by omega, ?_, hrel⟩
        rw [hmid _ (by omega) (by omega), show L.length + j - L.length = j by omega]
        exact hj1
      have htakeW : (cell? k.mem y).isSome = true → pm (ρ i) y < pm a' y → ∃ q vr vw md,
          L.length ≤ q ∧ q < L.length + l'.length ∧
          Lf[q]? = some (i, PoolEv.mem (.update (gd y) vr vw md)) ∧ ModeClass.acq md = true := by
        intro hex htk
        obtain ⟨wu, hwu, ⟨vr, vw, md, rfl, hacq⟩⟩ :=
          hG.take _ _ _ _ _ _ _ _ _ hpre l₁ nx s' hr1 rS' a' hS' hA' y hSy
            (by rw [hget]; exact hex) (hbound y hex) htk
        rw [hget] at hwu
        obtain ⟨q, hq1, hq2, hq⟩ := hpos _ hwu
        exact ⟨q, vr, vw, md, hq1, hq2, hq, hacq⟩
      have hcore := need_step_run_le (n := L.length) (n' := L.length + l'.length) (by omega)
        (hU y hSy) (hA y hSy) (hN y hSy) hCT1 hCT2 (hKmono a)
        (fun q _ h1 h2 hq he hRun => hanchor a q h1 h2 ⟨_, hq, he⟩ (.inr hRun)) (hbound y)
        (hnone y) hnr hdepW htakeW
      constructor
      · grind
      · intro hW
        have := hR.2 hW
        grind
    · -- an access of the step: the thread held the cell, the others hold the rest
      have han' : L.length ≤ a := by omega
      obtain ⟨hwext, hxi⟩ := hext a x w han' ha hw
      rw [hxi] at hw
      have hAl := (hG.acc _ _ _ _ _ _ _ _ _ hpre l₁ (.ok nx) s' hr1 w (by rw [hget]; exact hwext) y
        hy).2 hSy
      have hp0 := pm_pos_iff.mpr (hAl y hy).1
      obtain ⟨hKa1, hKa2⟩ := hanchor a a han' ha ⟨_, hw, rfl⟩ (.inl rfl)
      have h0 := hCT2 ⟨hKa1, hKa2⟩
      have hothers : ((k.thr.map Thr.id).map fun j => if j = i then 0 else
            if Knows Lf (L.length + l'.length) j a then 0 else pm (ρ' j) y).sum ≤
          ((k.thr.map Thr.id).map fun j => if j = i then 0 else pm (ρ j) y).sum := by
        apply sum_mono; intro j hj
        by_cases hji : j = i
        · simp [hji]
        · simp only [hji, ite_false, hρo j hj hji]
          split
          · exact pm_nonneg _ _
          · exact Rat.le_refl
      have hsplitpm := sum_split hi hnd (fun j => pm (ρ j) y)
      have htoty := htot y
      have hc0 := pm_nonneg c y
      have hTi0 : (if Knows Lf (L.length + l'.length) i a then 0 else pm (ρ' i) y) = 0 := by
        simp [hKa1]
      have hS'b : (if Publishes Lf (L.length + l'.length) (gd y) a then 0 else pm rS' y) ≤
          pm rS y := by
        by_cases hdep : pm rS y < pm rS' y
        · have hex : (cell? k.mem y).isSome = true := by
            have h1 := pm_le_view (hk.part hi) y
            rw [pm_view] at h1
            cases hcy : cell? k.mem y with
            | some _ => rfl
            | none => rw [hcy] at h1; simp only [Option.isSome_none, Bool.false_eq_true,
                ite_false] at h1; grind
          obtain ⟨A, wd, B, hextd, ⟨vr, vw, md, rfl, hrel⟩, hB⟩ :=
            hG.dep _ _ _ _ _ _ _ _ _ hpre l₁ nx s' hr1 rS' a' hS' hA' y hSy
              (by rw [hget]; exact hex) (hbound y hex) hdep
          rw [hget] at hextd
          obtain ⟨j, hj1, hj2⟩ := stepLog_after (p := p) (i := i) (l₁ := l₁) (nx := nx)
            (t := th.next) hextd
          rw [← hl'] at hj1 hj2
          have hjl : j < l'.length := by
            rcases Nat.lt_or_ge j l'.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hj1; cases hj1
          have hja : l'[a - L.length]? = some (i, PoolEv.mem w) := by
            rw [← hmid a han' ha]; exact hw
          have hlt : a - L.length < j := by
            rcases Nat.lt_trichotomy (a - L.length) j with h | h | h
            · exact h
            · rw [h, hj1] at hja
              simp only [Option.some.injEq, Prod.mk.injEq, PoolEv.mem.injEq, true_and] at hja
              subst hja
              simp only [Access.cell?, Option.some.injEq] at hy
              exact absurd (hy ▸ hG.gsh y hSy) hSy
            · exact absurd hy (hB w (hj2 _ _ _ h hja))
          have hq : Lf[L.length + j]? = some (i, PoolEv.mem (.update (gd y) vr vw md)) := by
            rw [hmid _ (by omega) (by omega), show L.length + j - L.length = j by omega]
            exact hj1
          have hP : Publishes Lf (L.length + l'.length) (gd y) a :=
            publishes_of_rel hq hrel (by omega) (hU y hSy) (hA y hSy) (hN y hSy)
              (.inr (.single (.sb (by omega) hw hq rfl rfl)))
          simp only [hP, ite_true]
          exact pm_nonneg _ _
        · split
          · exact pm_nonneg _ _
          · grind
      constructor
      · grind
      · intro hW
        have h1 := pm_eq_one_iff.mpr ((hAl y hy).2 hW)
        grind
  · -- conflicting accesses with one of the step's are ordered
    intro a b x₁ x₂ w w' hab hb ha hb' hc
    rw [hlen] at hb
    by_cases hbn : b < L.length
    · exact hord a b x₁ x₂ w w' hab hbn ha hb' hc
    · have hb1 : L.length ≤ b := by omega
      obtain ⟨hw'ext, hxi⟩ := hext b x₂ w' hb1 hb hb'
      rw [hxi] at hb'
      by_cases han : L.length ≤ a
      · obtain ⟨-, hxa⟩ := hext a x₁ w han (by omega) ha
        rw [hxa] at ha
        exact .single (.sb hab ha hb' rfl rfl)
      · have han' : a < L.length := by omega
        obtain ⟨z, hwz, hw'z, hwr, hat⟩ := hc
        by_cases hSz : Sh z
        · exact absurd ⟨hSh z hSz a x₁ w ha hwz, hSh z hSz b _ w' hb' hw'z⟩ hat
        · have hR := hinv a x₁ w z han' ha hwz hSz
          have hAl := (hG.acc _ _ _ _ _ _ _ _ _ hpre l₁ (.ok nx) s' hr1 w'
            (by rw [hget]; exact hw'ext) z hw'z).2 hSz
          exact knows_of_need hi hR hAl hw'z hwr b hb1 (.inl ⟨_, hb', rfl⟩)

open Classical in
/-- **A join keeps the race invariant**: the joiner knows what the joined thread knew, and holds
what it held. -/
theorem race_step_join (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc} {po : POrc}
    {Lf : List (Ev E (Access Loc V Md))} {L : List (Ev E (Access Loc V Md))}
    {k : Cfg σ μ E C R} {g : Ghost X} {rS c : Res Blk Loc Cell Info}
    {ρ : Tid → Res Blk Loc Cell Info} (hk : PInvX sp po g k rS c ρ)
    (hinv : RaceInv Sh gd Lf L.length (k.thr.map Thr.id) ρ rS) (hord : Ordered Lf L.length)
    {i tj : Tid} {th u : Thr σ μ E C R} {f : R → C} {v : R} (hth : k.get i = some th)
    (hst : th.status = .blocked (.join tj f)) (hu : k.get tj = some u)
    (hus : u.status = .done v) (huj : u.joined = false) {t : List (Ev E (Access Loc V Md))}
    (ht : L ++ [(i, PoolEv.join tj)] ++ t = Lf) :
    ∃ (g' : Ghost X) (ρ' : Tid → Res Blk Loc Cell Info),
      PInvX sp po g' (k.wake i tj th u (f v)) rS c ρ' ∧
      RaceInv Sh gd Lf (L ++ [(i, PoolEv.join tj)]).length
        ((k.wake i tj th u (f v)).thr.map Thr.id) ρ' rS ∧
      Ordered Lf (L ++ [(i, PoolEv.join tj)]).length := by
  obtain ⟨g', ρ', hk', hJ, hρt, hρo⟩ := hk.step_join sp hth hst hu hus huj
  have hit := join_ne hth hst hu hus
  have hi := Cfg.mem_ids_of_get hth
  have htj := Cfg.mem_ids_of_get hu
  have hnd := hk.ids.nodup
  have hids : (k.wake i tj th u (f v)).thr.map Thr.id = k.thr.map Thr.id := by
    unfold Cfg.wake
    rw [Cfg.ids_upd _ (by simpa using Cfg.get_id hth), Cfg.ids_upd _ (by simpa using Cfg.get_id hu)]
  have hlen : (L ++ [(i, PoolEv.join tj)]).length = L.length + 1 := by simp
  have hjn : Lf[L.length]? = some (i, PoolEv.join tj) := by
    rw [getElem?_mid ht (Nat.le_refl _) (by simp)]; simp
  have hnotmem : ∀ (x : Tid) (w : Access Loc V Md), Lf[L.length]? ≠ some (x, PoolEv.mem w) := by
    intro x w h; rw [hjn] at h; cases h
  refine ⟨g', ρ', hk', ?_, ?_⟩
  · intro a x w y ha hw hy hSy
    rw [hlen] at ha
    have han : a < L.length := by
      rcases Nat.lt_or_ge a L.length with h | h
      · exact h
      · have : a = L.length := by omega
        subst this; exact absurd hw (hnotmem x w)
    have hR := hinv a x w y han hw hy hSy
    unfold Need at hR ⊢
    rw [hids, hlen]
    have hK1 : Knows Lf L.length i a ∨ Knows Lf L.length tj a → Knows Lf (L.length + 1) i a := by
      rintro (h | h)
      · exact knows_of_anchor hjn rfl (by omega) (.inr (h _ (Nat.le_refl _) (.inl ⟨_, hjn, rfl⟩)))
      · exact knows_of_anchor hjn rfl (by omega) (.inr (h _ (Nat.le_refl _) (.inr ⟨i, hjn⟩)))
    have hsum : ((k.thr.map Thr.id).map fun j =>
          if Knows Lf (L.length + 1) j a then 0 else pm (ρ' j) y).sum ≤
        ((k.thr.map Thr.id).map fun j => if Knows Lf L.length j a then 0 else pm (ρ j) y).sum := by
      refine sum_le_pair hi htj hit hnd (fun j hj hji hjt => ?_) ?_
      · rw [hρo j hji hjt]
        by_cases hK : Knows Lf L.length j a
        · simp [hK, hK.mono (Nat.le_succ _)]
        · simp only [hK, ite_false]
          split
          · exact pm_nonneg _ _
          · exact Rat.le_refl
      · have ht0 : (if Knows Lf (L.length + 1) tj a then 0 else pm (ρ' tj) y) = 0 := by
          rw [hρt]; split <;> rfl
        rw [ht0]
        have := need_terms_nonneg Lf L.length ρ a y i
        have := need_terms_nonneg Lf L.length ρ a y tj
        by_cases hK : Knows Lf L.length i a ∨ Knows Lf L.length tj a
        · simp only [hK1 hK, ite_true]; grind
        · rw [not_or] at hK
          simp only [hK.1, hK.2, ite_false]
          have e := pm_join hJ y
          have : (if Knows Lf (L.length + 1) i a then 0 else pm (ρ' i) y) ≤ pm (ρ' i) y := by
            split
            · exact pm_nonneg _ _
            · exact Rat.le_refl
          grind
    have hS : (if Publishes Lf (L.length + 1) (gd y) a then 0 else pm rS y) ≤
        (if Publishes Lf L.length (gd y) a then 0 else pm rS y) := by
      by_cases hP : Publishes Lf L.length (gd y) a
      · simp [hP, hP.mono (Nat.le_succ _)]
      · simp only [hP, ite_false]
        split
        · exact pm_nonneg _ _
        · exact Rat.le_refl
    have hn := need_nonneg (Lf := Lf) (n := L.length + 1) (ids := k.thr.map Thr.id) (ρ := ρ')
      (rS := rS) (l := gd y) (a := a) (y := y)
    unfold Need at hn
    constructor
    · grind
    · intro hW; have := hR.2 hW; grind
  · intro a b x₁ x₂ w w' hab hb ha hb' hc
    rw [hlen] at hb
    have hbn : b < L.length := by
      rcases Nat.lt_or_ge b L.length with h | h
      · exact h
      · have : b = L.length := by omega
        subst this; exact absurd hb' (hnotmem x₂ w')
    exact hord a b x₁ x₂ w w' hab hbn ha hb' hc

/-- **The race invariant along a run**: every configuration a run reaches has named parts
satisfying the pool invariant and the race invariant at the run's length, and the run's
conflicting accesses are ordered. -/
theorem race_inv (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc} (hG : sp.Guarded Sh gd)
    {po : POrc} {g₀ : Ghost X} {k₀ : Cfg σ μ E C R} (h₀ : PInv sp po g₀ k₀)
    (hNR : NoReuse p po k₀) {Lf : List (Ev E (Access Loc V Md))}
    (hU : ∀ y, ¬ Sh y → UpdOnly Lf (gd y)) (hA : ∀ y, ¬ Sh y → AtomOnly Lf (gd y))
    (hSh : ∀ y, Sh y → AtomOnly Lf y)
    (hN : ∀ y, ¬ Sh y → ∀ a b, WritesNapart Lf (gd y) a b) {L : List (Ev E (Access Loc V Md))}
    {k : Cfg σ μ E C R} (hr : Reach p po k₀ L k) : L <+: Lf →
      ∃ (g : Ghost X) (rS c : Res Blk Loc Cell Info) (ρ : Tid → Res Blk Loc Cell Info),
        PInvX sp po g k rS c ρ ∧ RaceInv Sh gd Lf L.length (k.thr.map Thr.id) ρ rS ∧
        Ordered Lf L.length := by
  induction hr with
  | refl =>
    intro _
    obtain ⟨rS, c, ρ, hk⟩ := h₀.named
    exact ⟨g₀, rS, c, ρ, hk, fun a _ _ _ ha => absurd ha (Nat.not_lt_zero _),
      fun _ b _ _ _ _ _ hb => absurd hb (Nat.not_lt_zero _)⟩
  | @tail k k' L l' i hr' hs ih =>
    intro hpre
    obtain ⟨t, ht⟩ := hpre
    obtain ⟨g, rS, c, ρ, hk, hinv, hord⟩ := ih ⟨l' ++ t, by rw [← ht, List.append_assoc]⟩
    have hs' := hs
    cases hs.cases with
    | @step th cc l₁ nx s' hth hst hr1 hf =>
      exact race_step_run sp hG hNR hU hA hSh hN hr' hk hinv hord hth hst hr1 hf rfl hs' ht
    | @join th u tj f v hth hst hu hus huj =>
      obtain ⟨g', ρ', h1, h2, h3⟩ := race_step_join sp hk hinv hord hth hst hu hus huj ht
      exact ⟨g', rS, c, ρ', h1, h2, h3⟩
    | @wake th q cc hth hst hq =>
      have hids : (k.unblock i th cc).thr.map Thr.id = k.thr.map Thr.id :=
        Cfg.ids_upd _ (by simpa using Cfg.get_id hth)
      refine ⟨g, rS, c, ρ, hk.step_wake sp hth hst hq, ?_, ?_⟩
      · rw [List.append_nil, hids]; exact hinv
      · rw [List.append_nil]; exact hord
    | bar hth hst _ => exact (hk.pinv.no_bar_wait' hth hst).elim
    | @detach th u tj cc hth hst hu huj hud =>
      -- a detach moves no resource and logs no access
      have hids : (k.detachT i tj th u cc).thr.map Thr.id = k.thr.map Thr.id :=
        Cfg.ids_detachT _ _ hth hu
      have hjn : Lf[L.length]? = some (i, PoolEv.detach tj) := by
        rw [getElem?_mid ht (Nat.le_refl _) (by simp)]; simp
      have hnm : ∀ x w, Lf[L.length]? ≠ some (x, PoolEv.mem w) := fun x w h => by
        rw [hjn] at h; cases h
      have hlen : (L ++ [(i, PoolEv.detach tj)]).length = L.length + 1 := by simp
      refine ⟨g.join tj, rS, c, ρ, hk.step_detach sp hth hst hu huj hud, ?_, ?_⟩
      · rw [hids, hlen]; exact hinv.succ hnm
      · rw [hlen]; exact hord.succ hnm

end RaceInv

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section RaceInv

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

/-- **A program proved with the guard discipline orders its conflicting accesses**: in every run
from a configuration satisfying the pool invariant, of two conflicting accesses (one cell, one a
write, not both atomic), the earlier happens before the later in the run-level order
(`RunHB`: program order, spawns and joins, and synchronisation at the guards' updates), when the
guards are written in modes that act together (`hM`, `PSpec.GuardModes`). -/
theorem PSpec.race_order (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.Guarded Sh gd) {ms : Loc → Md → Prop} (hM : sp.GuardModes Sh gd ms) {po : POrc}
    {g₀ : Ghost X} {k₀ kf : Cfg σ μ E C R}
    {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀)
    (hr : Reach p po k₀ Lf kf) :
    ∀ (a b : Nat) (x y : Tid) (w w' : Access Loc V Md), a < b →
      Lf[a]? = some (x, PoolEv.mem w) → Lf[b]? = some (y, PoolEv.mem w') → w.Conflict w' →
        RunHB Lf a b := by
  have hall := Reach.mem_access sp (Φ := fun w => ∀ y, w.cell? = some y →
      (Sh y → w.isAtomic = true) ∧ ∀ z, ¬ Sh z → y = gd z → w.isWrite = true →
        w.isUpdate = true ∧ ms (gd z) w.mode)
    (fun i x P c o s h as a hpre l res s' hrun w hw y hy =>
      ⟨(hG.acc i x P c o s h as a hpre l res s' hrun w hw y hy).1, fun z hz hyz hW =>
        ⟨hG.upd i x P c o s h as a hpre l res s' hrun w hw z hz (hyz ▸ hy) hW,
          hM.wr i x P c o s h as a hpre l res s' hrun w hw z hz (hyz ▸ hy) hW⟩⟩) h₀ hr
  have hU : ∀ y, ¬ Sh y → UpdOnly Lf (gd y) := fun y hy r z w hr' hc hW =>
    ((hall z w (mem_of_getElem? hr') (gd y) hc).2 y hy rfl hW).1
  have hA : ∀ y, ¬ Sh y → AtomOnly Lf (gd y) := fun y hy r z w hr' hc =>
    (hall z w (mem_of_getElem? hr') (gd y) hc).1 (hG.gsh y hy)
  have hSh : ∀ y, Sh y → AtomOnly Lf y := fun y hy r z w hr' hc =>
    (hall z w (mem_of_getElem? hr') y hc).1 hy
  have hN : ∀ y, ¬ Sh y → ∀ a b, WritesNapart Lf (gd y) a b := fun y hy =>
    WritesNapart.of_modes (hM.nap (gd y)) fun r z w hr' hc hW =>
      ((hall z w (mem_of_getElem? hr') (gd y) hc).2 y hy rfl hW).2
  obtain ⟨-, -, -, -, -, -, hord⟩ :=
    race_inv sp hG h₀ hNR hU hA hSh hN hr (List.prefix_refl Lf)
  intro a b x y w w' hab ha hb hc
  exact hord a b x y w w' hab (List.getElem?_eq_some_iff.mp hb).1 ha hb hc

end RaceInv

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-! ## The run's graph -/

section RunGraph

open Graph RE

variable {E Loc V Md O : Type} [ModeClass Md]

/-- **Thread `t`'s labels in the graph of a log**: its events, labelled by `PoolEv.lab`, the
labels of the pool's graph of the log (`labelRun_proj_numLog`). -/
def labsOf (obs : E → Option O) (Lf : List (Ev E (Access Loc V Md))) (t : Nat) :
    List (Lab Md Loc V O) :=
  Lf.filterMap fun e => if e.1.enc = t then PoolEv.lab obs e.2 else none

omit [ModeClass Md] in
theorem labelRun_proj_numLog (obs : E → Option O) (Lf : List (Ev E (Access Loc V Md)))
    (t : Nat) : (labelRun (PoolEv.lab obs) (numLog Lf)).proj t = labsOf obs Lf t := by
  induction Lf with
  | nil => rfl
  | cons e Lf ih =>
    simp only [labelRun, numLog, LabRun.proj, labsOf, List.map_cons, List.filterMap_cons] at ih ⊢
    rw [← ih]
    cases h : PoolEv.lab obs e.2 with
    | none => simp [numEv, h]
    | some l =>
      by_cases ht : e.1.enc = t
      · simp [numEv, h, selThr, ht]
      · simp [numEv, h, selThr, ht]

/-- **The event of the graph at position `q` of a log**: its thread's code, and how many of its
thread's labelled events come before it. -/
def eidAt (obs : E → Option O) (Lf : List (Ev E (Access Loc V Md))) (q : Nat) : Eid :=
  match Lf[q]? with
  | some (x, _) => ⟨x.enc, (labsOf obs (Lf.take q) x.enc).length⟩
  | none => ⟨0, 0⟩

omit [ModeClass Md] in
theorem labsOf_append (obs : E → Option O) (A B : List (Ev E (Access Loc V Md))) (t : Nat) :
    labsOf obs (A ++ B) t = labsOf obs A t ++ labsOf obs B t := List.filterMap_append

end RunGraph

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section RunGraph

open Graph RE

variable {E Loc V Md O : Type} [ModeClass Md]

omit [ModeClass Md] in
/-- A core event is labelled. -/
theorem PoolEv.lab_of_core (obs : E → Option O) {e : PoolEv E (Access Loc V Md)}
    (h : e.isCore = true) : ∃ l : Lab Md Loc V O, PoolEv.lab obs e = some l := by
  cases e with
  | spawn t kd => cases kd <;> simp_all [PoolEv.isCore, PoolEv.lab]
  | _ => simp_all [PoolEv.isCore, PoolEv.lab]

omit [ModeClass Md] in
/-- A label with a location is an access's. -/
theorem PoolEv.lab_loc {obs : E → Option O} {ev : PoolEv E (Access Loc V Md)}
    {la : Lab Md Loc V O} {z : Loc} (h : PoolEv.lab obs ev = some la) (hz : la.loc? = some z) :
    ∃ acc : Access Loc V Md, ev = .mem acc ∧ la = acc.lab := by
  cases ev with
  | mem a => exact ⟨a, rfl, (Option.some.inj h).symm⟩
  | ev e =>
    simp only [PoolEv.lab, Option.map_eq_some_iff] at h
    obtain ⟨o, -, rfl⟩ := h; cases hz
  | badJoin t why =>
    cases why <;> simp only [PoolEv.lab, Option.some.injEq, reduceCtorEq] at h <;>
      (try subst h) <;> cases hz
  | spawn t kd =>
    cases kd <;> simp only [PoolEv.lab, Option.some.injEq] at h <;> (try subst h) <;> cases hz
  | arrive b n kd =>
    cases kd <;> simp only [PoolEv.lab, Option.some.injEq] at h <;> (try subst h) <;> cases hz
  | rdv r e =>
    cases e with
    | meet n kd =>
      cases kd <;> simp only [PoolEv.lab, Option.some.injEq] at h <;> (try subst h) <;> cases hz
    | _ =>
      simp only [PoolEv.lab, Option.some.injEq, reduceCtorEq] at h <;> (try subst h) <;> cases hz
  | test b n m =>
    cases m <;> simp only [PoolEv.lab, Option.some.injEq, reduceCtorEq] at h <;> (try subst h) <;>
      cases hz
  | _ => simp only [PoolEv.lab, Option.some.injEq, reduceCtorEq] at h <;> (try subst h) <;> cases hz

omit [ModeClass Md] in
theorem Access.lab_loc (a : Access Loc V Md) : (a.lab : Lab Md Loc V O).loc? = a.cell? := by
  cases a <;> rfl

omit [ModeClass Md] in
theorem Access.lab_isW (a : Access Loc V Md) : (a.lab : Lab Md Loc V O).isW = a.isWrite := by
  cases a <;> rfl

omit [ModeClass Md] in
theorem Access.lab_md (a : Access Loc V Md) (f : Md → Bool) :
    (a.lab : Lab Md Loc V O).md f = f a.mode := by
  cases a <;> rfl

end RunGraph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section RunGraph

open Graph RE

variable {E Loc V Md O : Type} [ModeClass Md]

theorem filterMap_index {α β : Type} (f : α → Option β) :
    ∀ (L : List α) (j : Nat) (b : β), (L.filterMap f)[j]? = some b →
      ∃ q a, L[q]? = some a ∧ f a = some b ∧ ((L.take q).filterMap f).length = j
  | [], j, b, h => by simp at h
  | a :: L, j, b, h => by
    cases hfa : f a with
    | none =>
      rw [List.filterMap_cons, hfa] at h
      obtain ⟨q, a', h1, h2, h3⟩ := filterMap_index f L j b h
      exact ⟨q + 1, a', by simpa using h1, h2, by simp [hfa, h3]⟩
    | some c =>
      rw [List.filterMap_cons, hfa] at h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨0, a, rfl, hfa, by simp⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at h
        obtain ⟨q, a', h1, h2, h3⟩ := filterMap_index f L j b h
        exact ⟨q + 1, a', by simpa using h1, h2, by simp [hfa, h3]⟩

variable {obs : E → Option O} {Lf : List (Ev E (Access Loc V Md))} {n : Nat}
  {G : Graph Md Loc V O}

omit [ModeClass Md] in
theorem eidAt_eq {q : Nat} {x : Tid} {ev : PoolEv E (Access Loc V Md)}
    (hq : Lf[q]? = some (x, ev)) :
    eidAt obs Lf q = ⟨x.enc, (labsOf obs (Lf.take q) x.enc).length⟩ := by
  simp [eidAt, hq]

omit [ModeClass Md] in
theorem split_at {q : Nat} {e : Ev E (Access Loc V Md)} (hq : Lf[q]? = some e) :
    Lf = Lf.take q ++ e :: Lf.drop (q + 1) := by
  have hlt : q < Lf.length := (List.getElem?_eq_some_iff.mp hq).1
  have hget : Lf[q] = e := by
    have := List.getElem?_eq_getElem hlt; rw [hq] at this; exact (Option.some.inj this).symm
  conv => lhs; rw [← List.take_append_drop q Lf]
  rw [List.drop_eq_getElem_cons hlt, hget]

omit [ModeClass Md] in
/-- **A labelled position's event has its label.** -/
theorem lab_eidAt (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hn : ∀ e ∈ Lf, e.1.enc < n) {q : Nat} {x : Tid} {ev : PoolEv E (Access Loc V Md)}
    {l : Lab Md Loc V O} (hq : Lf[q]? = some (x, ev)) (hl : PoolEv.lab obs ev = some l) :
    G.lab (eidAt obs Lf q) = some l := by
  have hx : x.enc < n := hn _ (List.mem_of_getElem? hq)
  rw [eidAt_eq hq]
  simp only [Graph.lab, hthr, List.getElem?_map, List.getElem?_range hx, Option.map_some,
    Option.bind_some]
  have hs := split_at hq
  have hl2 : labsOf obs Lf x.enc = labsOf obs (Lf.take q) x.enc ++
      labsOf obs ((x, ev) :: Lf.drop (q + 1)) x.enc := by
    conv => lhs; rw [hs]
    exact labsOf_append obs _ _ _
  rw [hl2, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  simp [labsOf, hl]

omit [ModeClass Md] in
/-- **Every event of the graph is a labelled position's.** -/
theorem exists_pos_of_lab (hthr : G.thr = (List.range n).map (labsOf obs Lf)) {e : Eid}
    {l : Lab Md Loc V O} (he : G.lab e = some l) :
    ∃ q x ev, Lf[q]? = some (x, ev) ∧ PoolEv.lab obs ev = some l ∧ eidAt obs Lf q = e := by
  simp only [Graph.lab, hthr, List.getElem?_map] at he
  by_cases hlt : e.tid < n
  · rw [List.getElem?_range hlt] at he
    simp only [Option.map_some, Option.bind_some] at he
    obtain ⟨q, ⟨x, ev⟩, h1, h2, h3⟩ := filterMap_index _ Lf e.idx l he
    have hx : x.enc = e.tid := by
      by_cases hne : x.enc = e.tid
      · exact hne
      · simp [hne] at h2
    simp only [hx, ite_true] at h2
    refine ⟨q, x, ev, h1, h2, ?_⟩
    rw [eidAt_eq h1]
    obtain ⟨t, i⟩ := e
    simp only at hx h3 ⊢
    subst hx
    unfold labsOf
    rw [h3]
  · rw [List.getElem?_eq_none (by simp; omega)] at he
    simp at he

omit [ModeClass Md] in
/-- An earlier labelled event of a thread comes earlier in the thread's events. -/
theorem labsOf_take_lt {a b : Nat} (hab : a < b) {x : Tid} {ev : PoolEv E (Access Loc V Md)}
    {l : Lab Md Loc V O} (ha : Lf[a]? = some (x, ev)) (hl : PoolEv.lab obs ev = some l) :
    (labsOf obs (Lf.take a) x.enc).length < (labsOf obs (Lf.take b) x.enc).length := by
  have hlt : a < Lf.length := (List.getElem?_eq_some_iff.mp ha).1
  have hb : Lf.take b = Lf.take a ++ (Lf.drop a).take (b - a) := by
    rw [← List.take_add]; congr 1; omega
  have hd : Lf.drop a = (x, ev) :: Lf.drop (a + 1) := by
    rw [List.drop_eq_getElem_cons hlt]
    have := List.getElem?_eq_getElem hlt; rw [ha] at this; rw [← Option.some.inj this]
  rw [hb, hd, show b - a = (b - a - 1) + 1 by omega, List.take_succ_cons, labsOf_append]
  simp [labsOf, hl]

/-- **A chain of synchronising updates**, each reading the one before through a reads-from step
between modes that are not apart (`RE.rfS`), from `w` to `v` in graph `G`. -/
inductive UChain (G : Graph Md Loc V O) : Eid → Eid → Prop where
  /-- the empty chain -/
  | refl (w : Eid) : UChain G w w
  /-- one more update, reading the chain's last event through a synchronising step -/
  | tail {w u v : Eid} : UChain G w u → (rfS : RE Md Loc V O).den G u v → G.has Lab.isU v →
      UChain G w v

/-- **Updates read the last write before them**: the reads-from of a graph of a log at its
updates is that of a sequentially consistent memory running it, in which a read-modify-write
reads the last write to its location. -/
def RfLast (obs : E → Option O) (Lf : List (Ev E (Access Loc V Md))) (G : Graph Md Loc V O) :
    Prop :=
  ∀ (q : Nat) (x : Tid) (l : Loc) (vr vw : V) (m : Md) (w : Nat),
    Lf[q]? = some (x, PoolEv.mem (.update l vr vw m)) → w < q → WriteAt Lf w l →
      (∀ r, w < r → r < q → ¬ WriteAt Lf r l) → G.rf (eidAt obs Lf q) = some (eidAt obs Lf w)

end RunGraph

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section RunGraph

open Graph RE

variable {E Loc V Md O : Type} [ModeClass Md]

variable {obs : E → Option O} {Lf : List (Ev E (Access Loc V Md))} {n : Nat}
  {G : Graph Md Loc V O}

/-- Two accesses' labels are apart exactly when their modes are. -/
theorem Access.lab_apart (a b : Access Loc V Md) :
    (a.lab : Lab Md Loc V O).apart b.lab = ModeClass.apart a.mode b.mode := by
  cases a <;> cases b <;> rfl

end RunGraph

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

section RunGraph

open Graph RE

variable {E Loc V Md O : Type} [ModeClass Md]

variable {obs : E → Option O} {Lf : List (Ev E (Access Loc V Md))} {n : Nat}
  {G : Graph Md Loc V O}

/-- **An update reading the last write of its location before it synchronises with it** in a
graph of the log, when the two act together (`WritesNapart`). -/
theorem rfS_last (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hn : ∀ e ∈ Lf, e.1.enc < n) (hrf : RfLast obs Lf G) {a b w0 : Nat} {l : Loc} {y : Tid}
    {vr vw : V} {m : Md} (hb : Lf[b]? = some (y, PoolEv.mem (.update l vr vw m)))
    (hN : WritesNapart Lf l a b) (h1 : a ≤ w0) (h2 : w0 < b) (h3 : WriteAt Lf w0 l)
    (h4 : ∀ r, w0 < r → r < b → ¬ WriteAt Lf r l) :
    (rfS : RE Md Loc V O).den G (eidAt obs Lf w0) (eidAt obs Lf b) := by
  obtain ⟨x0, acc0, hp0, hc0, hw0⟩ := h3
  have hap := hN w0 b x0 y acc0 (.update l vr vw m) h1 h2 (Nat.le_refl _) hp0 hb hc0 rfl hw0
    rfl h4
  exact rfS_of (hrf b y l vr vw m w0 hb h2 ⟨x0, acc0, hp0, hc0, hw0⟩ h4)
    (lab_eidAt hthr hn hp0 rfl) (lab_eidAt hthr hn hb rfl)
    ((Access.lab_apart acc0 (.update l vr vw m)).trans hap)

/-- **A chain of synchronising updates**: from a write of `l` at `a`, the last write of `l`
before `b`, when every write of `l` between them is an update and acts together with the one
before it (`WritesNapart`), is reached from `a` by updates each reading the one before through a
synchronising step. -/
theorem rf_chain (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hn : ∀ e ∈ Lf, e.1.enc < n) (hrf : RfLast obs Lf G) {a : Nat} {l : Loc}
    (ha : WriteAt Lf a l) : ∀ b, a < b →
      (∀ (r : Nat) (z : Tid) (w : Access Loc V Md), a < r → r < b →
        Lf[r]? = some (z, PoolEv.mem w) → w.cell? = some l → w.isWrite = true →
          w.isUpdate = true) → WritesNapart Lf l a b →
      ∃ w0, a ≤ w0 ∧ w0 < b ∧ WriteAt Lf w0 l ∧ (∀ r, w0 < r → r < b → ¬ WriteAt Lf r l) ∧
        UChain G (eidAt obs Lf a) (eidAt obs Lf w0)
  | 0, h, _, _ => absurd h (Nat.not_lt_zero _)
  | b + 1, hab, hU, hN => by
    rcases Nat.lt_or_ge a b with hlt | hge
    · obtain ⟨w0, h1, h2, h3, h4, h5⟩ := rf_chain hthr hn hrf ha b hlt
        (fun r z w hr1 hr2 => hU r z w hr1 (by omega)) (hN.mono (Nat.le_succ b))
      by_cases hWb : WriteAt Lf b l
      · obtain ⟨x, acc, hb, hcb, hwb⟩ := hWb
        have hupd := hU b x acc hlt (by omega) hb hcb hwb
        cases acc with
        | update l' vr vw m =>
          simp only [Access.cell?, Option.some.injEq] at hcb
          subst hcb
          refine ⟨b, by omega, by omega, ⟨x, _, hb, rfl, rfl⟩, fun r hr1 hr2 => by omega, ?_⟩
          exact .tail h5 (rfS_last hthr hn hrf hb (hN.mono (Nat.le_succ b)) h1 h2 h3 h4)
            ⟨_, lab_eidAt hthr hn hb rfl, rfl⟩
        | _ => simp [Access.isUpdate] at hupd
      · refine ⟨w0, h1, by omega, h3, fun r hr1 hr2 => ?_, h5⟩
        by_cases hrb : r = b
        · subst hrb; exact hWb
        · exact h4 r hr1 (by omega)
    · have : a = b := by omega
      subst this
      exact ⟨a, Nat.le_refl _, by omega, ha, fun r hr1 hr2 => by omega, .refl _⟩

/-- **A release sequence that goes on through chains of synchronising updates**, each reading
the one before through a reads-from step between modes that are not apart (`RE.rfS`), and
synchronises with an update that reads the chain's end through such a step. RC11's two have it
for every instance (`rs11_chain`, `rs20_chain`). A chain whose steps are apart (accesses of
different extents, say) synchronises nothing; the run-level order asks of each synchronisation
that its writes act together (`RunStep.sw`, `WritesNapart`), so its chains are of this kind. -/
def RsChain (rs : RE Md Loc V O) : Prop :=
  ∀ (G : Graph Md Loc V O) (w v u : Eid) (lw : Lab Md Loc V O), G.lab w = some lw →
    (lw.isW && lw.md ModeClass.atomic) = true → UChain G w v → (rfS : RE Md Loc V O).den G v u →
    G.has Lab.isU u → (seq rs rfS).den G w u

/-- A chain of synchronising updates is a chain of synchronising reads-from steps into updates,
and ends at an event. -/
theorem star_rfU {G : Graph Md Loc V O} {w v : Eid} (hw : G.mem w) (h : UChain G w v) :
    (star (seq rfS (filt Lab.isU)) : RE Md Loc V O).den G w v ∧ G.mem v := by
  induction h with
  | refl => exact ⟨.inl (den_id.mpr ⟨rfl, hw⟩), hw⟩
  | tail _ hrf hU ih =>
    have hv := mem_of_has hU
    have hs : (seq rfS (filt Lab.isU) : RE Md Loc V O).den G _ _ :=
      ⟨_, hrf, den_filt.mpr ⟨rfl, hU⟩⟩
    refine ⟨?_, hv⟩
    rcases ih.1 with ih | ih
    · obtain ⟨rfl, -⟩ := den_id.mp ih; exact .inr (.single hs)
    · exact .inr (.tail ih hs)

/-- The C++20 release sequence goes on through chains of synchronising updates. -/
theorem rs20_chain : RsChain (RC11.rs20 : RE Md Loc V O) := by
  intro G w v u lw hlw hW h hrf hU
  obtain ⟨hs, -⟩ := star_rfU (mem_of_lab hlw) h
  exact ⟨v, ⟨w, den_filt.mpr ⟨rfl, lw, hlw, hW⟩, hs⟩, hrf⟩

/-- The C++11 release sequence goes on through chains of synchronising updates. -/
theorem rs11_chain [DecidableEq Loc] : RsChain (RC11.rs11 : RE Md Loc V O) := by
  intro G w v u lw hlw hW h hrf hU
  have hw : lw.isW = true := by simp only [Bool.and_eq_true] at hW; exact hW.1
  obtain ⟨c, hc, hcu⟩ := rs20_chain G w v u lw hlw hW h hrf hU
  exact ⟨c, ⟨w, den_filt.mpr ⟨rfl, lw, hlw, hw⟩, w, .inl (den_id.mpr ⟨rfl, mem_of_lab hlw⟩), hc⟩,
    hcu⟩

/-- **A graph of a log whose atomic accesses to each location have modes of one class has no apart
atomics** (`Graph.NoApartAtomics`): no two atomic accesses to one location with apart modes. -/
theorem noApartAtomics_of_log (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    {ms : Loc → Md → Prop} (hms : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false)
    (hlog : ∀ (x : Tid) (w : Access Loc V Md), (x, PoolEv.mem w) ∈ Lf → ∀ y,
      w.cell? = some y → w.isAtomic = true → ms y w.mode) :
    G.NoApartAtomics := by
  intro a b la lb y ha hb hla hlb hA hB
  obtain ⟨qa, xa, eva, ha1, ha2, -⟩ := exists_pos_of_lab hthr ha
  obtain ⟨qb, xb, evb, hb1, hb2, -⟩ := exists_pos_of_lab hthr hb
  obtain ⟨wa, rfl, rfl⟩ := PoolEv.lab_loc ha2 hla
  obtain ⟨wb, rfl, rfl⟩ := PoolEv.lab_loc hb2 hlb
  rw [Access.lab_apart]
  rw [Access.lab_loc] at hla hlb
  rw [Access.lab_md] at hA hB
  exact hms y _ _ (hlog xa wa (mem_of_getElem? ha1) y hla hA)
    (hlog xb wb (mem_of_getElem? hb1) y hlb hB)

/-- **One edge of the run-level order is happens-before** in a graph of the log, for RC11 and
for SC. -/
theorem hb_of_runStep (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hn : ∀ e ∈ Lf, e.1.enc < n) (hrf : RfLast obs Lf G) {rs : RE Md Loc V O}
    (hrs : RsChain rs) {a b : Nat} (h : RunStep Lf a b) :
    (RC11.hb rs).den G (eidAt obs Lf a) (eidAt obs Lf b) ∧
      (SC.cat : Cat Md Loc V O).hb.den G (eidAt obs Lf a) (eidAt obs Lf b) := by
  have hpo : G.po (eidAt obs Lf a) (eidAt obs Lf b) →
      (RC11.hb rs).den G (eidAt obs Lf a) (eidAt obs Lf b) ∧
        (SC.cat : Cat Md Loc V O).hb.den G (eidAt obs Lf a) (eidAt obs Lf b) :=
    fun h => ⟨RC11.po_sub_hb rs _ _ h, .single (.inl (den_po ▸ h))⟩
  cases h with
  | @sb x ea eb hab ha hb hea heb =>
    obtain ⟨la, hla⟩ := PoolEv.lab_of_core obs hea
    obtain ⟨lb, hlb⟩ := PoolEv.lab_of_core obs heb
    apply hpo
    refine .single (Graph.poStep_iff_union.mpr (.inl ⟨?_, ?_, mem_of_lab (lab_eidAt hthr hn hb hlb)⟩))
    · rw [eidAt_eq ha, eidAt_eq hb]
    · rw [eidAt_eq ha, eidAt_eq hb]; exact labsOf_take_lt hab ha hla
  | @spawn x t eb hab ha hb heb =>
    obtain ⟨lb, hlb⟩ := PoolEv.lab_of_core obs heb
    apply hpo
    refine .single (Graph.poStep_iff_union.mpr (.inr (.inl ⟨?_, mem_of_lab (lab_eidAt hthr hn hb hlb)⟩)))
    rw [lab_eidAt hthr hn ha rfl, eidAt_eq hb]
  | @sj x y t hab ha hb =>
    apply hpo
    exact .single (Graph.poStep_iff_union.mpr (.inr (.inr (.inr (.inl ⟨t.enc, lab_eidAt hthr hn ha rfl,
      lab_eidAt hthr hn hb rfl⟩)))))
  | @join y t ea hab ha hea hb =>
    obtain ⟨la, hla⟩ := PoolEv.lab_of_core obs hea
    apply hpo
    refine .single (Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨?_, mem_of_lab (lab_eidAt hthr hn ha hla)⟩))))
    rw [lab_eidAt hthr hn hb rfl, eidAt_eq ha]
  | @sw x y l vr vw vr' vw' m m' hab ha hrel hat hb hacq hat' hU hN =>
    have hWa : WriteAt Lf a l := ⟨x, _, ha, rfl, rfl⟩
    obtain ⟨w0, h1, h2, h3, h4, h5⟩ := rf_chain hthr hn hrf hWa b hab hU hN
    have hrfb := rfS_last hthr hn hrf hb hN h1 h2 h3 h4
    have hla : G.lab (eidAt obs Lf a) = some (.upd m l vr vw) := lab_eidAt hthr hn ha rfl
    have hlb : G.lab (eidAt obs Lf b) = some (.upd m' l vr' vw') := lab_eidAt hthr hn hb rfl
    constructor
    · obtain ⟨v, hrs', hrfS⟩ := hrs G _ _ _ _ hla
        (by show (true && ModeClass.atomic m) = true; rw [hat]; rfl) h5 hrfb ⟨_, hlb, rfl⟩
      have hsw : (RC11.sw rs).den G (eidAt obs Lf a) (eidAt obs Lf b) :=
        ⟨_, den_filt.mpr ⟨rfl, _, hla, hrel⟩, _, .inl (den_id.mpr ⟨rfl, mem_of_lab hla⟩), _, hrs',
          _, hrfS, _, den_filt.mpr ⟨rfl, _, hlb, by show (true && ModeClass.atomic m') = true
                                                    rw [hat']; rfl⟩,
          _, .inl (den_id.mpr ⟨rfl, mem_of_lab hlb⟩), den_filt.mpr ⟨rfl, _, hlb, hacq⟩⟩
      exact .single (.inr hsw)
    · have key : ∀ v, UChain G (eidAt obs Lf a) v → ∀ e, G.rf e = some v →
          (SC.cat : Cat Md Loc V O).hb.den G (eidAt obs Lf a) e := by
        intro v hc
        induction hc with
        | refl => intro e hr; exact .single (.inr hr)
        | @tail u v _ hrv _ ih =>
          intro e hr
          exact .tail (ih v (rf_of_rfS hrv)) (.inr hr)
      exact key _ h5 _ (rf_of_rfS hrfb)

/-- **The run-level happens-before is happens-before** in a graph of the log, for RC11 and SC. -/
theorem hb_of_runHB (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hn : ∀ e ∈ Lf, e.1.enc < n) (hrf : RfLast obs Lf G) {rs : RE Md Loc V O}
    (hrs : RsChain rs) {a b : Nat} (h : RunHB Lf a b) :
    (RC11.hb rs).den G (eidAt obs Lf a) (eidAt obs Lf b) ∧
      (SC.cat : Cat Md Loc V O).hb.den G (eidAt obs Lf a) (eidAt obs Lf b) := by
  induction h with
  | single h => exact hb_of_runStep hthr hn hrf hrs h
  | tail _ h ih =>
    obtain ⟨h1, h2⟩ := hb_of_runStep hthr hn hrf hrs h
    exact ⟨Relation.TransGen.trans ih.1 h1, Relation.TransGen.trans ih.2 h2⟩

end RunGraph

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM.Memory.Binding FVM.Memory.WeakModels
open FVM FVM.Memory MemModel MProp

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)} {K : PGhost X σ μ E C R Blk Loc Cell Info}

/-! ## Race freedom of the run's graph -/

section GraphRace

variable {μ Blk Loc Cell Info Γ : Type} {Op : Type → Type} {Err : Type}
  [MemModel μ Blk Loc Cell Info Γ Op Err] {σ ε E C R X V Md O : Type} [ModeClass Md]
  {p : Prog σ μ ε E C R (Access Loc V Md)}

/-- **A program proved with the guard discipline has race-free graphs**: for every run from a
configuration satisfying the pool invariant, every graph whose events are the run's labelled
events (`labsOf`, the pool's graph's labels, `labelRun_proj_numLog`) and whose updates read the
last write before them (`RfLast`, as a sequentially consistent memory gives) has no data race,
under RC11's happens-before for a release sequence that goes on through chains of synchronising
updates (`rs11`, `rs20`) and under SC's, when the guards are written in modes that act together
(`hM`, `PSpec.GuardModes`: one extent for every write to a lock word, say). The instance may have
apart modes elsewhere: atomic accesses of different extents to a cell of `Sh` that is no guard,
for instance. -/
theorem PSpec.race_free_graph_modes (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.Guarded Sh gd) {ms : Loc → Md → Prop} (hM : sp.GuardModes Sh gd ms) {po : POrc}
    {g₀ : Ghost X} {k₀ kf : Cfg σ μ E C R}
    {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀)
    (hr : Reach p po k₀ Lf kf) (obs : E → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Md Loc V O} (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hrf : RfLast obs Lf G) {rs : RE Md Loc V O} (hrs : RsChain rs) :
    ¬ G.Racy ((RC11.hb rs).den G) ∧ ¬ G.Racy ((SC.cat : Cat Md Loc V O).hb.den G) := by
  have hord := sp.race_order hG hM h₀ hNR hr
  have hacc : ∀ e z, G.loc? e = some z → ∃ (q : Nat) (x : Tid) (acc : Access Loc V Md),
      Lf[q]? = some (x, PoolEv.mem acc) ∧ eidAt obs Lf q = e ∧ G.lab e = some acc.lab ∧
        acc.cell? = some z := by
    intro e z hz
    obtain ⟨la, hla, hlz⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨q, x, ev, h1, h2, h3⟩ := exists_pos_of_lab hthr hla
    obtain ⟨acc, rfl, rfl⟩ := PoolEv.lab_loc h2 hlz
    exact ⟨q, x, acc, h1, h3, hla, by rw [← Access.lab_loc (O := O)]; exact hlz⟩
  have both : ∀ hb : Rel, (∀ a b, RunHB Lf a b → hb (eidAt obs Lf a) (eidAt obs Lf b)) →
      ¬ G.Racy hb := by
    rintro hb hsub ⟨a', b', hne, ⟨z, hza, hzb⟩, hw, hat, hab, hba⟩
    obtain ⟨qa, xa, wa, ha1, ha2, ha3, ha4⟩ := hacc a' z hza
    obtain ⟨qb, xb, wb, hb1, hb2, hb3, hb4⟩ := hacc b' z hzb
    have hconf : wa.Conflict wb := by
      refine ⟨z, ha4, hb4, ?_, fun ⟨h1, h2⟩ => hat ⟨⟨_, ha3, ?_⟩, ⟨_, hb3, ?_⟩⟩⟩
      · rcases hw with ⟨l, hl, hlw⟩ | ⟨l, hl, hlw⟩
        · rw [ha3] at hl; cases hl; rw [Access.lab_isW] at hlw; exact .inl hlw
        · rw [hb3] at hl; cases hl; rw [Access.lab_isW] at hlw; exact .inr hlw
      · rw [Access.lab_md]; exact h1
      · rw [Access.lab_md]; exact h2
    rcases Nat.lt_trichotomy qa qb with hlt | heq | hgt
    · apply hab
      rw [← ha2, ← hb2]
      exact hsub _ _ (hord qa qb xa xb wa wb hlt ha1 hb1 hconf)
    · subst heq; exact hne (ha2.symm.trans hb2)
    · apply hba
      rw [← ha2, ← hb2]
      exact hsub _ _ (hord qb qa xb xa wb wa hgt hb1 ha1 hconf.symm)
  exact ⟨both _ fun a b h => (hb_of_runHB hthr hn hrf hrs h).1,
    both _ fun a b h => (hb_of_runHB hthr hn hrf hrs h).2⟩

/-- **A program proved with the guard discipline has race-free graphs**, for an instance with no
apart modes (by default, `rfl` on the instance's `ModeClass.apart`): `race_free_graph_modes`
with every mode in every guard's class (`GuardModes.of_noApart`). -/
theorem PSpec.race_free_graph (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.Guarded Sh gd) {po : POrc} {g₀ : Ghost X} {k₀ kf : Cfg σ μ E C R}
    {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀)
    (hr : Reach p po k₀ Lf kf) (obs : E → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Md Loc V O} (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hrf : RfLast obs Lf G) {rs : RE Md Loc V O} (hrs : RsChain rs)
    (hnap : ∀ m m' : Md, ModeClass.apart m m' = false := by intros; rfl) :
    ¬ G.Racy ((RC11.hb rs).den G) ∧ ¬ G.Racy ((SC.cat : Cat Md Loc V O).hb.den G) :=
  sp.race_free_graph_modes hG (.of_noApart sp hnap) h₀ hNR hr obs hn hthr hrf hrs

omit [MemModel μ Blk Loc Cell Info Γ Op Err] in
/-- **A race-free graph with no apart atomics has no apart race**, under any happens-before: of
two accesses with apart modes, unordered, one is not atomic, so they race (`Graph.Race`). -/
theorem Graph.apartFree_of_not_racy {G : Graph Md Loc V O} {hb : Rel} (hfree : ¬ G.Racy hb)
    (hnap : G.NoApartAtomics) : G.ApartFree hb := by
  rintro a b ⟨hne, hl, hw, ⟨la, lb, ha, hb', hap⟩, hab, hba⟩
  refine hfree ⟨a, b, hne, hl, hw, fun ⟨⟨la', ha', hA⟩, ⟨lb', hb'', hB⟩⟩ => ?_, hab, hba⟩
  rw [ha] at ha'; cases ha'; rw [hb'] at hb''; cases hb''
  rw [hnap.of_sameLoc ha hb' hl hA hB] at hap; exact Bool.false_ne_true hap

/-- **A program proved with the guard discipline whose atomic accesses to each cell act together
has graphs with no race, apart races included**: with the atomic accesses to each cell of one
class of modes no two of which are apart (`hms`, `PSpec.AtomIn`: one extent for every atomic
access to a cell, say), the run's graphs have no two atomic accesses to one location with apart
modes (`Graph.NoApartAtomics`, `noApartAtomics_of_log`), no data race (`race_free_graph_modes`,
the class bounding the guards' writes, `AtomIn.guardModes`), and so no apart race either
(`Graph.ApartRace`: two accesses with apart modes, one a write, unordered, which a race rule
counting a mixed-size pair of atomics as a race also judges), under RC11's happens-before and
SC's. -/
theorem PSpec.race_free_graph_atom (sp : PSpec p X) {Sh : Loc → Prop} {gd : Loc → Loc}
    (hG : sp.Guarded Sh gd) {ms : Loc → Md → Prop}
    (hms : ∀ l m m', ms l m → ms l m' → ModeClass.apart m m' = false) (hA : sp.AtomIn ms)
    {po : POrc} {g₀ : Ghost X} {k₀ kf : Cfg σ μ E C R}
    {Lf : List (Ev E (Access Loc V Md))} (h₀ : PInv sp po g₀ k₀) (hNR : NoReuse p po k₀)
    (hr : Reach p po k₀ Lf kf) (obs : E → Option O) {n : Nat} (hn : ∀ e ∈ Lf, e.1.enc < n)
    {G : Graph Md Loc V O} (hthr : G.thr = (List.range n).map (labsOf obs Lf))
    (hrf : RfLast obs Lf G) {rs : RE Md Loc V O} (hrs : RsChain rs) :
    G.NoApartAtomics ∧
      (¬ G.Racy ((RC11.hb rs).den G) ∧ G.ApartFree ((RC11.hb rs).den G)) ∧
      (¬ G.Racy ((SC.cat : Cat Md Loc V O).hb.den G) ∧
        G.ApartFree ((SC.cat : Cat Md Loc V O).hb.den G)) := by
  have hnap : G.NoApartAtomics := noApartAtomics_of_log hthr hms (Reach.mem_access sp hA h₀ hr)
  obtain ⟨h1, h2⟩ :=
    sp.race_free_graph_modes hG (hA.guardModes hG hms) h₀ hNR hr obs hn hthr hrf hrs
  exact ⟨hnap, ⟨h1, Graph.apartFree_of_not_racy h1 hnap⟩,
    ⟨h2, Graph.apartFree_of_not_racy h2 hnap⟩⟩

end GraphRace

end FVM.Concurrency
