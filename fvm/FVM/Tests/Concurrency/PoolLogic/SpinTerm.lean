import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Tests.Core.Memory.Concrete
import FVM.Libraries.Concurrency.PoolLogic.PhaseRule
import FVM.Libraries.Concurrency.PoolLogic.SyncRule
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Lift
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Empty
import FVM.Libraries.Concurrency.Pool.FairMeasure

/-!
# A thread that spins on a gated observer right: safety, no lapping, fair termination

The program, over the memory layer's toy (no memory access):

* **main** creates barrier `A` (one member, one phase, one observer right that carries a phase,
  `protoA`: `obsGate`, its over slots moving), spawns the tester passing it the observer right, at
  phase `0`, arrives at `A` and waits for the phase, which its arrival completes, and finishes;
* **the tester** tests phase `0` of `A` through its right until the answer is true, a false answer
  sending it back to the test, then finishes, its right then past every phase.

The tester spins: a scheduler that always picks it before main's arrival runs the program forever.
Proved under every schedule, with the barrier logic (`BarSpec`, `BarPSpec`): no barrier fault,
`stuck` included (`no_bar_fault`); no join fault (`no_join_fault`, `run_ok`); and the right is not
lapped: wherever a thread holds it at phase `0`, the barrier is at phase `0` or `1` (`not_lapped`,
`BarOk.obs_lag`). With one phase that holds of every phase the barrier can be at, so `not_lapped`
here only shows the lemma at work; `SpinMeet`'s, at two phases, is the one the observer gate makes
hold.

**Fair termination** (`spin_fair`): at every schedule weakly fair to every thread, the program
terminates with no bad end (a stop with a thread not finished, or a fault), by the fair measure
rule (`fairEnd_of_helper`). The invariant: a configuration reached from the start, either one of
the seven before the phase completes (`Early`), whose moves are computed (`early_go`), or one from
which every interleaving ends (`Ends`). The measure: before the phase completes, main's rank above
every such number of moves; after, the least number of moves within which every interleaving ends.
That a helper exists comes from progress at the levels, in the combined logic
(`BarSpec.toSyncSpec`): some thread that can move does not spin (`exists_ready_not_spinning`), while the tester, whose view holds
the right at the open phase, spins (`SpinsAt.of_obs`, `tester_spins`); so before the phase
completes the helper is main, each of whose moves lowers its rank (`helper_exists`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.SpinTerm

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk triple_of_false mem₀_wf)

/-! ## The program -/

/-- The controls. Main creates `A` (`m0`), spawns the tester (`m1 a`), arrives at `A` (`m2 a`) and
finishes (`m3`); the tester tests phase `0` of `A` (`t0 a`) and finishes (`t1`). -/
inductive K where
  /-- main creates barrier `A` -/
  | m0
  /-- main spawns the tester -/
  | m1 (a : Tid)
  /-- main arrives at `A` and waits for the phase -/
  | m2 (a : Tid)
  /-- main finishes -/
  | m3
  /-- the tester tests phase `0` of `A` -/
  | t0 (a : Tid)
  /-- the tester finishes -/
  | t1

/-- One step of a thread. The tester's test resumes at `t1` on a true answer and at `t0` again on
a false one. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.new 1 false (fun a => .m1 a) false)))
  | _, .m1 a => pure (.spawn (.t0 a) mem₀ (fun _ => .m2 a) .sync)
  | _, .m2 a => pure (.block (.bar (.arrive a [] .m3)))
  | _, .m3 => pure (.done 0)
  | _, .t0 a => pure (.block (.bar (.test a (.phase 0) (fun t => if t then .t1 else .t0 a))))
  | _, .t1 => pure (.done 0)

/-- The program. -/
def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

/-! ## The protocol -/

/-- **Barrier `A`**: one slot, one phase, level `0`, not strict, nothing handed in or taken out;
one observer right, which carries a phase (`obsGate`, its over slots moving), so the right starts
at phase `0` and a true test of that phase moves it past every phase. -/
def protoA : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := 1
  level _ := 0
  strict := false
  key _ := []
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h
  observers := 1
  moves := true
  obsGate := true

/-- The observer right of `A` lives at entry `1`, past the slot. -/
theorem oIdx0 : protoA.oIdx 0 = 1 := rfl

/-! ## The specification -/

/-- The threads' roles. -/
inductive Role where
  /-- the main thread -/
  | main
  /-- the tester, which holds the observer right of `A` -/
  | tester

/-- A view of the barriers. -/
abbrev BV := BarView Nat (Nat × Nat) Nat Nat

/-- A view with no slot. -/
def NoSlot (V : BV) : Prop := ∀ b s, V b s = none

/-- Main's view after creating `A`: its slot and the observer right, both at phase `0`. -/
def vA (a : Tid) : BV := fun b' s => if b' = a ∧ s < 2 then some (protoA, 0) else none

/-- Main's view once it passed the right: its slot, at entry `e`. -/
def mv (a : Tid) (e : Nat) : BV := fun b' s => if b' = a ∧ s = 0 then some (protoA, e) else none

/-- The tester's view: the observer right, at entry `e`. -/
def vT (a : Tid) (e : Nat) : BV := fun b' s => if b' = a ∧ s = 1 then some (protoA, e) else none

/-- What a thread knows at a control; no thread owns memory. Main: no slot, then its slot and the
right, then its slot alone at phase `0`, then every slot's phases over. The tester: the right at
phase `0`, then every slot's phases over. -/
def IvP : Role → BV → K → Prop
  | .main, V, .m0 => NoSlot V
  | .main, V, .m1 a => V = vA a
  | .main, V, .m2 a => V = mv a 0
  | .main, V, .m3 => V.Idle
  | .tester, V, .t0 a => V = vT a 0
  | .tester, V, .t1 => V.Idle
  | _, _, _ => False

/-- The threads' assertions: `IvP`, owning nothing. -/
def Iv (_ : Tid) (x : Role) (_ : Perms Role) (V : BV) (c : K) : SA :=
  fun _ _ _ r => IvP x V c ∧ emp r

/-- The threads' postconditions: nothing owned. -/
def Po (_ : Tid) (_ : Role) (_ : Nat) : SA := fun _ _ _ => emp

/-- The waits: main for phase `0` of `A`, its slot moved on. -/
def WtP : Role → BV → Wait TM K Nat → Prop
  | .main, V, .bar (.phase a n .m3) => n = 0 ∧ V = mv a 1
  | _, _, _ => False

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (_ : Tid) (x : Role) (_ : Perms Role) (V : BV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ r => WtP x V w ∧ emp r

/-- No shared resource. -/
def S0 : TM → MP := fun _ => emp

/-- With no shared resource, an assertion is unchanged. -/
theorem withS_S0 (L' : Lens TM TM) (P : SA) : withS L' S0 P = P := by
  funext o s h; simp only [withS, S0, emp_sep]

/-! ## The views -/

/-- **Main's view after the creation of `A`**: its slot and the observer right, at phase `0`
(`BarView.add`, `BarProtocol.obsAt`). -/
theorem add_A {V : BV} (hV : NoSlot V) (a : Tid) : V.add a protoA = vA a := by
  funext b' s
  by_cases hb : b' = a
  · subst hb
    have h1 : protoA.slots + protoA.rights = 1 := rfl
    have h2 : protoA.slots + 2 * protoA.rights = 1 := rfl
    have h3 : protoA.observers = 1 := rfl
    have h4 : protoA.obsAt 0 = 0 := rfl
    rcases (show s = 0 ∨ s = 1 ∨ 2 ≤ s by omega) with rfl | rfl | h
    · simp [BarView.add, vA, h1]
    · simp [BarView.add, vA, h1, h2, h3, h4]
    · have ha : ¬ s < 1 := by omega
      have hd : s - 1 ≠ 0 := by omega
      have hc : ¬ s < 2 := by omega
      simp [BarView.add, vA, h1, h2, h3, ha, hc, hd]
  · simp [BarView.add, vA, hb, hV b' s]

/-- **The tester's right, passed at its spawn**: part of main's view, which keeps its slot. -/
theorem pass_T (a : Tid) : (vT a 0).Sub (vA a) ∧ (vA a).without (vT a 0) = mv a 0 := by
  refine ⟨fun b' s y hy => ?_, ?_⟩
  · simp only [vT] at hy
    split at hy
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; simp [vA]
    · cases hy
  · funext b' s
    by_cases h1 : b' = a
    · subst h1
      rcases (show s = 0 ∨ s = 1 ∨ 2 ≤ s by omega) with rfl | rfl | h
      · simp [BarView.without, vT, vA, mv]
      · simp [BarView.without, vT, mv]
      · have h0 : s ≠ 0 := by omega
        have h1' : s ≠ 1 := by omega
        have h2' : ¬ s < 2 := by omega
        simp [BarView.without, vT, vA, mv, h0, h1', h2']
    · simp [BarView.without, vT, vA, mv, h1]

/-- Main's arrival moves its slot on. -/
theorem mv_arrive (a : Tid) : (mv a 0).arriveSet protoA a 0 0 = mv a 1 := by
  rw [BarView.arriveSet_eq_set rfl]
  funext b' s
  by_cases h : b' = a ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := h; simp [BarView.set, mv]
  · simp only [BarView.set, h, ite_false]; unfold mv; rw [ite_eq_right h, ite_eq_right h]

/-- Main's view after the phase has every slot's phases over. -/
theorem mv_idle (a : Tid) : (mv a 1).Idle := by
  intro b' s π n h
  unfold mv at h
  split at h
  · cases h; decide
  · cases h

/-- The tester's view after its true test has every slot's phases over: its right is past every
phase. -/
theorem vT_idle (a : Tid) : ((vT a 0).set a 1 (some (protoA, 2))).Idle := by
  intro b' s π n h
  by_cases he : b' = a ∧ s = 1
  · obtain ⟨rfl, rfl⟩ := he
    simp only [BarView.set, and_self, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; decide
  · simp [BarView.set, vT, he] at h

/-- Main's level rule at its arrival: it holds no other entry. -/
theorem mv_level (a : Tid) : (mv a 0).LevelOk a 0 (protoA.level 0) := by
  intro b' s' π' n' hne h _
  unfold mv at h
  split at h
  · rename_i he; exact absurd he hne
  · cases h

/-- The tester's level rule at its test: it holds no other entry. -/
theorem vT_level (a : Tid) : (vT a 0).LevelOk a (protoA.oIdx 0) (protoA.level 0) := by
  intro b' s' π' n' hne h _
  unfold vT at h
  split at h
  · rename_i he; exact absurd he hne
  · cases h

/-- A view with no slot has every slot's phases over. -/
theorem idle_of {V : BV} (h : NoSlot V) : V.Idle := fun _ _ _ _ h' => by rw [h] at h'; cases h'

/-! ## The steps -/

/-- A step that is a `pure` value. -/
theorem tpure {α : Type} (a : α) {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat}
    {D : DivPost Nat} (h : ∀ o s hi r, P o s hi r → Q a o s hi r) :
    LTriple L (pure a : SemM TErr TM Nat α) P Q QE D :=
  (LTriple.pure (Q := Q) a).conseq h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- A resource joined with the empty one. -/
theorem join_emp (r : Res Nat (Nat × Nat) Nat Nat) : Res.Join r Res.emp r :=
  (Res.Join.emp_left_iff.2 rfl).comm

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (i : Tid) (x : Role) (P : Perms Role) (V : BV) (c : K)
    (nx : Next TM TM K Nat) (hs : prog.step i c = pure nx)
    (h : ∀ o s hi r, Iv i x P V c o s hi r →
      barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i x P V nx o s hi r) :
    LTriple L (prog.step i c) (Iv i x P V c)
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i x P V) (QEk i)
      (fun _ => True) := by
  rw [hs]; exact tpure nx h

/-- **The specification** in the barrier logic, by its parts. -/
def specB : BarSpec prog Role where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x P V c := by
    simp only [withS_S0]
    cases x <;> cases c
    case main.m0 =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ =>
        ⟨trivial, fun a _ => ⟨protoA, rfl, rfl, add_A hV a, hr⟩⟩
    case main.m1 a =>
      -- the tester gets the observer right
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨hV, hr⟩ n _ _ _ =>
        ⟨.tester, Perms.empty, vT a 0, Perms.empty_sub _,
          by rw [hV]; exact (pass_T a).1, r, Res.emp, join_emp r,
          ⟨by rw [hV]; exact (pass_T a).2, hr⟩, ⟨rfl, rfl⟩⟩
    case main.m2 a =>
      -- the arrival, which waits for the phase
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨hV, hr⟩ =>
        ⟨trivial, rfl, 0, protoA, 0, by rw [hV]; simp [mv], Nat.one_pos, Nat.one_pos,
          fun h => absurd h (by decide), by rw [hV]; exact mv_level a, rfl, rfl,
          ⟨fun _ h => (by cases h), fun h => (by cases h), fun h => (by cases h),
            fun _ h0 => absurd h0 (Nat.lt_irrefl 0)⟩,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
          Res.emp, r, (join_emp r).comm, rfl,
          ⟨⟨rfl, by rw [hV, BarView.without_empty]; exact mv_arrive a⟩, hr⟩⟩
    case main.m3 =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ => ⟨hV, hr⟩
    case tester.t0 a =>
      -- the observer's test of phase `0`: false, it tests again; true, its right moves on
      exact triple_pure i _ P V _ _ rfl fun _ _ _ r ⟨hV, hr⟩ =>
        ⟨trivial, .inr (.inr ⟨0, protoA, 0, by rw [hV]; simp [vT, oIdx0], Nat.one_pos,
          Nat.one_pos, rfl, by rw [hV]; exact vT_level a, ⟨hV, hr⟩,
          ⟨by rw [hV]; exact vT_idle a, hr⟩⟩)⟩
    case tester.t1 =>
      exact triple_pure i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ => ⟨hV, hr⟩
    all_goals exact triple_of_false fun _ _ _ _ h => h.1
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ x _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := by
    cases x <;> exact sep_elim_left ha fun _ h => False.elim h.1
  wake _ x _ _ _ _ _ _ _ _ _ h := by cases x <;> exact False.elim h.1
  leave _ x P V b n c sl π _ _ _ a hv _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨_, d, hj, ⟨hw, rfl⟩, hd⟩ := ha
    rw [Res.Join.emp_left_iff.1 hj]
    cases x with
    | main =>
      cases c with
      | m3 =>
        obtain ⟨rfl, rfl⟩ := hw
        have hπ : π = protoA := by
          unfold mv at hv
          split at hv
          · cases hv; rfl
          · cases hv
        subst hπ
        exact ⟨mv_idle b, hd⟩
      | _ => exact hw.elim
    | tester => exact hw.elim

/-- **The specification** in the barrier logic. -/
def spec : BarPSpec prog Role specB.carry := specB.toBarPSpec

/-! ## Every schedule: no fault, and the right is not lapped -/

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, no barrier yet. -/
theorem start_inv (po : POrc) :
    BarPInv spec po (Ghost.start fun _ => .main) BarGhost.empty k₀ := by
  refine BarPInv.init spec po .main mem₀_wf ?_
  show own (emp ∗ _) mem₀
  rw [emp_sep]
  exact own_mono (fun r h => ⟨fun _ _ => rfl, h⟩) (FVM.Tests.Core.Memory.Concrete.own_emp mem₀)

/-- **No barrier fault, `stuck` included**, in every interleaving. -/
theorem no_bar_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i b : Tid} {why : BarFail} (hr : Reach prog po k₀ l k)
    (he : MoveFault prog po k i l' (.bar b why) k') : False :=
  spec.no_bar_fault (start_inv po) hr he

/-- **No join fault** in every interleaving. -/
theorem no_join_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i t : Tid} (hr : Reach prog po k₀ l k) {why : JoinFail}
    (he : MoveFault prog po k i l' (.join t why) k') : False :=
  spec.no_join_fault (start_inv po) hr he

/-- **The scheduler-driven run ends in no join fault, no barrier fault and no disallowed
error**, at every pool oracle. -/
theorem run_ok (po : POrc) {l : List (Ev Nat Unit)} {k' : Cfg TM TM Nat K Nat} {i : Tid}
    {f : Fault TErr} (h : run prog po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (TErr.kind e).allowed = true :=
  spec.run_safe (fun _ _ _ _ => rfl) po (start_inv po) h

/-- **The observer right is not lapped**: in every interleaving, at a ghost state of the
invariant, a thread whose view holds the observer right of a barrier at phase `0` finds that
barrier at phase `0` or `1` (`BarOk.obs_lag`): main's arrival at a phase after the first would
need the right at that phase (`BarProtocol.ObsGate`). -/
theorem not_lapped (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) :
    ∃ g bg, BarPInv spec po g bg k ∧ ∀ t a, bg.view t a (protoA.oIdx 0) = some (protoA, 0) →
      ∃ o, k.bar? a = some o ∧ (o.phase = 0 ∨ o.phase = 1) := by
  obtain ⟨g, bg, hk, -⟩ := spec.adequacy (start_inv po) hr
  refine ⟨g, bg, hk, fun t a hv => ?_⟩
  have hb : BarsOk bg k := hk.2.2.1.2.1
  obtain ⟨hbp, sg, hsl, hwho, hent⟩ := BarGhost.view_eq_some hv
  obtain ⟨o, ho, hok⟩ := hb.object a protoA hbp
  have hc : 0 < protoA.observers := Nat.one_pos
  obtain ⟨m, hsl'⟩ : ∃ m, bg.slot a (protoA.oIdx 0) = some (.idle t 0) ∧ protoA.obsAt m = 0 := by
    rcases hok.obs 0 hc with e | ⟨t', m, e⟩ <;> rw [hsl] at e <;> cases e
    simp only [BarSlot.who, BarSlot.entry] at hwho hent
    subst hwho
    exact ⟨m, by rw [hsl, hent], hent⟩
  refine ⟨o, ho, ?_⟩
  rcases hok.obs_lag hc hsl'.1 Nat.one_pos with h | h <;> omega

/-! ## The configurations before the phase completes -/

/-- Barrier `A`'s id: main's first creation. -/
abbrev a₀ : Tid := Tid.root.child 0

/-- The tester's id: main's second creation. -/
abbrev t₁ : Tid := Tid.root.child 1

/-- Barrier `A` as created, at phase `0`. -/
def B0 : Bar := Bar.mk' a₀ 1 false false

/-- The tester's test of phase `0` of `A`. -/
def tst : Status TM K Nat :=
  .blocked (.bar (.test a₀ (.phase 0) (fun t => if t then .t1 else .t0 a₀)))

/-- Main's arrival at `A`. -/
def arr : Status TM K Nat := .blocked (.bar (.arrive a₀ [] .m3))

/-- A configuration once the tester is spawned and before the phase completes: main at `sm`, the
tester at `st`, barrier `A` at phase `0`. -/
def cfg (sm st : Status TM K Nat) : Cfg TM TM Nat K Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := sm, kids := 2 },
      { id := t₁, st := mem₀, status := st }], bars := [B0] }

/-- Main's creation of `A`. -/
def newA : Status TM K Nat := .blocked (.bar (.new 1 false (fun a => .m1 a) false))

/-- Main at the creation of `A`. -/
def N1 : Cfg TM TM Nat K Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := newA }] }

/-- Main about to spawn the tester. -/
def N2 : Cfg TM TM Nat K Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := .run (.m1 a₀), kids := 1 }],
    bars := [B0] }

/-- A move of thread `i` from `k` to `k'` without a fault. -/
def Goes (po : POrc) (k : Cfg TM TM Nat K Nat) (i : Tid) (k' : Cfg TM TM Nat K Nat) : Prop :=
  ∃ l, move prog po k i = some (.ret l (.ok (), k'))

/-- Main's creation of `A`. -/
theorem go0 (po : POrc) : Goes po k₀ .root N1 := ⟨_, rfl⟩
/-- Main's move at its creation request: `A` exists, at phase `0`. -/
theorem go1 (po : POrc) : Goes po N1 .root N2 := ⟨_, rfl⟩
/-- Main's spawn of the tester. -/
theorem go2 (po : POrc) : Goes po N2 .root (cfg (.run (.m2 a₀)) (.run (.t0 a₀))) := ⟨_, rfl⟩
/-- Main's step to its arrival. -/
theorem go3 (po : POrc) : Goes po (cfg (.run (.m2 a₀)) (.run (.t0 a₀))) .root
    (cfg arr (.run (.t0 a₀))) := ⟨_, rfl⟩
/-- The tester's step to its test. -/
theorem go4 (po : POrc) (sm : Status TM K Nat) : Goes po (cfg sm (.run (.t0 a₀))) t₁
    (cfg sm tst) := ⟨_, rfl⟩
/-- **The tester's test before the phase completes**: false, it tests again; nothing else
changes. -/
theorem go5 (po : POrc) (sm : Status TM K Nat) : Goes po (cfg sm tst) t₁
    (cfg sm (.run (.t0 a₀))) := ⟨_, rfl⟩
/-- Main's step to its arrival, the tester at its test. -/
theorem go6 (po : POrc) : Goes po (cfg (.run (.m2 a₀)) tst) .root (cfg arr tst) := ⟨_, rfl⟩

/-- At the start, main alone can move. -/
theorem rd0 : k₀.readyList = [.root] := rfl
/-- At its creation request, main alone can move. -/
theorem rd1 : N1.readyList = [.root] := rfl
/-- Before the spawn, main alone can move. -/
theorem rd2 : N2.readyList = [.root] := rfl
/-- Once the tester is spawned and before the phase completes, both threads can move. -/
theorem rd3 (sm st : Status TM K Nat) (h1 : sm = .run (.m2 a₀) ∨ sm = arr)
    (h2 : st = .run (.t0 a₀) ∨ st = tst) : (cfg sm st).readyList = [.root, t₁] := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rfl

/-! ## Fair termination -/

/-- The bad ends: a stop with a thread not finished, or a fault. -/
abbrev bad : Out TM TM TErr Nat K Nat → Prop := Out.Bad (fun _ => True) prog.poolKinds

/-- A least number with a property that some number has. -/
theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) : ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hc : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hpj⟩ := hc
      exact ih j hj hpj
    · exact ⟨n, hn, fun j hj hpj => hc ⟨j, hj, hpj⟩⟩

/-- Every interleaving from `k` at `po` ends within some number of moves. -/
def Ends (po : POrc) (k : Cfg TM TM Nat K Nat) : Prop := ∃ n, allEnd? prog po bad n k = true

open Classical in
/-- The least number of moves within which every interleaving from `k` ends, `0` if none. -/
noncomputable def fuel (po : POrc) (k : Cfg TM TM Nat K Nat) : Nat :=
  if h : Ends po k then Classical.choose (exists_least h) else 0

/-- The least number of moves: every interleaving ends within it, and within no fewer. -/
theorem fuel_spec {po : POrc} {k : Cfg TM TM Nat K Nat} (h : Ends po k) :
    allEnd? prog po bad (fuel po k) k = true ∧
      ∀ j, j < fuel po k → ¬ allEnd? prog po bad j k = true := by
  simp only [fuel, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_least h)

/-- The least number of moves is at most any number within which every interleaving ends. -/
theorem fuel_le {po : POrc} {k : Cfg TM TM Nat K Nat} {n : Nat}
    (h : allEnd? prog po bad n k = true) : fuel po k ≤ n :=
  Nat.le_of_not_lt fun hlt => (fuel_spec ⟨n, h⟩).2 n hlt h

/-- The check after one move: a check within `n + 1` moves passes within `n` from where an ok move
leads. -/
theorem allEnd?_move {po : POrc} {n : Nat} {k k' : Cfg TM TM Nat K Nat} {i : Tid}
    {l : List (Ev Nat Unit)} (h : allEnd? prog po bad (n + 1) k = true)
    (hi : i ∈ k.readyList) (hm : move prog po k i = some (.ret l (.ok (), k'))) :
    allEnd? prog po bad n k' = true := by
  simp only [allEnd?, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 i hi
  rw [hm] at this
  exact this

/-- The check at a move that faults or diverges: the fault is not bad, and no move diverges. -/
theorem allEnd?_fault {po : POrc} {n : Nat} {k : Cfg TM TM Nat K Nat} {i : Tid}
    (h : allEnd? prog po bad n k = true) (hi : i ∈ k.readyList) :
    (∀ l f k', move prog po k i = some (.ret l (.error f, k')) →
      ¬ bad (.error (i, f), k')) ∧ ∀ s, move prog po k i ≠ some (.div s) := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [allEnd?, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 i hi
    refine ⟨fun l f k' hm => ?_, fun s hm => ?_⟩
    · rw [hm] at this; simpa using this
    · rw [hm] at this; cases this

/-- The check at a stop: the stop is not bad. -/
theorem allEnd?_stop {po : POrc} {n : Nat} {k : Cfg TM TM Nat K Nat}
    (h : allEnd? prog po bad n k = true) (hr : k.readyList = []) : ¬ bad (.ok (), k) := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [allEnd?, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rw [hr] at h
    simpa using h.1

/-- An ok move from where every interleaving ends lowers the least number of moves. -/
theorem fuel_move {po : POrc} {k k' : Cfg TM TM Nat K Nat} {i : Tid} {l : List (Ev Nat Unit)}
    (h : Ends po k) (hi : i ∈ k.readyList) (hm : move prog po k i = some (.ret l (.ok (), k'))) :
    Ends po k' ∧ fuel po k' < fuel po k := by
  obtain ⟨hf, -⟩ := fuel_spec h
  cases e : fuel po k with
  | zero => rw [e] at hf; cases hf
  | succ n =>
    rw [e] at hf
    have h' := allEnd?_move hf hi hm
    exact ⟨⟨n, h'⟩, Nat.lt_succ_of_le (fuel_le h')⟩

/-- The move a match of `go_arr`'s form names. -/
theorem goes_of_match {po : POrc} {k : Cfg TM TM Nat K Nat} {i : Tid} {n : Nat}
    (h : (match move prog po k i with
      | some (.ret _ (.ok (), k')) => allEnd? prog po bad n k'
      | _ => false) = true) : ∃ k', Goes po k i k' ∧ allEnd? prog po bad n k' = true := by
  split at h
  · next l k' hm => exact ⟨k', ⟨l, hm⟩, h⟩
  · cases h

/-- Main's arrival completes the phase: from where it leads, every interleaving ends within `7`
moves. -/
theorem go_arr (po : POrc) {st : Status TM K Nat} (h : st = .run (.t0 a₀) ∨ st = tst) :
    ∃ k', Goes po (cfg arr st) .root k' ∧ allEnd? prog po bad 7 k' = true :=
  goes_of_match (by rcases h with rfl | rfl <;> rfl)

/-- The configurations where the tester spins: spawned, the phase open. -/
def Spin (k : Cfg TM TM Nat K Nat) : Prop :=
  ∃ sm st, (sm = .run (.m2 a₀) ∨ sm = arr) ∧ (st = .run (.t0 a₀) ∨ st = tst) ∧ k = cfg sm st

/-- The configurations before the phase completes. -/
def Early (k : Cfg TM TM Nat K Nat) : Prop := k = k₀ ∨ k = N1 ∨ k = N2 ∨ Spin k

/-- **The tester can spin**: from a configuration where it spins, no number of moves bounds every
interleaving. -/
theorem spin_not_ends (po : POrc) {k : Cfg TM TM Nat K Nat} (h : Spin k) : ¬ Ends po k := by
  obtain ⟨sm, st, hsm, hst, rfl⟩ := h
  rintro ⟨n, hn⟩
  have key : ∀ n, ¬ allEnd? prog po bad n (cfg sm (.run (.t0 a₀))) = true ∧
      ¬ allEnd? prog po bad n (cfg sm tst) = true := by
    intro n
    induction n with
    | zero => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | succ n ih =>
      have hr : (cfg sm (.run (.t0 a₀))).readyList = [.root, t₁] := rd3 _ _ hsm (.inl rfl)
      have hr' : (cfg sm tst).readyList = [.root, t₁] := rd3 _ _ hsm (.inr rfl)
      obtain ⟨l, hm⟩ := go4 po sm
      obtain ⟨l', hm'⟩ := go5 po sm
      exact ⟨fun h => ih.2 (allEnd?_move h (by rw [hr]; simp) hm),
        fun h => ih.1 (allEnd?_move h (by rw [hr']; simp) hm')⟩
  rcases hst with rfl | rfl
  · exact (key n).1 hn
  · exact (key n).2 hn

/-- No configuration before the phase completes is one from which every interleaving ends. -/
theorem early_not_ends (po : POrc) {k : Cfg TM TM Nat K Nat} (h : Early k) : ¬ Ends po k := by
  have h3 := spin_not_ends po ⟨_, _, .inl rfl, .inl rfl, rfl⟩
  have h2 : ¬ Ends po N2 := fun ⟨n, hn⟩ => by
    cases n with
    | zero => cases hn
    | succ n => obtain ⟨l, hm⟩ := go2 po; exact h3 ⟨n, allEnd?_move hn (by rw [rd2]; simp) hm⟩
  have h1 : ¬ Ends po N1 := fun ⟨n, hn⟩ => by
    cases n with
    | zero => cases hn
    | succ n => obtain ⟨l, hm⟩ := go1 po; exact h2 ⟨n, allEnd?_move hn (by rw [rd1]; simp) hm⟩
  rcases h with rfl | rfl | rfl | h
  · exact fun ⟨n, hn⟩ => by
      cases n with
      | zero => cases hn
      | succ n => obtain ⟨l, hm⟩ := go0 po; exact h1 ⟨n, allEnd?_move hn (by rw [rd0]; simp) hm⟩
  · exact h1
  · exact h2
  · exact spin_not_ends po h

/-- Main's rank before the phase completes: what it has left to do. -/
def mrank (k : Cfg TM TM Nat K Nat) : Nat :=
  match k.get .root with
  | some th => match th.status with
    | .run .m0 => 5
    | .blocked (.bar (.new _ _ _ _)) => 4
    | .run (.m1 _) => 3
    | .run (.m2 _) => 2
    | .blocked (.bar (.arrive _ _ _ _)) => 1
    | _ => 0
  | none => 0

open Classical in
/-- **The measure**: the least number of moves within which every interleaving ends, where there
is one; before the phase completes, main's rank above every such number. -/
noncomputable def ν (po : POrc) (k : Cfg TM TM Nat K Nat) : Nat :=
  if Ends po k then fuel po k else mrank k + 8

/-- What a move from a configuration before the phase completes does: main's move lowers its rank
or completes the phase, from where every interleaving ends within `7` moves; the tester's keeps
main's rank and leaves main able to move. -/
def EarlyStep (po : POrc) (k : Cfg TM TM Nat K Nat) (i : Tid) (k' : Cfg TM TM Nat K Nat) : Prop :=
  (Early k' ∧ (i = .root → mrank k' < mrank k) ∧
      (i ≠ .root → mrank k' = mrank k ∧ Tid.root ∈ k'.readyList)) ∨
    (i = .root ∧ allEnd? prog po bad 7 k' = true)

/-- **Every move from a configuration before the phase completes**, without a fault. -/
theorem early_go (po : POrc) {k : Cfg TM TM Nat K Nat} (h : Early k) {i : Tid}
    (hi : i ∈ k.readyList) : ∃ k', Goes po k i k' ∧ EarlyStep po k i k' := by
  have neR : t₁ ≠ Tid.root := by decide
  rcases h with rfl | rfl | rfl | ⟨sm, st, hsm, hst, rfl⟩
  · rw [rd0, List.mem_singleton] at hi; subst hi
    exact ⟨_, go0 po, .inl ⟨.inr (.inl rfl), fun _ => (by show 4 < 5; decide),
      fun h => absurd rfl h⟩⟩
  · rw [rd1, List.mem_singleton] at hi; subst hi
    exact ⟨_, go1 po, .inl ⟨.inr (.inr (.inl rfl)), fun _ => (by show 3 < 4; decide),
      fun h => absurd rfl h⟩⟩
  · rw [rd2, List.mem_singleton] at hi; subst hi
    exact ⟨_, go2 po, .inl ⟨.inr (.inr (.inr ⟨_, _, .inl rfl, .inl rfl, rfl⟩)),
      fun _ => (by show 2 < 3; decide), fun h => absurd rfl h⟩⟩
  · rw [rd3 _ _ hsm hst] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · rcases hsm with rfl | rfl
      · rcases hst with rfl | rfl
        · exact ⟨_, go3 po, .inl ⟨.inr (.inr (.inr ⟨_, _, .inr rfl, .inl rfl, rfl⟩)),
            fun _ => (by show 1 < 2; decide), fun h => absurd rfl h⟩⟩
        · exact ⟨_, go6 po, .inl ⟨.inr (.inr (.inr ⟨_, _, .inr rfl, .inr rfl, rfl⟩)),
            fun _ => (by show 1 < 2; decide), fun h => absurd rfl h⟩⟩
      · obtain ⟨k', hg, he⟩ := go_arr po hst
        exact ⟨k', hg, .inr ⟨rfl, he⟩⟩
    · rcases hst with rfl | rfl
      · exact ⟨_, go4 po sm, .inl ⟨.inr (.inr (.inr ⟨_, _, hsm, .inr rfl, rfl⟩)),
          fun h => absurd h neR, fun _ => ⟨by rcases hsm with rfl | rfl <;> rfl,
            by rw [rd3 _ _ hsm (.inr rfl)]; simp⟩⟩⟩
      · exact ⟨_, go5 po sm, .inl ⟨.inr (.inr (.inr ⟨_, _, hsm, .inl rfl, rfl⟩)),
          fun h => absurd h neR, fun _ => ⟨by rcases hsm with rfl | rfl <;> rfl,
            by rw [rd3 _ _ hsm (.inl rfl)]; simp⟩⟩⟩

/-- A configuration before the phase completes has a thread that can move. -/
theorem early_ready {k : Cfg TM TM Nat K Nat} (h : Early k) : Tid.root ∈ k.readyList := by
  rcases h with rfl | rfl | rfl | ⟨sm, st, hsm, hst, rfl⟩
  · rw [rd0]; simp
  · rw [rd1]; simp
  · rw [rd2]; simp
  · rw [rd3 _ _ hsm hst]; simp

/-! ## The helper, from progress at the levels -/

/-- **The specification in the combined logic**: the barrier one, its threads holding no
rendezvous slot (`BarSpec.toSyncSpec`). -/
def sspec : SyncSpec prog Role := specB.toSyncSpec

/-- The invariant at the start, in the combined logic. -/
theorem sstart (po : POrc) : PInv sspec.toSyncPSpec po
    ((Ghost.start fun _ => .main, BarGhost.empty, RdvGhost.empty, fun _ => 0) :
      SyncG Role Nat (Nat × Nat) Nat Nat) k₀ := by
  refine SyncSpec.init sspec po .main mem₀_wf ?_
  show own (emp ∗ _) mem₀
  rw [emp_sep]
  exact own_mono (fun r h => ⟨rfl, fun _ _ => rfl, h⟩)
    (FVM.Tests.Core.Memory.Concrete.own_emp mem₀)

/-- **The tester's view where it spins**, from its assertion: the observer right at phase `0`, and
no rendezvous slot. -/
theorem tester_view {po : POrc} {g₀ : Ghost Role} {bg : BarGhost Nat (Nat × Nat) Nat Nat}
    {rg : RdvGhost Nat (Nat × Nat) Nat Nat} {kd : Tid → Nat} {sm st : Status TM K Nat}
    (hk : PInv sspec.toSyncPSpec po (g₀, bg, rg, kd) (cfg sm st))
    (hst : st = .run (.t0 a₀) ∨ st = tst) :
    bg.view t₁ = vT a₀ 0 ∧ rg.view t₁ = RdvView.empty := by
  obtain ⟨-, -, hok, hown, hids⟩ := hk
  have hth : (cfg sm st).get t₁ = some { id := t₁, st := mem₀, status := st } := rfl
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hids.nodup, threadAssn_of hth rfl] at hown
  have hmv := SyncOkAll.bar_mview hok
  refine own_elim hown fun _ hr => sep_elim_right hr fun _ hb => sep_elim_left hb
    fun _ ha => sep_elim_left ha fun _ h => ?_
  have key : rg.view t₁ = RdvView.empty ∧ IvP (g₀.ix t₁) (bg.mview t₁) (.t0 a₀) := by
    rcases hst with rfl | rfl
    · exact ⟨h.1, h.2.1⟩
    · rcases h with ⟨_, _, _, _, _, hI, _⟩ | ⟨_, _, _, _, hI, _⟩ |
          ⟨_, _, _, _, _, _, _, _, hI, _⟩ <;>
        exact ⟨hI.1, hI.2.1⟩
  obtain ⟨hU, hI⟩ := key
  rw [hmv] at hI
  refine ⟨?_, hU⟩
  generalize g₀.ix t₁ = x at hI
  cases x
  · exact hI.elim
  · exact hI

/-- **No thread waits on a condition**, by its assertion. -/
theorem no_cond {po : POrc} {g : SyncG Role Nat (Nat × Nat) Nat Nat} {k : Cfg TM TM Nat K Nat}
    (hk : PInv sspec.toSyncPSpec po g k) :
    ∀ u th q c, k.get u = some th → th.status ≠ .blocked (.cond q c) := by
  intro u th q c hth hst
  obtain ⟨-, hjd, -, hown, hids⟩ := hk
  have hj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hids.nodup, threadAssn_of hth hj, hst] at hown
  refine own_elim hown fun _ hr => sep_elim_right hr fun _ hb => sep_elim_left hb
    fun _ ha => sep_elim_left ha fun _ h => ?_
  have hw := h.2.1
  generalize (syncGhost Role sspec.carry sspec.rcarry).ix g u = x at hw
  cases x <;> exact hw.elim

/-- **The tester spins where it tests an open phase** (`SpinsAt.of_obs`): its view holds the
observer right at phase `0`, which has not completed, and nothing else; it waits for no phase and
no meeting, and holds no rendezvous slot. -/
theorem tester_spins {po : POrc} {g : SyncG Role Nat (Nat × Nat) Nat Nat}
    {k : Cfg TM TM Nat K Nat} (hk : PInv sspec.toSyncPSpec po g k) (hs : Spin k) :
    SpinsAt g.2.1 g.2.2.1 k t₁ a₀ 0 := by
  obtain ⟨g₀, bg, rg, kd⟩ := g
  obtain ⟨sm, st, -, hst, rfl⟩ := hs
  obtain ⟨hV, hU⟩ := tester_view hk hst
  have hok := hk.2.2.1
  refine SpinsAt.of_obs (c := 0) (π := protoA) (o := B0) hok.2.1 rfl (Nat.lt_irrefl 0)
    (by rw [hV]; rfl) Nat.one_pos Nat.one_pos (by rw [hV]; exact vT_level a₀)
    (by rcases hst with rfl | rfl <;> rfl) (by rcases hst with rfl | rfl <;> rfl) ?_
  intro r t' p π' hs hp
  change rg.slot r t' = _ at hs
  change rg.protocol r = _ at hp
  have := congrFun (congrFun hU r) t'
  simp [RdvGhost.view, hp, hs, RSlot.who, RdvView.empty] at this

/-- The invariant: a configuration reached from the start, before the phase completes or from
which every interleaving ends. -/
def Inv (po : POrc) (k : Cfg TM TM Nat K Nat) : Prop :=
  (∃ l, Reach prog po k₀ l k) ∧ (Early k ∨ Ends po k)

/-- The helpers: a thread that can move, but the tester where it spins. -/
def Helper (k : Cfg TM TM Nat K Nat) (h : Tid) : Prop := h ∈ k.readyList ∧ ¬ (h = t₁ ∧ Spin k)

/-- **A helper exists wherever a thread can move**, by progress at the levels: some thread that can
move does not spin (`exists_ready_not_spinning`), and the tester spins where it tests the open
phase (`tester_spins`), so that thread is a helper. -/
theorem helper_exists {po : POrc} {k : Cfg TM TM Nat K Nat} (hk : Inv po k)
    (hr : k.readyList ≠ []) : ∃ h, Helper k h := by
  obtain ⟨⟨l, hrch⟩, -⟩ := hk
  obtain ⟨g, hg, -⟩ := adequacy sspec.toSyncPSpec (sstart po) hrch
  have hok := hg.2.2.1
  obtain ⟨u, hu, hns⟩ :=
    exists_ready_not_spinning hok.2.1 hok.2.2.1 hok.2.2.2.2.1 (no_cond hg) hr
  exact ⟨u, hu, fun ⟨hut, hs⟩ => hns a₀ 0 (hut ▸ tester_spins hg hs)⟩

/-- Before the phase completes, the helper is main. -/
theorem helper_root {k : Cfg TM TM Nat K Nat} {h : Tid} (he : Early k) (hh : Helper k h) :
    h = .root := by
  obtain ⟨hi, hns⟩ := hh
  rcases he with rfl | rfl | rfl | ⟨sm, st, hsm, hst, rfl⟩
  · rwa [rd0, List.mem_singleton] at hi
  · rwa [rd1, List.mem_singleton] at hi
  · rwa [rd2, List.mem_singleton] at hi
  · rw [rd3 _ _ hsm hst] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · rfl
    · exact absurd ⟨rfl, ⟨sm, st, hsm, hst, rfl⟩⟩ hns

/-- **Fair termination**: the program terminates at every schedule weakly fair to every thread,
with no bad end (`fairEnd_of_helper`). The helper is the thread that can move and does not spin
(`helper_exists`): main until its arrival completes the phase, any thread after. -/
theorem spin_fair : PoolTerminatesFair Criterion.all prog bad k₀ := by
  intro po hf
  refine fairEnd_of_helper (Inv po) (ν po) Helper (fun _ _ => 0)
    (fun k hk hr => ?_) (fun k i l k' hk hi hm => ?_) (fun k i l f k' hk hi hm => ?_)
    (fun k i s hk hi => ?_) (fun k hk hr => helper_exists hk hr) (fun k h _ hh => ?_)
    (fun k h l k' hk hh hi hm => ?_) (fun k h i l k' hk hh hih hi hm hν => ?_) k₀
    ⟨⟨[], .refl _⟩, .inl (.inl rfl)⟩ hf
  · -- a stop is not bad
    rcases hk.2 with he | ⟨n, hn⟩
    · exact absurd hr (List.ne_nil_of_mem (early_ready he))
    · exact allEnd?_stop hn hr
  · -- an ok move keeps the invariant and does not raise the measure
    obtain ⟨⟨l₀, hrch⟩, hk⟩ := hk
    have hrch' : Reach prog po k₀ (l₀ ++ l) k' := .tail hrch hm
    rcases hk with he | hE
    · obtain ⟨k'', ⟨l', hm'⟩, hs⟩ := early_go po he hi
      rw [hm'] at hm; cases hm
      have hne := early_not_ends po he
      rcases hs with ⟨he', hlt, heq⟩ | ⟨-, hE'⟩
      · refine ⟨⟨⟨_, hrch'⟩, .inl he'⟩, ?_⟩
        simp only [ν, hne, early_not_ends po he', ↓reduceIte]
        by_cases hir : i = .root
        · have := hlt hir; omega
        · exact Nat.le_of_eq (by rw [(heq hir).1])
      · refine ⟨⟨⟨_, hrch'⟩, .inr ⟨7, hE'⟩⟩, ?_⟩
        simp only [ν, hne, show Ends po k' from ⟨7, hE'⟩, ↓reduceIte]
        have := fuel_le hE'; omega
    · obtain ⟨hE', hlt⟩ := fuel_move hE hi hm
      refine ⟨⟨⟨_, hrch'⟩, .inr hE'⟩, ?_⟩
      simp only [ν, hE, hE', ↓reduceIte]; omega
  · -- a fault is not bad
    rcases hk.2 with he | ⟨n, hn⟩
    · obtain ⟨k'', ⟨l', hm'⟩, -⟩ := early_go po he hi
      rw [hm'] at hm; cases hm
    · exact (allEnd?_fault hn hi).1 l f k' hm
  · -- no move diverges
    rcases hk.2 with he | ⟨n, hn⟩
    · obtain ⟨k'', ⟨l', hm'⟩, -⟩ := early_go po he hi
      rw [hm']; intro h; cases h
    · exact (allEnd?_fault hn hi).2 s
  · -- a helper can move
    exact (List.mem_filter.mp hh.1).2
  · -- a helper's move lowers the measure
    left
    rcases hk.2 with he | hE
    · obtain ⟨k'', ⟨l', hm'⟩, hs⟩ := early_go po he hi
      rw [hm'] at hm; cases hm
      have hroot := helper_root he hh
      rcases hs with ⟨he', hlt, -⟩ | ⟨-, hE'⟩
      · simp only [ν, early_not_ends po he, early_not_ends po he', ↓reduceIte]
        have := hlt hroot; omega
      · simp only [ν, early_not_ends po he, show Ends po k' from ⟨7, hE'⟩, ↓reduceIte]
        have := fuel_le hE'; omega
    · obtain ⟨hE', hlt⟩ := fuel_move hE hi hm
      simp only [ν, hE, hE', ↓reduceIte]; exact hlt
  · -- another thread's move that keeps the measure keeps the helper
    rcases hk.2 with he | hE
    · obtain ⟨k'', ⟨l', hm'⟩, hs⟩ := early_go po he hi
      rw [hm'] at hm; cases hm
      obtain rfl := helper_root he hh
      rcases hs with ⟨-, -, heq⟩ | ⟨rfl, -⟩
      · exact ⟨⟨(heq hih).2, fun ⟨e, _⟩ => absurd e (by decide)⟩, Nat.le_refl _⟩
      · exact absurd rfl hih
    · obtain ⟨hE', hlt⟩ := fuel_move hE hi hm
      simp only [ν, hE, hE', ↓reduceIte] at hν; omega

end FVM.Tests.Concurrency.PoolLogic.SpinTerm
