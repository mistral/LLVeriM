import FVM.Tests.Concurrency.PoolLogic.SpinTerm

/-!
# A member that spins through its pending slot while another works: fair termination by distance

The program, over the memory layer's toy (no memory access), for every amount of work `N`:

* **main** creates barrier `A` (two member slots, one phase, `protoA`), spawns the worker passing
  it slot `1`, arrives at slot `0` without waiting, tests phase `0` through its pending slot until
  the answer is true, a false answer sending it back to the test, and finishes;
* **the worker** takes `N` steps of its own work, then arrives at slot `1` and waits for the
  phase, and finishes.

Main spins while the worker works: a scheduler that always picks main once it has arrived runs the
program forever. **Fair termination** (`spin_fair`): at every schedule weakly fair to every thread,
for every `N`, the program terminates with no bad end, by the fair measure rule
(`fairEnd_of_helper`), with a distance that is not zero. The invariant: a configuration reached
from the start, either one before the phase completes (`Early`: the worker at any number of steps
left, so the configurations are not enumerated), or one from which every interleaving ends
(`Ends`). The measure: before the phase completes, the arrivals left above every number of moves
within which an interleaving ends after it; after, the least such number. The helpers: a thread
ready to move that has not arrived, of positive distance (its steps left before its arrival), or
any thread ready to move once every interleaving ends. A helper's moves before its arrival keep
the measure and lower its distance; its arrival lowers the measure; another thread's moves leave
its distance as it is. The helper changes: main until its arrival, the worker after.

That a helper exists comes from progress at the levels, in the combined logic
(`BarSpec.toSyncSpec`): some thread ready to move does not spin (`exists_ready_not_spinning`),
while main, which holds its slot pending at the open phase, spins once it has arrived
(`SpinsAt.of_pend`, `main_spins`); so a thread ready to move and not spinning is one that has not
arrived. Main's arrival does not wait, so its test asks no level rule; its specification gives the
level rule at its slot from its view, where it holds nothing else.

Proved under every schedule, with the barrier logic (`BarSpec`, `BarPSpec`): no barrier fault,
`stuck` included (`no_bar_fault`), and no join fault (`no_join_fault`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.SpinWork

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy
  FVM.Tests.Core.Memory.Bridge MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk triple_of_false mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.SpinTerm (tpure join_emp exists_least)

/-! ## The program -/

/-- The controls. Main creates `A` (`m0`), spawns the worker (`m1 a`), arrives at `A` without
waiting (`m2 a`), tests phase `0` of `A` (`m3 a`) and finishes (`m4`); the worker works with `j`
steps left (`w a j`), arrives at `A` and waits (`w a 0`), and finishes (`w1`). -/
inductive K where
  /-- main creates barrier `A` -/
  | m0
  /-- main spawns the worker -/
  | m1 (a : Tid)
  /-- main arrives at `A` without waiting -/
  | m2 (a : Tid)
  /-- main tests phase `0` of `A` -/
  | m3 (a : Tid)
  /-- main finishes -/
  | m4
  /-- the worker, with `j` steps of work left -/
  | w (a : Tid) (j : Nat)
  /-- the worker finishes -/
  | w1

/-- One step of a thread, for `N` steps of the worker's work. Main's test resumes at `m4` on a
true answer and at `m3` again on a false one. -/
def step (N : Nat) : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.new 2 false (fun a => .m1 a) false)))
  | _, .m1 a => pure (.spawn (.w a N) mem₀ (fun _ => .m2 a) .sync)
  | _, .m2 a => pure (.block (.bar (.arrive a [] (.m3 a) { wait := false })))
  | _, .m3 a => pure (.block (.bar (.test a (.phase 0) (fun t => if t then .m4 else .m3 a))))
  | _, .m4 => pure (.done 0)
  | _, .w a (j + 1) => pure (.cont (.w a j))
  | _, .w a 0 => pure (.block (.bar (.arrive a [] .w1)))
  | _, .w1 => pure (.done 0)

/-- The program, for `N` steps of the worker's work. -/
def prog (N : Nat) : Prog TM TM TErr Nat K Nat Unit := { L := L, step := step N, kind := TErr.kind }

/-! ## The protocol -/

/-- **Barrier `A`**: two slots, one phase, level `0`, not strict, nothing handed in or taken
out. -/
def protoA : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 2
  phases := 1
  level _ := 0
  strict := false
  key _ := []
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h

/-! ## The specification -/

/-- The threads' roles. -/
inductive Role where
  /-- the main thread -/
  | main
  /-- the worker -/
  | worker

/-- A view of the barriers. -/
abbrev BV := BarView Nat (Nat × Nat) Nat Nat

/-- A view with no slot. -/
def NoSlot (V : BV) : Prop := ∀ b s, V b s = none

/-- Main's view after creating `A`: both slots, at phase `0`. -/
def vA (a : Tid) : BV := fun b' s => if b' = a ∧ s < 2 then some (protoA, 0) else none

/-- Main's view once it passed slot `1`: slot `0`, at entry `e`. -/
def mv (a : Tid) (e : Nat) : BV := fun b' s => if b' = a ∧ s = 0 then some (protoA, e) else none

/-- The worker's view: slot `1`, at entry `e`. -/
def wv (a : Tid) (e : Nat) : BV := fun b' s => if b' = a ∧ s = 1 then some (protoA, e) else none

/-- What a thread knows at a control; no thread owns memory. Main: no slot, then both slots, then
its slot at phase `0`, then its slot pending at phase `0` (the entry `phases + 2`), then every
slot's phases over. The worker: its slot at phase `0`, then every slot's phases over. -/
def IvP : Role → BV → K → Prop
  | .main, V, .m0 => NoSlot V
  | .main, V, .m1 a => V = vA a
  | .main, V, .m2 a => V = mv a 0
  | .main, V, .m3 a => V = mv a 3
  | .main, V, .m4 => V.Idle
  | .worker, V, .w a _ => V = wv a 0
  | .worker, V, .w1 => V.Idle
  | _, _, _ => False

/-- The threads' assertions: `IvP`, owning nothing. -/
def Iv (_ : Tid) (x : Role) (_ : Perms Role) (V : BV) (c : K) : SA :=
  fun _ _ _ r => IvP x V c ∧ emp r

/-- The threads' postconditions: nothing owned. -/
def Po (_ : Tid) (_ : Role) (_ : Nat) : SA := fun _ _ _ => emp

/-- The waits for phase `0` of `A`: main's after its true test, the worker's after its arrival,
each one's slot moved on. -/
def WtP : Role → BV → Wait TM K Nat → Prop
  | .main, V, .bar (.phase a n .m4) => n = 0 ∧ V = mv a 1
  | .worker, V, .bar (.phase a n .w1) => n = 0 ∧ V = wv a 1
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

/-- **Main's view after the creation of `A`**: both slots, at phase `0` (`BarView.add`). -/
theorem add_A {V : BV} (hV : NoSlot V) (a : Tid) : V.add a protoA = vA a := by
  funext b' s
  by_cases hb : b' = a
  · subst hb
    have h1 : protoA.slots + protoA.rights = 2 := rfl
    have h2 : protoA.slots + 2 * protoA.rights = 2 := rfl
    have h3 : protoA.observers = 0 := rfl
    rcases (show s < 2 ∨ 2 ≤ s by omega) with h | h
    · simp [BarView.add, vA, h1, h]
    · have ha : ¬ s < 2 := by omega
      simp [BarView.add, vA, h1, h2, h3, ha]
  · simp [BarView.add, vA, hb, hV b' s]

/-- **The worker's slot, passed at its spawn**: part of main's view, which keeps slot `0`. -/
theorem pass_W (a : Tid) : (wv a 0).Sub (vA a) ∧ (vA a).without (wv a 0) = mv a 0 := by
  refine ⟨fun b' s y hy => ?_, ?_⟩
  · simp only [wv] at hy
    split at hy
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; simp [vA]
    · cases hy
  · funext b' s
    by_cases h1 : b' = a
    · subst h1
      rcases (show s = 0 ∨ s = 1 ∨ 2 ≤ s by omega) with rfl | rfl | h
      · simp [BarView.without, wv, vA, mv]
      · simp [BarView.without, wv, mv]
      · have h0 : s ≠ 0 := by omega
        have h1' : s ≠ 1 := by omega
        have h2' : ¬ s < 2 := by omega
        simp [BarView.without, wv, vA, mv, h0, h1', h2']
    · simp [BarView.without, wv, vA, mv, h1]

/-- Main's arrival without waiting leaves its slot pending at phase `0`. -/
theorem mv_pend (a : Tid) : (mv a 0).set a 0 (some (protoA, protoA.phases + 2 + 0)) = mv a 3 := by
  funext b' s
  by_cases h : b' = a ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := h; simp [BarView.set, mv]; rfl
  · simp only [BarView.set, h, ite_false]; unfold mv; rw [ite_eq_right h, ite_eq_right h]

/-- Main's true test moves its pending slot on. -/
theorem mv_arrive (a : Tid) : (mv a 3).arriveSet protoA a 0 0 = mv a 1 := by
  rw [BarView.arriveSet_eq_set rfl]
  funext b' s
  by_cases h : b' = a ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := h; simp [BarView.set, mv]
  · simp only [BarView.set, h, ite_false]; unfold mv; rw [ite_eq_right h, ite_eq_right h]

/-- The worker's arrival moves its slot on. -/
theorem wv_arrive (a : Tid) : (wv a 0).arriveSet protoA a 1 0 = wv a 1 := by
  rw [BarView.arriveSet_eq_set rfl]
  funext b' s
  by_cases h : b' = a ∧ s = 1
  · obtain ⟨rfl, rfl⟩ := h; simp [BarView.set, wv]
  · simp only [BarView.set, h, ite_false]; unfold wv; rw [ite_eq_right h, ite_eq_right h]

/-- Main's view after the phase has every slot's phases over. -/
theorem mv_idle (a : Tid) : (mv a 1).Idle := by
  intro b' s π n h
  unfold mv at h
  split at h
  · cases h; decide
  · cases h

/-- The worker's view after the phase has every slot's phases over. -/
theorem wv_idle (a : Tid) : (wv a 1).Idle := by
  intro b' s π n h
  unfold wv at h
  split at h
  · cases h; decide
  · cases h

/-- Main's level rule at its slot: it holds no other entry. -/
theorem mv_level (a : Tid) (e : Nat) : (mv a e).LevelOk a 0 (protoA.level 0) := by
  intro b' s' π' n' hne h _
  unfold mv at h
  split at h
  · rename_i he; exact absurd he hne
  · cases h

/-- The worker's level rule at its arrival: it holds no other entry. -/
theorem wv_level (a : Tid) : (wv a 0).LevelOk a 1 (protoA.level 0) := by
  intro b' s' π' n' hne h _
  unfold wv at h
  split at h
  · rename_i he; exact absurd he hne
  · cases h

/-! ## The steps -/

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (N : Nat) (i : Tid) (x : Role) (P : Perms Role) (V : BV) (c : K)
    (nx : Next TM TM K Nat) (hs : (prog N).step i c = pure nx)
    (h : ∀ o s hi r, Iv i x P V c o s hi r →
      barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i x P V nx o s hi r) :
    LTriple L ((prog N).step i c) (Iv i x P V c)
      (barNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) L i x P V) (QEk i)
      (fun _ => True) := by
  rw [hs]; exact tpure nx h

/-- **The specification** in the barrier logic, by its parts. -/
def specB (N : Nat) : BarSpec (prog N) Role where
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
      exact triple_pure N i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ =>
        ⟨trivial, fun a _ => ⟨protoA, rfl, rfl, add_A hV a, hr⟩⟩
    case main.m1 a =>
      -- the worker gets slot `1`
      exact triple_pure N i _ P V _ _ rfl fun _ _ _ r ⟨hV, hr⟩ n _ _ _ =>
        ⟨.worker, Perms.empty, wv a 0, Perms.empty_sub _,
          by rw [hV]; exact (pass_W a).1, r, Res.emp, join_emp r,
          ⟨by rw [hV]; exact (pass_W a).2, hr⟩, ⟨rfl, rfl⟩⟩
    case main.m2 a =>
      -- the arrival without waiting: the slot pending at phase `0`
      exact triple_pure N i _ P V _ _ rfl fun _ _ _ r ⟨hV, hr⟩ =>
        ⟨trivial, rfl, 0, protoA, 0, by rw [hV]; simp [mv], by decide, Nat.one_pos,
          fun h => absurd h (by decide), rfl,
          ⟨fun _ h => (by cases h), fun h => (by cases h), fun h => (by cases h),
            fun _ h0 => absurd h0 (Nat.lt_irrefl 0)⟩,
          BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
          Res.emp, r, (join_emp r).comm, rfl,
          ⟨by rw [hV, BarView.without_empty]; exact mv_pend a, hr⟩⟩
    case main.m3 a =>
      -- the test through the pending slot: false, it tests again; true, it waits for the phase
      exact triple_pure N i _ P V _ _ rfl fun _ _ _ r ⟨hV, hr⟩ =>
        ⟨trivial, .inl ⟨0, protoA, 0, by rw [hV]; simp [mv]; rfl, rfl, ⟨hV, hr⟩,
          ⟨⟨rfl, by rw [hV]; exact mv_arrive a⟩, hr⟩⟩⟩
    case main.m4 =>
      exact triple_pure N i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ => ⟨hV, hr⟩
    case worker.w a j =>
      cases j with
      | succ j =>
        -- a step of work
        exact triple_pure N i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ => ⟨trivial, hV, hr⟩
      | zero =>
        -- the arrival, which waits for the phase
        exact triple_pure N i _ P V _ _ rfl fun _ _ _ r ⟨hV, hr⟩ =>
          ⟨trivial, rfl, 1, protoA, 0, by rw [hV]; simp [wv], by decide, Nat.one_pos,
            fun h => absurd h (by decide), by rw [hV]; exact wv_level a, rfl, rfl,
            ⟨fun _ h => (by cases h), fun h => (by cases h), fun h => (by cases h),
              fun _ h0 => absurd h0 (Nat.lt_irrefl 0)⟩,
            BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
            Res.emp, r, (join_emp r).comm, rfl,
            ⟨⟨rfl, by rw [hV, BarView.without_empty]; exact wv_arrive a⟩, hr⟩⟩
    case worker.w1 =>
      exact triple_pure N i _ P V _ _ rfl fun _ _ _ _ ⟨hV, hr⟩ => ⟨hV, hr⟩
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
      | m4 =>
        obtain ⟨rfl, rfl⟩ := hw
        have hπ : π = protoA := by
          unfold mv at hv
          split at hv
          · cases hv; rfl
          · cases hv
        subst hπ
        exact ⟨mv_idle b, hd⟩
      | _ => exact hw.elim
    | worker =>
      cases c with
      | w1 =>
        obtain ⟨rfl, rfl⟩ := hw
        have hπ : π = protoA := by
          unfold wv at hv
          split at hv
          · cases hv; rfl
          · cases hv
        subst hπ
        exact ⟨wv_idle b, hd⟩
      | _ => exact hw.elim

/-- **The specification** in the barrier logic. -/
def spec (N : Nat) : BarPSpec (prog N) Role (specB N).carry := (specB N).toBarPSpec

/-! ## Every schedule: no fault -/

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, no barrier yet. -/
theorem start_inv (N : Nat) (po : POrc) :
    BarPInv (spec N) po (Ghost.start fun _ => .main) BarGhost.empty k₀ := by
  refine BarPInv.init (spec N) po .main mem₀_wf ?_
  show own (emp ∗ _) mem₀
  rw [emp_sep]
  exact own_mono (fun r h => ⟨fun _ _ => rfl, h⟩) (FVM.Tests.Core.Memory.Concrete.own_emp mem₀)

/-- **No barrier fault, `stuck` included**, in every interleaving. -/
theorem no_bar_fault (N : Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i b : Tid} {why : BarFail} (hr : Reach (prog N) po k₀ l k)
    (he : MoveFault (prog N) po k i l' (.bar b why) k') : False :=
  (spec N).no_bar_fault (start_inv N po) hr he

/-- **No join fault** in every interleaving. -/
theorem no_join_fault (N : Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i t : Tid} (hr : Reach (prog N) po k₀ l k) {why : JoinFail}
    (he : MoveFault (prog N) po k i l' (.join t why) k') : False :=
  (spec N).no_join_fault (start_inv N po) hr he

/-! ## The configurations before the phase completes -/

/-- Barrier `A`'s id: main's first creation. -/
abbrev a₀ : Tid := Tid.root.child 0

/-- The worker's id: main's second creation. -/
abbrev w₁ : Tid := Tid.root.child 1

/-- Barrier `A` as created, at phase `0`, no arrival yet. -/
def B0 : Bar := Bar.mk' a₀ 2 false false

/-- Barrier `A` once main has arrived. -/
def BM : Bar := { B0 with arrived := [(.root, { key := [] })] }

/-- Barrier `A` once the worker has arrived. -/
def BW : Bar := { B0 with arrived := [(w₁, { key := [] })] }

/-- Main's creation of `A`. -/
def newA : Status TM K Nat := .blocked (.bar (.new 2 false (fun a => .m1 a) false))

/-- Main's arrival at `A`, without waiting. -/
def arrM : Status TM K Nat := .blocked (.bar (.arrive a₀ [] (.m3 a₀) { wait := false }))

/-- Main's test of phase `0` of `A`. -/
def tstM : Status TM K Nat :=
  .blocked (.bar (.test a₀ (.phase 0) (fun t => if t then .m4 else .m3 a₀)))

/-- The worker's arrival at `A`. -/
def arrW : Status TM K Nat := .blocked (.bar (.arrive a₀ [] .w1))

/-- The worker waiting for phase `0` of `A`. -/
def waitW : Status TM K Nat := .blocked (.bar (.phase a₀ 0 .w1))

/-- A configuration once the worker is spawned: main at `sm`, the worker at `sw`, barrier `A` at
`B`. -/
def cfg (sm sw : Status TM K Nat) (B : Bar) : Cfg TM TM Nat K Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := sm, kids := 2 },
      { id := w₁, st := mem₀, status := sw }], bars := [B] }

/-- Main at the creation of `A`. -/
def N1 : Cfg TM TM Nat K Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := newA }] }

/-- Main about to spawn the worker. -/
def N2 : Cfg TM TM Nat K Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := .run (.m1 a₀), kids := 1 }],
    bars := [B0] }

/-- A move of thread `i` from `k` to `k'` without a fault. -/
def Goes (N : Nat) (po : POrc) (k : Cfg TM TM Nat K Nat) (i : Tid) (k' : Cfg TM TM Nat K Nat) :
    Prop :=
  ∃ l, move (prog N) po k i = some (.ret l (.ok (), k'))

section Moves
variable (N : Nat) (po : POrc)

/-- Main's creation of `A`. -/
theorem go0 : Goes N po k₀ .root N1 := ⟨_, rfl⟩
/-- Main's move at its creation request: `A` exists, at phase `0`. -/
theorem go1 : Goes N po N1 .root N2 := ⟨_, rfl⟩
/-- Main's spawn of the worker, with `N` steps of work. -/
theorem go2 : Goes N po N2 .root (cfg (.run (.m2 a₀)) (.run (.w a₀ N)) B0) := ⟨_, rfl⟩
/-- Main's step to its arrival. -/
theorem gm1 (sw : Status TM K Nat) (B : Bar) :
    Goes N po (cfg (.run (.m2 a₀)) sw B) .root (cfg arrM sw B) := ⟨_, rfl⟩
/-- **Main's arrival without waiting**: its slot pending, the phase not full. -/
theorem gm2 (sw : Status TM K Nat) :
    Goes N po (cfg arrM sw B0) .root (cfg (.run (.m3 a₀)) sw BM) := ⟨_, rfl⟩
/-- Main's step to its test. -/
theorem gm3 (sw : Status TM K Nat) :
    Goes N po (cfg (.run (.m3 a₀)) sw BM) .root (cfg tstM sw BM) := ⟨_, rfl⟩
/-- **Main's test before the phase completes**: false, it tests again. -/
theorem gm4 (sw : Status TM K Nat) :
    Goes N po (cfg tstM sw BM) .root (cfg (.run (.m3 a₀)) sw BM) := ⟨_, rfl⟩
/-- A step of the worker's work. -/
theorem gw1 (sm : Status TM K Nat) (B : Bar) (j : Nat) :
    Goes N po (cfg sm (.run (.w a₀ (j + 1))) B) w₁ (cfg sm (.run (.w a₀ j)) B) := ⟨_, rfl⟩
/-- The worker's step to its arrival. -/
theorem gw2 (sm : Status TM K Nat) (B : Bar) :
    Goes N po (cfg sm (.run (.w a₀ 0)) B) w₁ (cfg sm arrW B) := ⟨_, rfl⟩
/-- The worker's arrival before main's: it waits. -/
theorem gw3 (sm : Status TM K Nat) :
    Goes N po (cfg sm arrW B0) w₁ (cfg sm waitW BW) := ⟨_, rfl⟩

end Moves

/-- At the start, main alone can move. -/
theorem rd0 : k₀.readyList = [.root] := rfl
/-- At its creation request, main alone can move. -/
theorem rd1 : N1.readyList = [.root] := rfl
/-- Before the spawn, main alone can move. -/
theorem rd2 : N2.readyList = [.root] := rfl

/-- The worker before its arrival: working, or at its arrival request. -/
def Pre (sw : Status TM K Nat) : Prop := (∃ j, sw = .run (.w a₀ j)) ∨ sw = arrW

/-- Main before its arrival, once the worker is spawned. -/
def MPre (sm : Status TM K Nat) : Prop := sm = .run (.m2 a₀) ∨ sm = arrM

/-- Main once it has arrived, testing. -/
def MSpin (sm : Status TM K Nat) : Prop := sm = .run (.m3 a₀) ∨ sm = tstM

/-- Once the worker is spawned and before either has arrived, or main alone has, both threads can
move. -/
theorem rd3 {sm sw : Status TM K Nat} (B : Bar) (h1 : MPre sm ∨ MSpin sm) (h2 : Pre sw) :
    (cfg sm sw B).readyList = [.root, w₁] := by
  rcases h2 with ⟨j, rfl⟩ | rfl <;>
    rcases h1 with (rfl | rfl) | (rfl | rfl) <;> rfl

/-! ## Fair termination -/

/-- The bad ends: a stop with a thread not finished, or a fault. -/
abbrev bad (N : Nat) : Out TM TM TErr Nat K Nat → Prop := Out.Bad (fun _ => True) (prog N).poolKinds

/-- Every interleaving from `k` at `po` ends within some number of moves. -/
def Ends (N : Nat) (po : POrc) (k : Cfg TM TM Nat K Nat) : Prop :=
  ∃ n, allEnd? (prog N) po (bad N) n k = true

open Classical in
/-- The least number of moves within which every interleaving from `k` ends, `0` if none. -/
noncomputable def fuel (N : Nat) (po : POrc) (k : Cfg TM TM Nat K Nat) : Nat :=
  if h : Ends N po k then Classical.choose (exists_least h) else 0

section Fuel
variable {N : Nat} {po : POrc}

/-- The least number of moves: every interleaving ends within it, and within no fewer. -/
theorem fuel_spec {k : Cfg TM TM Nat K Nat} (h : Ends N po k) :
    allEnd? (prog N) po (bad N) (fuel N po k) k = true ∧
      ∀ j, j < fuel N po k → ¬ allEnd? (prog N) po (bad N) j k = true := by
  simp only [fuel, h, ↓reduceDIte]
  exact Classical.choose_spec (exists_least h)

/-- The least number of moves is at most any number within which every interleaving ends. -/
theorem fuel_le {k : Cfg TM TM Nat K Nat} {n : Nat}
    (h : allEnd? (prog N) po (bad N) n k = true) : fuel N po k ≤ n :=
  Nat.le_of_not_lt fun hlt => (fuel_spec ⟨n, h⟩).2 n hlt h

/-- The check after one move: a check within `n + 1` moves passes within `n` from where an ok move
leads. -/
theorem allEnd?_move {n : Nat} {k k' : Cfg TM TM Nat K Nat} {i : Tid} {l : List (Ev Nat Unit)}
    (h : allEnd? (prog N) po (bad N) (n + 1) k = true) (hi : i ∈ k.readyList)
    (hm : move (prog N) po k i = some (.ret l (.ok (), k'))) :
    allEnd? (prog N) po (bad N) n k' = true := by
  simp only [allEnd?, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 i hi
  rw [hm] at this
  exact this

/-- The check at a move that faults or diverges: the fault is not bad, and no move diverges. -/
theorem allEnd?_fault {n : Nat} {k : Cfg TM TM Nat K Nat} {i : Tid}
    (h : allEnd? (prog N) po (bad N) n k = true) (hi : i ∈ k.readyList) :
    (∀ l f k', move (prog N) po k i = some (.ret l (.error f, k')) →
      ¬ bad N (.error (i, f), k')) ∧ ∀ s, move (prog N) po k i ≠ some (.div s) := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [allEnd?, Bool.and_eq_true, List.all_eq_true] at h
    have := h.2 i hi
    refine ⟨fun l f k' hm => ?_, fun s hm => ?_⟩
    · rw [hm] at this; simpa using this
    · rw [hm] at this; cases this

/-- The check at a stop: the stop is not bad. -/
theorem allEnd?_stop {n : Nat} {k : Cfg TM TM Nat K Nat}
    (h : allEnd? (prog N) po (bad N) n k = true) (hr : k.readyList = []) :
    ¬ bad N (.ok (), k) := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [allEnd?, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    rw [hr] at h
    simpa using h.1

/-- An ok move from where every interleaving ends lowers the least number of moves. -/
theorem fuel_move {k k' : Cfg TM TM Nat K Nat} {i : Tid} {l : List (Ev Nat Unit)}
    (h : Ends N po k) (hi : i ∈ k.readyList)
    (hm : move (prog N) po k i = some (.ret l (.ok (), k'))) :
    Ends N po k' ∧ fuel N po k' < fuel N po k := by
  obtain ⟨hf, -⟩ := fuel_spec h
  cases e : fuel N po k with
  | zero => rw [e] at hf; cases hf
  | succ n =>
    rw [e] at hf
    have h' := allEnd?_move hf hi hm
    exact ⟨⟨n, h'⟩, Nat.lt_succ_of_le (fuel_le h')⟩

/-- The move a match of `go_end`'s form names. -/
theorem goes_of_match {k : Cfg TM TM Nat K Nat} {i : Tid} {n : Nat}
    (h : (match move (prog N) po k i with
      | some (.ret _ (.ok (), k')) => allEnd? (prog N) po (bad N) n k'
      | _ => false) = true) :
    ∃ k', Goes N po k i k' ∧ allEnd? (prog N) po (bad N) n k' = true := by
  split at h
  · next l k' hm => exact ⟨k', ⟨l, hm⟩, h⟩
  · cases h

end Fuel

/-- **The worker's arrival after main's completes the phase**: from where it leads, every
interleaving ends within `7` moves. -/
theorem go_end (N : Nat) (po : POrc) {sm : Status TM K Nat} (h : MSpin sm) :
    ∃ k', Goes N po (cfg sm arrW BM) w₁ k' ∧ allEnd? (prog N) po (bad N) 7 k' = true :=
  goes_of_match (by rcases h with rfl | rfl <;> rfl)

/-- The check one move back: where one thread alone can move, a check within `n` moves from where
its ok move leads passes within `n + 1`. -/
theorem allEnd?_one {N : Nat} {po : POrc} {n : Nat} {k k' : Cfg TM TM Nat K Nat} {i : Tid}
    {l : List (Ev Nat Unit)} (hr : k.readyList = [i])
    (hm : move (prog N) po k i = some (.ret l (.ok (), k')))
    (h : allEnd? (prog N) po (bad N) n k' = true) :
    allEnd? (prog N) po (bad N) (n + 1) k = true := by
  simp only [allEnd?, Bool.and_eq_true, List.all_eq_true]
  refine ⟨by rw [hr]; simp, fun j hj => ?_⟩
  rw [hr, List.mem_singleton] at hj
  subst hj
  rw [hm]
  exact h

/-- **Main's arrival after the worker's completes the phase**: from where it leads, every
interleaving ends within `7` moves. -/
theorem go_end' (N : Nat) (po : POrc) :
    ∃ k', Goes N po (cfg arrM waitW BW) .root k' ∧ allEnd? (prog N) po (bad N) 7 k' = true :=
  goes_of_match rfl

/-- **The worker waits, main has not arrived**: every interleaving ends within `9` moves, main's
arrival completing the phase. -/
theorem wait_ends (N : Nat) (po : POrc) {sm : Status TM K Nat} (h : MPre sm) :
    ∃ n, n < 12 ∧ allEnd? (prog N) po (bad N) n (cfg sm waitW BW) = true := by
  obtain ⟨k', ⟨l, hm⟩, he⟩ := go_end' N po
  have h8 : allEnd? (prog N) po (bad N) 8 (cfg arrM waitW BW) = true := allEnd?_one rfl hm he
  rcases h with rfl | rfl
  · obtain ⟨l', hm'⟩ := gm1 N po waitW BW
    exact ⟨9, by decide, allEnd?_one rfl hm' h8⟩
  · exact ⟨8, by decide, h8⟩

/-- The configurations where main spins: it has arrived, the worker has not. -/
def Spin (k : Cfg TM TM Nat K Nat) : Prop :=
  ∃ sm sw, MSpin sm ∧ Pre sw ∧ k = cfg sm sw BM

/-- The configurations where neither has arrived, the worker spawned. -/
def Both (k : Cfg TM TM Nat K Nat) : Prop :=
  ∃ sm sw, MPre sm ∧ Pre sw ∧ k = cfg sm sw B0

/-- The configurations before an arrival that waits or completes the phase. -/
def Early (k : Cfg TM TM Nat K Nat) : Prop := k = k₀ ∨ k = N1 ∨ k = N2 ∨ Both k ∨ Spin k

/-- **Main can spin**: from a configuration where it spins, no number of moves bounds every
interleaving. -/
theorem spin_not_ends (N : Nat) (po : POrc) {k : Cfg TM TM Nat K Nat} (h : Spin k) :
    ¬ Ends N po k := by
  obtain ⟨sm, sw, hsm, hsw, rfl⟩ := h
  rintro ⟨n, hn⟩
  have key : ∀ n, ¬ allEnd? (prog N) po (bad N) n (cfg (.run (.m3 a₀)) sw BM) = true ∧
      ¬ allEnd? (prog N) po (bad N) n (cfg tstM sw BM) = true := by
    intro n
    induction n with
    | zero => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | succ n ih =>
      have hr : (cfg (.run (.m3 a₀)) sw BM).readyList = [.root, w₁] := rd3 _ (.inr (.inl rfl)) hsw
      have hr' : (cfg tstM sw BM).readyList = [.root, w₁] := rd3 _ (.inr (.inr rfl)) hsw
      obtain ⟨l, hm⟩ := gm3 N po sw
      obtain ⟨l', hm'⟩ := gm4 N po sw
      exact ⟨fun h => ih.2 (allEnd?_move h (by rw [hr]; simp) hm),
        fun h => ih.1 (allEnd?_move h (by rw [hr']; simp) hm')⟩
  rcases hsm with rfl | rfl
  · exact (key n).1 hn
  · exact (key n).2 hn

/-- A configuration one ok move of a ready thread before `k'` is not one from which every
interleaving ends, if `k'` is not. -/
theorem not_ends_back {N : Nat} {po : POrc} {k k' : Cfg TM TM Nat K Nat} {i : Tid}
    (hi : i ∈ k.readyList) (hg : Goes N po k i k') (h' : ¬ Ends N po k') : ¬ Ends N po k :=
  fun ⟨n, hn⟩ => by
    obtain ⟨l, hm⟩ := hg
    cases n with
    | zero => cases hn
    | succ n => exact h' ⟨n, allEnd?_move hn hi hm⟩

/-- No configuration before an arrival that waits or completes the phase is one from which every
interleaving ends: main can arrive, then spin. -/
theorem early_not_ends (N : Nat) (po : POrc) {k : Cfg TM TM Nat K Nat} (h : Early k) :
    ¬ Ends N po k := by
  have hboth : ∀ sw, Pre sw → ¬ Ends N po (cfg (.run (.m2 a₀)) sw B0) ∧
      ¬ Ends N po (cfg arrM sw B0) := fun sw hsw => by
    have ha : ¬ Ends N po (cfg arrM sw B0) :=
      not_ends_back (by rw [rd3 _ (.inl (.inr rfl)) hsw]; simp) (gm2 N po sw)
        (spin_not_ends N po ⟨_, _, .inl rfl, hsw, rfl⟩)
    exact ⟨not_ends_back (by rw [rd3 _ (.inl (.inl rfl)) hsw]; simp) (gm1 N po sw B0) ha, ha⟩
  have h2 : ¬ Ends N po N2 := not_ends_back (by rw [rd2]; simp) (go2 N po)
    (hboth _ (.inl ⟨N, rfl⟩)).1
  have h1 : ¬ Ends N po N1 := not_ends_back (by rw [rd1]; simp) (go1 N po) h2
  rcases h with rfl | rfl | rfl | ⟨sm, sw, hsm, hsw, rfl⟩ | h
  · exact not_ends_back (by rw [rd0]; simp) (go0 N po) h1
  · exact h1
  · exact h2
  · rcases hsm with rfl | rfl
    · exact (hboth sw hsw).1
    · exact (hboth sw hsw).2
  · exact spin_not_ends N po h

/-- Main's moves left before its arrival, at its status. -/
def srank : Status TM K Nat → Nat
  | .run .m0 => 5
  | .blocked (.bar (.new _ _ _ _)) => 4
  | .run (.m1 _) => 3
  | .run (.m2 _) => 2
  | .blocked (.bar (.arrive _ _ _ _)) => 1
  | _ => 0

/-- The worker's moves left before its arrival, at its status: its steps of work, then the step
to its arrival, then the arrival. -/
def wsrank : Status TM K Nat → Nat
  | .run (.w _ j) => j + 2
  | .blocked (.bar (.arrive _ _ _ _)) => 1
  | _ => 0

/-- Main's distance. -/
def mrank (k : Cfg TM TM Nat K Nat) : Nat :=
  match k.get .root with
  | some th => srank th.status
  | none => 0

/-- The worker's distance. -/
def wrank (k : Cfg TM TM Nat K Nat) : Nat :=
  match k.get w₁ with
  | some th => wsrank th.status
  | none => 0

/-- **The distance** of a thread: main's or the worker's moves left before its arrival. -/
def d (k : Cfg TM TM Nat K Nat) (h : Tid) : Nat := if h = .root then mrank k else wrank k

/-- The arrivals left at `A`. -/
def left (k : Cfg TM TM Nat K Nat) : Nat :=
  match k.bars with
  | [B] => 2 - B.arrived.length
  | _ => 2

theorem d_root (sm sw : Status TM K Nat) (B : Bar) : d (cfg sm sw B) .root = srank sm := rfl
theorem d_w (sm sw : Status TM K Nat) (B : Bar) : d (cfg sm sw B) w₁ = wsrank sw := rfl
theorem left_cfg (sm sw : Status TM K Nat) (B : Bar) :
    left (cfg sm sw B) = 2 - B.arrived.length := rfl

open Classical in
/-- **The measure**: the least number of moves within which every interleaving ends, where there
is one; before, the arrivals left above every such number. -/
noncomputable def ν (N : Nat) (po : POrc) (k : Cfg TM TM Nat K Nat) : Nat :=
  if Ends N po k then fuel N po k else left k + 12

/-- What a move from a configuration before an arrival that waits or completes the phase does: it
leads to such a configuration, the arrivals left not raised; the mover's distance, where positive,
falls and stays positive, or the arrivals left fall; and the other thread, if ready, stays ready at
the same distance. Or it is an arrival that waits or completes the phase, after which every
interleaving ends within fewer than `12` moves. -/
def EarlyStep (k : Cfg TM TM Nat K Nat) (i : Tid) (k' : Cfg TM TM Nat K Nat) (N : Nat)
    (po : POrc) : Prop :=
  (Early k' ∧ left k' ≤ left k ∧
      (0 < d k i → left k' < left k ∨ (0 < d k' i ∧ d k' i < d k i ∧ i ∈ k'.readyList)) ∧
      ∀ h, h ≠ i → h ∈ k.readyList → d k' h = d k h ∧ h ∈ k'.readyList) ∨
    ∃ n, n < 12 ∧ allEnd? (prog N) po (bad N) n k' = true

/-- The ready threads of a configuration once the worker is spawned, before its arrival. -/
theorem mem_rd3 {sm sw : Status TM K Nat} {B : Bar} (h1 : MPre sm ∨ MSpin sm) (h2 : Pre sw)
    {h : Tid} (hh : h ∈ (cfg sm sw B).readyList) : h = .root ∨ h = w₁ := by
  rw [rd3 B h1 h2] at hh
  simpa using hh

theorem w₁_ne_root : w₁ ≠ Tid.root := by decide

/-- The worker's distance before its arrival is positive. -/
theorem wrank_pos {sm sw : Status TM K Nat} {B : Bar} (h : Pre sw) : 0 < d (cfg sm sw B) w₁ := by
  rw [d_w]
  rcases h with ⟨j, rfl⟩ | rfl
  · show 0 < j + 2; omega
  · decide

/-- **Every move from a configuration before an arrival that waits or completes the phase**,
without a fault. -/
theorem early_go (N : Nat) (po : POrc) {k : Cfg TM TM Nat K Nat} (h : Early k) {i : Tid}
    (hi : i ∈ k.readyList) : ∃ k', Goes N po k i k' ∧ EarlyStep k i k' N po := by
  rcases h with rfl | rfl | rfl | ⟨sm, sw, hsm, hsw, rfl⟩ | ⟨sm, sw, hsm, hsw, rfl⟩
  · rw [rd0, List.mem_singleton] at hi; subst hi
    refine ⟨_, go0 N po, .inl ⟨.inr (.inl rfl), Nat.le_refl _, fun _ => .inr ⟨by decide,
      by decide, by rw [rd1]; simp⟩, fun h hne hh => ?_⟩⟩
    rw [rd0, List.mem_singleton] at hh; exact absurd hh hne
  · rw [rd1, List.mem_singleton] at hi; subst hi
    refine ⟨_, go1 N po, .inl ⟨.inr (.inr (.inl rfl)), Nat.le_refl _, fun _ => .inr ⟨by decide,
      by decide, by rw [rd2]; simp⟩, fun h hne hh => ?_⟩⟩
    rw [rd1, List.mem_singleton] at hh; exact absurd hh hne
  · rw [rd2, List.mem_singleton] at hi; subst hi
    refine ⟨_, go2 N po, .inl ⟨.inr (.inr (.inr (.inl ⟨_, _, .inl rfl, .inl ⟨N, rfl⟩, rfl⟩))),
      Nat.le_refl _, fun _ => .inr ⟨by rw [d_root]; decide, by rw [d_root]; decide,
        by rw [rd3 _ (.inl (.inl rfl)) (.inl ⟨N, rfl⟩)]; simp⟩, fun h hne hh => ?_⟩⟩
    rw [rd2, List.mem_singleton] at hh; exact absurd hh hne
  · -- neither has arrived
    rcases mem_rd3 (.inl hsm) hsw hi with rfl | rfl
    · rcases hsm with rfl | rfl
      · -- main's step to its arrival
        refine ⟨_, gm1 N po sw B0, .inl ⟨.inr (.inr (.inr (.inl ⟨_, _, .inr rfl, hsw, rfl⟩))),
          Nat.le_refl _, fun _ => .inr ⟨by rw [d_root]; decide, by rw [d_root, d_root]; decide,
            by rw [rd3 _ (.inl (.inr rfl)) hsw]; simp⟩, fun h hne hh => ?_⟩⟩
        rcases mem_rd3 (.inl (.inl rfl)) hsw hh with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨rfl, by rw [rd3 _ (.inl (.inr rfl)) hsw]; simp⟩
      · -- main's arrival: main spins
        refine ⟨_, gm2 N po sw, .inl ⟨.inr (.inr (.inr (.inr ⟨_, _, .inl rfl, hsw, rfl⟩))),
          by rw [left_cfg, left_cfg]; decide, fun _ => .inl (by rw [left_cfg, left_cfg]; decide),
          fun h hne hh => ?_⟩⟩
        rcases mem_rd3 (.inl (.inr rfl)) hsw hh with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨rfl, by rw [rd3 _ (.inr (.inl rfl)) hsw]; simp⟩
    · rcases hsw with ⟨j, rfl⟩ | rfl
      · cases j with
        | succ j =>
          -- a step of work
          refine ⟨_, gw1 N po sm B0 j, .inl ⟨.inr (.inr (.inr (.inl
            ⟨_, _, hsm, .inl ⟨j, rfl⟩, rfl⟩))), Nat.le_refl _, fun _ => .inr ⟨by
              rw [d_w]; show 0 < j + 2; omega, by rw [d_w, d_w]; show j + 2 < j + 1 + 2; omega,
              by rw [rd3 _ (.inl hsm) (.inl ⟨j, rfl⟩)]; simp⟩, fun h hne hh => ?_⟩⟩
          rcases mem_rd3 (.inl hsm) (.inl ⟨_, rfl⟩) hh with rfl | rfl
          · exact ⟨rfl, by rw [rd3 _ (.inl hsm) (.inl ⟨j, rfl⟩)]; simp⟩
          · exact absurd rfl hne
        | zero =>
          -- the worker's step to its arrival
          refine ⟨_, gw2 N po sm B0, .inl ⟨.inr (.inr (.inr (.inl
            ⟨_, _, hsm, .inr rfl, rfl⟩))), Nat.le_refl _, fun _ => .inr ⟨by rw [d_w]; decide,
              by rw [d_w, d_w]; decide, by rw [rd3 _ (.inl hsm) (.inr rfl)]; simp⟩, fun h hne hh => ?_⟩⟩
          rcases mem_rd3 (.inl hsm) (.inl ⟨_, rfl⟩) hh with rfl | rfl
          · exact ⟨rfl, by rw [rd3 _ (.inl hsm) (.inr rfl)]; simp⟩
          · exact absurd rfl hne
      · -- the worker's arrival, before main's: it waits, and every interleaving ends
        exact ⟨_, gw3 N po sm, .inr (wait_ends N po hsm)⟩
  · -- main spins
    rcases mem_rd3 (.inr hsm) hsw hi with rfl | rfl
    · rcases hsm with rfl | rfl
      · refine ⟨_, gm3 N po sw, .inl ⟨.inr (.inr (.inr (.inr ⟨_, _, .inr rfl, hsw, rfl⟩))),
          Nat.le_refl _, fun h => absurd h (by rw [d_root]; decide), fun h hne hh => ?_⟩⟩
        rcases mem_rd3 (.inr (.inl rfl)) hsw hh with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨rfl, by rw [rd3 _ (.inr (.inr rfl)) hsw]; simp⟩
      · refine ⟨_, gm4 N po sw, .inl ⟨.inr (.inr (.inr (.inr ⟨_, _, .inl rfl, hsw, rfl⟩))),
          Nat.le_refl _, fun h => absurd h (by rw [d_root]; decide), fun h hne hh => ?_⟩⟩
        rcases mem_rd3 (.inr (.inr rfl)) hsw hh with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨rfl, by rw [rd3 _ (.inr (.inl rfl)) hsw]; simp⟩
    · rcases hsw with ⟨j, rfl⟩ | rfl
      · cases j with
        | succ j =>
          refine ⟨_, gw1 N po sm BM j, .inl ⟨.inr (.inr (.inr (.inr
            ⟨_, _, hsm, .inl ⟨j, rfl⟩, rfl⟩))), Nat.le_refl _, fun _ => .inr ⟨by
              rw [d_w]; show 0 < j + 2; omega, by rw [d_w, d_w]; show j + 2 < j + 1 + 2; omega,
              by rw [rd3 _ (.inr hsm) (.inl ⟨j, rfl⟩)]; simp⟩, fun h hne hh => ?_⟩⟩
          rcases mem_rd3 (.inr hsm) (.inl ⟨_, rfl⟩) hh with rfl | rfl
          · exact ⟨rfl, by rw [rd3 _ (.inr hsm) (.inl ⟨j, rfl⟩)]; simp⟩
          · exact absurd rfl hne
        | zero =>
          refine ⟨_, gw2 N po sm BM, .inl ⟨.inr (.inr (.inr (.inr
            ⟨_, _, hsm, .inr rfl, rfl⟩))), Nat.le_refl _, fun _ => .inr ⟨by rw [d_w]; decide,
              by rw [d_w, d_w]; decide, by rw [rd3 _ (.inr hsm) (.inr rfl)]; simp⟩, fun h hne hh => ?_⟩⟩
          rcases mem_rd3 (.inr hsm) (.inl ⟨_, rfl⟩) hh with rfl | rfl
          · exact ⟨rfl, by rw [rd3 _ (.inr hsm) (.inr rfl)]; simp⟩
          · exact absurd rfl hne
      · -- the worker's arrival completes the phase
        obtain ⟨k', hg, he⟩ := go_end N po hsm
        exact ⟨k', hg, .inr ⟨7, by decide, he⟩⟩

/-- A configuration before an arrival that waits or completes the phase has a thread that can
move. -/
theorem early_ready {k : Cfg TM TM Nat K Nat} (h : Early k) : Tid.root ∈ k.readyList := by
  rcases h with rfl | rfl | rfl | ⟨sm, sw, hsm, hsw, rfl⟩ | ⟨sm, sw, hsm, hsw, rfl⟩
  · rw [rd0]; simp
  · rw [rd1]; simp
  · rw [rd2]; simp
  · rw [rd3 _ (.inl hsm) hsw]; simp
  · rw [rd3 _ (.inr hsm) hsw]; simp

/-! ## A helper exists, by progress at the levels -/

/-- **The specification in the combined logic**: the barrier one, its threads holding no
rendezvous slot (`BarSpec.toSyncSpec`). -/
def sspec (N : Nat) : SyncSpec (prog N) Role := (specB N).toSyncSpec

/-- The invariant at the start, in the combined logic. -/
theorem sstart (N : Nat) (po : POrc) : PInv (sspec N).toSyncPSpec po
    ((Ghost.start fun _ => .main, BarGhost.empty, RdvGhost.empty, fun _ => 0) :
      SyncG Role Nat (Nat × Nat) Nat Nat) k₀ := by
  refine SyncSpec.init (sspec N) po .main mem₀_wf ?_
  show own (emp ∗ _) mem₀
  rw [emp_sep]
  exact own_mono (fun r h => ⟨rfl, fun _ _ => rfl, h⟩)
    (FVM.Tests.Core.Memory.Concrete.own_emp mem₀)

/-- **Main's view where it spins**, from its assertion: its slot pending at phase `0`, and no
rendezvous slot. -/
theorem main_view {N : Nat} {po : POrc} {g₀ : Ghost Role} {bg : BarGhost Nat (Nat × Nat) Nat Nat}
    {rg : RdvGhost Nat (Nat × Nat) Nat Nat} {kd : Tid → Nat} {sm sw : Status TM K Nat}
    (hk : PInv (sspec N).toSyncPSpec po (g₀, bg, rg, kd) (cfg sm sw BM)) (hsm : MSpin sm) :
    bg.view .root = mv a₀ 3 ∧ rg.view .root = RdvView.empty := by
  obtain ⟨-, -, hok, hown, hids⟩ := hk
  have hth : (cfg sm sw BM).get .root =
      some { id := .root, st := mem₀, status := sm, kids := 2 } := rfl
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hids.nodup, threadAssn_of hth rfl] at hown
  have hmv := SyncOkAll.bar_mview hok
  refine own_elim hown fun _ hr => sep_elim_right hr fun _ hb => sep_elim_left hb
    fun _ ha => sep_elim_left ha fun _ h => ?_
  have key : rg.view .root = RdvView.empty ∧ IvP (g₀.ix .root) (bg.mview .root) (.m3 a₀) := by
    rcases hsm with rfl | rfl
    · exact ⟨h.1, h.2.1⟩
    · rcases h with ⟨_, _, _, _, _, hI, _⟩ | ⟨_, _, _, _, hI, _⟩ |
          ⟨_, _, _, _, _, _, _, _, hI, _⟩ <;>
        exact ⟨hI.1, hI.2.1⟩
  obtain ⟨hU, hI⟩ := key
  rw [hmv] at hI
  refine ⟨?_, hU⟩
  generalize g₀.ix .root = x at hI
  cases x
  · exact hI
  · exact hI.elim

/-- **No thread waits on a condition**, by its assertion. -/
theorem no_cond {N : Nat} {po : POrc} {g : SyncG Role Nat (Nat × Nat) Nat Nat}
    {k : Cfg TM TM Nat K Nat} (hk : PInv (sspec N).toSyncPSpec po g k) :
    ∀ u th q c, k.get u = some th → th.status ≠ .blocked (.cond q c) := by
  intro u th q c hth hst
  obtain ⟨-, hjd, -, hown, hids⟩ := hk
  have hj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hids.nodup, threadAssn_of hth hj, hst] at hown
  refine own_elim hown fun _ hr => sep_elim_right hr fun _ hb => sep_elim_left hb
    fun _ ha => sep_elim_left ha fun _ h => ?_
  have hw := h.2.1
  generalize (syncGhost Role (sspec N).carry (sspec N).rcarry).ix g u = x at hw
  cases x <;> exact hw.elim

/-- **Main spins once it has arrived** (`SpinsAt.of_pend`): its view holds its slot pending at
phase `0`, which has not completed, and nothing else; it waits for no phase and no meeting, and
holds no rendezvous slot. -/
theorem main_spins {N : Nat} {po : POrc} {g : SyncG Role Nat (Nat × Nat) Nat Nat}
    {k : Cfg TM TM Nat K Nat} (hk : PInv (sspec N).toSyncPSpec po g k) (hs : Spin k) :
    SpinsAt g.2.1 g.2.2.1 k .root a₀ 0 := by
  obtain ⟨g₀, bg, rg, kd⟩ := g
  obtain ⟨sm, sw, hsm, -, rfl⟩ := hs
  obtain ⟨hV, hU⟩ := main_view hk hsm
  have hok := hk.2.2.1
  refine SpinsAt.of_pend (s := 0) (π := protoA) (o := BM) hok.2.1 rfl (Nat.lt_irrefl 0)
    (by rw [hV]; simp [mv]; rfl) (by decide) (by rw [hV]; exact mv_level a₀ 3)
    (by rcases hsm with rfl | rfl <;> rfl) (by rcases hsm with rfl | rfl <;> rfl) ?_
  intro r t' p π' hs hp
  change rg.slot r t' = _ at hs
  change rg.protocol r = _ at hp
  have := congrFun (congrFun hU r) t'
  simp [RdvGhost.view, hp, hs, RSlot.who, RdvView.empty] at this

/-- The invariant: a configuration reached from the start, before an arrival that waits or
completes the phase, or one from which every interleaving ends. -/
def Inv (N : Nat) (po : POrc) (k : Cfg TM TM Nat K Nat) : Prop :=
  (∃ l, Reach (prog N) po k₀ l k) ∧ (Early k ∨ Ends N po k)

/-- **The helpers**: a thread ready to move whose distance is positive (it has not arrived), or any
thread ready to move once every interleaving ends. -/
def Helper (N : Nat) (po : POrc) (k : Cfg TM TM Nat K Nat) (h : Tid) : Prop :=
  h ∈ k.readyList ∧ (Ends N po k ∨ 0 < d k h)

/-- **A helper exists wherever a thread can move**, by progress at the levels: some thread ready to
move does not spin (`exists_ready_not_spinning`), and main spins once it has arrived
(`main_spins`), so that thread has not arrived. -/
theorem helper_exists {N : Nat} {po : POrc} {k : Cfg TM TM Nat K Nat} (hk : Inv N po k)
    (hr : k.readyList ≠ []) : ∃ h, Helper N po k h := by
  obtain ⟨⟨l, hrch⟩, he | hE⟩ := hk
  · obtain ⟨g, hg, -⟩ := adequacy (sspec N).toSyncPSpec (sstart N po) hrch
    have hok := hg.2.2.1
    obtain ⟨u, hu, hns⟩ :=
      exists_ready_not_spinning hok.2.1 hok.2.2.1 hok.2.2.2.2.1 (no_cond hg) hr
    refine ⟨u, hu, .inr ?_⟩
    rcases he with rfl | rfl | rfl | ⟨sm, sw, hsm, hsw, rfl⟩ | ⟨sm, sw, hsm, hsw, rfl⟩
    · rw [rd0, List.mem_singleton] at hu; subst hu; decide
    · rw [rd1, List.mem_singleton] at hu; subst hu; decide
    · rw [rd2, List.mem_singleton] at hu; subst hu; decide
    · rcases mem_rd3 (.inl hsm) hsw hu with rfl | rfl
      · rcases hsm with rfl | rfl <;> (rw [d_root]; decide)
      · exact wrank_pos hsw
    · rcases mem_rd3 (.inr hsm) hsw hu with rfl | rfl
      · exact absurd (main_spins hg ⟨sm, sw, hsm, hsw, rfl⟩) (hns a₀ 0)
      · exact wrank_pos hsw
  · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hr
    exact ⟨u, hu, .inl hE⟩

/-- **Fair termination**, for every amount of work `N`: the program terminates at every schedule
weakly fair to every thread, with no bad end (`fairEnd_of_helper`). The distance is the helper's
moves left before its arrival: main's until it arrives, the worker's after, while main spins. -/
theorem spin_fair (N : Nat) : PoolTerminatesFair Criterion.all (prog N) (bad N) k₀ := by
  intro po hf
  refine fairEnd_of_helper (Inv N po) (ν N po) (Helper N po) d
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
    have hrch' : Reach (prog N) po k₀ (l₀ ++ l) k' := .tail hrch hm
    rcases hk with he | hE
    · obtain ⟨k'', ⟨l', hm'⟩, hs⟩ := early_go N po he hi
      rw [hm'] at hm; cases hm
      have hne := early_not_ends N po he
      rcases hs with ⟨he', hle, -, -⟩ | hE'
      · refine ⟨⟨⟨_, hrch'⟩, .inl he'⟩, ?_⟩
        simp only [ν, hne, early_not_ends N po he', ↓reduceIte]
        omega
      · obtain ⟨n, hn, hE'⟩ := hE'
        refine ⟨⟨⟨_, hrch'⟩, .inr ⟨n, hE'⟩⟩, ?_⟩
        simp only [ν, hne, show Ends N po k' from ⟨n, hE'⟩, ↓reduceIte]
        have := fuel_le hE'; omega
    · obtain ⟨hE', hlt⟩ := fuel_move hE hi hm
      refine ⟨⟨⟨_, hrch'⟩, .inr hE'⟩, ?_⟩
      simp only [ν, hE, hE', ↓reduceIte]; omega
  · -- a fault is not bad
    rcases hk.2 with he | ⟨n, hn⟩
    · obtain ⟨k'', ⟨l', hm'⟩, -⟩ := early_go N po he hi
      rw [hm'] at hm; cases hm
    · exact (allEnd?_fault hn hi).1 l f k' hm
  · -- no move diverges
    rcases hk.2 with he | ⟨n, hn⟩
    · obtain ⟨k'', ⟨l', hm'⟩, -⟩ := early_go N po he hi
      rw [hm']; intro h; cases h
    · exact (allEnd?_fault hn hi).2 s
  · -- a helper can move
    exact (List.mem_filter.mp hh.1).2
  · -- a helper's move lowers the measure, or keeps it and lowers the helper's distance
    rcases hk.2 with he | hE
    · obtain ⟨k'', ⟨l', hm'⟩, hs⟩ := early_go N po he hi
      rw [hm'] at hm; cases hm
      have hne := early_not_ends N po he
      have hd : 0 < d k h := hh.2.resolve_left hne
      rcases hs with ⟨he', -, hself, -⟩ | hE'
      · rcases hself hd with hlt | ⟨hd', hlt, hi'⟩
        · left
          simp only [ν, hne, early_not_ends N po he', ↓reduceIte]
          omega
        · right
          exact ⟨⟨hi', .inr hd'⟩, hlt⟩
      · left
        obtain ⟨n, hn, hE'⟩ := hE'
        simp only [ν, hne, show Ends N po k' from ⟨n, hE'⟩, ↓reduceIte]
        have := fuel_le hE'; omega
    · obtain ⟨hE', hlt⟩ := fuel_move hE hi hm
      left
      simp only [ν, hE, hE', ↓reduceIte]; exact hlt
  · -- another thread's move that keeps the measure keeps the helper, at no greater distance
    rcases hk.2 with he | hE
    · obtain ⟨k'', ⟨l', hm'⟩, hs⟩ := early_go N po he hi
      rw [hm'] at hm; cases hm
      have hne := early_not_ends N po he
      have hd : 0 < d k h := hh.2.resolve_left hne
      rcases hs with ⟨-, -, -, hoth⟩ | hE'
      · obtain ⟨hdeq, hh'⟩ := hoth h (Ne.symm hih) hh.1
        exact ⟨⟨hh', .inr (hdeq ▸ hd)⟩, Nat.le_of_eq hdeq⟩
      · obtain ⟨n, hn, hE'⟩ := hE'
        simp only [ν, hne, show Ends N po k' from ⟨n, hE'⟩, ↓reduceIte] at hν
        have := fuel_le hE'; omega
    · obtain ⟨hE', hlt⟩ := fuel_move hE hi hm
      simp only [ν, hE, hE', ↓reduceIte] at hν; omega

end FVM.Tests.Concurrency.PoolLogic.SpinWork
