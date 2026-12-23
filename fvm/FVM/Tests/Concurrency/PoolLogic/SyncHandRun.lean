import FVM.Tests.Concurrency.PoolLogic.SyncRule
import FVM.Tests.Concurrency.PoolLogic.SyncHand
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Spec

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.SyncRule.Hand`: a program that hands over a join

A toy program of pure steps, proved with the combined logic by its parts at hand-overs
(`SyncSpec prog Role (some es)`, over `SyncHand`'s roles and hand-overs: `A` hands over `B`'s join
permission, the others nothing) under every schedule. It is the use of the hand-over through a
program that `SyncHand`, which follows the ghost state on data, lacks.

* **the root** spawns `A` (its child `0`), passing it nothing, then joins `A`; with `A`'s result,
  `1`, it joins `B`, and finishes with the sum of both results;
* **`A`** spawns `B` (its child `0`), passing it nothing, and **finishes holding `B`'s join
  permission**, which its index hands over (`hands_end`);
* **`B`** finishes with `2`.

The root never holds `B`'s permission before it joins `A`: it receives it from `A` at that join
(`syncJoined` in the specification's `join`), so its join of `B` is the hand-over's use. Without
the hand-over `A`'s permission to join `B` is lost when `A` finishes, and nobody may join `B`.

Proved under every schedule: the invariant at the start (`SyncSpec.init`); no join fault, the join
of `B` included (`no_join_fault`); no barrier or rendezvous fault (`no_bar_fault`, through
`SyncPSpec.no_bar_fault` at `some es`); the root, once finished, ends with `3`, `A`'s `1` and `B`'s
`2` (`root_result`). The program is also run under a few schedules (`outs`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.SyncHandRun

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L SA QEk mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf S0 withS_S0 join_emp NoSlot idle_of_noSlot outs)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (BW BNone)
open FVM.Tests.Concurrency.PoolLogic.SyncHand (Role aId bId es)

/-! ## The program -/

/-- The controls: the root spawns `A` (`r0`), joins `A` (`r1`), joins `B` holding `A`'s result `y`
(`r2 y`), finishes with `w` (`r3 w`); `A` spawns `B` (`a0`), then finishes (`a1`); `B` finishes
(`b0`). -/
inductive K where
  /-- the root spawns `A` -/
  | r0
  /-- the root joins `A` -/
  | r1
  /-- the root joins `B`, holding `A`'s result `y` -/
  | r2 (y : Nat)
  /-- the root finishes with `w` -/
  | r3 (w : Nat)
  /-- `A` spawns `B` -/
  | a0
  /-- `A` finishes, holding `B`'s join permission -/
  | a1
  /-- `B` finishes -/
  | b0

/-- **What a step at a control ends in**: the root spawns `A`, joins it, joins `B` and finishes
with the sum of their results; `A` spawns `B` and finishes with `1`; `B` finishes with `2`. -/
def nxOf : K → Next TM TM K Nat
  | .r0 => .spawn .a0 mem₀ fun _ => .r1
  | .r1 => .block (.join aId fun y => .r2 y)
  | .r2 y => .block (.join bId fun z => .r3 (y + z))
  | .r3 w => .done w
  | .a0 => .spawn .b0 mem₀ fun _ => .a1
  | .a1 => .done 1
  | .b0 => .done 2

/-- The program: pure steps. -/
def prog : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun _ c => pure (nxOf c), kind := TErr.kind }

/-! ## The specification -/

/-- A thread's view at the combined component, over the roles: permissions, barrier slots,
rendezvous slots, count of creations. -/
abbrev SV := SyncV Role Nat (Nat × Nat) Nat Nat

/-- A barrier view with no slot has every slot's phases over. -/
theorem bnone_idle {W : BW} (h : BNone W) : W.Idle := fun b s _ _ h' => by
  rw [h b s] at h'; cases h'

/-- A spawn that passes no rendezvous slot leaves the parent's rendezvous view as it was. -/
theorem rdv_without_empty (W : RdvView Nat (Nat × Nat) Nat Nat) : W.without RdvView.empty = W := by
  funext r t; simp [RdvView.without, RdvView.empty]

/-- The result a thread of each role ends with: the root `3`, `A` `1`, `B` `2`. -/
def resOf : Role → Nat
  | .root => 3
  | .a => 1
  | .b => 2

/-- What thread `i` of role `x` knows at a control, with view `V`; no thread holds a slot of either
kind. The root before spawning `A`: it is the root, at count `0`, without `B`'s permission; before
joining `A`: it holds `A`'s permission and not `B`'s; before joining `B`: `A`'s result is `1` and it
holds `B`'s permission, which the join of `A` handed it; at the end: its result is `3`. `A` before
spawning `B`: it is `A`, at count `0`; before finishing: it holds `B`'s permission. -/
def IvP (i : Tid) (x : Role) (V : SV) : K → Prop
  | .r0 => i = Tid.root ∧ x = .root ∧ V.2.2.2 = 0 ∧ V.1 bId = none ∧ BNone V.2.1 ∧
      NoSlot V.2.2.1
  | .r1 => x = .root ∧ V.1 aId = some .a ∧ V.1 bId = none ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .r2 y => x = .root ∧ y = 1 ∧ V.1 bId = some .b ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .r3 w => x = .root ∧ w = 3 ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .a0 => i = aId ∧ x = .a ∧ V.2.2.2 = 0 ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .a1 => x = .a ∧ V.1 bId = some .b ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .b0 => x = .b ∧ BNone V.2.1 ∧ NoSlot V.2.2.1

/-- The root waits to join `A`, holding `A`'s permission and not `B`'s, to resume at the join of
`B` with `A`'s result; or to join `B`, holding `B`'s permission, to resume at its end with `1` plus
`B`'s result. -/
def WtP (x : Role) (V : SV) : Wait TM K Nat → Prop
  | .join t f => x = .root ∧ BNone V.2.1 ∧ NoSlot V.2.2.1 ∧
      ((t = aId ∧ V.1 aId = some .a ∧ V.1 bId = none ∧ ∀ y, f y = .r2 y) ∨
        (t = bId ∧ V.1 bId = some .b ∧ ∀ z, f z = .r3 (1 + z)))
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (i : Tid) (x : Role) (V : SV) (c : K) : SA := fun _ _ _ => pf (IvP i x V c)

/-- A thread of role `x` finishes with `resOf x`. -/
def Po (_ : Tid) (x : Role) (y : Nat) : SA := fun _ _ _ => pf (y = resOf x)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (_ : Tid) (x : Role) (V : SV) (w : Wait TM K Nat) : SA := fun _ _ _ => pf (WtP x V w)

/-- The postcondition of a step, at the combined component with nothing carried. -/
abbrev NB (i : Tid) (x : Role) (V : SV) : Next TM TM K Nat → SA :=
  syncNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) (fun _ _ _ _ W => W = BarView.empty)
    L i x V

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (i : Tid) (x : Role) (V : SV) (c : K)
    (h : ∀ o s hi r, Iv i x V c o s hi r → NB i x V (nxOf c) o s hi r) :
    LTriple L (prog.step i c) (Iv i x V c) (NB i x V) (QEk i) (fun _ => True) :=
  (LTriple.pure (Q := NB i x V) (nxOf c)).conseq h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **Every step of the program** ends as its assertion says: the spawns (of `A`, then of `B`,
each passed nothing, the parent keeping the right to join the child), the joins (holding the
permission, every slot over), the ends. -/
theorem nx_ok (i : Tid) (x : Role) (V : SV) (c : K) (o : Orc) (s : TM) (hi : List Nat)
    (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv i x V c o s hi a) : NB i x V (nxOf c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | r0 =>
    obtain ⟨rfl, rfl, hc, hb, hB, hN⟩ := hp
    intro _ _
    have hct : Tid.root.child V.2.2.2 = aId := by rw [hc]; rfl
    rw [hct]
    exact ⟨.a, Perms.empty, BarView.empty, RdvView.empty, Perms.empty_sub _,
      BarView.empty_sub _, RdvView.empty_sub _, a, Res.emp, join_emp a,
      ⟨⟨rfl, Perms.add_self (V.1.without Perms.empty) aId .a,
        by simp [Perms.add, show bId ≠ aId by decide, hb],
        by rw [BarView.without_empty]; exact hB, by rw [rdv_without_empty]; exact hN⟩, ha⟩,
      ⟨⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩
  | r1 =>
    obtain ⟨rfl, hA, hb, hB, hN⟩ := hp
    exact ⟨⟨bnone_idle hB, idle_of_noSlot hN⟩, ⟨_, hA⟩,
      ⟨rfl, hB, hN, .inl ⟨rfl, hA, hb, fun _ => rfl⟩⟩, ha⟩
  | r2 y =>
    obtain ⟨rfl, rfl, hb, hB, hN⟩ := hp
    exact ⟨⟨bnone_idle hB, idle_of_noSlot hN⟩, ⟨_, hb⟩,
      ⟨rfl, hB, hN, .inr ⟨rfl, hb, fun _ => rfl⟩⟩, ha⟩
  | r3 w =>
    obtain ⟨rfl, rfl, hB, hN⟩ := hp
    exact ⟨⟨bnone_idle hB, idle_of_noSlot hN⟩, rfl, ha⟩
  | a0 =>
    obtain ⟨rfl, rfl, hc, hB, hN⟩ := hp
    intro _ _
    have hct : aId.child V.2.2.2 = bId := by rw [hc]; rfl
    rw [hct]
    exact ⟨.b, Perms.empty, BarView.empty, RdvView.empty, Perms.empty_sub _,
      BarView.empty_sub _, RdvView.empty_sub _, a, Res.emp, join_emp a,
      ⟨⟨rfl, Perms.add_self (V.1.without Perms.empty) bId .b,
        by rw [BarView.without_empty]; exact hB, by rw [rdv_without_empty]; exact hN⟩, ha⟩,
      ⟨⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩
  | a1 =>
    obtain ⟨rfl, -, hB, hN⟩ := hp
    exact ⟨⟨bnone_idle hB, idle_of_noSlot hN⟩, rfl, ha⟩
  | b0 =>
    obtain ⟨rfl, hB, hN⟩ := hp
    exact ⟨⟨bnone_idle hB, idle_of_noSlot hN⟩, rfl, ha⟩

/-- **The program's specification by its parts, at hand-overs**: `A` hands over `B`'s permission
(`es`), which its finishing step holds (`hands_end`); the root's join of `A` resumes with it
(`join`, at `syncJoined (some es)`). -/
def specS : SyncSpec prog Role (some es) where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact triple_pure i x V c (nx_ok i x V c)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ x V t f xt r _ _ _ _ _ _ a hv ha := by
    obtain ⟨_, _, hj, ⟨hw, he⟩, hp, he'⟩ := ha
    subst he he'
    obtain ⟨rfl, hB, hN, ⟨rfl, hA, hb, hf⟩ | ⟨rfl, hb, hf⟩⟩ := hw
    · -- the join of `A`: the root resumes with `B`'s permission, which `A` hands over
      rw [hA] at hv
      cases hv
      subst hp
      rw [hf]
      refine ⟨⟨rfl, rfl, ?_, hB, hN⟩, Res.Join.emp_left_iff.1 hj⟩
      show (V.1.handed aId ((V.1 aId).elim Perms.empty (estOf es))) bId = some .b
      rw [hA]
      simp [Perms.handed, estOf, es, hb, show bId ≠ aId by decide]
    · -- the join of `B`: the root resumes at its end with `1 + 2`
      rw [hb] at hv
      cases hv
      subst hp
      rw [hf]
      exact ⟨⟨rfl, rfl, hB, hN⟩, Res.Join.emp_left_iff.1 hj⟩
  hands_end i x V c _ _ _ _ nx _ _ hown hr := by
    simp only [prog, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    have hp : IvP i x V c := own_elim hown fun _ h => sep_elim_right h fun _ h => h.1
    cases c with
    | a1 =>
      -- `A` finishes holding `B`'s permission, which it hands over
      obtain ⟨rfl, hb, -⟩ := hp
      intro u y hy
      simp only [estOf, es, Option.getD_some] at hy
      split at hy
      · rename_i hu
        cases hy
        rw [hu]
        exact hb
      · cases hy
    | r3 w =>
      obtain ⟨rfl, -⟩ := hp
      exact Perms.empty_sub _
    | b0 =>
      obtain ⟨rfl, -⟩ := hp
      exact Perms.empty_sub _
    | _ => trivial
  wake _ _ _ _ _ _ _ _ _ _ h := h.1.elim
  leave := by
    intros
    rename_i ha
    exact (sep_elim_left ha fun _ h => h.1).elim
  gathered := by
    intros
    rename_i ha
    exact (sep_elim_left ha fun _ h => h.1).elim

/-- **The program's pool specification** at the combined component, at hand-overs. -/
def spec : SyncPSpec prog Role specS.carry specS.rcarry none (some es) := specS.toSyncPSpec

/-- The start: the root alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .r0

/-- **The invariant at the start** (`SyncSpec.init`), the root alone, holding no permission or slot
and owning nothing. -/
theorem start_inv (po : POrc) :
    PInv spec po ((Ghost.start fun _ => .root, BarGhost.empty, RdvGhost.empty, fun _ => 0) :
      SyncG Role Nat (Nat × Nat) Nat Nat) k₀ := by
  refine SyncSpec.init specS po .root mem₀_wf ?_
  show own (emp ∗
    pf (IvP Tid.root .root (Perms.empty, BarView.empty, RdvView.empty, 0) .r0)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm,
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩

/-- **No join fault, under every schedule**: the root's join of `B`, a thread it did not spawn,
included. -/
theorem no_join_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i t : Tid} {why : JoinFail} (hr : Reach prog po k₀ l k)
    (he : MoveFault prog po k i l' (.join t why) k') : False :=
  FVM.Concurrency.no_join_fault spec (start_inv po) hr he

/-- **No barrier or rendezvous fault, under every schedule**: `SyncPSpec.no_bar_fault` at the
hand-overs `some es`. -/
theorem no_bar_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i b : Tid} {why : BarFail} (hr : Reach prog po k₀ l k)
    (he : MoveFault prog po k i l' (.bar b why) k') : False :=
  SyncPSpec.no_bar_fault spec (start_inv po) hr he

/-- **The root ends with `3`, under every schedule**: once finished, its result is `A`'s `1` plus
`B`'s `2`, `B`'s through the permission `A` handed over. -/
theorem root_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get Tid.root = some th) (hd : th.status = .done y) (hj : th.joined = false) :
    y = 3 := by
  obtain ⟨x, hx, hown⟩ := adequacy_done spec (start_inv po) hr hth hd hj
  obtain rfl := hx (by simp [k₀, Cfg.init])
  exact own_elim hown fun _ h => h.1

-- four schedules: the root ends with 3, `A` with 1, `B` with 2
#guard outs prog k₀ [Tid.root, aId, bId] [] == [some 3, some 1, some 2]
#guard outs prog k₀ [Tid.root, aId, bId] [0, 1, 0, 1, 2, 1, 0, 0] == [some 3, some 1, some 2]
#guard outs prog k₀ [Tid.root, aId, bId] [1, 1, 2, 2, 0, 0, 0, 0] == [some 3, some 1, some 2]
#guard outs prog k₀ [Tid.root, aId, bId] [2, 0, 2, 1, 0, 2, 1, 0, 0] == [some 3, some 1, some 2]

/--
info: 'FVM.Tests.Concurrency.PoolLogic.SyncHandRun.no_join_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_join_fault

/--
info: 'FVM.Tests.Concurrency.PoolLogic.SyncHandRun.no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_bar_fault

/--
info: 'FVM.Tests.Concurrency.PoolLogic.SyncHandRun.root_result' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms root_result

end FVM.Tests.Concurrency.PoolLogic.SyncHandRun
