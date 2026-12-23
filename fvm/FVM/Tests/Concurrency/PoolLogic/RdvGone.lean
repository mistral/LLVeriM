import FVM.Tests.Concurrency.PoolLogic.RdvRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.RdvRule`: member lists that share a member that has quit

At a strict rendezvous, two meetings whose member lists share a thread clash unless that thread has
quit (`Rdv.overlapsLive`). The meeting rule asks, of two meetings whose lists share a member not
known gone at either, that the later one's attending members be members of the earlier
(`RdvProtocol.uniform`); a member is known gone at a meeting when each of the meeting's attending
members went through an earlier meeting that lists that member and that it does not attend, which
completes only once that member has quit (`RdvProtocol.GoneAt`). The order of the protocol's
meetings tells it, whatever the run.

* **Ordered** (`Ordered`): main creates a strict rendezvous without exit order and spawns `Q`
  (child `1`), which quits at once, and `B` and `C` (children `2`, `3`) with inputs `v 2`, `v 3`;
  main, `B` and `C` meet with member list `[M, Q, B, C]`, which `Q` does not attend; then main and
  `B` meet with `[M, B, Q]` and `C` with `[Q, C]`, lists that share only `Q`, which the first
  meeting tells is gone. Each thread ends with its result under every schedule (`Ordered.result`,
  `Ordered.m_result`, `Ordered.b_result`, `Ordered.c_result`); no rendezvous fault
  (`Ordered.no_bar_fault`).
* **A later list naming a member that does not attend** (`Grow`): a protocol whose meeting `0`
  lists `A` and `B` and whose meeting `1` lists `A`, `B` and `W`, which `W` does not attend: the
  later list does not lie inside the earlier, its attending members do (`Grow.proto`,
  `Grow.not_inside`).
* **Unordered** (`Unordered`), the control: `Q` quits with nothing ordering its quit before the
  arrivals; main meets with `[M, Q]` and `B` with `[Q, B]`, lists that share only `Q`. No strict
  protocol with these meetings passes `uniform` (`Unordered.refused`), and a run under one schedule
  faults with `diverge` (`Unordered.faults_run`, `Unordered.faults`): `B` arrives first, then main,
  while `Q` has not quit yet. So no specification with the meeting rule exists for it
  (`Unordered.no_spec`).

**Not covered: a quit ordered by a join.** The same lists as `Ordered`'s, with `Q`'s quit ordered
before the arrivals by main's join of `Q` instead of by a meeting, have no proof with the meeting
rule: a thread blocks on a join only while no slot it holds has a meeting ahead (`RdvEndOk`), and
main, the rendezvous's creator, holds the slots of `M`, `B` and `C` while it joins. Slots pass only
from the creator down through spawns, so no member arriving after a join learns of what it ordered.
-/

namespace FVM.Tests.Concurrency.PoolLogic.RdvGone

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule
open FVM.Tests.Concurrency.PoolLogic.RdvRule.Draw (sumG)

/-! ## Shared definitions -/

/-- Main, a member of the meetings. -/
abbrev tM : Tid := Tid.root

/-- Thread `Q`, main's child `1`: it quits. -/
abbrev tQ : Tid := ch 1

/-- Thread `B`, main's child `2`. -/
abbrev tB : Tid := ch 2

/-- Thread `C`, main's child `3`. -/
abbrev tC : Tid := ch 3

/-- A slot alone with no meeting ahead that lists it: no slot has a meeting ahead. -/
theorem idle_of_solo_past (π : RdvProtocol Nat (Nat × Nat) Nat Nat) {W : RW} {r t : Tid} {p : Nat}
    (hS : Solo π W r t p) (hp : ∀ j, p ≤ j → j < π.meetings → t ∉ π.mem j) : W.Idle := by
  intro r' t' π' p' h ⟨j, hpj, hj, ht⟩
  by_cases he : r' = r ∧ t' = t
  · obtain ⟨rfl, rfl⟩ := he
    rw [hS.1] at h; cases h
    exact hp j hpj hj ht
  · rw [hS.2 r' t' he] at h; cases h

/-- Holding one slot of `r`: holding it alone. -/
theorem solo_of_holds (π : RdvProtocol Nat (Nat × Nat) Nat Nat) {W : RW} {r t : Tid}
    (h : Holds π W r [t]) : Solo π W r t 0 :=
  ⟨by rw [h]; simp, fun r' t' hne => by
    rw [h]; exact ite_eq_right fun ⟨h1, h2⟩ => hne ⟨h1, List.mem_singleton.1 h2⟩⟩

/-! ## A quit ordered by an earlier meeting -/

namespace Ordered

/-- The workers, in spawn order. -/
def workers : List Tid := [tQ, tB, tC]

/-- Meeting `j`'s member list: all four, then main's and `B`'s with `Q`, then `C`'s with `Q`. -/
def memOf (j : Nat) : List Tid :=
  if j = 0 then [tM, tQ, tB, tC] else if j = 1 then [tM, tB, tQ] else [tQ, tC]

/-- Meeting `j`'s attending members: every member but `Q`. -/
def liveOf (j : Nat) : List Tid :=
  if j = 0 then [tM, tB, tC] else if j = 1 then [tM, tB] else [tC]

/-- A thread's second meeting: `2` for `C`, `1` for main and `B`. -/
def second (i : Tid) : Nat := if i = tC then 2 else 1

/-- **`Q` is known gone at meetings `1` and `2`**: each of their attending members attended
meeting `0`, which completes only once `Q` has quit, since `Q` does not attend it. -/
theorem goneAt_tQ {j : Nat} (hj : j = 1 ∨ j = 2) : RdvProtocol.GoneAt memOf liveOf tQ j := by
  intro i hi
  refine ⟨0, by omega, ?_, by decide, by decide⟩
  rcases hj with rfl | rfl
  · simp only [liveOf] at hi
    simp at hi
    rcases hi with rfl | rfl <;> decide
  · simp only [liveOf] at hi
    simp at hi
    subst hi; decide

/-- **The lists nest but for `Q`**: of two meetings sharing a member not known gone at either,
the later one's attending members are members of the earlier. Meetings `1` and `2` share only `Q`,
known gone at both. -/
theorem uniform_lists : ∀ j j', j < j' → j' < 3 →
    (∃ u, u ∈ memOf j ∧ u ∈ memOf j' ∧ ¬ RdvProtocol.GoneAt memOf liveOf u j ∧
      ¬ RdvProtocol.GoneAt memOf liveOf u j') → ∀ t ∈ liveOf j', t ∈ memOf j := by
  intro j j' hjj' hj' hov t ht
  obtain ⟨u, hu, hu', hn, -⟩ := hov
  rcases (by omega : (j = 0 ∧ j' = 1) ∨ (j = 0 ∧ j' = 2) ∨ (j = 1 ∧ j' = 2)) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [liveOf] at ht; simp at ht
    rcases ht with rfl | rfl <;> decide
  · simp only [liveOf] at ht; simp at ht
    subst ht; decide
  · have : u = tQ := by
      simp only [memOf] at hu hu'; simp at hu hu'
      rcases hu with rfl | rfl | rfl <;> first | rfl | (revert hu'; decide)
    subst this
    exact absurd (goneAt_tQ (.inl rfl)) hn

/-- The controls: main creates the rendezvous (`m0`), then has spawned `n` workers (`ms r n`); `Q`
quits `r` (`q r`); a member meets at `r` with all four, bringing `y` (`w r y`), then at its second
meeting bringing `y` again, holding the first meeting's sum `x` (`w2 r y x`); a thread finishes
with `y` (`wf y`). -/
inductive K where
  /-- main creates the rendezvous -/
  | m0
  /-- main has spawned `n` workers, for rendezvous `r` -/
  | ms (r : Tid) (n : Nat)
  /-- `Q` quits `r` -/
  | q (r : Tid)
  /-- a member meets at `r` with all four, bringing `y` -/
  | w (r : Tid) (y : Nat)
  /-- a member meets at `r` a second time, bringing `y`, holding `x` -/
  | w2 (r : Tid) (y x : Nat)
  /-- a thread finishes with `y` -/
  | wf (y : Nat)

/-- Worker `n`'s control: `Q` quits, `B` and `C` meet bringing `v 2`, `v 3`. -/
def ctlOf (v : Nat → Nat) (r : Tid) : Nat → K
  | 0 => .q r
  | n + 1 => .w r (v (n + 2))

/-- The first meeting's request, bringing `y`: the member then meets a second time. -/
def meet0 (r : Tid) (y : Nat) : Next TM TM K Nat :=
  .block (.bar (.rdv (.meet r [] (memOf 0) [y] .sync fun g => .w2 r y (sumG g))))

/-- **What a step of thread `i` at a control ends in**, for inputs `v`: main creates a strict
rendezvous without exit order and spawns worker `n` (its child `n + 1`) for `n < 3`, then meets
with all four bringing `v 0`; `Q` quits and finishes with `0`; a member meets with all four and
keeps the gather's sum, meets at its second meeting (`[M, B, Q]` for main and `B`, `[Q, C]` for
`C`) and finishes with the two sums. -/
def nxOf (v : Nat → Nat) : Tid → K → Next TM TM K Nat
  | _, .m0 => .block (.bar (.rdv (.new true (fun r => .ms r 0) false)))
  | _, .ms r n => if n < 3 then .spawn (ctlOf v r n) mem₀ fun _ => .ms r (n + 1) else meet0 r (v 0)
  | _, .q r => .block (.bar (.rdv (.quit r .sync (.wf 0))))
  | _, .w r y => meet0 r y
  | i, .w2 r y x =>
    .block (.bar (.rdv (.meet r [] (memOf (second i)) [y] .sync fun g => .wf (x + sumG g))))
  | _, .wf y => .done y

/-- The program, for inputs `v`: pure steps. -/
def prog (v : Nat → Nat) : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun i c => pure (nxOf v i c), kind := TErr.kind }

/-- Thread `t`'s input: main brings `v 0`, `B` `v 2`, `C` `v 3`. -/
def vOf (v : Nat → Nat) (t : Tid) : Nat := if t = tB then v 2 else if t = tC then v 3 else v 0

/-- What meeting `j` gathers: each attending member's input, in member order. -/
def gath (v : Nat → Nat) (j : Nat) : Gather := fixedGather (liveOf j) fun t => [vOf v t]

/-- The first meeting's sum: main's, `B`'s and `C`'s inputs. -/
def total (v : Nat → Nat) : Nat := v 0 + v 2 + v 3

/-- What thread `t` ends with: a member, the first meeting's sum plus its second meeting's; `Q`
`0`. -/
def res (v : Nat → Nat) (t : Tid) : Nat :=
  if t ∈ liveOf 0 then total v + sumG (gath v (second t)) else 0

/-- **The protocol**: members `Q`, `B`, `C` and main, three meetings (`memOf`), strict and without
exit order, `Q` attending none (`liveOf`). Each attending member hands in the fact that its payload
is its input, and takes out the fact that the meeting gathered the attending members' inputs
(`gath`). -/
def proto (v : Nat → Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [tQ, tB, tC, tM]
  meetings := 3
  level _ := 0
  strict := true
  exitOrd := false
  key _ := []
  mem := memOf
  live := liveOf
  pre _ t w := pf (w = [vOf v t])
  post j _ g := pf (g = gath v j)
  slots_nodup := by decide
  mem_nodup j _ := by unfold memOf; split <;> (try split) <;> decide
  mem_slots j _ := by unfold memOf; split <;> (try split) <;> decide
  live_sub j _ := by unfold liveOf memOf; split <;> (try split) <;> decide
  uniform _ := uniform_lists
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ _ h := fixed_rule h

/-- The members are distinct. -/
theorem tids_ne : tM ≠ tB ∧ tM ≠ tC ∧ tC ≠ tB ∧ tB ≠ tC := by decide

/-- What the first meeting's gather sums to. -/
theorem sumG_gath0 (v : Nat → Nat) : sumG (gath v 0) = total v := by
  simp [sumG, gath, fixedGather, liveOf, vOf, total, Nat.add_assoc, tids_ne.1, tids_ne.2.1,
    tids_ne.2.2.1]

/-- **Where a member goes second**: its second meeting is one of the protocol's after meeting `0`,
which it attends, and no meeting in between lists it. -/
theorem second_facts {i : Tid} (hi : i ∈ liveOf 0) :
    1 ≤ second i ∧ second i < 3 ∧ i ∈ liveOf (second i) ∧
      ∀ j', 1 ≤ j' → j' < second i → i ∉ memOf j' := by
  simp only [liveOf] at hi; simp at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide, fun j' h1 h2 => by
      have : second tM = 1 := by decide
      omega⟩
  · exact ⟨by decide, by decide, by decide, fun j' h1 h2 => by
      have : second tB = 1 := by decide
      omega⟩
  · refine ⟨by decide, by decide, by decide, fun j' h1 h2 => ?_⟩
    have : second tC = 2 := by decide
    obtain rfl : j' = 1 := by omega
    decide

/-- No meeting after a member's second lists it: its slot is idle there. -/
theorem past_second {i : Tid} (hi : i ∈ liveOf 0) :
    ∀ j, second i + 1 ≤ j → j < 3 → i ∉ memOf j := by
  simp only [liveOf] at hi; simp at hi
  intro j h1 h2
  rcases hi with rfl | rfl | rfl
  · have : second tM = 1 := by decide
    obtain rfl : j = 2 := by omega
    decide
  · have : second tB = 1 := by decide
    obtain rfl : j = 2 := by omega
    decide
  · have : second tC = 2 := by decide
    omega

/-- Main's input is `v 0`. -/
theorem vOf_tM (v : Nat → Nat) : vOf v tM = v 0 := by
  unfold vOf; rw [ite_eq_right (by decide), ite_eq_right (by decide)]

/-- What thread `i` knows at a control, with view `V`. Main: as in the exchange
(`Exchange.IvP`), holding the slots of the workers not spawned yet and its own. `Q`: its slot
alone, at position `0`. A member before its first meeting: it brings its input, its slot alone at
position `0`; before its second, holding the first meeting's sum, at position `1`. A finished
thread: its value is its result and no slot has a meeting ahead. -/
def IvP (v : Nat → Nat) (i : Tid) (V : RV) : K → Prop
  | .m0 => i = Tid.root ∧ V.2.2 = 0 ∧ NoSlot V.2.1
  | .ms r n => i = Tid.root ∧ n ≤ 3 ∧ V.2.2 = n + 1 ∧
      Holds (proto v) V.2.1 r (workers.drop n ++ [tM])
  | .q r => i = tQ ∧ Solo (proto v) V.2.1 r i 0
  | .w r y => i ∈ liveOf 0 ∧ y = vOf v i ∧ Solo (proto v) V.2.1 r i 0
  | .w2 r y x => i ∈ liveOf 0 ∧ y = vOf v i ∧ x = total v ∧ Solo (proto v) V.2.1 r i 1
  | .wf y => y = res v i ∧ V.2.1.Idle

/-- A member waits at its first meeting, its slot at position `1`, to meet again with the
gather's sum; or at its second, its slot past it, to finish with the two sums. -/
def WtP (v : Nat → Nat) (i : Tid) (V : RV) : Wait TM K Nat → Prop
  | .bar (.rdv (.gathered r _ _ f)) =>
    (i ∈ liveOf 0 ∧ Solo (proto v) V.2.1 r i 1 ∧ ∀ g, f g = .w2 r (vOf v i) (sumG g)) ∨
    (i ∈ liveOf 0 ∧ Solo (proto v) V.2.1 r i (second i + 1) ∧
      ∀ g, f g = .wf (total v + sumG g))
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (v : Nat → Nat) (i : Tid) (_ : Unit) (V : RV) (c : K) : SA :=
  fun _ _ _ => pf (IvP v i V c)

/-- Each thread finishes with its result (`res`). -/
def Po (v : Nat → Nat) (i : Tid) (_ : Unit) (y : Nat) : SA := fun _ _ _ => pf (y = res v i)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (v : Nat → Nat) (i : Tid) (_ : Unit) (V : RV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ => pf (WtP v i V w)

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (v : Nat → Nat) (i : Tid) (x : Unit) (V : RV) (c : K)
    (h : ∀ o s hi r, Iv v i x V c o s hi r →
      nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi r) :
    LTriple L ((prog v).step i c) (Iv v i x V c) (nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V)
      (QEk i) (fun _ => True) :=
  (LTriple.pure (Q := nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V) (nxOf v i c)).conseq h
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **A member's first arrival**, its slot alone at position `0`: at meeting `0`, which it
attends, with the protocol's key and list; it waits, its slot at position `1`, to meet again. -/
theorem meet0_ok (v : Nat → Nat) (i : Tid) (x : Unit) (V : RV) (r : Tid) (o : Orc) (s : TM)
    (hi' : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (hi : i ∈ liveOf 0)
    (hS : Solo (proto v) V.2.1 r i 0) (ha : emp a) :
    nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V (meet0 r (vOf v i)) o s hi' a :=
  ⟨proto v, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_succ 2, hi, fun _ _ h => absurd h (Nat.not_lt_zero _),
    rfl, rfl, levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨rfl, rfl⟩,
    fun _ => ⟨.inl ⟨hi, solo_set _ hS 1, fun _ => rfl⟩, ha⟩⟩

/-- **Every step of the program** ends as its assertion says; `Q`'s quit with every meeting
ahead, none of which it attends, is allowed (`RdvProtocol.Quits`). -/
theorem nx_ok (v : Nat → Nat) (i : Tid) (x : Unit) (V : RV) (c : K) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv v i x V c o s hi a) :
    nxK (KG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | m0 =>
    obtain ⟨rfl, hc, hN⟩ := hp
    exact ⟨proto v, rfl, rfl, ⟨rfl, Nat.zero_le _, by rw [hc], holds_add (proto v) hN _⟩, ha⟩
  | ms r n =>
    obtain ⟨rfl, hn3, hc, hW⟩ := hp
    by_cases hn : n < 3
    · have e : nxOf v Tid.root (.ms r n) = .spawn (ctlOf v r n) mem₀ fun _ => .ms r (n + 1) :=
        ite_eq_left hn
      rw [e]
      intro t _ _ ⟨_, ht⟩
      rw [hc] at ht
      obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      · have htQ : t = tQ := ht
        subst htQ
        obtain ⟨hq, hW', hS⟩ := holds_give (proto v) (t := tQ) (ts := [tB, tC, tM]) hW (by decide)
        exact ⟨(), (Perms.empty, RdvView.empty.set r tQ (some (proto v, 0))),
          ⟨Perms.empty_sub _, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2 + 1 = _; omega, hW'⟩, ha⟩, ⟨⟨rfl, hS⟩, rfl⟩⟩
      · have htB : t = tB := ht
        subst htB
        obtain ⟨hq, hW', hS⟩ := holds_give (proto v) (t := tB) (ts := [tC, tM]) hW (by decide)
        exact ⟨(), (Perms.empty, RdvView.empty.set r tB (some (proto v, 0))),
          ⟨Perms.empty_sub _, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2 + 1 = _; omega, hW'⟩, ha⟩,
          ⟨⟨by decide, by unfold vOf; rw [ite_eq_left rfl], hS⟩, rfl⟩⟩
      · have htC : t = tC := ht
        subst htC
        obtain ⟨hq, hW', hS⟩ := holds_give (proto v) (t := tC) (ts := [tM]) hW (by decide)
        exact ⟨(), (Perms.empty, RdvView.empty.set r tC (some (proto v, 0))),
          ⟨Perms.empty_sub _, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2 + 1 = _; omega, hW'⟩, ha⟩,
          ⟨⟨by decide, by unfold vOf; rw [ite_eq_right (by decide), ite_eq_left rfl], hS⟩, rfl⟩⟩
    · have e : nxOf v Tid.root (.ms r n) = meet0 r (v 0) := ite_eq_right hn
      rw [e, ← vOf_tM v]
      obtain rfl : n = 3 := by omega
      exact meet0_ok v tM x V r o s hi a (by decide) (solo_of_holds (proto v) hW) ha
  | q r =>
    obtain ⟨rfl, hS⟩ := hp
    -- `Q` quits with every meeting ahead, none of which it attends
    refine ⟨proto v, 0, hS.1, fun j _ hj _ => ⟨?_, rfl⟩,
      ⟨?_, idle_of_noSlot (noSlot_unset _ hS)⟩, ha⟩
    · show tQ ∉ liveOf j
      have : j < 3 := hj
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      all_goals decide
    · unfold res; rw [ite_eq_right (by decide)]
  | w r y =>
    obtain ⟨hm, rfl, hS⟩ := hp
    exact meet0_ok v i x V r o s hi a hm hS ha
  | w2 r y x =>
    obtain ⟨hm, hy, hx, hS⟩ := hp
    obtain ⟨h1, h3, hl, hskip⟩ := second_facts hm
    exact ⟨proto v, 1, second i, hS.1, h1, h3, hl, hskip, rfl, rfl, levelOk_of_solo _ hS _,
      Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨by rw [hy], rfl⟩,
      fun _ => ⟨.inr ⟨hm, solo_set _ hS (second i + 1), fun _ => by rw [hx]⟩, ha⟩⟩
  | wf y =>
    obtain ⟨hy, _⟩ := hp
    exact ⟨hy, ha⟩

/-- **Every step ends as the component allows**: a thread finishes only with no meeting ahead. -/
theorem end_ok (v : Nat → Nat) (i : Tid) (V : RV) (c : K) (h : IvP v i V c) :
    RdvEndOk V.2.1 (nxOf v i c) := by
  cases c with
  | ms r n =>
    by_cases hn : n < 3
    · have e : nxOf v i (.ms r n) = .spawn (ctlOf v r n) mem₀ fun _ => .ms r (n + 1) :=
        ite_eq_left hn
      rw [e]; trivial
    · have e : nxOf v i (.ms r n) = meet0 r (v 0) := ite_eq_right hn
      rw [e]; trivial
  | wf y => exact h.2
  | _ => trivial

/-- **The specification** with the meeting rule, for inputs `v`. -/
def spec (v : Nat → Nat) : RdvPSpec (prog v) Unit where
  S := S0
  Inv := Iv v
  Post := Po v
  Wt := Wt' v
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact triple_pure v i x V c (nx_ok v i x V c)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stable _ _ _ _ _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ | (_ | _ | _ | _ | _ | _ | (_ | _ | _ | _)) | ⟨t, c⟩) <;>
      exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  ends i _ V c _ _ _ _ nx _ _ hown hr := by
    simp only [prog, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    exact end_ok v i V c (own_elim hown fun _ h => sep_elim_right h fun _ h => h.1)
  ob i x V r n _ f π j g o s hs a hv _ ha := by
    obtain ⟨a₁, a₂, hj, ⟨hw, he⟩, hp⟩ := ha
    subst he
    rw [Res.Join.emp_left_iff.1 hj]
    rcases hw with ⟨hi, hS, hf⟩ | ⟨hi, hS, hf⟩
    · -- the first meeting: its gather lists main's, `B`'s and `C`'s inputs
      rw [hS.1] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, hj0⟩ := hv
      obtain rfl : j = 0 := by omega
      obtain ⟨rfl, hp⟩ := hp
      rw [hf, sumG_gath0]
      exact ⟨⟨hi, rfl, rfl, hS⟩, hp⟩
    · -- the second meeting: its slot is past every meeting that lists it
      rw [hS.1] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, hj1⟩ := hv
      obtain rfl : j = second i := by omega
      obtain ⟨rfl, hp⟩ := hp
      rw [hf]
      refine ⟨⟨?_, idle_of_solo_past (proto v) hS (past_second hi)⟩, hp⟩
      unfold res; rw [ite_eq_left hi]

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, holding no slot and owning nothing. -/
theorem start_inv (v : Nat → Nat) (po : POrc) : PInv (spec v) po ((KG K).start ()) k₀ := by
  refine PInv.init (spec v) po () mem₀_wf ?_
  show own (emp ∗ pf (IvP v Tid.root (Perms.empty, RdvView.empty, 0) .m0)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, ⟨rfl, rfl, fun _ _ => rfl⟩, rfl⟩

/-- **Each thread finishes with its result**, under every schedule: whenever a thread has
finished, unjoined, its result is `res v` of its id. -/
theorem result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {t : Tid} {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get t = some th) (hd : th.status = .done y) (hj : th.joined = false) :
    y = res v t := by
  obtain ⟨_, _, hown⟩ := adequacy_done (spec v) (start_inv v po) hr hth hd hj
  exact own_elim hown fun _ h => h.1

/-- **Main ends with the first sum plus its and `B`'s inputs**, under every schedule: its second
meeting gathered its and `B`'s payloads. -/
theorem m_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get tM = some th) (hd : th.status = .done y) (hj : th.joined = false) :
    y = total v + (v 0 + v 2) := by
  rw [result v po hr hth hd hj]; unfold res; rw [ite_eq_left (by decide)]
  simp [sumG, gath, fixedGather, liveOf, second, vOf, tids_ne.1, tids_ne.2.1]

/-- **`B` ends with the first sum plus main's and its own inputs**, under every schedule. -/
theorem b_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get tB = some th) (hd : th.status = .done y) (hj : th.joined = false) :
    y = total v + (v 0 + v 2) := by
  rw [result v po hr hth hd hj]; unfold res; rw [ite_eq_left (by decide)]
  simp [sumG, gath, fixedGather, liveOf, second, vOf, tids_ne.1, tids_ne.2.1, tids_ne.2.2.2]

/-- **`C` ends with the first sum plus its own input**, under every schedule: its second meeting,
with `Q` alone besides it, gathered its payload only. -/
theorem c_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get tC = some th) (hd : th.status = .done y) (hj : th.joined = false) :
    y = total v + v 3 := by
  rw [result v po hr hth hd hj]; unfold res; rw [ite_eq_left (by decide)]
  simp [sumG, gath, fixedGather, liveOf, second, vOf, tids_ne.2.2.1]

/-- **No rendezvous fault, `stuck` included, under every schedule**: in particular no arrival at
the second meetings, whose lists share `Q` only, clashes. -/
theorem no_bar_fault (v : Nat → Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i b : Tid} {why : BarFail} (hr : Reach (prog v) po k₀ l k)
    (he : MoveFault (prog v) po k i l' (.bar b why) k') : False :=
  RdvPSpec.no_bar_fault (spec v) (start_inv v po) hr he

-- the first ready thread each time, and the last (`11` modulo one to four threads): main and `B`
-- end with `35 + 22`, `C` with `35 + 13`, `Q` with `0`
#guard outs (prog fun n => n + 10) k₀ [tM, tQ, tB, tC] [] == [some 57, some 0, some 57, some 48]
#guard outs (prog fun n => n + 10) k₀ [tM, tQ, tB, tC] (List.replicate 60 11) ==
  [some 57, some 0, some 57, some 48]

end Ordered

/-! ## A later list naming a member that does not attend -/

namespace Grow

/-- Thread `A`, main's child `1`. -/
abbrev tA : Tid := ch 1

/-- Thread `W`, main's child `3`. -/
abbrev tW : Tid := ch 3

/-- Meeting `j`'s member list: `A` and `B`, then `A`, `B` and `W`. -/
def memOf (j : Nat) : List Tid := if j = 0 then [tA, tB] else [tA, tB, tW]

/-- **A group meets, then names a member that does not attend**: meeting `1`'s list holds `W`
besides meeting `0`'s, and `W` attends neither; strict, without exit order. The later list does
not lie inside the earlier, but its attending members do (`RdvProtocol.uniform`). -/
def proto : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [tA, tB, tW]
  meetings := 2
  level _ := 0
  strict := true
  exitOrd := false
  key _ := []
  mem := memOf
  live _ := [tA, tB]
  pre _ _ _ := emp
  post _ _ _ := emp
  slots_nodup := by decide
  mem_nodup j _ := by unfold memOf; split <;> decide
  mem_slots j _ := by unfold memOf; split <;> decide
  live_sub j _ := by unfold memOf; split <;> decide
  uniform _ j j' hjj' hj' _ t ht := by
    obtain rfl : j = 0 := by omega
    exact ht
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ _ h := h

/-- **Meeting `1`'s list does not lie inside meeting `0`'s**: the nesting of whole lists refuses
this protocol. -/
theorem not_inside : ¬ ∀ t ∈ memOf 1, t ∈ memOf 0 := by decide

end Grow

/-! ## The control: a quit that nothing orders -/

namespace Unordered

/-- Meeting `j`'s member list: main's with `Q`, then `B`'s with `Q`. -/
def memOf (j : Nat) : List Tid := if j = 0 then [tM, tQ] else [tQ, tB]

/-- Meeting `j`'s attending members: main, then `B`; `Q` attends neither. -/
def liveOf (j : Nat) : List Tid := if j = 0 then [tM] else [tB]

/-- `Q` is known gone at neither meeting: the first has none before it, and `B`, attending the
second, is not listed at the first. -/
theorem not_goneAt {j : Nat} (hj : j ≤ 1) : ¬ RdvProtocol.GoneAt memOf liveOf tQ j := by
  intro hg
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · obtain ⟨j₀, hlt, -⟩ := hg tM (by decide)
    omega
  · obtain ⟨j₀, hlt, hm, -⟩ := hg tB (by decide)
    obtain rfl : j₀ = 0 := by omega
    revert hm; decide

/-- **No strict protocol with these two meetings passes `uniform`**: they share `Q` only, known
gone at neither, and `B`, attending the later, is not listed at the earlier. -/
theorem refused (π : RdvProtocol Nat (Nat × Nat) Nat Nat) (hs : π.strict = true)
    (hm : π.mem = memOf) (hl : π.live = liveOf) (hn : 1 < π.meetings) : False := by
  have := π.uniform hs 0 1 (by omega) hn
    ⟨tQ, by rw [hm]; decide, by rw [hm]; decide, by rw [hm, hl]; exact not_goneAt (by omega),
      by rw [hm, hl]; exact not_goneAt (by omega)⟩ tB (by rw [hl]; decide)
  rw [hm] at this
  revert this; decide

/-- The controls: main creates the rendezvous (`m0`), then has spawned `n` workers (`ms r n`); `Q`
quits `r` (`q r`); `B` meets at `r` (`w r`); a thread finishes with `y` (`wf y`). -/
inductive K where
  /-- main creates the rendezvous -/
  | m0
  /-- main has spawned `n` workers, for rendezvous `r` -/
  | ms (r : Tid) (n : Nat)
  /-- `Q` quits `r` -/
  | q (r : Tid)
  /-- `B` meets at `r` -/
  | w (r : Tid)
  /-- a thread finishes with `y` -/
  | wf (y : Nat)

/-- **What a step of thread `i` at a control ends in**: main creates a strict rendezvous without
exit order, spawns `Q` (child `1`), which quits, and `B` (child `2`), which meets with `[Q, B]`,
then meets with `[M, Q]`; each finishes with its gather's sum. -/
def nxOf : Tid → K → Next TM TM K Nat
  | _, .m0 => .block (.bar (.rdv (.new true (fun r => .ms r 0) false)))
  | _, .ms r n =>
    if n < 2 then .spawn (if n = 0 then .q r else .w r) mem₀ fun _ => .ms r (n + 1)
    else .block (.bar (.rdv (.meet r [] (memOf 0) [1] .sync fun g => .wf (sumG g))))
  | _, .q r => .block (.bar (.rdv (.quit r .sync (.wf 0))))
  | _, .w r => .block (.bar (.rdv (.meet r [] (memOf 1) [2] .sync fun g => .wf (sumG g))))
  | _, .wf y => .done y

/-- The program: pure steps. -/
def prog : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun i c => pure (nxOf i c), kind := TErr.kind }

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- The schedule that faults: main runs until it has spawned both workers, `B` arrives, then main
(`Q` has not quit). -/
def sch : List Nat := [0, 0, 0, 0, 2, 2]

/-- The pool's oracle under `sch`. -/
def po : POrc := ⟨fun _ => Orc.zero, fun n => sch.getD n 0⟩

/-- **How `n` pool steps under `sch` end**, if in a rendezvous fault: its reason. -/
def faultOf (n : Nat) : Option BarFail :=
  match runN prog po n (0, k₀) with
  | .ret _ (.inr (.error (_, .bar _ why), _)) => some why
  | _ => none

/-- **The run faults with `diverge`**: `B`'s arrival with `[Q, B]` pends when main arrives with
`[M, Q]`, and `Q`, which both lists name, has not quit. -/
theorem faults_run : faultOf 8 = some .diverge := by decide


/-- **A reachable configuration faults with `diverge`.** -/
theorem faults : ∃ k l i l' b k', Reach prog po k₀ l k ∧ MoveFault prog po k i l' (.bar b .diverge) k' := by
  have h := faults_run
  unfold faultOf at h
  split at h
  · rename_i l i b why k' e
    cases h
    obtain ⟨k, l₁, l₂, hr, hf, -⟩ := runN_sound prog po k₀ 0 8 _ _ e
    exact ⟨k, l₁, i, l₂, b, k', hr, hf⟩
  · cases h

/-- **No specification with the meeting rule exists for the control**: one would exclude the
fault that the run reaches (`RdvPSpec.no_bar_fault`). -/
theorem no_spec {X : Type} (sp : RdvPSpec (Blk := Nat) (Loc := Nat × Nat) (Cell := Nat)
    (Info := Nat) prog X) {g₀ : RdvG X Nat (Nat × Nat) Nat Nat} (h₀ : PInv sp po g₀ k₀) :
    False := by
  obtain ⟨k, l, i, l', b, k', hr, hf⟩ := faults
  exact RdvPSpec.no_bar_fault sp h₀ hr hf

end Unordered

end FVM.Tests.Concurrency.PoolLogic.RdvGone
