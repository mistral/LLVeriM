import FVM.Tests.Concurrency.PoolLogic.MeetCarry
import FVM.Tests.Concurrency.PoolLogic.SpinTerm

/-!
# A thread that spins on a gated observer right across two phases, through a meeting

The two-phase version of `SpinTerm`, under the combined logic (`SyncSpec`), over the memory
layer's toy (no memory access):

* **main** creates barrier `A` (`protoA`: one member slot, two phases of levels `0` and `2`, one
  observer right that carries a phase, `obsGate`, its over slots moving) and rendezvous `R` (`rq`:
  members the tester and main, one meeting of level `1`), spawns the tester passing it the observer
  right, at phase `0`, and its slot of `R`; arrives at phase `0` of `A` and waits for it, which its
  own arrival completes; meets at `R`, taking out the right the tester hands in, now at phase `1`;
  arrives at phase `1` without waiting, which the observer gate lets it do since it holds the right
  at phase `1`; tests phase `1` through the right until the answer is true, the right then past
  every phase; and finishes;
* **the tester** tests phase `0` of `A` through its right until the answer is true (it spins
  while main has not arrived), the right moving to phase `1`; meets at `R`, handing the right in;
  and finishes.

Why a meeting: main's arrival at phase `1` needs every observer right in its view at phase `1` or
later (`BarProtocol.ObsGate`); the right moves on only at its holder's true test, and only a
meeting carries an entry at a phase (`BarView.MCarried`), a barrier phase carrying only entries
past every phase (`BarView.Carried`). Main's arrival at phase `1` does not wait: a waiting arrival
asks the level rule, which the right, idle at phase `1` beside the slot, would break; main's slot,
pending at the last phase, is over, so the level rule of its test through the right holds.

Proved under every schedule, with the combined logic: no barrier or rendezvous fault, `stuck`
included (`no_bar_fault`); no join fault (`no_join_fault`, `run_ok`); and the right is not lapped:
wherever a thread holds it at phase `n < 2`, the barrier is at phase `n` or `n + 1` (`not_lapped`,
`BarOk.obs_lag`).

**Fair termination** (`spin_fair`): at every schedule weakly fair to every thread, the program
terminates with no bad end (a stop with a thread not finished, or a fault), by the fair measure
rule (`fairEnd_of_helper`), as in `SpinTerm`. The invariant: a configuration reached from the
start, either one of the nine before phase `0` completes (`Early`), whose moves are computed
(`early_go`), or one from which every interleaving ends (`Ends`; from main's arrival at phase `0`,
the check `allEnd?` runs every interleaving of the rest, the meeting and phase `1` included). The
measure: before phase `0` completes, main's rank above every such number of moves; after, the least
number of moves within which every interleaving ends. That a helper exists comes from progress at
the levels: some thread that can move does not spin (`exists_ready_not_spinning`), while the tester, which
waits at no meeting and so sees its whole view, holds the right at the open phase and its slot of
`R` above that phase's level, spins (`SpinsAt.of_obs`, `tester_spins`); so before phase `0`
completes the helper is main, each of whose moves lowers its rank (`helper_exists`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.SpinMeet

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L SA QEk mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf ch S0 withS_S0 join_emp NoSlot Solo Holds
  holds_add holds_give idle_of_solo levelOk_of_solo solo_set)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (BW SV BNone)
open FVM.Tests.Concurrency.PoolLogic.MeetCarry (without_self_none union_bnone bnone_idle)

/-! ## The program -/

/-- Barrier `A`'s id: main's first creation. -/
abbrev a₀ : Tid := ch 0

/-- Rendezvous `R`'s id: main's second creation. -/
abbrev r₀ : Tid := ch 1

/-- The tester's id: main's third creation. -/
abbrev t₁ : Tid := ch 2

/-- The controls. Main creates `A` (`m0`) and `R` (`m1 a`), spawns the tester (`m2 a r`), arrives
at phase `0` of `A` (`m3 a r`), meets at `R` (`m4 a r`), arrives at phase `1` (`m5 a`), tests phase
`1` (`m6 a`) and finishes (`m7`); the tester tests phase `0` (`t0 a r`), meets at `R` (`t1 r`)
and finishes (`t2`). -/
inductive K where
  /-- main creates barrier `A` -/
  | m0
  /-- main creates rendezvous `R` -/
  | m1 (a : Tid)
  /-- main spawns the tester -/
  | m2 (a r : Tid)
  /-- main arrives at phase `0` of `A` and waits for it -/
  | m3 (a r : Tid)
  /-- main meets at `R` -/
  | m4 (a r : Tid)
  /-- main arrives at phase `1` of `A` without waiting -/
  | m5 (a : Tid)
  /-- main tests phase `1` of `A` -/
  | m6 (a : Tid)
  /-- main finishes -/
  | m7
  /-- the tester tests phase `0` of `A` -/
  | t0 (a r : Tid)
  /-- the tester meets at `R` -/
  | t1 (r : Tid)
  /-- the tester finishes -/
  | t2

/-- What a step at a control ends in. Each test resumes at the next control on a true answer and
at itself again on a false one; the meeting's members are the tester and main, each bringing
nothing. -/
def nxOf : K → Next TM TM K Nat
  | .m0 => .block (.bar (.new 1 false (fun a => .m1 a) false))
  | .m1 a => .block (.bar (.rdv (.new true (fun r => .m2 a r) true)))
  | .m2 a r => .spawn (.t0 a r) mem₀ (fun _ => .m3 a r) .sync
  | .m3 a r => .block (.bar (.arrive a [] (.m4 a r)))
  | .m4 a r => .block (.bar (.rdv (.meet r [] [t₁, .root] [] .sync fun _ => .m5 a)))
  | .m5 a => .block (.bar (.arrive a [] (.m6 a) { wait := false }))
  | .m6 a => .block (.bar (.test a (.phase 1) (fun t => if t then .m7 else .m6 a)))
  | .m7 => .done 0
  | .t0 a r => .block (.bar (.test a (.phase 0) (fun t => if t then .t1 r else .t0 a r)))
  | .t1 r => .block (.bar (.rdv (.meet r [] [t₁, .root] [] .sync fun _ => .t2)))
  | .t2 => .done 0

/-- The program: pure steps. -/
def prog : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun _ c => pure (nxOf c), kind := TErr.kind }

/-! ## The protocols -/

/-- **Barrier `A`**: one slot, two phases, phase `n` of level `2 * n` (`0`, then `2`, above the
meeting's), not strict, nothing handed in or taken out; one observer right, which carries a phase
(`obsGate`, its over slots moving): it starts at phase `0`, and a true test of its phase moves it to
the next, past every phase after the last. -/
def protoA : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := 2
  level n := 2 * n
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

/-- **Rendezvous `R`**: members the tester and main, one meeting of both, of level `1`, strict and
keeping exit order; nothing handed in or taken out of the resources. -/
def rq : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [t₁, .root]
  meetings := 1
  level _ := 1
  strict := true
  exitOrd := true
  key _ := []
  mem _ := [t₁, .root]
  pre _ _ _ := emp
  post _ _ _ := emp
  slots_nodup := by decide
  mem_nodup _ _ := by decide
  mem_slots _ _ _ h := h
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ _ h := h

/-! ## The barrier views -/

/-- Main's view after creating `A`: its slot and the observer right, both at phase `0`. -/
def vA : BW := fun b s => if b = a₀ ∧ s < 2 then some (protoA, 0) else none

/-- Main's view while it holds its slot alone, at entry `e`. -/
def mv (e : Nat) : BW := fun b s => if b = a₀ ∧ s = 0 then some (protoA, e) else none

/-- The tester's view: the observer right, at entry `e`. -/
def vT (e : Nat) : BW := fun b s => if b = a₀ ∧ s = 1 then some (protoA, e) else none

/-- Main's view after the meeting: its slot and the right, both at phase `1`. -/
def vM : BW := fun b s => if b = a₀ ∧ s < 2 then some (protoA, 1) else none

/-- Main's view after its arrival at phase `1`: its slot pending at phase `1` (entry
`protoA.phases + 2 + 1`), the right at phase `1`. -/
def vP : BW := fun b s =>
  if b = a₀ ∧ s = 0 then some (protoA, 5) else if b = a₀ ∧ s = 1 then some (protoA, 1) else none

/-- **Main's view after the creation of `A`**: its slot and the observer right, at phase `0`
(`BarView.add`, `BarProtocol.obsAt`). -/
theorem add_A {V : BW} (hV : BNone V) : V.add a₀ protoA = vA := by
  funext b s
  by_cases hb : b = a₀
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
  · simp [BarView.add, vA, hb, hV b s]

/-- **The tester's right, passed at its spawn**: part of main's view, which keeps its slot. -/
theorem pass_T : (vT 0).Sub vA ∧ vA.without (vT 0) = mv 0 := by
  refine ⟨fun b s y hy => ?_, ?_⟩
  · simp only [vT] at hy
    split at hy
    · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; simp [vA]
    · cases hy
  · funext b s
    by_cases h1 : b = a₀
    · subst h1
      rcases (show s = 0 ∨ s = 1 ∨ 2 ≤ s by omega) with rfl | rfl | h
      · simp [BarView.without, vT, vA, mv]
      · simp [BarView.without, vT, mv]
      · have h0 : s ≠ 0 := by omega
        have h1' : s ≠ 1 := by omega
        have h2' : ¬ s < 2 := by omega
        simp [BarView.without, vT, vA, mv, h0, h1', h2']
    · simp [BarView.without, vT, vA, mv, h1]

/-- An entry of `mv e` is main's slot, at `e`. -/
theorem mv_inv {e : Nat} {b : Tid} {s : Nat} {π : BarProtocol Nat (Nat × Nat) Nat Nat} {n : Nat}
    (h : mv e b s = some (π, n)) : π = protoA ∧ n = e ∧ b = a₀ ∧ s = 0 := by
  unfold mv at h
  split at h
  · rename_i hc; cases h; exact ⟨rfl, rfl, hc.1, hc.2⟩
  · cases h

/-- An entry of `vT e` is the right, at `e`. -/
theorem vT_inv {e : Nat} {b : Tid} {s : Nat} {π : BarProtocol Nat (Nat × Nat) Nat Nat} {n : Nat}
    (h : vT e b s = some (π, n)) : π = protoA ∧ n = e ∧ b = a₀ ∧ s = 1 := by
  unfold vT at h
  split at h
  · rename_i hc; cases h; exact ⟨rfl, rfl, hc.1, hc.2⟩
  · cases h

/-- An entry of `vM` is main's slot or the right, at phase `1`. -/
theorem vM_inv {b : Tid} {s : Nat} {π : BarProtocol Nat (Nat × Nat) Nat Nat} {n : Nat}
    (h : vM b s = some (π, n)) : π = protoA ∧ n = 1 ∧ b = a₀ := by
  unfold vM at h
  split at h
  · rename_i hc; cases h; exact ⟨rfl, rfl, hc.1⟩
  · cases h

/-- Main's arrival at phase `0` moves its slot on. -/
theorem mv_arrive : (mv 0).arriveSet protoA a₀ 0 0 = mv 1 := by
  rw [BarView.arriveSet_eq_set rfl]
  funext b s
  by_cases h : b = a₀ ∧ s = 0
  · obtain ⟨rfl, rfl⟩ := h; simp [BarView.set, mv]
  · simp only [BarView.set, h, ite_false]; unfold mv; rw [ite_eq_right h, ite_eq_right h]

/-- **The meeting's share**: main's slot at phase `1` with the right the tester handed in, at phase
`1`. -/
theorem mv_union : (mv 1).union (vT 1) = vM := by
  funext b s
  unfold BarView.union
  by_cases hb : b = a₀
  · subst hb
    rcases (show s = 0 ∨ s = 1 ∨ 2 ≤ s by omega) with rfl | rfl | h
    · simp [mv, vM]
    · simp [mv, vT, vM]
    · have h0 : s ≠ 0 := by omega
      have h1 : s ≠ 1 := by omega
      have h2 : ¬ s < 2 := by omega
      simp [mv, vT, vM, h0, h1, h2]
  · simp [mv, vT, vM, hb]

/-- **Main's arrival at phase `1` without waiting**: its slot pending at phase `1`. -/
theorem vM_arrive : vM.set a₀ 0 (some (protoA, protoA.phases + 2 + 1)) = vP := by
  funext b s
  by_cases hb : b = a₀
  · subst hb
    rcases (show s = 0 ∨ s = 1 ∨ 2 ≤ s by omega) with rfl | rfl | h
    · simp [BarView.set, vP]; rfl
    · simp [BarView.set, vM, vP]
    · have h0 : s ≠ 0 := by omega
      have h1 : s ≠ 1 := by omega
      have h2 : ¬ s < 2 := by omega
      simp [BarView.set, vM, vP, h0, h1, h2]
  · simp [BarView.set, vM, vP, hb]

/-- Main's view after its true test of phase `1` has every slot's phases over: its slot pending at
the last phase, the right past every phase. -/
theorem vP_idle : (vP.set a₀ 1 (some (protoA, protoA.obsAt 2))).Idle := by
  intro b s π n h
  by_cases he : b = a₀ ∧ s = 1
  · obtain ⟨rfl, rfl⟩ := he
    simp only [BarView.set, and_self, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; decide
  · have h' : vP b s = some (π, n) := by simpa only [BarView.set, he, ite_false] using h
    unfold vP at h'
    by_cases h0 : b = a₀ ∧ s = 0
    · rw [ite_eq_left h0] at h'; cases h'; decide
    · rw [ite_eq_right h0, ite_eq_right he] at h'; cases h'

/-- **The tester's true test of phase `0`**: the right moves to phase `1`. -/
theorem vT_move : (vT 0).set a₀ (protoA.oIdx 0) (some (protoA, protoA.obsAt (0 + 1))) = vT 1 := by
  have h1 : protoA.obsAt 1 = 1 := rfl
  funext b s
  by_cases he : b = a₀ ∧ s = 1
  · obtain ⟨rfl, rfl⟩ := he; simp [BarView.set, vT, oIdx0, h1]
  · simp only [BarView.set, oIdx0, he, ite_false]; unfold vT; rw [ite_eq_right he, ite_eq_right he]

/-- Main's level rule at its arrival at phase `0`: it holds no other entry. -/
theorem mv_level (lv : Nat) : (mv 0).LevelOk a₀ 0 lv := by
  intro b' s' π' n' hne h _
  obtain ⟨-, -, rfl, rfl⟩ := mv_inv h
  exact absurd ⟨rfl, rfl⟩ hne

/-- The tester's level rule at its test: it holds no other entry. -/
theorem vT_level (lv : Nat) : (vT 0).LevelOk a₀ (protoA.oIdx 0) lv := by
  intro b' s' π' n' hne h _
  obtain ⟨-, -, rfl, rfl⟩ := vT_inv h
  exact absurd ⟨rfl, rfl⟩ hne

/-- Main's level rule at its test of phase `1` through the right: its slot, pending at the last
phase, is over. -/
theorem vP_level (lv : Nat) : vP.LevelOk a₀ (protoA.oIdx 0) lv := by
  intro b' s' π' n' hne h hn
  unfold vP at h
  split at h
  · cases h; exact absurd hn (by decide)
  · split at h
    · rename_i _ h2; exact absurd ⟨h2.1, h2.2⟩ hne
    · cases h

/-! ## What the meeting carries -/

/-- **What member `t` may hand in at meeting `j`** (`RdvCarry.meetIn`): at a meeting the tester
and main attend, the tester hands in the observer right at phase `1` (`vT 1`), main nothing; at any
other meeting, nothing. -/
def mIn (π : RdvProtocol Nat (Nat × Nat) Nat Nat) (j : Nat) (t : Tid) (_ : List Nat) (W : BW) :
    Prop :=
  W = if t = t₁ ∧ π.live j = [t₁, .root] then vT 1 else BarView.empty

/-- **What member `t` takes out of meeting `j`** (`RdvCarry.meetOut`): at a meeting the tester and
main attend, main takes what the tester handed in, the tester nothing; and at such a meeting, what
the tester handed in is the right at phase `1`. -/
def mOut (π : RdvProtocol Nat (Nat × Nat) Nat Nat) (j : Nat) (t : Tid) (_ : Gather)
    (Ws : Tid → BW) (G : BW) : Prop :=
  G = (if t = .root ∧ π.live j = [t₁, .root] then Ws t₁ else BarView.empty) ∧
    (π.live j = [t₁, .root] → Ws t₁ = vT 1)

/-- The tester is not main. -/
theorem t₁_ne_root : t₁ ≠ Tid.root := by decide

/-- **The share-out of a meeting** (`RdvCarry.meet_split`): main's share is what the tester handed
in, the tester's nothing, at a meeting both attend; nothing is handed in at any other. -/
theorem mSplit (π : RdvProtocol Nat (Nat × Nat) Nat Nat) (j : Nat) (vals : Tid → List Nat)
    (Ws : Tid → BW) (_ : j < π.meetings) (h : ∀ t ∈ π.live j, mIn π j t (vals t) (Ws t)) :
    ∃ G, BarView.SharesL (π.live j) Ws G ∧
      ∀ t ∈ π.live j, mOut π j t (π.gatherOf j vals) Ws (G t) := by
  have hT : π.live j = [t₁, .root] → Ws t₁ = vT 1 := fun hl => by
    rw [h t₁ (by rw [hl]; simp)]; simp [hl]
  refine ⟨fun t => if t = .root ∧ π.live j = [t₁, .root] then Ws t₁ else BarView.empty,
    ⟨?_, ?_, ?_⟩, fun t _ => ⟨rfl, hT⟩⟩
  · -- each entry of a share was handed in by an attending member
    intro u _ b s y hy
    dsimp only at hy
    split at hy
    · rename_i hc; exact ⟨t₁, by rw [hc.2]; simp, hy⟩
    · cases hy
  · -- each entry handed in is in main's share
    intro t ht b s y hy
    rw [h t ht] at hy
    split at hy
    · rename_i hc
      obtain ⟨rfl, hl⟩ := hc
      refine ⟨.root, by rw [hl]; simp, ?_⟩
      dsimp only
      rw [ite_eq_left ⟨rfl, hl⟩, hT hl]
      exact hy
    · cases hy
  · -- no entry is in two shares: only main's is not empty
    intro u₁ _ u₂ _ hne b s
    by_cases h1 : u₁ = .root
    · have h2 : ¬ (u₂ = .root ∧ π.live j = [t₁, .root]) := fun h2 => hne (h1.trans h2.1.symm)
      exact .inr (by simp only [h2, ite_false]; rfl)
    · have h1' : ¬ (u₁ = .root ∧ π.live j = [t₁, .root]) := fun h' => h1 h'.1
      exact .inl (by simp only [h1', ite_false]; rfl)

/-! ## The specification -/

/-- `W` holds slot `t` of `R` alone, at position `p`. -/
abbrev SoloR (W : RdvView Nat (Nat × Nat) Nat Nat) (t : Tid) (p : Nat) : Prop := Solo rq W r₀ t p

/-- What thread `i` knows at a control, with view `V`; no thread owns memory. Main is the root:
no entry, then `A`'s two entries, then `R`'s slots too, then its slot of each alone, at phase `0`
and position `0`, its slot of `A` at phase `1`, both entries of `A` at phase `1` and its slot of `R`
past the meeting, its slot pending at phase `1`, and at its end no entry with work ahead. The
tester: the right at phase `0`, then at phase `1`, and its slot of `R` alone at position `0`; at its
end, no entry with work ahead. -/
def IvP (i : Tid) (V : SV) : K → Prop
  | .m0 => i = .root ∧ V.2.2.2 = 0 ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .m1 a => i = .root ∧ V.2.2.2 = 1 ∧ a = a₀ ∧ V.2.1 = vA ∧ NoSlot V.2.2.1
  | .m2 a r => i = .root ∧ V.2.2.2 = 2 ∧ a = a₀ ∧ r = r₀ ∧ V.2.1 = vA ∧
      Holds rq V.2.2.1 r₀ rq.slots
  | .m3 a r => i = .root ∧ a = a₀ ∧ r = r₀ ∧ V.2.1 = mv 0 ∧ Holds rq V.2.2.1 r₀ [.root]
  | .m4 a r => i = .root ∧ a = a₀ ∧ r = r₀ ∧ V.2.1 = mv 1 ∧ SoloR V.2.2.1 .root 0
  | .m5 a => i = .root ∧ a = a₀ ∧ V.2.1 = vM ∧ SoloR V.2.2.1 .root 1
  | .m6 a => i = .root ∧ a = a₀ ∧ V.2.1 = vP ∧ SoloR V.2.2.1 .root 1
  | .m7 => V.2.1.Idle ∧ V.2.2.1.Idle
  | .t0 a r => i = t₁ ∧ a = a₀ ∧ r = r₀ ∧ V.2.1 = vT 0 ∧ SoloR V.2.2.1 t₁ 0
  | .t1 r => i = t₁ ∧ r = r₀ ∧ V.2.1 = vT 1 ∧ SoloR V.2.2.1 t₁ 0
  | .t2 => V.2.1.Idle ∧ V.2.2.1.Idle

/-- The waits: main for phase `0` of `A`, its slot moved on; main for the meeting, its slot of `R`
moved past it, to resume at its arrival at phase `1`; the tester for the meeting, the right handed
in, to resume at its end. -/
def WtP (i : Tid) (V : SV) : Wait TM K Nat → Prop
  | .bar (.phase b n c) => b = a₀ ∧ n = 0 ∧ c = .m4 a₀ r₀ ∧ i = .root ∧ V.2.1 = mv 1 ∧
      SoloR V.2.2.1 .root 0
  | .bar (.rdv (.gathered r _ _ f)) => r = r₀ ∧
      ((i = .root ∧ V.2.1 = mv 1 ∧ SoloR V.2.2.1 .root 1 ∧ ∀ g, f g = .m5 a₀) ∨
        (i = t₁ ∧ BNone V.2.1 ∧ SoloR V.2.2.1 t₁ 1 ∧ ∀ g, f g = .t2))
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (i : Tid) (_ : Unit) (V : SV) (c : K) : SA := fun _ _ _ => pf (IvP i V c)

/-- The threads' postconditions: nothing owned. -/
def Po (_ : Tid) (_ : Unit) (_ : Nat) : SA := fun _ _ _ => emp

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (i : Tid) (_ : Unit) (V : SV) (w : Wait TM K Nat) : SA := fun _ _ _ => pf (WtP i V w)

/-- The postcondition of a step: `syncNextAssn` at the default barrier carry and the meetings'
carry `mIn`. -/
abbrev NB (i : Tid) (x : Unit) (V : SV) : Next TM TM K Nat → SA :=
  syncNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) mIn L i x V

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (i : Tid) (x : Unit) (V : SV) (c : K)
    (h : ∀ o s hi r, Iv i x V c o s hi r → NB i x V (nxOf c) o s hi r) :
    LTriple L (prog.step i c) (Iv i x V c) (NB i x V) (QEk i) (fun _ => True) :=
  (LTriple.pure (Q := NB i x V) (nxOf c)).conseq h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- A slot of `R` held alone by `t` is the only rendezvous slot of the view. -/
theorem soloR_inv {W : RdvView Nat (Nat × Nat) Nat Nat} {t : Tid} {p : Nat} (hS : SoloR W t p)
    {r t' : Tid} {π : RdvProtocol Nat (Nat × Nat) Nat Nat} {q : Nat} (h : W r t' = some (π, q)) :
    r = r₀ ∧ t' = t ∧ π = rq ∧ q = p := by
  by_cases he : r = r₀ ∧ t' = t
  · obtain ⟨rfl, rfl⟩ := he
    rw [hS.1] at h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [hS.2 r t' he] at h; cases h

/-- Main's slot of `R`, the only one it keeps after the spawn, alone. -/
theorem solo_of_holds {W : RdvView Nat (Nat × Nat) Nat Nat} (h : Holds rq W r₀ [.root]) :
    SoloR W .root 0 :=
  ⟨by rw [h]; simp, fun r' t' hne => by
    rw [h]; rw [ite_eq_right]; rintro ⟨rfl, ht⟩; exact hne ⟨rfl, by simpa using ht⟩⟩

/-- **The level rule across kinds at a meeting**: an entry of `A` at phase `1` is of level `2`,
above the meeting's. -/
theorem cross_meet {V : SV} {i : Tid} {p : Nat} (hS : SoloR V.2.2.1 i p)
    (hV : ∀ b s π n, V.2.1 b s = some (π, n) → π = protoA ∧ n = 1) : RdvCross V r₀ i := by
  intro π q j hp _ _ _ _ b s π' n hb _
  obtain ⟨-, -, rfl, -⟩ := soloR_inv hS hp
  obtain ⟨rfl, rfl⟩ := hV b s π' n hb
  exact (by decide : (1 : Nat) < 2)

/-- **Every step of the program** ends as its assertion says: the creations, the spawn passing the
tester the right and its slot of `R`, main's arrival at phase `0` (the level rule across kinds: its
slot of `R` is of a higher level), the meetings (the tester handing in the right, the level rule
across kinds: the entries of `A` held are at phase `1`, of a higher level), main's arrival at phase
`1` without waiting (the observer gate: it holds the right at phase `1`), the tests through the
right, the ends. -/
theorem nx_ok (i : Tid) (x : Unit) (V : SV) (c : K) (o : Orc) (s : TM) (hi : List Nat)
    (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv i x V c o s hi a) : NB i x V (nxOf c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | m0 =>
    obtain ⟨P, BV, RV, kd⟩ := V
    obtain ⟨rfl, hc, hB, hN⟩ := hp
    change kd = 0 at hc
    subst hc
    exact ⟨trivial, fun _ => ⟨protoA, rfl, rfl, ⟨rfl, rfl, rfl, add_A hB, hN⟩, ha⟩⟩
  | m1 a =>
    obtain ⟨P, BV, RV, kd⟩ := V
    obtain ⟨rfl, hc, rfl, hB, hN⟩ := hp
    change kd = 1 at hc
    subst hc
    exact ⟨trivial, rq, rfl, rfl, ⟨rfl, rfl, rfl, rfl, hB, holds_add rq hN _⟩, ha⟩
  | m2 a r =>
    obtain ⟨P, BV, RV, kd⟩ := V
    obtain ⟨rfl, hc, rfl, rfl, hB, hW⟩ := hp
    change kd = 2 at hc
    subst hc
    change BV = vA at hB
    subst hB
    intro _ _
    obtain ⟨hq, hW', hS⟩ := holds_give rq (t := t₁) (ts := [.root]) hW (by decide)
    exact ⟨(), Perms.empty, vT 0, RdvView.empty.set r₀ t₁ (some (rq, 0)), Perms.empty_sub _,
      pass_T.1, hq, a, Res.emp, join_emp a, ⟨⟨rfl, rfl, rfl, pass_T.2, hW'⟩, ha⟩,
      ⟨⟨rfl, rfl, rfl, rfl, hS⟩, rfl⟩⟩
  | m3 a r =>
    obtain ⟨rfl, rfl, rfl, hV, hW⟩ := hp
    have hS := solo_of_holds hW
    refine ⟨trivial, ?_, rfl, 0, protoA, 0, by rw [hV]; rfl, Nat.one_pos, by decide,
      fun h => absurd h (by decide), by rw [hV]; exact mv_level _, rfl, rfl,
      ⟨fun _ h => (by cases h), fun h => (by cases h), fun h => (by cases h),
        fun _ h0 => absurd h0 (Nat.lt_irrefl 0)⟩,
      BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
      Res.emp, a, (join_emp a).comm, rfl,
      ⟨⟨rfl, rfl, rfl, rfl, by rw [hV, BarView.without_empty]; exact mv_arrive, hS⟩, ha⟩⟩
    -- the level rule across kinds: main's slot of `R` is of level `1`, above phase `0`'s
    intro sl π n hb _ r t π' p hr
    rw [hV] at hb
    obtain ⟨rfl, rfl, -, -⟩ := mv_inv hb
    obtain ⟨-, rfl, rfl, rfl⟩ := soloR_inv hS hr
    intro j _ _ _
    exact (by decide : (0 : Nat) < 1)
  | m4 a r =>
    obtain ⟨rfl, rfl, rfl, hV, hS⟩ := hp
    refine ⟨trivial, cross_meet hS fun b s π n h => ?_, BarView.empty, BarView.empty_sub _,
      BarView.empty_mcarried, fun π p j _ _ _ _ _ => ⟨?_, fun h => absurd rfl h⟩,
      rq, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, by decide,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl, levelOk_of_solo _ hS _,
      Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl,
      fun _ => ⟨⟨rfl, .inl ⟨rfl, by rw [hV, BarView.without_empty], solo_set _ hS 1,
        fun _ => rfl⟩⟩, ha⟩⟩
    · rw [hV] at h
      obtain ⟨h1, h2, -⟩ := mv_inv h
      exact ⟨h1, h2⟩
    · -- main hands nothing in
      show BarView.empty = if Tid.root = t₁ ∧ _ then _ else _
      rw [ite_eq_right fun h => t₁_ne_root h.1.symm]
  | m5 a =>
    obtain ⟨rfl, rfl, hV, hS⟩ := hp
    refine ⟨trivial, ?_, rfl, 0, protoA, 1, by rw [hV]; rfl, Nat.one_pos, by decide,
      fun h => absurd h (by decide), rfl,
      ⟨fun _ h => (by cases h), fun h => (by cases h), fun h => (by cases h), ?_⟩,
      BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
      Res.emp, a, (join_emp a).comm, rfl,
      ⟨⟨rfl, rfl, by rw [hV, BarView.without_empty]; exact vM_arrive, hS⟩, ha⟩⟩
    · -- the level rule across kinds: main's slot of `R` has no meeting ahead
      intro sl π n _ _ r t π' p hr
      obtain ⟨-, rfl, rfl, rfl⟩ := soloR_inv hS hr
      intro j h1 h2 _
      exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl 1)
    · -- the observer gate: main holds the right at phase `1`
      intro _ _ c hc
      obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
      exact ⟨1, by rw [hV]; simp [vM, oIdx0], Nat.le_refl 1⟩
  | m6 a =>
    obtain ⟨rfl, rfl, hV, hS⟩ := hp
    exact ⟨trivial, .inr (.inr ⟨0, protoA, 1, by rw [hV]; simp [vP, oIdx0], Nat.one_pos,
      by decide, rfl, by rw [hV]; exact vP_level _, ⟨⟨rfl, rfl, hV, hS⟩, ha⟩,
      ⟨⟨by rw [hV]; exact vP_idle, idle_of_solo _ hS⟩, ha⟩⟩)⟩
  | m7 => exact ⟨hp, ha⟩
  | t0 a r =>
    obtain ⟨rfl, rfl, rfl, hV, hS⟩ := hp
    exact ⟨trivial, .inr (.inr ⟨0, protoA, 0, by rw [hV]; simp [vT, oIdx0], Nat.one_pos,
      by decide, rfl, by rw [hV]; exact vT_level _, ⟨⟨rfl, rfl, rfl, hV, hS⟩, ha⟩,
      ⟨⟨rfl, rfl, by rw [hV]; exact vT_move, hS⟩, ha⟩⟩)⟩
  | t1 r =>
    obtain ⟨rfl, rfl, hV, hS⟩ := hp
    refine ⟨trivial, cross_meet hS fun b s π n h => ?_, V.2.1, fun _ _ _ h => h, ?_,
      fun π p j hp _ _ _ _ => ?_,
      rq, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, by decide,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl, levelOk_of_solo _ hS _,
      Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl,
      fun _ => ⟨⟨rfl, .inr ⟨rfl, without_self_none _, solo_set _ hS 1, fun _ => rfl⟩⟩, ha⟩⟩
    · rw [hV] at h
      obtain ⟨h1, h2, -⟩ := vT_inv h
      exact ⟨h1, h2⟩
    · -- the meeting may carry the right, at phase `1`
      rw [hV]
      intro b s π e h
      obtain ⟨rfl, rfl, -, -⟩ := vT_inv h
      exact ⟨by decide, fun h => absurd h (by decide)⟩
    · -- the tester hands the right in
      obtain ⟨-, -, rfl, rfl⟩ := soloR_inv hS hp
      refine ⟨?_, fun _ => rfl⟩
      show V.2.1 = if t₁ = t₁ ∧ rq.live j = [t₁, .root] then vT 1 else BarView.empty
      rw [ite_eq_left ⟨rfl, rfl⟩, hV]
  | t2 => exact ⟨hp, ha⟩

/-- **The program's specification** with the combined logic, by its parts: the meeting carries the
right from the tester to main (`mIn`, `mOut`, `mSplit`). -/
def specS : SyncSpec prog Unit where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  meetIn := mIn
  meetOut := mOut
  meet_split := mSplit
  triple i x V c := by
    simp only [withS_S0]
    exact triple_pure i x V c (nx_ok i x V c)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := (sep_elim_left ha fun _ h => h.1).elim
  wake _ _ _ _ _ _ _ _ _ _ h := h.1.elim
  leave i x V b n c sl π o s h a hv _ G hG _ ha := by
    -- the leave of phase `0`: main resumes at its meeting
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨a₁, a₂, hj, ⟨⟨rfl, rfl, rfl, rfl, hV, hS⟩, he⟩, hp⟩ := ha
    rw [hV] at hv
    obtain ⟨rfl, -, -, -⟩ := mv_inv hv
    obtain rfl : a₁ = Res.emp := he
    obtain rfl : a = a₂ := Res.Join.emp_left_iff.1 hj
    exact ⟨⟨rfl, rfl, rfl, hV, hS⟩, hp⟩
  gathered i x V r n val f π j g o s h a hv _ Ws G hG _ ha := by
    -- the meeting's leave: main takes the right, the tester nothing
    obtain ⟨a₁, a₂, hj, ⟨⟨rfl, hw⟩, he⟩, hp⟩ := ha
    obtain rfl : a₁ = Res.emp := he
    obtain rfl : a = a₂ := Res.Join.emp_left_iff.1 hj
    obtain ⟨hGe, hT⟩ := hG
    rcases hw with ⟨rfl, hV, hS, hf⟩ | ⟨rfl, hN, hS, hf⟩
    · obtain ⟨-, -, rfl, hj1⟩ := soloR_inv hS hv
      obtain rfl : j = 0 := by omega
      rw [ite_eq_left ⟨rfl, rfl⟩, hT rfl] at hGe
      rw [hf, hGe, hV, mv_union]
      exact ⟨⟨rfl, rfl, rfl, hS⟩, hp⟩
    · obtain ⟨-, -, rfl, -⟩ := soloR_inv hS hv
      rw [ite_eq_right fun h => t₁_ne_root h.1] at hGe
      rw [hf, hGe, union_bnone hN]
      exact ⟨⟨BarView.empty_idle, idle_of_solo _ hS⟩, hp⟩

/-- **The program's specification** at the combined component, with the meeting's carry. -/
def spec : SyncPSpec prog Unit specS.carry specS.rcarry := specS.toSyncPSpec

/-! ## Every schedule: no fault, and the right is not lapped -/

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, holding no entry or slot and owning nothing. -/
theorem start_inv (po : POrc) :
    PInv spec po (Ghost.start fun _ => (), BarGhost.empty, RdvGhost.empty, fun _ => 0) k₀ := by
  refine SyncSpec.init specS po () mem₀_wf ?_
  show own (emp ∗ pf (IvP Tid.root (Perms.empty, BarView.empty, RdvView.empty, 0) .m0)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm,
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩

/-- **No barrier or rendezvous fault, `stuck` included**, in every interleaving. -/
theorem no_bar_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i b : Tid} {why : BarFail} (hr : Reach prog po k₀ l k)
    (he : MoveFault prog po k i l' (.bar b why) k') : False :=
  SyncPSpec.no_bar_fault spec (start_inv po) hr he

/-- **No join fault** in every interleaving. -/
theorem no_join_fault (po : POrc) {l l' : List (Ev Nat Unit)} {k k' : Cfg TM TM Nat K Nat}
    {i t : Tid} (hr : Reach prog po k₀ l k) {why : JoinFail}
    (he : MoveFault prog po k i l' (.join t why) k') : False :=
  FVM.Concurrency.no_join_fault spec (start_inv po) hr he

/-- **The scheduler-driven run ends in no join fault, no barrier or rendezvous fault and no
disallowed error**, at every pool oracle. -/
theorem run_ok (po : POrc) {l : List (Ev Nat Unit)} {k' : Cfg TM TM Nat K Nat} {i : Tid}
    {f : Fault TErr} (h : run prog po k₀ = .ret l (.error (i, f), k')) :
    ∃ e, f = .err e ∧ (TErr.kind e).allowed = true :=
  run_safe spec (fun _ _ _ _ => rfl) po (start_inv po) h

/-- **The observer right is not lapped**: in every interleaving, at a ghost state of the
invariant, a thread whose view holds the observer right of a barrier of protocol `protoA` at phase
`n < 2` finds that barrier at phase `n` or `n + 1` (`BarOk.obs_lag`). The observer gate
(`BarProtocol.ObsGate`) is what makes it hold here: main arrives at phase `1` only holding the
right at phase `1`, so while the tester holds it at phase `0`, the barrier cannot pass phase `1`. -/
theorem not_lapped (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) :
    ∃ g, PInv spec po g k ∧ ∀ t a n, n < 2 →
      g.2.1.view t a (protoA.oIdx 0) = some (protoA, n) →
      ∃ o, k.bar? a = some o ∧ (o.phase = n ∨ o.phase = n + 1) := by
  obtain ⟨g, hg, -⟩ := adequacy spec (start_inv po) hr
  refine ⟨g, hg, fun t a n hn hv => ?_⟩
  have hb : BarsOk g.2.1 k _ := hg.2.2.1.2.1
  obtain ⟨hbp, sg, hsl, hwho, hent⟩ := BarGhost.view_eq_some hv
  obtain ⟨o, ho, hok⟩ := hb.object a protoA hbp
  have hc : 0 < protoA.observers := Nat.one_pos
  have hsl' : g.2.1.slot a (protoA.oIdx 0) = some (.idle t n) := by
    rcases hok.obs 0 hc with e | ⟨t', m, e⟩ <;> rw [hsl] at e <;> cases e
    simp only [BarSlot.who, BarSlot.entry] at hwho hent
    subst hwho
    rw [hsl, hent]
  refine ⟨o, ho, ?_⟩
  rcases hok.obs_lag hc hsl' hn with h | h <;> omega

/-! ## The configurations before phase `0` completes -/

/-- Barrier `A` as created, at phase `0`. -/
def B0 : Bar := Bar.mk' a₀ 1 false false

/-- Rendezvous `R` as created, no meeting open. -/
def R0 : Rdv := Rdv.mk' r₀ true true

/-- The tester's test of phase `0` of `A`. -/
def tst : Status TM K Nat :=
  .blocked (.bar (.test a₀ (.phase 0) (fun t => if t then .t1 r₀ else .t0 a₀ r₀)))

/-- Main's arrival at phase `0` of `A`. -/
def arr : Status TM K Nat := .blocked (.bar (.arrive a₀ [] (.m4 a₀ r₀)))

/-- A configuration once the tester is spawned and before phase `0` completes: main at `sm`, the
tester at `st`, barrier `A` at phase `0`, rendezvous `R` with no meeting open. -/
def cfg (sm st : Status TM K Nat) : Cfg TM TM Nat K Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := sm, kids := 3 },
      { id := t₁, st := mem₀, status := st }], bars := [B0], rdvs := [R0] }

/-- Main's creation of `A`. -/
def newA : Status TM K Nat := .blocked (.bar (.new 1 false (fun a => .m1 a) false))

/-- Main's creation of `R`. -/
def newR : Status TM K Nat := .blocked (.bar (.rdv (.new true (fun r => .m2 a₀ r) true)))

/-- Main at the creation of `A`. -/
def N1 : Cfg TM TM Nat K Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := newA }] }

/-- Main about to create `R`. -/
def N2 : Cfg TM TM Nat K Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := .run (.m1 a₀), kids := 1 }],
    bars := [B0] }

/-- Main at the creation of `R`. -/
def N3 : Cfg TM TM Nat K Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := newR, kids := 1 }],
    bars := [B0] }

/-- Main about to spawn the tester. -/
def N4 : Cfg TM TM Nat K Nat :=
  { mem := mem₀, thr := [{ id := .root, st := mem₀, status := .run (.m2 a₀ r₀), kids := 2 }],
    bars := [B0], rdvs := [R0] }

/-- A move of thread `i` from `k` to `k'` without a fault. -/
def Goes (po : POrc) (k : Cfg TM TM Nat K Nat) (i : Tid) (k' : Cfg TM TM Nat K Nat) : Prop :=
  ∃ l, move prog po k i = some (.ret l (.ok (), k'))

/-- Main's creation request for `A`. -/
theorem go0 (po : POrc) : Goes po k₀ .root N1 := ⟨_, rfl⟩
/-- Main's creation of `A`, at phase `0`. -/
theorem go1 (po : POrc) : Goes po N1 .root N2 := ⟨_, rfl⟩
/-- Main's creation request for `R`. -/
theorem go2 (po : POrc) : Goes po N2 .root N3 := ⟨_, rfl⟩
/-- Main's creation of `R`. -/
theorem go3 (po : POrc) : Goes po N3 .root N4 := ⟨_, rfl⟩
/-- Main's spawn of the tester. -/
theorem go4 (po : POrc) : Goes po N4 .root (cfg (.run (.m3 a₀ r₀)) (.run (.t0 a₀ r₀))) :=
  ⟨_, rfl⟩
/-- Main's step to its arrival. -/
theorem go5 (po : POrc) (st : Status TM K Nat) : Goes po (cfg (.run (.m3 a₀ r₀)) st) .root
    (cfg arr st) := ⟨_, rfl⟩
/-- The tester's step to its test. -/
theorem go6 (po : POrc) (sm : Status TM K Nat) : Goes po (cfg sm (.run (.t0 a₀ r₀))) t₁
    (cfg sm tst) := ⟨_, rfl⟩
/-- **The tester's test before phase `0` completes**: false, it tests again; nothing else
changes. -/
theorem go7 (po : POrc) (sm : Status TM K Nat) : Goes po (cfg sm tst) t₁
    (cfg sm (.run (.t0 a₀ r₀))) := ⟨_, rfl⟩

/-! ## Fair termination -/

/-- The bad ends: a stop with a thread not finished, or a fault. -/
abbrev bad : Out TM TM TErr Nat K Nat → Prop := Out.Bad (fun _ => True) prog.poolKinds

/-- The move a match of `go_arr`'s form names. -/
theorem goes_of_match {po : POrc} {k : Cfg TM TM Nat K Nat} {i : Tid} {n : Nat}
    (h : (match move prog po k i with
      | some (.ret _ (.ok (), k')) => allEnd? prog po bad n k'
      | _ => false) = true) : ∃ k', Goes po k i k' ∧ allEnd? prog po bad n k' = true := by
  split at h
  · next l k' hm => exact ⟨k', ⟨l, hm⟩, h⟩
  · cases h

/-- Main's arrival completes phase `0`: from where it leads, every interleaving ends within `16`
moves. -/
theorem go_arr (po : POrc) {st : Status TM K Nat} (h : st = .run (.t0 a₀ r₀) ∨ st = tst) :
    ∃ k', Goes po (cfg arr st) .root k' ∧ allEnd? prog po bad 16 k' = true :=
  goes_of_match (by rcases h with rfl | rfl <;> rfl)

/-- At the start, main alone can move. -/
theorem rd0 : k₀.readyList = [.root] := rfl
/-- At its creation request for `A`, main alone can move. -/
theorem rd1 : N1.readyList = [.root] := rfl
/-- Before creating `R`, main alone can move. -/
theorem rd2 : N2.readyList = [.root] := rfl
/-- At its creation request for `R`, main alone can move. -/
theorem rd3 : N3.readyList = [.root] := rfl
/-- Before the spawn, main alone can move. -/
theorem rd4 : N4.readyList = [.root] := rfl
/-- Once the tester is spawned and before phase `0` completes, both threads can move. -/
theorem rd5 (sm st : Status TM K Nat) (h1 : sm = .run (.m3 a₀ r₀) ∨ sm = arr)
    (h2 : st = .run (.t0 a₀ r₀) ∨ st = tst) : (cfg sm st).readyList = [.root, t₁] := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rfl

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

/-- The configurations where the tester spins: spawned, phase `0` open. -/
def Spin (k : Cfg TM TM Nat K Nat) : Prop :=
  ∃ sm st, (sm = .run (.m3 a₀ r₀) ∨ sm = arr) ∧ (st = .run (.t0 a₀ r₀) ∨ st = tst) ∧
    k = cfg sm st

/-- The configurations before phase `0` completes. -/
def Early (k : Cfg TM TM Nat K Nat) : Prop := k = k₀ ∨ k = N1 ∨ k = N2 ∨ k = N3 ∨ k = N4 ∨ Spin k

/-- **The tester can spin**: from a configuration where it spins, no number of moves bounds every
interleaving. -/
theorem spin_not_ends (po : POrc) {k : Cfg TM TM Nat K Nat} (h : Spin k) : ¬ Ends po k := by
  obtain ⟨sm, st, hsm, hst, rfl⟩ := h
  rintro ⟨n, hn⟩
  have key : ∀ n, ¬ allEnd? prog po bad n (cfg sm (.run (.t0 a₀ r₀))) = true ∧
      ¬ allEnd? prog po bad n (cfg sm tst) = true := by
    intro n
    induction n with
    | zero => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | succ n ih =>
      have hr : (cfg sm (.run (.t0 a₀ r₀))).readyList = [.root, t₁] := rd5 _ _ hsm (.inl rfl)
      have hr' : (cfg sm tst).readyList = [.root, t₁] := rd5 _ _ hsm (.inr rfl)
      obtain ⟨l, hm⟩ := go6 po sm
      obtain ⟨l', hm'⟩ := go7 po sm
      exact ⟨fun h => ih.2 (allEnd?_move h (by rw [hr]; simp) hm),
        fun h => ih.1 (allEnd?_move h (by rw [hr']; simp) hm')⟩
  rcases hst with rfl | rfl
  · exact (key n).1 hn
  · exact (key n).2 hn

/-- Where main alone can move, to a configuration from which no number of moves bounds every
interleaving, none bounds them. -/
theorem not_ends_back {po : POrc} {k k' : Cfg TM TM Nat K Nat} (hr : k.readyList = [.root])
    (hg : Goes po k .root k') (h : ¬ Ends po k') : ¬ Ends po k := fun ⟨n, hn⟩ => by
  cases n with
  | zero => cases hn
  | succ n => obtain ⟨l, hm⟩ := hg; exact h ⟨n, allEnd?_move hn (by rw [hr]; simp) hm⟩

/-- No configuration before phase `0` completes is one from which every interleaving ends. -/
theorem early_not_ends (po : POrc) {k : Cfg TM TM Nat K Nat} (h : Early k) : ¬ Ends po k := by
  have h5 := spin_not_ends po ⟨_, _, .inl rfl, .inl rfl, rfl⟩
  have h4 := not_ends_back rd4 (go4 po) h5
  have h3 := not_ends_back rd3 (go3 po) h4
  have h2 := not_ends_back rd2 (go2 po) h3
  have h1 := not_ends_back rd1 (go1 po) h2
  rcases h with rfl | rfl | rfl | rfl | rfl | h
  · exact not_ends_back rd0 (go0 po) h1
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact spin_not_ends po h

/-- Main's rank before phase `0` completes: what it has left to do. -/
def mrank (k : Cfg TM TM Nat K Nat) : Nat :=
  match k.get .root with
  | some th => match th.status with
    | .run .m0 => 7
    | .blocked (.bar (.new _ _ _ _)) => 6
    | .run (.m1 _) => 5
    | .blocked (.bar (.rdv (.new _ _ _))) => 4
    | .run (.m2 _ _) => 3
    | .run (.m3 _ _) => 2
    | .blocked (.bar (.arrive _ _ _ _)) => 1
    | _ => 0
  | none => 0

open Classical in
/-- **The measure**: the least number of moves within which every interleaving ends, where there
is one; before phase `0` completes, main's rank above every such number. -/
noncomputable def ν (po : POrc) (k : Cfg TM TM Nat K Nat) : Nat :=
  if Ends po k then fuel po k else mrank k + 17

/-- What a move from a configuration before phase `0` completes does: main's move lowers its rank
or completes the phase, from where every interleaving ends within `16` moves; the tester's keeps
main's rank and leaves main able to move. -/
def EarlyStep (po : POrc) (k : Cfg TM TM Nat K Nat) (i : Tid) (k' : Cfg TM TM Nat K Nat) : Prop :=
  (Early k' ∧ (i = .root → mrank k' < mrank k) ∧
      (i ≠ .root → mrank k' = mrank k ∧ Tid.root ∈ k'.readyList)) ∨
    (i = .root ∧ allEnd? prog po bad 16 k' = true)

/-- A move of main alone from one configuration before phase `0` completes to another, of lower
rank. -/
theorem early_root {po : POrc} {k k' : Cfg TM TM Nat K Nat} (hr : k.readyList = [.root])
    {i : Tid} (hi : i ∈ k.readyList) (hg : Goes po k .root k') (he : Early k')
    (hlt : mrank k' < mrank k) : ∃ k'', Goes po k i k'' ∧ EarlyStep po k i k'' := by
  rw [hr, List.mem_singleton] at hi; subst hi
  exact ⟨k', hg, .inl ⟨he, fun _ => hlt, fun h => absurd rfl h⟩⟩

/-- **Every move from a configuration before phase `0` completes**, without a fault. -/
theorem early_go (po : POrc) {k : Cfg TM TM Nat K Nat} (h : Early k) {i : Tid}
    (hi : i ∈ k.readyList) : ∃ k', Goes po k i k' ∧ EarlyStep po k i k' := by
  rcases h with rfl | rfl | rfl | rfl | rfl | ⟨sm, st, hsm, hst, rfl⟩
  · exact early_root rd0 hi (go0 po) (.inr (.inl rfl)) (by show 6 < 7; decide)
  · exact early_root rd1 hi (go1 po) (.inr (.inr (.inl rfl))) (by show 5 < 6; decide)
  · exact early_root rd2 hi (go2 po) (.inr (.inr (.inr (.inl rfl)))) (by show 4 < 5; decide)
  · exact early_root rd3 hi (go3 po) (.inr (.inr (.inr (.inr (.inl rfl)))))
      (by show 3 < 4; decide)
  · exact early_root rd4 hi (go4 po) (.inr (.inr (.inr (.inr (.inr ⟨_, _, .inl rfl, .inl rfl,
      rfl⟩))))) (by show 2 < 3; decide)
  · rw [rd5 _ _ hsm hst] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · rcases hsm with rfl | rfl
      · exact ⟨_, go5 po st, .inl ⟨.inr (.inr (.inr (.inr (.inr ⟨_, _, .inr rfl, hst, rfl⟩)))),
          fun _ => (by rcases hst with rfl | rfl <;> (show 1 < 2; decide)),
          fun h => absurd rfl h⟩⟩
      · obtain ⟨k', hg, he⟩ := go_arr po hst
        exact ⟨k', hg, .inr ⟨rfl, he⟩⟩
    · rcases hst with rfl | rfl
      · exact ⟨_, go6 po sm, .inl ⟨.inr (.inr (.inr (.inr (.inr ⟨_, _, hsm, .inr rfl, rfl⟩)))),
          fun h => absurd h t₁_ne_root, fun _ => ⟨by rcases hsm with rfl | rfl <;> rfl,
            by rw [rd5 _ _ hsm (.inr rfl)]; simp⟩⟩⟩
      · exact ⟨_, go7 po sm, .inl ⟨.inr (.inr (.inr (.inr (.inr ⟨_, _, hsm, .inl rfl, rfl⟩)))),
          fun h => absurd h t₁_ne_root, fun _ => ⟨by rcases hsm with rfl | rfl <;> rfl,
            by rw [rd5 _ _ hsm (.inl rfl)]; simp⟩⟩⟩

/-- A configuration before phase `0` completes has main able to move. -/
theorem early_ready {k : Cfg TM TM Nat K Nat} (h : Early k) : Tid.root ∈ k.readyList := by
  rcases h with rfl | rfl | rfl | rfl | rfl | ⟨sm, st, hsm, hst, rfl⟩
  · rw [rd0]; simp
  · rw [rd1]; simp
  · rw [rd2]; simp
  · rw [rd3]; simp
  · rw [rd4]; simp
  · rw [rd5 _ _ hsm hst]; simp

/-! ## The helper, from progress at the levels -/

/-- **The tester's view where it spins**, from its assertion: the observer right at phase `0` in
what it sees, and its slot of `R` alone at position `0`. -/
theorem tester_view {po : POrc} {g₀ : Ghost Unit} {bg : BarGhost Nat (Nat × Nat) Nat Nat}
    {rg : RdvGhost Nat (Nat × Nat) Nat Nat} {kd : Tid → Nat} {sm st : Status TM K Nat}
    (hk : PInv spec po (g₀, bg, rg, kd) (cfg sm st))
    (hst : st = .run (.t0 a₀ r₀) ∨ st = tst) :
    bg.mview t₁ = vT 0 ∧ SoloR (rg.view t₁) t₁ 0 := by
  obtain ⟨-, -, -, hown, hids⟩ := hk
  have hth : (cfg sm st).get t₁ = some { id := t₁, st := mem₀, status := st } := rfl
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hids.nodup, threadAssn_of hth rfl] at hown
  refine own_elim hown fun _ hr => sep_elim_right hr fun _ hb => sep_elim_left hb
    fun _ ha => sep_elim_left ha fun _ h => ?_
  have key : IvP t₁ (g₀.perms t₁, bg.mview t₁, rg.view t₁, kd t₁) (.t0 a₀ r₀) := by
    rcases hst with rfl | rfl
    · exact h.1
    · rcases h with ⟨_, _, _, _, _, hI, _⟩ | ⟨_, _, _, _, hI, _⟩ |
          ⟨_, _, _, _, _, _, _, _, hI, _⟩ <;>
        exact hI.1
  exact ⟨key.2.2.2.1, key.2.2.2.2⟩

/-- **No thread waits on a condition**, by its assertion. -/
theorem no_cond {po : POrc} {g : SyncG Unit Nat (Nat × Nat) Nat Nat} {k : Cfg TM TM Nat K Nat}
    (hk : PInv spec po g k) :
    ∀ u th q c, k.get u = some th → th.status ≠ .blocked (.cond q c) := by
  intro u th q c hth hst
  obtain ⟨-, hjd, -, hown, hids⟩ := hk
  have hj : th.joined = false := joined_false hjd hth (by rw [hst]; intro r h; cases h)
  rw [sepAll_pick _ (Cfg.mem_ids_of_get hth) hids.nodup, threadAssn_of hth hj, hst] at hown
  refine own_elim hown fun _ hr => sep_elim_right hr fun _ hb => sep_elim_left hb
    fun _ ha => sep_elim_left ha fun _ h => ?_
  exact h.1.elim

/-- **The tester spins where it tests an open phase** (`SpinsAt.of_obs`): its view holds the
observer right at phase `0`, which has not completed, and nothing else of `A`; it waits for no
phase and no meeting, so it sees its whole view (`MeetCarryOk.mview_eq`); and its slot of `R` is of
level `1`, above phase `0`'s. -/
theorem tester_spins {po : POrc} {g : SyncG Unit Nat (Nat × Nat) Nat Nat}
    {k : Cfg TM TM Nat K Nat} (hk : PInv spec po g k) (hs : Spin k) :
    SpinsAt g.2.1 g.2.2.1 k t₁ a₀ 0 := by
  obtain ⟨g₀, bg, rg, kd⟩ := g
  obtain ⟨sm, st, -, hst, rfl⟩ := hs
  obtain ⟨hV, hS⟩ := tester_view hk hst
  have hok := hk.2.2.1
  have hrw : (cfg sm st).rdvWait t₁ = none := by rcases hst with rfl | rfl <;> rfl
  have hmv : bg.mview t₁ = bg.view t₁ := hok.2.2.2.2.2.2.mview_eq fun r j v hw => by
    obtain ⟨n, -, hw'⟩ := hok.2.2.1.slot_waits r t₁ j v hw
    rw [hrw] at hw'; cases hw'
  rw [hmv] at hV
  refine SpinsAt.of_obs (c := 0) (π := protoA) (o := B0) hok.2.1 rfl (Nat.lt_irrefl 0)
    (by rw [hV]; rfl) Nat.one_pos (by decide) (by rw [hV]; exact vT_level _)
    (by rcases hst with rfl | rfl <;> rfl) hrw ?_
  intro r t' p π' hs hp
  change rg.slot r t' = _ at hs
  change rg.protocol r = _ at hp
  have hv : rg.view t₁ r t' = some (π', p) := by
    simp only [RdvGhost.view, hp, hs]
    exact ite_eq_left rfl
  obtain ⟨-, rfl, rfl, rfl⟩ := soloR_inv hS hv
  intro j _ _ _
  exact (by decide : (0 : Nat) < 1)

/-- The invariant: a configuration reached from the start, before phase `0` completes or from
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
  obtain ⟨g, hg, -⟩ := adequacy spec (start_inv po) hrch
  have hok := hg.2.2.1
  obtain ⟨u, hu, hns⟩ :=
    exists_ready_not_spinning hok.2.1 hok.2.2.1 hok.2.2.2.2.1 (no_cond hg) hr
  exact ⟨u, hu, fun ⟨hut, hs⟩ => hns a₀ 0 (hut ▸ tester_spins hg hs)⟩

/-- Before phase `0` completes, the helper is main. -/
theorem helper_root {k : Cfg TM TM Nat K Nat} {h : Tid} (he : Early k) (hh : Helper k h) :
    h = .root := by
  obtain ⟨hi, hns⟩ := hh
  rcases he with rfl | rfl | rfl | rfl | rfl | ⟨sm, st, hsm, hst, rfl⟩
  · rwa [rd0, List.mem_singleton] at hi
  · rwa [rd1, List.mem_singleton] at hi
  · rwa [rd2, List.mem_singleton] at hi
  · rwa [rd3, List.mem_singleton] at hi
  · rwa [rd4, List.mem_singleton] at hi
  · rw [rd5 _ _ hsm hst] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · rfl
    · exact absurd ⟨rfl, ⟨sm, st, hsm, hst, rfl⟩⟩ hns

/-- **Fair termination**: the program terminates at every schedule weakly fair to every thread,
with no bad end (`fairEnd_of_helper`). The helper is the thread that can move and does not spin
(`helper_exists`): main until its arrival completes phase `0`, any thread after. -/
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
      · refine ⟨⟨⟨_, hrch'⟩, .inr ⟨16, hE'⟩⟩, ?_⟩
        simp only [ν, hne, show Ends po k' from ⟨16, hE'⟩, ↓reduceIte]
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
      · simp only [ν, early_not_ends po he, show Ends po k' from ⟨16, hE'⟩, ↓reduceIte]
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

end FVM.Tests.Concurrency.PoolLogic.SpinMeet
