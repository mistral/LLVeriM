import FVM.Tests.Concurrency.PoolLogic.SyncRule

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.SyncRule`: a meeting and a phase in a loop

The shape of a program whose threads, in each of `N` rounds, meet at a collective operation,
then at their group's barrier, as a toy program of pure steps, proved with the combined logic
(`SyncPSpec`, the pool logic at `syncGhost`) for every `N` and under every schedule. Nothing is
handed in or taken out at either (`pre` and `post` are `emp`).

* **main** creates a strict barrier of two members with `N` phases (key `[0]` each), which is its
  child `0`, then a strict rendezvous of members `A` and `B` with `N` meetings, each listing
  `[A, B]`, its child `1`; it spawns `A` (child `2`) and `B` (child `3`), passing each its
  rendezvous slot and one barrier slot, and finishes with `0`;
* **`A` and `B`** each loop `N` times: meet at the rendezvous with member list `[A, B]` and payload
  the round's number, then arrive at the barrier and leave it; after the `N` rounds each finishes
  with `N`.

A thread waits at a meeting, then at a phase, then at a meeting again: with one level per
rendezvous and one per barrier, the level rule across kinds asks the rendezvous's level to be both
below and above the barrier's, so from two rounds on no levels prove the loop. With a level per
meeting and per phase (meeting `j` at `2 * j`, phase `n` at `2 * n + 1`, so
`R#0 < B#0 < R#1 < B#1 < …`), it holds at every arrival: at meeting `j` the barrier slot is at
phase `j`, of level `2 * j + 1` (`RdvCross`); at phase `j` the rendezvous slot is at position
`j + 1`, every meeting ahead of level at least `2 * j + 2` (`BarCross`).

Proved for every `N`, under every schedule: `A` and `B` both end with `N` (`worker_result`); no
barrier or rendezvous fault, a pool stuck at either included (`no_bar_fault`). The program is also
run under a few schedules (`outs`), with the result the theorem gives.
-/

namespace FVM.Tests.Concurrency.PoolLogic.SyncLoop

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L SA QEk mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf S0 withS_S0 join_emp RW NoSlot idle_of_noSlot
  outs Solo Holds holds_add noSlot_of_holds holds_give idle_of_solo levelOk_of_solo solo_set)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (tA tB tA_ne_tB BW SV SG BNone)

/-! ## The program -/

/-- The controls: main creates the barrier (`m0`), then the rendezvous (`m1 b`), then has spawned
`n` workers (`ms b r n`); a worker before round `k` meets at `r` (`w b r k`), then arrives at `b`
(`ar b r k`). -/
inductive K where
  /-- main creates the barrier -/
  | m0
  /-- main creates the rendezvous, having created barrier `b` -/
  | m1 (b : Tid)
  /-- main has spawned `n` workers, for barrier `b` and rendezvous `r` -/
  | ms (b r : Tid) (n : Nat)
  /-- a worker before round `k`: it meets at `r`, or finishes after the last round -/
  | w (b r : Tid) (k : Nat)
  /-- a worker in round `k`, past the meeting: it arrives at `b` -/
  | ar (b r : Tid) (k : Nat)

/-- **What a step of a thread at a control ends in**, for `N` rounds: main creates a strict
barrier of two members, then a strict rendezvous, both keeping exit order, spawns worker `n`, for
`n < 2`, then finishes with `0`; a worker in round `k < N` meets with member list `[A, B]`,
bringing `k`, then arrives at the barrier with key `[0]` and goes on to round `k + 1`; at round
`N` it finishes with `N`. -/
def nxOf (N : Nat) : Tid → K → Next TM TM K Nat
  | _, .m0 => .block (.bar (.new 2 true (fun b => .m1 b) true))
  | _, .m1 b => .block (.bar (.rdv (.new true (fun r => .ms b r 0) true)))
  | _, .ms b r n => if n < 2 then .spawn (.w b r 0) mem₀ fun _ => .ms b r (n + 1) else .done 0
  | _, .w b r k =>
    if k < N then .block (.bar (.rdv (.meet r [] [tA, tB] [k] .sync fun _ => .ar b r k)))
    else .done k
  | _, .ar b r k => .block (.bar (.arrive b [0] (.w b r (k + 1))))

/-- The program of `N` rounds: pure steps. -/
def prog (N : Nat) : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun i c => pure (nxOf N i c), kind := TErr.kind }

/-! ## The protocols -/

/-- **The barrier's protocol**: two slots, `N` phases of key `[0]`, strict, phase `n` at level
`2 * n + 1`, between meetings `n` and `n + 1`; nothing handed in or taken out. -/
def bp (N : Nat) : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 2
  phases := N
  level n := 2 * n + 1
  strict := true
  key _ := [0]
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h

/-- **The rendezvous's protocol**: members `A` and `B`, `N` meetings of both, strict and keeping
exit order, meeting `j` at level `2 * j` (rising along each member's meetings); nothing handed in
or taken out. -/
def rp (N : Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [tA, tB]
  meetings := N
  level j := 2 * j
  strict := true
  exitOrd := true
  key _ := []
  mem _ := [tA, tB]
  pre _ _ _ := emp
  post _ _ _ := emp
  slots_nodup := by decide
  mem_nodup _ _ := by decide
  mem_slots _ _ _ h := h
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ h _ _ _ := Nat.mul_le_mul_left 2 h
  rule _ _ _ _ h := h

-- the levels interleave: meeting `0`, phase `0`, meeting `1`, phase `1`, meeting `2`
#guard [(rp 3).level 0, (bp 3).level 0, (rp 3).level 1, (bp 3).level 1, (rp 3).level 2] ==
  [0, 1, 2, 3, 4]

/-! ## Slots held -/

/-- A slot alone gives the protocol and position of every slot the view holds. -/
theorem solo_eq {π π' : RdvProtocol Nat (Nat × Nat) Nat Nat} {W : RW} {r r' t t' : Tid}
    {p p' : Nat} (hS : Solo π W r t p) (h : W r' t' = some (π', p')) : π' = π ∧ p' = p := by
  by_cases he : r' = r ∧ t' = t
  · obtain ⟨rfl, rfl⟩ := he; rw [hS.1] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [hS.2 r' t' he] at h; cases h

/-- `W` holds the slots `n, n + 1, …` below `2` of barrier `b`, of `N` phases, at phase `0`, and
nothing else: what main holds after its `n`-th spawn. -/
def BFrom (N : Nat) (W : BW) (b : Tid) (n : Nat) : Prop :=
  ∀ b' s, W b' s = if b' = b ∧ n ≤ s ∧ s < 2 then some (bp N, 0) else none

/-- `W` holds slot `s` of barrier `b`, of `N` phases, alone, at phase `n`. -/
def BSolo (N : Nat) (W : BW) (b : Tid) (s n : Nat) : Prop :=
  W b s = some (bp N, n) ∧ ∀ b' s', ¬ (b' = b ∧ s' = s) → W b' s' = none

/-- A creator's slots: both slots of the new barrier, at phase `0`. -/
theorem bfrom_add {N : Nat} {W : BW} (hW : BNone W) (b : Tid) :
    BFrom N (W.add b (bp N)) b 0 := by
  intro b' s
  by_cases h : b' = b
  · subst h; by_cases hs : s < 2 <;> simp [BarView.add, bp, hs]
  · simp [BarView.add, h, hW b' s]

/-- A spawn passing slot `n` of `b`: the gift is part of the view, the parent keeps the slots
above it, and the child holds slot `n` alone. -/
theorem bfrom_give {N : Nat} {W : BW} {b : Tid} {n : Nat} (hW : BFrom N W b n) (hn : n < 2) :
    (BarView.empty.set b n (some (bp N, 0))).Sub W ∧
      BFrom N (W.without (BarView.empty.set b n (some (bp N, 0)))) b (n + 1) ∧
      BSolo N (BarView.empty.set b n (some (bp N, 0))) b n 0 := by
  refine ⟨fun b' s y hy => ?_, fun b' s => ?_, by simp [BarView.set], fun b' s h => ?_⟩
  · simp only [BarView.set, BarView.empty] at hy
    split at hy
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; cases hy; rw [hW]; simp [hn]
    · cases hy
  · simp only [BarView.without, BarView.set, BarView.empty, hW b' s]
    by_cases h1 : b' = b
    · subst h1
      by_cases h2 : s = n
      · subst h2; simp <;> omega
      · have e : (n ≤ s ∧ s < 2) ↔ (n + 1 ≤ s ∧ s < 2) := by omega
        simp [h2, e]
    · simp [h1]
  · show (if b' = b ∧ s = n then _ else _) = none
    rw [ite_eq_right h]; rfl

/-- After both spawns main holds no barrier slot, so every slot's phases are over. -/
theorem bfrom_idle {N : Nat} {W : BW} {b : Tid} (h : BFrom N W b 2) : W.Idle :=
  fun b' s _ _ h' => by
    rw [h b' s] at h'
    split at h'
    · rename_i hc; have := hc.2.1; have := hc.2.2; omega
    · cases h'

/-- A slot alone gives the protocol and phase of every barrier slot the view holds. -/
theorem bsolo_eq {N : Nat} {W : BW} {b b' : Tid} {s s' n n' : Nat}
    {π : BarProtocol Nat (Nat × Nat) Nat Nat} (hS : BSolo N W b s n)
    (h : W b' s' = some (π, n')) : π = bp N ∧ n' = n := by
  by_cases he : b' = b ∧ s' = s
  · obtain ⟨rfl, rfl⟩ := he; rw [hS.1] at h; cases h; exact ⟨rfl, rfl⟩
  · rw [hS.2 b' s' he] at h; cases h

/-- A slot alone, moved to phase `n'`. -/
theorem bsolo_set {N : Nat} {W : BW} {b : Tid} {s n : Nat} (hS : BSolo N W b s n) (n' : Nat) :
    BSolo N (W.set b s (some (bp N, n'))) b s n' :=
  ⟨by simp [BarView.set], fun b' s' h => by
    simp only [BarView.set, ite_eq_right h]; exact hS.2 b' s' h⟩

/-- With a slot alone, the level rule holds at its arrivals. -/
theorem bsolo_levelOk {N : Nat} {W : BW} {b : Tid} {s n : Nat} (hS : BSolo N W b s n)
    (lv : Nat) : W.LevelOk b s lv :=
  fun b' s' _ _ hne h' _ => by rw [hS.2 b' s' hne] at h'; cases h'

/-- A slot alone, past the barrier's last phase: every slot's phases are over. -/
theorem bsolo_idle {N : Nat} {W : BW} {b : Tid} {s : Nat} (hS : BSolo N W b s N) : W.Idle := by
  intro b' s' π n h
  obtain ⟨rfl, rfl⟩ := bsolo_eq hS h
  rw [BarProtocol.nextAt_of_lt (by simp [bp])]
  exact Nat.le_refl _

/-! ## The specification -/

/-- What thread `i` knows at a control, with view `V`. Main: it is the root; before creating the
barrier, its count is `0` and it holds no slot; before creating the rendezvous, its count is `1`
and it holds both barrier slots; having spawned `n` workers, its count is `n + 2` and it holds the
slots of both kinds of the workers not spawned yet. A worker before round `k`: it is `A` or `B`,
`k` is at most `N`, it holds its rendezvous slot alone, at position `k`, and one barrier slot
alone, at phase `k`; in round `k`, past the meeting: the same, `k` below `N`, its rendezvous slot
at position `k + 1`. -/
def IvP (N : Nat) (i : Tid) (V : SV) : K → Prop
  | .m0 => i = Tid.root ∧ V.2.2.2 = 0 ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .m1 b => i = Tid.root ∧ V.2.2.2 = 1 ∧ BFrom N V.2.1 b 0 ∧ NoSlot V.2.2.1
  | .ms b r n => i = Tid.root ∧ n ≤ 2 ∧ V.2.2.2 = n + 2 ∧ BFrom N V.2.1 b n ∧
      Holds (rp N) V.2.2.1 r ([tA, tB].drop n)
  | .w b r k => i ∈ [tA, tB] ∧ k ≤ N ∧ Solo (rp N) V.2.2.1 r i k ∧
      ∃ s, s < 2 ∧ BSolo N V.2.1 b s k
  | .ar b r k => i ∈ [tA, tB] ∧ k < N ∧ Solo (rp N) V.2.2.1 r i (k + 1) ∧
      ∃ s, s < 2 ∧ BSolo N V.2.1 b s k

/-- A worker waits for meeting `k`, its rendezvous slot moved past it, to resume at its arrival at
phase `k`; or for phase `n`, its barrier slot moved past it, to resume before round `n + 1`. -/
def WtP (N : Nat) (i : Tid) (V : SV) : Wait TM K Nat → Prop
  | .bar (.rdv (.gathered r _ _ f)) => i ∈ [tA, tB] ∧ ∃ b k, k < N ∧
      Solo (rp N) V.2.2.1 r i (k + 1) ∧ (∃ s, s < 2 ∧ BSolo N V.2.1 b s k) ∧
      ∀ g, f g = .ar b r k
  | .bar (.phase b n c) => i ∈ [tA, tB] ∧ n < N ∧ (∃ s, s < 2 ∧ BSolo N V.2.1 b s (n + 1)) ∧
      ∃ r, c = .w b r (n + 1) ∧ Solo (rp N) V.2.2.1 r i (n + 1)
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (N : Nat) (i : Tid) (_ : Unit) (V : SV) (c : K) : SA :=
  fun _ _ _ => pf (IvP N i V c)

/-- Every thread but main finishes with `N`. -/
def Po (N : Nat) (i : Tid) (_ : Unit) (y : Nat) : SA :=
  fun _ _ _ => pf (i ≠ Tid.root → y = N)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (N : Nat) (i : Tid) (_ : Unit) (V : SV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ => pf (WtP N i V w)

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (N : Nat) (i : Tid) (x : Unit) (V : SV) (c : K)
    (h : ∀ o s hi r, Iv N i x V c o s hi r →
      nxK (SG K) L (Iv N) (Po N) (Wt' N) i x V (nxOf N i c) o s hi r) :
    LTriple L ((prog N).step i c) (Iv N i x V c) (nxK (SG K) L (Iv N) (Po N) (Wt' N) i x V)
      (QEk i) (fun _ => True) :=
  (LTriple.pure (Q := nxK (SG K) L (Iv N) (Po N) (Wt' N) i x V) (nxOf N i c)).conseq h
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **Every step of the program** ends as its assertion says: the creations, the spawns passing
slots of both kinds, the meeting of round `k` (the meeting rule, and the level rule across kinds:
the barrier slot is at phase `k`, of level `2 * k + 1`, above the meeting's `2 * k`), the arrival
of round `k` (the phase rule, and the level rule across kinds: every meeting ahead of the
rendezvous slot is of level at least `2 * k + 2`, above the phase's `2 * k + 1`), the ends. -/
theorem nx_ok (N : Nat) (i : Tid) (x : Unit) (V : SV) (c : K) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv N i x V c o s hi a) :
    nxK (SG K) L (Iv N) (Po N) (Wt' N) i x V (nxOf N i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | m0 =>
    obtain ⟨rfl, hc, hB, hN⟩ := hp
    intro _
    exact ⟨bp N, rfl, rfl, ⟨rfl, by rw [hc], bfrom_add hB _, hN⟩, ha⟩
  | m1 b =>
    obtain ⟨rfl, hc, hB, hN⟩ := hp
    exact ⟨rp N, rfl, rfl, ⟨rfl, Nat.zero_le _, by rw [hc], hB, holds_add (rp N) hN _⟩, ha⟩
  | ms b r n =>
    obtain ⟨rfl, hn2, hc, hB, hW⟩ := hp
    by_cases hn : n < 2
    · have e : nxOf N Tid.root (.ms b r n) = .spawn (.w b r 0) mem₀ fun _ => .ms b r (n + 1) :=
        ite_eq_left hn
      rw [e]
      intro t _ _ ⟨_, ht⟩
      rw [hc] at ht
      obtain ⟨hqb, hB', hBs⟩ := bfrom_give hB hn
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · have htA : t = tA := ht
        subst htA
        obtain ⟨hq, hW', hS⟩ := holds_give (rp N) hW (by simp [tA_ne_tB])
        exact ⟨(), (Perms.empty, _, RdvView.empty.set r tA (some (rp N, 0))),
          ⟨Perms.empty_sub _, hqb, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2.2 + 1 = _; omega, hB', hW'⟩, ha⟩,
          ⟨⟨by decide, Nat.zero_le _, hS, _, by decide, hBs⟩, rfl⟩⟩
      · have htB : t = tB := ht
        subst htB
        obtain ⟨hq, hW', hS⟩ := holds_give (rp N) hW (by simp)
        exact ⟨(), (Perms.empty, _, RdvView.empty.set r tB (some (rp N, 0))),
          ⟨Perms.empty_sub _, hqb, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2.2 + 1 = _; omega, hB', hW'⟩, ha⟩,
          ⟨⟨by decide, Nat.zero_le _, hS, _, by decide, hBs⟩, rfl⟩⟩
    · have e : nxOf N Tid.root (.ms b r n) = .done 0 := ite_eq_right hn
      rw [e]
      exact ⟨fun h => absurd rfl h, ha⟩
  | w b r k =>
    obtain ⟨hi, hk, hS, sl, hsl, hB⟩ := hp
    by_cases hkN : k < N
    · have e : nxOf N i (.w b r k) =
          .block (.bar (.rdv (.meet r [] [tA, tB] [k] .sync fun _ => .ar b r k))) :=
        ite_eq_left hkN
      rw [e]
      refine syncRequestAssn_meet_of (carryIn := BarCarry.none.carryIn) ?_
        ⟨rp N, k, k, hS.1, Nat.le_refl _, hkN, hi,
        fun _ h₁ h₂ => absurd (Nat.lt_of_le_of_lt h₁ h₂) (Nat.lt_irrefl _), rfl, rfl,
        levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl,
        fun _ => ⟨⟨hi, b, k, hkN, solo_set _ hS (k + 1), ⟨sl, hsl, hB⟩, fun _ => rfl⟩, ha⟩⟩
      -- the level rule across kinds: the meeting is `k`, the barrier slot at phase `k`
      intro π p j hp hpj _ _ hskip b' s' π' n' hb' _
      obtain ⟨rfl, hpk⟩ := solo_eq hS hp
      obtain ⟨rfl, hnk⟩ := bsolo_eq hB hb'
      have hjp : j ≤ p := Nat.le_of_not_lt fun h => hskip p (Nat.le_refl _) h hi
      rw [BarProtocol.nextAt_of_lt (show n' < (bp N).phases + 2 by show n' < N + 2; omega)]
      show 2 * j < 2 * n' + 1
      omega
    · have e : nxOf N i (.w b r k) = .done k := ite_eq_right hkN
      rw [e]
      exact ⟨fun _ => by omega, ha⟩
  | ar b r k =>
    obtain ⟨hi, hk, hS, sl, hsl, hB⟩ := hp
    refine ⟨?_, rfl, sl, bp N, k, hB.1, hsl, hk, fun _ => rfl, bsolo_levelOk hB _, rfl,
      rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
      BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl, Res.emp,
      a, Res.Join.emp_left_iff.2 rfl, rfl, ⟨hi, hk, ⟨sl, hsl, bsolo_set hB (k + 1)⟩, r, rfl, hS⟩,
      ha⟩
    -- the level rule across kinds: the rendezvous slot is past meeting `k`
    intro _ π n hb' _ r' t π' p hr' j hpj _ _
    obtain ⟨rfl, hnk⟩ := bsolo_eq hB hb'
    obtain ⟨rfl, hpk⟩ := solo_eq hS hr'
    show 2 * n + 1 < 2 * j
    omega

/-- **Every step ends as the component allows**: a thread finishes only with every slot of both
kinds over. -/
theorem end_ok (N : Nat) (i : Tid) (V : SV) (c : K) (h : IvP N i V c) :
    SyncEndOk V (nxOf N i c) := by
  cases c with
  | ms b r n =>
    obtain ⟨_, hn2, _, hB, hW⟩ := h
    by_cases hn : n < 2
    · have e : nxOf N i (.ms b r n) = .spawn (.w b r 0) mem₀ fun _ => .ms b r (n + 1) :=
        ite_eq_left hn
      rw [e]; trivial
    · have e : nxOf N i (.ms b r n) = .done 0 := ite_eq_right hn
      rw [e]
      obtain rfl : n = 2 := by omega
      exact ⟨bfrom_idle hB, idle_of_noSlot (noSlot_of_holds _ hW)⟩
  | w b r k =>
    obtain ⟨_, hk, hS, sl, -, hB⟩ := h
    by_cases hkN : k < N
    · have e : nxOf N i (.w b r k) =
          .block (.bar (.rdv (.meet r [] [tA, tB] [k] .sync fun _ => .ar b r k))) :=
        ite_eq_left hkN
      rw [e]; trivial
    · have e : nxOf N i (.w b r k) = .done k := ite_eq_right hkN
      rw [e]
      have hkN' : k = N := by omega
      rw [hkN'] at hS hB
      exact ⟨bsolo_idle hB, idle_of_solo (rp N) hS⟩
  | _ => trivial

/-- **The program's specification** with the combined logic, for `N` rounds. -/
def spec (N : Nat) : SyncPSpec (prog N) Unit where
  S := S0
  Inv := Iv N
  Post := Po N
  Wt := Wt' N
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact triple_pure N i x V c (nx_ok N i x V c)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stable _ _ _ _ _ st _ _ _ _ _ _ _ _ h := by
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ |
      (_ | ⟨_, _, _, ⟨_, _ | _, _, _, _ | _⟩⟩ | _ | _ | _ | _ | (_ | _ | _ | _)) | ⟨t, c⟩) <;>
      exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  ends i _ V c _ _ _ _ nx _ _ hown hr := by
    simp only [prog, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    exact end_ok N i V c (own_elim hown fun _ h => sep_elim_right h fun _ h => h.1)
  ob := by
    refine ⟨fun i x V b n c sl π o s hs a hv Ws G hG _ ha => ?_,
      fun i x V r n _ f π j g o s hs a hv _ _ G hG _ ha => ?_⟩
    · -- the barrier's leave: the worker resumes before its next round
      obtain rfl : G = BarView.empty := hG
      rw [BarView.union_empty]
      obtain ⟨_, _, hj, ⟨⟨hi, hn, ⟨sl', hsl', hB⟩, r, rfl, hS⟩, he⟩, hp⟩ := ha
      obtain ⟨rfl, -⟩ := bsolo_eq hB hv
      refine ⟨⟨hi, hn, hS, sl', hsl', hB⟩, ?_⟩
      subst he
      rw [Res.Join.emp_left_iff.1 hj]
      exact hp
    · -- the rendezvous's leave: the worker resumes at its arrival at the barrier
      obtain rfl : G = BarView.empty := hG
      rw [BarView.union_empty]
      obtain ⟨_, _, hj, ⟨⟨hi, b, k, hk, hS, ⟨sl, hsl, hB⟩, hf⟩, he⟩, hp⟩ := ha
      obtain ⟨rfl, -⟩ := solo_eq hS hv
      rw [hf]
      refine ⟨⟨hi, hk, hS, sl, hsl, hB⟩, ?_⟩
      subst he
      rw [Res.Join.emp_left_iff.1 hj]
      exact hp

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, holding no slot and owning nothing. -/
theorem start_inv (N : Nat) (po : POrc) : PInv (spec N) po ((SG K).start ()) k₀ := by
  refine PInv.init (spec N) po () mem₀_wf ?_
  show own (emp ∗ pf (IvP N Tid.root (Perms.empty, BarView.empty, RdvView.empty, 0) .m0)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm,
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩

/-- **`A` and `B` both end with `N`**, for every `N`, under every schedule: whenever either has
finished, unjoined, it has gone through the `N` rounds. -/
theorem worker_result (N : Nat) (po : POrc) {l : List (Ev Nat Unit)}
    {k : Cfg TM TM Nat K Nat} (hr : Reach (prog N) po k₀ l k) {t : Tid} (ht : t = tA ∨ t = tB)
    {th : Thr TM TM Nat K Nat} {y : Nat} (hth : k.get t = some th) (hd : th.status = .done y)
    (hj : th.joined = false) : y = N := by
  obtain ⟨_, _, hown⟩ := adequacy_done (spec N) (start_inv N po) hr hth hd hj
  have hne : t ≠ Tid.root := by rcases ht with rfl | rfl <;> exact Tid.child_ne_root _ _
  exact own_elim hown fun _ h => h.1 hne

/-- **No barrier or rendezvous fault, a pool stuck at either included**, for every `N`, under
every schedule. -/
theorem no_bar_fault (N : Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i b : Tid} {why : BarFail} (hr : Reach (prog N) po k₀ l k)
    (he : MoveFault (prog N) po k i l' (.bar b why) k') : False :=
  SyncPSpec.no_bar_fault (spec N) (start_inv N po) hr he

-- schedules of three and two rounds, and none: both workers end with the number of rounds
#guard outs (prog 3) k₀ [tA, tB] [] == [some 3, some 3]
#guard outs (prog 3) k₀ [tA, tB] [2, 1, 0, 2, 1, 0, 1, 2, 1, 1, 0, 1, 1, 0] == [some 3, some 3]
#guard outs (prog 3) k₀ [tA, tB] [1, 2, 2, 1, 0, 1, 2, 0, 1, 1, 1, 0, 0, 1] == [some 3, some 3]
#guard outs (prog 2) k₀ [tA, tB] [0, 0, 0, 1, 1, 1, 0, 1, 0, 1] == [some 2, some 2]
#guard outs (prog 0) k₀ [tA, tB] [] == [some 0, some 0]

end FVM.Tests.Concurrency.PoolLogic.SyncLoop
