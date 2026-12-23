import FVM.Tests.Concurrency.PoolLogic.RdvRule
import FVM.Libraries.Concurrency.PoolLogic.SyncRule
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Empty

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.SyncRule`: a rendezvous and a barrier together

The shape of a program whose threads meet at a collective operation, then at their group's
barrier, as a toy program of pure steps, proved with the combined logic (`SyncPSpec`, the pool
logic at `syncGhost`) for every input and under every schedule. Nothing is handed in or taken out
at either (`pre` and `post` are `emp`): the values travel in the rendezvous's payloads.

* **main** creates a strict barrier of two members (one phase, key `[0]`, level `1`), which is its
  child `0` (its assertion after the creation says so: the combined rule's creation clause names
  the id the pool gives, `barNewAssn` at `i.child kids`), then a strict rendezvous of members `A` and `B` (one meeting, level `0`), its child
  `1`; it spawns `A` (child `2`) and `B` (child `3`), with inputs `v 0` and `v 1`, passing each
  its rendezvous slot and one barrier slot, and finishes with `0`;
* **`A` and `B`** each (1) meet at the rendezvous with member list `[A, B]`, bringing their input,
  and add up the payloads of the gather; (2) arrive at the barrier and leave it; (3) finish with
  the sum.

The levels make the level rule across kinds hold: a worker waits at the meeting holding its
barrier slot, whose phase is not over, of a higher level (`RdvCross`); it waits at the barrier
once its rendezvous slot has no meeting ahead (`BarCross`).

Proved under every schedule: `A` and `B` both end with `v 0 + v 1` (`worker_result`); no barrier
or rendezvous fault, a pool stuck at either included (`no_bar_fault`). The program is also run
under a few schedules (`outs`), with the result the theorem gives.
-/

namespace FVM.Tests.Concurrency.PoolLogic.SyncRule

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L SA QEk mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf ch S0 withS_S0 join_emp NoSlot idle_of_noSlot
  outs Solo Holds holds_add noSlot_of_holds holds_give idle_of_solo levelOk_of_solo solo_set
  fixedGather fixed_rule)

/-! ## The program -/

/-- Thread `A`, main's child `2` (after the barrier and the rendezvous). -/
abbrev tA : Tid := ch 2

/-- Thread `B`, main's child `3`. -/
abbrev tB : Tid := ch 3

/-- `A` and `B` are distinct. -/
theorem tA_ne_tB : tA ≠ tB := by decide

/-- **The sum of a gather's payloads**, the first number of each. -/
def tot (g : Gather) : Nat := (g.map fun p => p.2.headD 0).sum

/-- The controls: main creates the barrier (`m0`), then the rendezvous (`m1 b`), then has spawned
`n` workers (`ms b r n`); a worker meets at `r` bringing `y` (`w b r y`), arrives at `b` holding
`y` (`ar b y`), finishes with `y` (`fin y`). -/
inductive K where
  /-- main creates the barrier -/
  | m0
  /-- main creates the rendezvous, having created barrier `b` -/
  | m1 (b : Tid)
  /-- main has spawned `n` workers, for barrier `b` and rendezvous `r` -/
  | ms (b r : Tid) (n : Nat)
  /-- a worker meets at `r`, bringing `y`, before arriving at `b` -/
  | w (b r : Tid) (y : Nat)
  /-- a worker arrives at `b`, holding `y` -/
  | ar (b : Tid) (y : Nat)
  /-- a worker finishes with `y` -/
  | fin (y : Nat)

/-- **What a step of a thread at a control ends in**, for inputs `v`: main creates a strict
barrier of two members, then a strict rendezvous, spawns worker `n` with input `v n`, for `n < 2`,
then finishes with `0`; a worker meets with member list `[A, B]`, bringing its value, resumes with
the sum of the payloads, arrives at the barrier with key `[0]`, then finishes with its value. -/
def nxOf (v : Nat → Nat) : Tid → K → Next TM TM K Nat
  | _, .m0 => .block (.bar (.new 2 true (fun b => .m1 b) true))
  | _, .m1 b => .block (.bar (.rdv (.new true (fun r => .ms b r 0) true)))
  | _, .ms b r n =>
    if n < 2 then .spawn (.w b r (v n)) mem₀ fun _ => .ms b r (n + 1) else .done 0
  | _, .w b r y => .block (.bar (.rdv (.meet r [] [tA, tB] [y] .sync fun g => .ar b (tot g))))
  | _, .ar b y => .block (.bar (.arrive b [0] (.fin y)))
  | _, .fin y => .done y

/-- The program, for inputs `v`: pure steps. -/
def prog (v : Nat → Nat) : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun i c => pure (nxOf v i c), kind := TErr.kind }

/-! ## The protocols -/

/-- Thread `t`'s input: `A` brings `v 0`, `B` brings `v 1`. -/
def vOf (v : Nat → Nat) (t : Tid) : Nat := if t = tA then v 0 else v 1

/-- **The barrier's protocol**: two slots, one phase of key `[0]`, strict, level `1`, above the
rendezvous's; nothing handed in or taken out. -/
def bp : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 2
  phases := 1
  level _ := 1
  strict := true
  key _ := [0]
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h

/-- What the meeting gathers: each member's input, in member order. -/
def gath (v : Nat → Nat) : Gather := fixedGather [tA, tB] fun t => [vOf v t]

/-- **The rendezvous's protocol**: members `A` and `B`, one meeting of both, strict and keeping
exit order, level `0`, each member bringing its input; nothing handed in or taken out but the
facts that each brings its input and that the meeting gathers both (`gath`). -/
def rp (v : Nat → Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [tA, tB]
  meetings := 1
  level _ := 0
  strict := true
  exitOrd := true
  key _ := []
  mem _ := [tA, tB]
  pre _ t w := pf (w = [vOf v t])
  post _ _ g := pf (g = gath v)
  slots_nodup := by decide
  mem_nodup _ _ := by decide
  mem_slots _ _ _ h := h
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ _ h := fixed_rule h

-- the meeting gathers both inputs; each member adds them up
#guard gath (fun n => n + 10) == [(tA, [10]), (tB, [11])]
#guard tot (gath fun n => n + 10) == 21

/-- **What a member computes from the meeting**: the sum of the two inputs. -/
theorem tot_gather (v : Nat → Nat) : tot (gath v) = v 0 + v 1 := by
  simp [tot, gath, fixedGather, vOf, tA_ne_tB.symm]

/-! ## Barrier slots held -/

/-- A barrier view over the toy's resources. -/
abbrev BW := BarView Nat (Nat × Nat) Nat Nat

/-- A thread's view at the combined component, with unit indices: permissions, barrier slots,
rendezvous slots, count of creations. -/
abbrev SV := SyncV Unit Nat (Nat × Nat) Nat Nat

/-- The combined component over the toy, with unit indices, for controls `K'`. -/
abbrev SG (K' : Type) := syncGhost (σ := TM) (μ := TM) (E := Nat) (C := K') (R := Nat)
  (Blk := Nat) (Loc := Nat × Nat) (Cell := Nat) (Info := Nat) Unit

/-- A barrier view with no slot. -/
def BNone (W : BW) : Prop := ∀ b s, W b s = none

/-- `W` holds the slots `n, n + 1, …` below `2` of barrier `b`, at phase `0`, and nothing else:
what main holds after its `n`-th spawn. -/
def BFrom (W : BW) (b : Tid) (n : Nat) : Prop :=
  ∀ b' s, W b' s = if b' = b ∧ n ≤ s ∧ s < 2 then some (bp, 0) else none

/-- `W` holds slot `s` of barrier `b` alone, at phase `n`. -/
def BSolo (W : BW) (b : Tid) (s n : Nat) : Prop :=
  W b s = some (bp, n) ∧ ∀ b' s', ¬ (b' = b ∧ s' = s) → W b' s' = none

/-- A creator's slots: both slots of the new barrier, at phase `0`. -/
theorem bfrom_add {W : BW} (hW : BNone W) (b : Tid) : BFrom (W.add b bp) b 0 := by
  intro b' s
  by_cases h : b' = b
  · subst h; by_cases hs : s < 2 <;> simp [BarView.add, bp, hs]
  · simp [BarView.add, h, hW b' s]

/-- A spawn passing slot `n` of `b`: the gift is part of the view, the parent keeps the slots
above it, and the child holds slot `n` alone. -/
theorem bfrom_give {W : BW} {b : Tid} {n : Nat} (hW : BFrom W b n) (hn : n < 2) :
    (BarView.empty.set b n (some (bp, 0))).Sub W ∧
      BFrom (W.without (BarView.empty.set b n (some (bp, 0)))) b (n + 1) ∧
      BSolo (BarView.empty.set b n (some (bp, 0))) b n 0 := by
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
theorem bfrom_idle {W : BW} {b : Tid} (h : BFrom W b 2) : W.Idle := fun b' s _ _ h' => by
  rw [h b' s] at h'
  split at h'
  · rename_i hc; have := hc.2.1; have := hc.2.2; omega
  · cases h'

/-- Every slot of a view holding one slot alone is of the barrier's protocol. -/
theorem bsolo_proto {W : BW} {b b' : Tid} {s s' n n' : Nat}
    {π : BarProtocol Nat (Nat × Nat) Nat Nat} (hS : BSolo W b s n) (h : W b' s' = some (π, n')) :
    π = bp := by
  by_cases he : b' = b ∧ s' = s
  · obtain ⟨rfl, rfl⟩ := he; rw [hS.1] at h; cases h; rfl
  · rw [hS.2 b' s' he] at h; cases h

/-- A slot alone, moved to phase `n'`. -/
theorem bsolo_set {W : BW} {b : Tid} {s n : Nat} (hS : BSolo W b s n) (n' : Nat) :
    BSolo (W.set b s (some (bp, n'))) b s n' :=
  ⟨by simp [BarView.set], fun b' s' h => by
    simp only [BarView.set, ite_eq_right h]; exact hS.2 b' s' h⟩

/-- With a slot alone, the level rule holds at its arrivals. -/
theorem bsolo_levelOk {W : BW} {b : Tid} {s n : Nat} (hS : BSolo W b s n) (lv : Nat) :
    W.LevelOk b s lv :=
  fun b' s' _ _ hne h' _ => by rw [hS.2 b' s' hne] at h'; cases h'

/-- A slot alone, past the barrier's phase: every slot's phases are over. -/
theorem bsolo_idle {W : BW} {b : Tid} {s : Nat} (hS : BSolo W b s 1) : W.Idle := by
  intro b' s' π n h
  by_cases he : b' = b ∧ s' = s
  · obtain ⟨rfl, rfl⟩ := he; rw [hS.1] at h; cases h; exact Nat.le_refl _
  · rw [hS.2 b' s' he] at h; cases h

/-! ## The specification -/

/-- What thread `i` knows at a control, with view `V`. Main: it is the root; before creating the
barrier, its count is `0` and it holds no slot; before creating the rendezvous, its count is `1`
and it holds both barrier slots; having spawned `n` workers, its count is `n + 2` and it holds the
slots of both kinds of the workers not spawned yet. A worker before the meeting: it is `A` or `B`,
brings its input, holds its rendezvous slot alone and one barrier slot alone; before the barrier:
its value is the sum, no rendezvous slot has a meeting ahead, and it holds one barrier slot alone;
at the end: its value is the sum and no slot of either kind has work ahead. -/
def IvP (v : Nat → Nat) (i : Tid) (V : SV) : K → Prop
  | .m0 => i = Tid.root ∧ V.2.2.2 = 0 ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .m1 b => i = Tid.root ∧ V.2.2.2 = 1 ∧ BFrom V.2.1 b 0 ∧ NoSlot V.2.2.1 ∧ b = Tid.root.child 0
  | .ms b r n => i = Tid.root ∧ n ≤ 2 ∧ V.2.2.2 = n + 2 ∧ BFrom V.2.1 b n ∧
      Holds (rp v) V.2.2.1 r ([tA, tB].drop n)
  | .w b r y => (i = tA ∨ i = tB) ∧ y = vOf v i ∧ Solo (rp v) V.2.2.1 r i 0 ∧
      ∃ s, s < 2 ∧ BSolo V.2.1 b s 0
  | .ar b y => y = v 0 + v 1 ∧ V.2.2.1.Idle ∧ ∃ s, s < 2 ∧ BSolo V.2.1 b s 0
  | .fin y => y = v 0 + v 1 ∧ V.2.1.Idle ∧ V.2.2.1.Idle

/-- A worker waits for the meeting, its rendezvous slot moved past it, to resume at its arrival
with the sum; or for the barrier's phase, its barrier slot moved past it, to resume at its end. -/
def WtP (v : Nat → Nat) (i : Tid) (V : SV) : Wait TM K Nat → Prop
  | .bar (.rdv (.gathered r _ _ f)) => (i = tA ∨ i = tB) ∧ Solo (rp v) V.2.2.1 r i 1 ∧
      ∃ b s, s < 2 ∧ BSolo V.2.1 b s 0 ∧ ∀ g, f g = .ar b (tot g)
  | .bar (.phase b _ c) => c = .fin (v 0 + v 1) ∧ (∃ s, BSolo V.2.1 b s 1) ∧ V.2.2.1.Idle
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (v : Nat → Nat) (i : Tid) (_ : Unit) (V : SV) (c : K) : SA :=
  fun _ _ _ => pf (IvP v i V c)

/-- Every thread but main finishes with `v 0 + v 1`. -/
def Po (v : Nat → Nat) (i : Tid) (_ : Unit) (y : Nat) : SA :=
  fun _ _ _ => pf (i ≠ Tid.root → y = v 0 + v 1)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (v : Nat → Nat) (i : Tid) (_ : Unit) (V : SV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ => pf (WtP v i V w)

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (v : Nat → Nat) (i : Tid) (x : Unit) (V : SV) (c : K)
    (h : ∀ o s hi r, Iv v i x V c o s hi r →
      nxK (SG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi r) :
    LTriple L ((prog v).step i c) (Iv v i x V c) (nxK (SG K) L (Iv v) (Po v) (Wt' v) i x V)
      (QEk i) (fun _ => True) :=
  (LTriple.pure (Q := nxK (SG K) L (Iv v) (Po v) (Wt' v) i x V) (nxOf v i c)).conseq h
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **Every step of the program** ends as its assertion says: the creations, the spawns passing
slots of both kinds, the meeting (the meeting rule and the level rule across kinds: the barrier
slot held is of a higher level), the arrival (the phase rule, and no meeting ahead), the ends. -/
theorem nx_ok (v : Nat → Nat) (i : Tid) (x : Unit) (V : SV) (c : K) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv v i x V c o s hi a) :
    nxK (SG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | m0 =>
    -- the creation's assertion is asked at the id the pool gives, main's child `0`
    obtain ⟨rfl, hc, hB, hN⟩ := hp
    intro _
    exact ⟨bp, rfl, rfl, ⟨rfl, by rw [hc], bfrom_add hB _, hN, by rw [hc]⟩, ha⟩
  | m1 b =>
    obtain ⟨rfl, hc, hB, hN, -⟩ := hp
    exact ⟨rp v, rfl, rfl, ⟨rfl, Nat.zero_le _, by rw [hc], hB, holds_add (rp v) hN _⟩, ha⟩
  | ms b r n =>
    obtain ⟨rfl, hn2, hc, hB, hW⟩ := hp
    by_cases hn : n < 2
    · have e : nxOf v Tid.root (.ms b r n) = .spawn (.w b r (v n)) mem₀ fun _ => .ms b r (n + 1) :=
        ite_eq_left hn
      rw [e]
      intro t _ _ ⟨_, ht⟩
      rw [hc] at ht
      obtain ⟨hqb, hB', hBs⟩ := bfrom_give hB hn
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · have htA : t = tA := ht
        subst htA
        obtain ⟨hq, hW', hS⟩ := holds_give (rp v) hW (by simp [tA_ne_tB])
        exact ⟨(), (Perms.empty, _, RdvView.empty.set r tA (some (rp v, 0))),
          ⟨Perms.empty_sub _, hqb, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2.2 + 1 = _; omega, hB', hW'⟩, ha⟩,
          ⟨⟨Or.inl rfl, by simp [vOf], hS, _, by decide, hBs⟩, rfl⟩⟩
      · have htB : t = tB := ht
        subst htB
        obtain ⟨hq, hW', hS⟩ := holds_give (rp v) hW (by simp)
        exact ⟨(), (Perms.empty, _, RdvView.empty.set r tB (some (rp v, 0))),
          ⟨Perms.empty_sub _, hqb, hq⟩, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2.2 + 1 = _; omega, hB', hW'⟩, ha⟩,
          ⟨⟨Or.inr rfl, by simp [vOf, tA_ne_tB.symm], hS, _, by decide, hBs⟩, rfl⟩⟩
    · have e : nxOf v Tid.root (.ms b r n) = .done 0 := ite_eq_right hn
      rw [e]
      exact ⟨fun h => absurd rfl h, ha⟩
  | w b r y =>
    obtain ⟨hi, hy, hS, sl, hsl, hB⟩ := hp
    refine syncRequestAssn_meet_of (carryIn := BarCarry.none.carryIn) ?_
      ⟨rp v, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, ?_,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨by rw [hy], rfl⟩,
      fun _ => ⟨⟨hi, solo_set _ hS 1, b, sl, hsl, hB, fun _ => rfl⟩, ha⟩⟩
    · -- the level rule across kinds: the barrier slot held is of a higher level
      intro π p _ hp' _ _ _ _ b' s' π' n' hb' _
      rw [hS.1] at hp'
      cases hp'
      rw [bsolo_proto hB hb']
      exact Nat.zero_lt_one
    · rcases hi with h | h <;> simp [h, rp]
  | ar b y =>
    obtain ⟨rfl, hR, sl, hsl, hB⟩ := hp
    refine ⟨?_, rfl, sl, bp, 0, hB.1, hsl, Nat.one_pos, fun _ => rfl, bsolo_levelOk hB _, rfl,
      rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
      BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
      Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl, ⟨rfl, ⟨sl, bsolo_set hB 1⟩, hR⟩, ha⟩
    -- the level rule across kinds: no rendezvous slot has a meeting ahead
    intro _ _ _ _ _ r t π' p h'
    exact π'.above_of_not_ahead (hR r t π' p h') _
  | fin y =>
    obtain ⟨hy, _⟩ := hp
    exact ⟨fun _ => hy, ha⟩

/-- **Every step ends as the component allows**: a thread finishes only with every slot of both
kinds over. -/
theorem end_ok (v : Nat → Nat) (i : Tid) (V : SV) (c : K) (h : IvP v i V c) :
    SyncEndOk V (nxOf v i c) := by
  cases c with
  | ms b r n =>
    obtain ⟨_, hn2, _, hB, hW⟩ := h
    by_cases hn : n < 2
    · have e : nxOf v i (.ms b r n) = .spawn (.w b r (v n)) mem₀ fun _ => .ms b r (n + 1) :=
        ite_eq_left hn
      rw [e]; trivial
    · have e : nxOf v i (.ms b r n) = .done 0 := ite_eq_right hn
      rw [e]
      obtain rfl : n = 2 := by omega
      exact ⟨bfrom_idle hB, idle_of_noSlot (noSlot_of_holds _ hW)⟩
  | fin y => exact h.2
  | _ => trivial

/-- **The program's specification** with the combined logic, for inputs `v`. -/
def spec (v : Nat → Nat) : SyncPSpec (prog v) Unit where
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
    rcases st with c | r | (⟨t, f⟩ | ⟨q, c⟩ |
      (_ | ⟨_, _, _, ⟨_, _ | _, _, _, _ | _⟩⟩ | _ | _ | _ | _ | (_ | _ | _ | _)) | ⟨t, c⟩) <;>
      exact h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  ends i _ V c _ _ _ _ nx _ _ hown hr := by
    simp only [prog, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    exact end_ok v i V c (own_elim hown fun _ h => sep_elim_right h fun _ h => h.1)
  ob := by
    refine ⟨fun i x V b n c sl π o s hs a hv Ws G hG _ ha => ?_,
      fun i x V r n _ f π j g o s hs a hv _ _ G hG _ ha => ?_⟩
    · -- the barrier's leave: the phase is over, the worker resumes at its end
      obtain rfl : G = BarView.empty := hG
      rw [BarView.union_empty]
      obtain ⟨_, _, hj, ⟨⟨rfl, ⟨sl', hB⟩, hR⟩, he⟩, hp⟩ := ha
      obtain rfl := bsolo_proto hB hv
      refine ⟨⟨rfl, bsolo_idle hB, hR⟩, ?_⟩
      subst he
      rw [Res.Join.emp_left_iff.1 hj]
      exact hp
    · -- the rendezvous's leave: the worker resumes with the sum of the gather
      obtain rfl : G = BarView.empty := hG
      rw [BarView.union_empty]
      obtain ⟨_, _, hj, ⟨⟨_, hS, b, sl, hsl, hB, hf⟩, he⟩, hp⟩ := ha
      rw [hS.1] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, -⟩ := hv
      obtain ⟨rfl, hp⟩ := hp
      rw [hf]
      refine ⟨⟨tot_gather v, idle_of_solo (rp v) hS, sl, hsl, hB⟩, ?_⟩
      subst he
      rw [Res.Join.emp_left_iff.1 hj]
      exact hp

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, holding no slot and owning nothing. -/
theorem start_inv (v : Nat → Nat) (po : POrc) : PInv (spec v) po ((SG K).start ()) k₀ := by
  refine PInv.init (spec v) po () mem₀_wf ?_
  show own (emp ∗ pf (IvP v Tid.root (Perms.empty, BarView.empty, RdvView.empty, 0) .m0)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm,
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩

/-- **`A` and `B` both end with `v 0 + v 1`**, under every schedule: whenever either has finished,
unjoined, its result is the sum of the two inputs. -/
theorem worker_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)}
    {k : Cfg TM TM Nat K Nat} (hr : Reach (prog v) po k₀ l k) {t : Tid} (ht : t = tA ∨ t = tB)
    {th : Thr TM TM Nat K Nat} {y : Nat} (hth : k.get t = some th) (hd : th.status = .done y)
    (hj : th.joined = false) : y = v 0 + v 1 := by
  obtain ⟨_, _, hown⟩ := adequacy_done (spec v) (start_inv v po) hr hth hd hj
  have hne : t ≠ Tid.root := by rcases ht with rfl | rfl <;> exact Tid.child_ne_root _ _
  exact own_elim hown fun _ h => h.1 hne

/-- **No barrier or rendezvous fault, a pool stuck at either included, under every schedule.** -/
theorem no_bar_fault (v : Nat → Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i b : Tid} {why : BarFail} (hr : Reach (prog v) po k₀ l k)
    (he : MoveFault (prog v) po k i l' (.bar b why) k') : False :=
  SyncPSpec.no_bar_fault (spec v) (start_inv v po) hr he

-- three schedules: both workers end with 10 + 11
#guard outs (prog fun n => n + 10) k₀ [tA, tB] [] == [some 21, some 21]
#guard outs (prog fun n => n + 10) k₀ [tA, tB] [2, 1, 0, 2, 1, 0, 1, 2, 1] == [some 21, some 21]
#guard outs (prog fun n => n + 10) k₀ [tA, tB] [1, 2, 2, 1, 0, 1, 2, 0, 1] == [some 21, some 21]

end FVM.Tests.Concurrency.PoolLogic.SyncRule
