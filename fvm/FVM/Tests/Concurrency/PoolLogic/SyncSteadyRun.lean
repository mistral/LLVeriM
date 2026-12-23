import FVM.Tests.Concurrency.PoolLogic.SyncRule
import FVM.Tests.Concurrency.PoolLogic.SyncSteady

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.SyncRule.Steady`: a join of a steady helper

A toy program of pure steps, proved with the combined logic at steady threads (`SyncPSpec` at
`sd := some never`, over the roles of `SyncSteady`: members and steady helpers) for every input and
under every schedule. It is the use of steady threads that the library's other tests lack, and it
shows that the rule is not vacuous: `SyncSteady` checks the end condition on abstract views, and
every other `SyncPSpec` of the tests is at the default `sd`, where a thread blocks on a join only
with every slot over. Nothing is handed in or taken out at the barrier or the rendezvous but pure
facts.

* **main**, a member, creates a strict barrier of two slots (one phase, key `[0]`, level `1`),
  then a strict rendezvous of members `A` and main (one meeting, level `0`); it spawns `A`
  (child `2`), passing it barrier slot `0` and `A`'s rendezvous slot, then the helper `H`
  (child `3`) with input `v`, passing nothing; it then **blocks on the join of `H` while it holds
  barrier slot `1` and its rendezvous slot, neither over**; with `H`'s result it meets `A`,
  bringing that result, arrives at the barrier, and finishes with the payload it took from the
  meeting;
* **`H`**, a helper, steady throughout, finishes with `v + 1`;
* **`A`**, a member, meets main, bringing `0`, takes main's payload, arrives at the barrier, and
  finishes with that payload.

Without steady threads main's join is not allowed: `SyncEndOk` lets a thread block on a join only
with every slot of both kinds over (`join_not_endOk`). At `some never` it is (`end_ok`): main holds
`H`'s join permission at the helper's role, and a helper never waits, so a pool stuck with main
blocked there cannot occur.

Proved under every schedule: every thread that has finished, `A` and main included, ends with
`v + 1`, `H`'s value (`result`); no barrier or rendezvous fault, a pool stuck at either included
(`no_bar_fault`). The program is also run under a few schedules (`outs`), with the result the
theorem gives.
-/

namespace FVM.Tests.Concurrency.PoolLogic.SyncSteadyRun

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L SA QEk mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf ch S0 withS_S0 join_emp RW NoSlot
  idle_of_noSlot outs Solo Holds holds_add holds_give idle_of_solo levelOk_of_solo solo_set
  fixedGather fixed_rule)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (bp BW BNone BFrom BSolo bfrom_add bfrom_give
  bsolo_proto bsolo_set bsolo_levelOk bsolo_idle)
open FVM.Tests.Concurrency.PoolLogic.SyncSteady (Role never)

/-! ## The program -/

/-- Thread `A`, main's child `2` (after the barrier and the rendezvous). -/
abbrev tA : Tid := ch 2

/-- The helper `H`, main's child `3`. -/
abbrev tH : Tid := ch 3

/-- **Main's payload in a gather**, its first number: what both members take from the meeting. -/
def pick (g : Gather) : Nat := ((g.lookup Tid.root).bind List.head?).getD 0

/-- The controls: main creates the barrier (`m0`), then the rendezvous (`m1 b`), spawns `A`
(`m2 b r`), spawns `H` (`m3 b r`), joins `H` (`m4 b r h`); a member meets at `r` bringing `y`
(`w b r y`), arrives at `b` holding `y` (`ar b y`), finishes with `y` (`fin y`); the helper
computes from its input (`h0 n`). -/
inductive K where
  /-- main creates the barrier -/
  | m0
  /-- main creates the rendezvous, having created barrier `b` -/
  | m1 (b : Tid)
  /-- main spawns `A`, for barrier `b` and rendezvous `r` -/
  | m2 (b r : Tid)
  /-- main spawns `H` -/
  | m3 (b r : Tid)
  /-- main joins `H`, thread `h`, holding a slot of `b` and one of `r` -/
  | m4 (b r h : Tid)
  /-- a member meets at `r`, bringing `y`, before arriving at `b` -/
  | w (b r : Tid) (y : Nat)
  /-- a member arrives at `b`, holding `y` -/
  | ar (b : Tid) (y : Nat)
  /-- a member finishes with `y` -/
  | fin (y : Nat)
  /-- the helper computes from its input `n` -/
  | h0 (n : Nat)

/-- **What a step of a thread at a control ends in**, for input `v`: main creates a strict barrier
of two slots, then a strict rendezvous, spawns `A` and then `H` with input `v`, and blocks on the
join of `H`; a member meets with member list `[A, main]`, bringing its value, resumes with main's
payload, arrives at the barrier with key `[0]`, then finishes with that payload; the helper
finishes with its input plus one. -/
def nxOf (v : Nat) : Tid → K → Next TM TM K Nat
  | _, .m0 => .block (.bar (.new 2 true (fun b => .m1 b) true))
  | _, .m1 b => .block (.bar (.rdv (.new true (fun r => .m2 b r) true)))
  | _, .m2 b r => .spawn (.w b r 0) mem₀ fun _ => .m3 b r
  | _, .m3 b r => .spawn (.h0 v) mem₀ fun h => .m4 b r h
  | _, .m4 b r h => .block (.join h fun y => .w b r y)
  | _, .w b r y =>
    .block (.bar (.rdv (.meet r [] [tA, Tid.root] [y] .sync fun g => .ar b (pick g))))
  | _, .ar b y => .block (.bar (.arrive b [0] (.fin y)))
  | _, .fin y => .done y
  | _, .h0 n => .done (n + 1)

/-- The program, for input `v`: pure steps. -/
def prog (v : Nat) : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun i c => pure (nxOf v i c), kind := TErr.kind }

/-! ## The rendezvous's protocol -/

/-- Member `t`'s payload: main brings `H`'s value, `v + 1`; `A` brings `0`. -/
def vOf (v : Nat) (t : Tid) : Nat := if t = Tid.root then v + 1 else 0

/-- What the meeting gathers: each member's payload, in member order. -/
def gath (v : Nat) : Gather := fixedGather [tA, Tid.root] fun t => [vOf v t]

/-- **The rendezvous's protocol**: members `A` and main, one meeting of both, strict and keeping
exit order, level `0`, below the barrier's; nothing handed in or taken out but the facts that each
brings its payload and that the meeting gathers both (`gath`). -/
def rp (v : Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [tA, Tid.root]
  meetings := 1
  level _ := 0
  strict := true
  exitOrd := true
  key _ := []
  mem _ := [tA, Tid.root]
  pre _ t w := pf (w = [vOf v t])
  post _ _ g := pf (g = gath v)
  slots_nodup := by decide
  mem_nodup _ _ := by decide
  mem_slots _ _ _ h := h
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ _ h := fixed_rule h

-- the meeting gathers `A`'s `0` and main's `11`; both take `11`
#guard gath 10 == [(tA, [0]), (Tid.root, [11])]
#guard pick (gath 10) == 11

/-- **What a member takes from the meeting**: main's payload, `H`'s value. -/
theorem pick_gath (v : Nat) : pick (gath v) = v + 1 := by
  simp [pick, gath, fixedGather, vOf, List.lookup, show (Tid.root == tA) = false by decide]

/-! ## Views -/

/-- A thread's view at the combined component, over the roles: permissions, barrier slots,
rendezvous slots, count of creations. -/
abbrev SV := SyncV Role Nat (Nat × Nat) Nat Nat

/-- The combined component over the toy, over the roles, the helpers steady, for controls `K'`. -/
abbrev SG (K' : Type) := syncGhost (σ := TM) (μ := TM) (E := Nat) (C := K') (R := Nat)
  (Blk := Nat) (Loc := Nat × Nat) (Cell := Nat) (Info := Nat) Role BarCarry.none RdvCarry.none
  (some never)

/-- A barrier view with no slot has every slot's phases over. -/
theorem bnone_idle {W : BW} (h : BNone W) : W.Idle := fun b s _ _ h' => by
  rw [h b s] at h'; cases h'

/-- Main's barrier slots after giving slot `0` away: slot `1` alone, at phase `0`. -/
theorem bsolo_of_bfrom {W : BW} {b : Tid} (h : BFrom W b 1) : BSolo W b 1 0 :=
  ⟨by rw [h]; simp, fun b' s hne => by
    rw [h, ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    exact hne ⟨h1, by omega⟩⟩

/-- Holding one slot of a rendezvous is holding it alone, at position `0`. -/
theorem solo_of_holds {π : RdvProtocol Nat (Nat × Nat) Nat Nat} {W : RW} {r t : Tid}
    (h : Holds π W r [t]) : Solo π W r t 0 :=
  ⟨by rw [h]; simp, fun r' t' hne => by rw [h, ite_eq_right (by simpa using hne)]⟩

/-- A spawn that passes no rendezvous slot leaves the parent's rendezvous view as it was. -/
theorem rdv_without_empty (W : RW) : W.without RdvView.empty = W := by
  funext r t; simp [RdvView.without, RdvView.empty]

/-- A slot alone of barrier `b` at phase `0` is not over: the one phase of `bp` is ahead. -/
theorem not_idle_of_bsolo {W : BW} {b : Tid} {s : Nat} (h : BSolo W b s 0) : ¬ W.Idle :=
  fun hI => absurd (hI b s bp 0 h.1) (by decide)

/-! ## The specification -/

/-- What thread `i` of role `x` knows at a control, with view `V`. Main is a member and the
root: before creating the barrier, its count is `0` and it holds no slot; before creating the
rendezvous, its count is `1` and it holds both barrier slots; before spawning `A`, its count is
`2` and it holds every slot of both; before spawning `H`, its count is `3` and it holds barrier slot
`1` and its rendezvous slot alone; before joining `H`, it holds the same slots and `H`'s join
permission at the helper's role. A member before the meeting: it is `A` or main, brings its
payload, holds its rendezvous slot alone and one barrier slot alone; before the barrier: its value
is `v + 1`, no rendezvous slot has a meeting ahead, and it holds one barrier slot alone; at the end:
its value is `v + 1` and no slot of either kind has work ahead. The helper: its input is `v` and it
holds no slot. -/
def IvP (v : Nat) (i : Tid) (x : Role) (V : SV) : K → Prop
  | .m0 => i = Tid.root ∧ x = .member ∧ V.2.2.2 = 0 ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .m1 b => i = Tid.root ∧ x = .member ∧ V.2.2.2 = 1 ∧ BFrom V.2.1 b 0 ∧ NoSlot V.2.2.1
  | .m2 b r => i = Tid.root ∧ x = .member ∧ V.2.2.2 = 2 ∧ BFrom V.2.1 b 0 ∧
      Holds (rp v) V.2.2.1 r [tA, Tid.root]
  | .m3 b r => i = Tid.root ∧ x = .member ∧ V.2.2.2 = 3 ∧ BSolo V.2.1 b 1 0 ∧
      Solo (rp v) V.2.2.1 r Tid.root 0
  | .m4 b r h => i = Tid.root ∧ x = .member ∧ V.1 h = some .helper ∧ BSolo V.2.1 b 1 0 ∧
      Solo (rp v) V.2.2.1 r Tid.root 0
  | .w b r y => x = .member ∧ (i = tA ∨ i = Tid.root) ∧ y = vOf v i ∧
      Solo (rp v) V.2.2.1 r i 0 ∧ ∃ s, s < 2 ∧ BSolo V.2.1 b s 0
  | .ar b y => x = .member ∧ y = v + 1 ∧ V.2.2.1.Idle ∧ ∃ s, s < 2 ∧ BSolo V.2.1 b s 0
  | .fin y => y = v + 1 ∧ V.2.1.Idle ∧ V.2.2.1.Idle
  | .h0 n => x = .helper ∧ n = v ∧ BNone V.2.1 ∧ NoSlot V.2.2.1

/-- Main waits to join `H`, holding `H`'s permission at the helper's role and its two slots, to
resume at the meeting with `H`'s result; a member waits for the meeting, its rendezvous slot moved
past it, to resume at its arrival with main's payload; or for the barrier's phase, its barrier slot
moved past it, to resume at its end. -/
def WtP (v : Nat) (i : Tid) (x : Role) (V : SV) : Wait TM K Nat → Prop
  | .join t f => i = Tid.root ∧ x = .member ∧ V.1 t = some .helper ∧
      ∃ b r, BSolo V.2.1 b 1 0 ∧ Solo (rp v) V.2.2.1 r Tid.root 0 ∧ ∀ y, f y = .w b r y
  | .bar (.rdv (.gathered r _ _ f)) => x = .member ∧ (i = tA ∨ i = Tid.root) ∧
      Solo (rp v) V.2.2.1 r i 1 ∧ ∃ b s, s < 2 ∧ BSolo V.2.1 b s 0 ∧ ∀ g, f g = .ar b (pick g)
  | .bar (.phase b _ c) => c = .fin (v + 1) ∧ (∃ s, BSolo V.2.1 b s 1) ∧ V.2.2.1.Idle
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (v : Nat) (i : Tid) (x : Role) (V : SV) (c : K) : SA :=
  fun _ _ _ => pf (IvP v i x V c)

/-- Every thread finishes with `v + 1`. -/
def Po (v : Nat) (_ : Tid) (_ : Role) (y : Nat) : SA := fun _ _ _ => pf (y = v + 1)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (v : Nat) (i : Tid) (x : Role) (V : SV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ => pf (WtP v i x V w)

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (v : Nat) (i : Tid) (x : Role) (V : SV) (c : K)
    (h : ∀ o s hi r, Iv v i x V c o s hi r →
      nxK (SG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi r) :
    LTriple L ((prog v).step i c) (Iv v i x V c) (nxK (SG K) L (Iv v) (Po v) (Wt' v) i x V)
      (QEk i) (fun _ => True) :=
  (LTriple.pure (Q := nxK (SG K) L (Iv v) (Po v) (Wt' v) i x V) (nxOf v i c)).conseq h
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **Every step of the program** ends as its assertion says: the creations, the spawns (of `A`,
a member, passing slots of both kinds; of `H`, a helper, passing nothing), the join of `H`, the
meeting (the meeting rule and the level rule across kinds: the barrier slot held is of a higher
level), the arrival (the phase rule, and no meeting ahead), the ends. -/
theorem nx_ok (v : Nat) (i : Tid) (x : Role) (V : SV) (c : K) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv v i x V c o s hi a) :
    nxK (SG K) L (Iv v) (Po v) (Wt' v) i x V (nxOf v i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | m0 =>
    obtain ⟨rfl, rfl, hc, hB, hN⟩ := hp
    intro _
    exact ⟨bp, rfl, rfl, ⟨rfl, rfl, by rw [hc], bfrom_add hB _, hN⟩, ha⟩
  | m1 b =>
    obtain ⟨rfl, rfl, hc, hB, hN⟩ := hp
    exact ⟨rp v, rfl, rfl, ⟨rfl, rfl, by rw [hc], hB, holds_add (rp v) hN _⟩, ha⟩
  | m2 b r =>
    -- `A`, a member, gets barrier slot `0` and its rendezvous slot
    obtain ⟨rfl, rfl, hc, hB, hW⟩ := hp
    intro t _ _ ⟨_, ht⟩
    rw [hc] at ht
    have htA : t = tA := ht
    subst htA
    obtain ⟨hqb, hB', hBs⟩ := bfrom_give hB (by decide : 0 < 2)
    obtain ⟨hq, hW', hS⟩ := holds_give (rp v) hW (by decide)
    exact ⟨.member, (Perms.empty, _, RdvView.empty.set r tA (some (rp v, 0))),
      ⟨Perms.empty_sub _, hqb, hq⟩, a, Res.emp, join_emp a,
      ⟨⟨rfl, rfl, by show V.2.2.2 + 1 = _; omega, bsolo_of_bfrom hB', solo_of_holds hW'⟩, ha⟩,
      ⟨⟨rfl, Or.inl rfl, by simp [vOf, show tA ≠ Tid.root by decide], hS, 0, by decide, hBs⟩,
        rfl⟩⟩
  | m3 b r =>
    -- `H`, a helper, gets nothing; main gets its join permission at the helper's role
    obtain ⟨rfl, rfl, hc, hB, hS⟩ := hp
    intro t _ _ ⟨_, ht⟩
    rw [hc] at ht
    have htH : t = tH := ht
    subst htH
    exact ⟨.helper, (Perms.empty, BarView.empty, RdvView.empty),
      ⟨Perms.empty_sub _, BarView.empty_sub _, RdvView.empty_sub _⟩, a, Res.emp, join_emp a,
      ⟨⟨rfl, rfl, Perms.add_self (V.1.without Perms.empty) tH .helper,
        show BSolo (V.2.1.without BarView.empty) b 1 0 by rw [BarView.without_empty]; exact hB,
        show Solo (rp v) (V.2.2.1.without RdvView.empty) r Tid.root 0 by
          rw [rdv_without_empty]; exact hS⟩, ha⟩,
      ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩
  | m4 b r t =>
    -- main blocks on the join of `H`, its two slots not over
    obtain ⟨rfl, rfl, hP, hB, hS⟩ := hp
    exact ⟨⟨_, hP⟩, ⟨rfl, rfl, hP, b, r, hB, hS, fun _ => rfl⟩, ha⟩
  | w b r y =>
    obtain ⟨rfl, hi, hy, hS, sl, hsl, hB⟩ := hp
    refine syncRequestAssn_meet_of (carryIn := BarCarry.none.carryIn) ?_
      ⟨rp v, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, ?_,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨by rw [hy], rfl⟩,
      fun _ => ⟨⟨rfl, hi, solo_set _ hS 1, b, sl, hsl, hB, fun _ => rfl⟩, ha⟩⟩
    · -- the level rule across kinds: the barrier slot held is of a higher level
      intro π p _ hp' _ _ _ _ b' s' π' n' hb' _
      rw [hS.1] at hp'
      cases hp'
      rw [bsolo_proto hB hb']
      exact Nat.zero_lt_one
    · rcases hi with h | h <;> simp [h, rp]
  | ar b y =>
    obtain ⟨rfl, rfl, hR, sl, hsl, hB⟩ := hp
    refine ⟨?_, rfl, sl, bp, 0, hB.1, hsl, Nat.one_pos, fun _ => rfl, bsolo_levelOk hB _, rfl,
      rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
      BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
      Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl, ⟨rfl, ⟨sl, bsolo_set hB 1⟩, hR⟩, ha⟩
    -- the level rule across kinds: no rendezvous slot has a meeting ahead
    intro _ _ _ _ _ r t π' p h'
    exact π'.above_of_not_ahead (hR r t π' p h') _
  | fin y =>
    obtain ⟨hy, _⟩ := hp
    exact ⟨hy, ha⟩
  | h0 n =>
    obtain ⟨-, rfl, -⟩ := hp
    exact ⟨rfl, ha⟩

/-- **Every step ends as the component at steady helpers allows**: main blocks on the join of `H`
holding slots not over, which `H`'s permission at the helper's role allows (`SyncEndJoin`); a
member never ends as a helper may not, which the members need not; the helper only finishes, with
no slot; a thread finishes only with every slot of both kinds over. -/
theorem end_ok (v : Nat) (i : Tid) (x : Role) (V : SV) (c : K) (h : IvP v i x V c) :
    SyncEndOkS (some never) x V (nxOf v i c) := by
  cases c with
  | m4 b r t =>
    obtain ⟨-, rfl, hP, -⟩ := h
    exact ⟨fun h' => h'.elim, .inr ⟨.helper, hP, trivial⟩⟩
  | w b r y =>
    obtain ⟨rfl, -⟩ := h
    exact ⟨fun h' => h'.elim, trivial⟩
  | ar b y =>
    obtain ⟨rfl, -⟩ := h
    exact ⟨fun h' => h'.elim, trivial⟩
  | fin y => exact ⟨fun _ => trivial, h.2⟩
  | h0 n => exact ⟨fun _ => trivial, bnone_idle h.2.2.1, idle_of_noSlot h.2.2.2⟩
  | _ => exact ⟨fun _ => trivial, trivial⟩

/-- **Main's join is outside `SyncEndOk`**: main blocks on the join of `H` holding barrier slot `1`,
whose phase is not over, so the end condition without steady threads forbids the step, and the
specification below exists only at `sd := some never`. -/
theorem join_not_endOk (v : Nat) {b r h : Tid} {x : Role} {V : SV}
    (hI : IvP v Tid.root x V (.m4 b r h)) : ¬ SyncEndOk V (nxOf v Tid.root (.m4 b r h)) :=
  fun hE => not_idle_of_bsolo hI.2.2.2.1 hE.1

/-- **The program's specification** with the combined logic at steady helpers, for input `v`. -/
def spec (v : Nat) : SyncPSpec (prog v) Role (sd := some never) where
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
  join _ _ _ _ _ _ y _ _ _ _ _ _ _ _ ha := by
    -- main resumes at the meeting with `H`'s result, `v + 1`
    obtain ⟨_, _, hj, ⟨⟨rfl, rfl, -, b, r, hB, hS, hf⟩, he⟩, hy, he'⟩ := ha
    rw [hf y]
    subst he he'
    exact ⟨⟨rfl, Or.inr rfl, by simp [vOf, hy], hS, 1, by decide, hB⟩,
      Res.Join.emp_left_iff.1 hj⟩
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  ends i x V c _ _ _ _ nx _ _ hown hr := by
    simp only [prog, SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hr
    obtain ⟨-, rfl, -⟩ := hr
    exact end_ok v i x V c (own_elim hown fun _ h => sep_elim_right h fun _ h => h.1)
  ob := by
    refine ⟨fun i x V b n c sl π o s hs a hv Ws G hG _ ha => ?_,
      fun i x V r n _ f π j g o s hs a hv _ _ G hG _ ha => ?_⟩
    · -- the barrier's leave: the phase is over, the member resumes at its end
      obtain rfl : G = BarView.empty := hG
      rw [BarView.union_empty]
      obtain ⟨_, _, hj, ⟨⟨rfl, ⟨sl', hB⟩, hR⟩, he⟩, hp⟩ := ha
      obtain rfl := bsolo_proto hB hv
      refine ⟨⟨rfl, bsolo_idle hB, hR⟩, ?_⟩
      subst he
      rw [Res.Join.emp_left_iff.1 hj]
      exact hp
    · -- the rendezvous's leave: the member resumes with main's payload
      obtain rfl : G = BarView.empty := hG
      rw [BarView.union_empty]
      obtain ⟨_, _, hj, ⟨⟨rfl, _, hS, b, sl, hsl, hB, hf⟩, he⟩, hp⟩ := ha
      rw [hS.1] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, -⟩ := hv
      obtain ⟨rfl, hp⟩ := hp
      rw [hf]
      refine ⟨⟨rfl, pick_gath v, idle_of_solo (rp v) hS, sl, hsl, hB⟩, ?_⟩
      subst he
      rw [Res.Join.emp_left_iff.1 hj]
      exact hp

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, a member, holding no slot and owning nothing. -/
theorem start_inv (v : Nat) (po : POrc) : PInv (spec v) po ((SG K).start .member) k₀ := by
  refine PInv.init (spec v) po .member mem₀_wf ?_
  show own (emp ∗ pf (IvP v Tid.root .member (Perms.empty, BarView.empty, RdvView.empty, 0) .m0))
    mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm,
    ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩

/-- **Every thread ends with `v + 1`, `H`'s value**, under every schedule: whenever a thread has
finished, unjoined, its result is `v + 1`; for `A`, the value it took from main at the meeting,
which main got by joining `H` while it held slots of both kinds. -/
theorem result (v : Nat) (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach (prog v) po k₀ l k) {t : Tid} {th : Thr TM TM Nat K Nat} {y : Nat}
    (hth : k.get t = some th) (hd : th.status = .done y) (hj : th.joined = false) : y = v + 1 := by
  obtain ⟨_, _, hown⟩ := adequacy_done (spec v) (start_inv v po) hr hth hd hj
  exact own_elim hown fun _ h => h.1

/-- **No barrier or rendezvous fault, a pool stuck at either included, under every schedule**,
with main blocked on a join while it holds slots of both kinds. -/
theorem no_bar_fault (v : Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i b : Tid} {why : BarFail} (hr : Reach (prog v) po k₀ l k)
    (he : MoveFault (prog v) po k i l' (.bar b why) k') : False :=
  SyncPSpec.no_bar_fault (spec v) (start_inv v po) hr he

-- four schedules: `A` and main both end with 10 + 1, and so does `H`
#guard outs (prog 10) k₀ [tA, Tid.root, tH] [] == [some 11, some 11, some 11]
#guard outs (prog 10) k₀ [tA, Tid.root, tH] [1, 2, 0, 2, 1, 0, 1, 2, 1] ==
  [some 11, some 11, some 11]
#guard outs (prog 10) k₀ [tA, Tid.root, tH] [2, 2, 1, 1, 0, 2, 1, 0, 2, 1, 0] ==
  [some 11, some 11, some 11]
#guard outs (prog 10) k₀ [tA, Tid.root, tH] [0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2] ==
  [some 11, some 11, some 11]

end FVM.Tests.Concurrency.PoolLogic.SyncSteadyRun
