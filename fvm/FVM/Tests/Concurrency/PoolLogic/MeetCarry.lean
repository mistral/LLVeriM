import FVM.Tests.Concurrency.PoolLogic.SyncRule
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Spec

/-!
# Tests of `FVM.Libraries.Concurrency.PoolLogic.SyncRule`: a barrier carried to an elected leader

A meeting that carries barrier entries (`RdvCarry`, the `meetIn`, `meetOut` and `meet_split` fields
of `SyncSpec`): two threads meet, the meeting elects a leader from what they bring, and the entries
one of them hands in reach the leader, which completes the barrier's phase and frees the barrier.
A toy program of pure steps, proved with the combined logic by its parts (`SyncSpec`,
`SyncSpec.toSyncPSpec`) for every input and under every schedule.

* **main** creates a barrier of one member, not strict, one phase of level `1`, with one completion
  right (`bp`: the member raises the pending count by 1 with its arrival, the right lowers it by 1,
  nothing handed in; its over slot may travel, `moves`), which is its child `0`, then a strict
  rendezvous of members `A` and `B`, one meeting of level `0` (`SyncRule`'s `rp`), its child `1`;
  it spawns `A` (child `2`, input `v 0`), passing it both entries of the barrier (the member slot
  and the right, `WA`) and its rendezvous slot, then `B` (child `3`, input `v 1`), passing it its
  rendezvous slot only, and finishes with `0`;
* **`A` and `B`** meet, each bringing `[input]`, `A` handing in both barrier entries; the gather
  elects the leader (`lead`: the member with the larger input, `A` on a tie), and the meeting's
  share-out gives the leader everything handed in and the other nothing (`mOut`, `mSplit`);
* **the leader** spends the right (a completion lowering the pending count by 1), arrives at the
  barrier (raising it by 1: the phase completes), leaves it, frees the barrier (it holds every
  entry, `BarView.HoldsAll`) and finishes with `1`; **the other** finishes with `0`.

The levels make the level rule across kinds hold: `A` waits at the meeting (level `0`) holding the
slot and the right, whose next phase is of level `1` (`RdvCross`); the leader arrives at the barrier
with no meeting ahead (`BarCross`). It spends the right before it arrives: a right counts as an
entry at phase `0` for the level rule, so a thread holding it beside its slot could not wait.

Proved under every schedule: each worker ends with `1` if it is the leader and `0` if not
(`worker_result`), the `1` coming only after its free, so the leader is the thread that frees the
barrier; the leader is the member with the larger input (`lead_gath`); no barrier or rendezvous
fault (`no_bar_fault`). The program is also run under a few schedules (`outs`).
-/

namespace FVM.Tests.Concurrency.PoolLogic.MeetCarry

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L SA QEk mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf ch S0 withS_S0 join_emp NoSlot idle_of_noSlot
  outs Solo Holds holds_add noSlot_of_holds holds_give idle_of_solo levelOk_of_solo solo_set)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (tA tB tA_ne_tB vOf rp gath BW SV BNone)

/-! ## The election -/

/-- **The leader a gather elects**: of its first two members, the second if the first number of
its payload is larger than the first's, else the first (the first on a tie); the only member of a
gather of one, the root for an empty gather. -/
def lead : Gather → Tid
  | (t, p) :: (u, q) :: _ => if p.headD 0 < q.headD 0 then u else t
  | [(t, _)] => t
  | [] => Tid.root

/-- The leader of a gather of two members is one of them. -/
theorem lead_mem_two (ta tb : Tid) (x y : List Nat) : lead [(ta, x), (tb, y)] ∈ [ta, tb] := by
  show (if x.headD 0 < y.headD 0 then tb else ta) ∈ [ta, tb]
  split <;> simp

/-- **The leader of the meeting** is the member with the larger input, `A` on a tie. -/
theorem lead_gath (v : Nat → Nat) : lead (gath v) = if v 0 < v 1 then tB else tA := by
  show (if [vOf v tA].headD 0 < [vOf v tB].headD 0 then tB else tA) = _
  simp [vOf, tA_ne_tB.symm]

/-! ## The program -/

/-- The controls: main creates the barrier (`m0`), then the rendezvous (`m1 b`), then has spawned
`n` workers (`ms b r n`); a worker meets at `r` bringing `y` (`w b r y`); the leader spends the
right (`cpl b`), arrives (`arr b`), frees the barrier (`fr b`); a worker finishes with `y`
(`fin y`). -/
inductive K where
  /-- main creates the barrier -/
  | m0
  /-- main creates the rendezvous, having created barrier `b` -/
  | m1 (b : Tid)
  /-- main has spawned `n` workers, for barrier `b` and rendezvous `r` -/
  | ms (b r : Tid) (n : Nat)
  /-- a worker meets at `r`, bringing `y`, barrier `b` being the one the meeting carries -/
  | w (b r : Tid) (y : Nat)
  /-- the leader spends the completion right of `b` -/
  | cpl (b : Tid)
  /-- the leader arrives at `b` and waits for its phase -/
  | arr (b : Tid)
  /-- the leader frees `b` -/
  | fr (b : Tid)
  /-- a worker finishes with `y` -/
  | fin (y : Nat)

/-- **What a step of thread `i` at a control ends in**, for inputs `v`: main creates a barrier of
one member, not strict, then a strict rendezvous, spawns worker `n` with input `v n`, for `n < 2`,
then finishes with `0`; a worker meets with member list `[A, B]`, bringing its input, and resumes
as the leader if the gather elects it, else finishes with `0`; the leader makes a completion at the
barrier (lowering its pending count by 1, without waiting), arrives (raising it by 1, waiting for
the phase), frees the barrier and finishes with `1`. -/
def nxOf (v : Nat → Nat) : Tid → K → Next TM TM K Nat
  | _, .m0 => .block (.bar (.new 1 false (fun b => .m1 b) true))
  | _, .m1 b => .block (.bar (.rdv (.new true (fun r => .ms b r 0) true)))
  | _, .ms b r n =>
    if n < 2 then .spawn (.w b r (v n)) mem₀ fun _ => .ms b r (n + 1) else .done 0
  | i, .w b r y => .block (.bar (.rdv (.meet r [] [tA, tB] [y] .sync
      fun g => if lead g = i then .cpl b else .fin 0)))
  | _, .cpl b => .block (.bar (.arrive b [] (.arr b)
      { kd := .sync, tx := -1, wait := false, arrives := false }))
  | _, .arr b => .block (.bar (.arrive b [] (.fr b) { kd := .sync, tx := 1 }))
  | _, .fr b => .block (.bar (.free b (.fin 1)))
  | _, .fin y => .done y

/-- The program, for inputs `v`: pure steps. -/
def prog (v : Nat → Nat) : Prog TM TM TErr Nat K Nat Unit :=
  { L := L, step := fun i c => pure (nxOf v i c), kind := TErr.kind }

/-! ## The barrier's protocol and its entries -/

/-- **The barrier's protocol**: one slot, one phase of level `1` (above the meeting's), not strict,
one completion right; the member raises the pending count by 1 with its arrival, the right lowers
it by 1, and nothing is handed in or taken out. Its over slot may travel through a meeting
(`moves`): it is freed, never dropped. -/
def bp : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := 1
  level _ := 1
  strict := false
  key _ := []
  pre _ _ := emp
  post _ _ := emp
  phase_rule _ _ _ h := h
  up _ _ := 1
  rights := 1
  down _ _ := 1
  down_pos _ _ _ := Nat.one_pos
  rights_strict _ := rfl
  owner_lt _ _ := Nat.one_pos
  rights_phases _ := Nat.one_pos
  rights_level _ _ h := absurd h (by omega)
  balanced _ := rfl
  tx_rule _ _ r hr := by
    have e1 : List.range 1 = [0] := rfl
    rw [e1] at hr ⊢
    simpa only [sepAll, emp_sep, sep_emp] using hr
  moves := true

/-- The completion right of phase `0` is the barrier's entry `1`, after its slot. -/
theorem bp_rIdx : bp.rIdx 0 0 = 1 := rfl

/-- **Both entries of barrier `bb`**, at phase `0`: the member slot (`0`) and the completion right
(`1`), what its creator holds and what the member that creates it hands in at the meeting. -/
def WA (bb : Tid) : BW := fun b s => if b = bb ∧ s < 2 then some (bp, 0) else none

/-- **The member slot of barrier `bb` alone, at phase `n`**: what the leader holds once it has
spent the right. -/
def W0 (bb : Tid) (n : Nat) : BW := fun b s => if b = bb ∧ s = 0 then some (bp, n) else none

/-- The entries of barrier `bb` member `i` meets with: both for `ta`, none for another. -/
def wB (ta bb i : Tid) : BW := if i = ta then WA bb else BarView.empty

/-- The barrier entries main holds once it has spawned `n` workers: both entries of its child `0`
before the first spawn, none after. -/
def mainB : Nat → BW
  | 0 => WA (ch 0)
  | _ + 1 => BarView.empty

/-- `ta` meets with both entries. -/
theorem wB_self (ta bb : Tid) : wB ta bb ta = WA bb := ite_eq_left rfl

/-- Another member meets with none. -/
theorem wB_ne {ta bb i : Tid} (h : i ≠ ta) : wB ta bb i = BarView.empty := ite_eq_right h

/-- An entry of `WA bb` is of the barrier's protocol, at phase `0`, an entry of `bb` below
`2`. -/
theorem wa_inv {bb b : Tid} {s : Nat} {π : BarProtocol Nat (Nat × Nat) Nat Nat} {e : Nat}
    (h : WA bb b s = some (π, e)) : π = bp ∧ e = 0 ∧ b = bb ∧ s < 2 := by
  unfold WA at h
  split at h
  · rename_i hc; cases h; exact ⟨rfl, rfl, hc.1, hc.2⟩
  · cases h

/-- An entry of `W0 bb n` is the slot `0` of `bb`, at phase `n`. -/
theorem w0_inv {bb : Tid} {n : Nat} {b : Tid} {s : Nat} {π : BarProtocol Nat (Nat × Nat) Nat Nat}
    {e : Nat} (h : W0 bb n b s = some (π, e)) : π = bp ∧ e = n ∧ b = bb ∧ s = 0 := by
  unfold W0 at h
  split at h
  · rename_i hc; cases h; exact ⟨rfl, rfl, hc.1, hc.2⟩
  · cases h

/-- An entry a member meets with is of the barrier's protocol, at phase `0`. -/
theorem wB_inv {ta bb i b : Tid} {s : Nat} {π : BarProtocol Nat (Nat × Nat) Nat Nat} {e : Nat}
    (h : wB ta bb i b s = some (π, e)) : π = bp ∧ e = 0 := by
  unfold wB at h
  split at h
  · obtain ⟨h1, h2, -, -⟩ := wa_inv h; exact ⟨h1, h2⟩
  · cases h

/-- **A meeting may carry what a member meets with** (`BarView.MCarried`): entries at phase `0`,
not past the barrier's phases. -/
theorem wB_mcarried (ta bb i : Tid) : (wB ta bb i).MCarried := fun _ _ _ _ h => by
  obtain ⟨rfl, rfl⟩ := wB_inv h
  exact ⟨Nat.zero_le _, fun _ => rfl⟩

/-- A creator with no entry holds both entries of the new barrier. -/
theorem add_wa {W : BW} (hW : BNone W) (bb : Tid) : W.add bb bp = WA bb := by
  funext b s
  by_cases hb : b = bb
  · subst hb; by_cases hs : s < 2 <;> simp [BarView.add, WA, bp, hs]
  · simp [BarView.add, WA, hb, hW b s]

/-- A view without all its entries has none. -/
theorem without_self (W : BW) : W.without W = BarView.empty := by
  funext b s
  unfold BarView.without
  cases h : W b s <;> simp [BarView.empty]

/-- A view without all its entries has none, entry by entry. -/
theorem without_self_none (W : BW) : BNone (W.without W) := fun b s => by
  rw [without_self]; rfl

/-- A view with no entry, with a share added, is the share. -/
theorem union_bnone {W : BW} (h : BNone W) (G : BW) : W.union G = G := by
  funext b s
  unfold BarView.union
  rw [h b s]

/-- A view with no entry has every entry's phases over. -/
theorem bnone_idle {W : BW} (h : BNone W) : W.Idle := fun b s _ _ h' => by
  rw [h b s] at h'; cases h'

/-- **The completion**: spending the right leaves the slot alone at phase `0`. -/
theorem wa_spend (bb : Tid) : (WA bb).set bb (bp.rIdx 0 0) none = W0 bb 0 := by
  rw [bp_rIdx]
  funext b s
  by_cases hb : b = bb
  · subst hb
    rcases s with _ | _ | s <;> simp [BarView.set, WA, W0]
  · simp [BarView.set, WA, W0, hb]

/-- **The arrival**: the slot alone moves to phase `1`, the last phase's arrival issuing no
right (`BarView.arriveSet_last`). -/
theorem w0_arrive (bb : Tid) : (W0 bb 0).arriveSet bp bb 0 0 = W0 bb 1 := by
  rw [BarView.arriveSet_last (π := bp) (Nat.le_refl _)]
  funext b s
  by_cases hb : b = bb
  · subst hb
    by_cases hs : s = 0
    · subst hs; simp [BarView.set, W0]
    · simp [BarView.set, W0, hs]
  · simp [BarView.set, W0, hb]

/-- With the slot alone, the level rule holds at its arrival. -/
theorem w0_levelOk (bb : Tid) (n lv : Nat) : (W0 bb n).LevelOk bb 0 lv :=
  fun _ _ _ _ hne h _ => by
    obtain ⟨-, -, hb, hs⟩ := w0_inv h
    exact absurd ⟨hb, hs⟩ hne

/-- **The free**: the slot alone, its phase over, is every entry of the barrier. -/
theorem w0_holdsAll (bb : Tid) : (W0 bb 1).HoldsAll bb bp :=
  ⟨Nat.one_pos, fun s hs => by
    obtain rfl : s = 0 := Nat.lt_one_iff.1 hs
    show W0 bb 1 bb 0 = some (bp, 1)
    simp [W0], fun _ hc => absurd hc (Nat.not_lt_zero _)⟩

/-- Once the barrier is freed, its freer holds no entry. -/
theorem w0_clear_idle (bb : Tid) : ((W0 bb 1).clear bb).Idle := fun b s _ _ h => by
  by_cases hb : b = bb
  · simp [BarView.clear, hb] at h
  · simp [BarView.clear, W0, hb] at h

/-! ## What the meeting carries -/

/-- A rendezvous protocol over the toy's resources. -/
abbrev RP := RdvProtocol Nat (Nat × Nat) Nat Nat

/-- **What member `t` may hand in at meeting `j`** (`RdvCarry.meetIn`), for members `ta`, `tb`
and barrier `bb`: at a meeting `ta` and `tb` attend, `ta` hands in both entries of `bb` (`WA`), the
other nothing; at any other meeting, nothing. -/
def mIn (ta tb bb : Tid) (π : RP) (j : Nat) (t : Tid) (_ : List Nat) (W : BW) : Prop :=
  W = if t = ta ∧ π.live j = [ta, tb] then WA bb else BarView.empty

/-- **What member `t` takes out of meeting `j`** (`RdvCarry.meetOut`), for members `ta`, `tb` and
barrier `bb`: the leader the gather elects takes everything the attending members handed in
(`BarView.gatherAll`), the others nothing; and at a meeting `ta` and `tb` attend, what they handed
in is what `mIn` asks. -/
def mOut (ta tb bb : Tid) (π : RP) (j : Nat) (t : Tid) (g : Gather) (Ws : Tid → BW) (G : BW) :
    Prop :=
  G = (if lead g = t then BarView.gatherAll (π.live j) Ws else BarView.empty) ∧
    (π.live j = [ta, tb] → Ws ta = WA bb ∧ Ws tb = BarView.empty)

/-- An entry of what the members handed in, together, is one a member handed in. -/
theorem gatherAll_some {M : List Tid} {Ws : Tid → BW} {b : Tid} {s : Nat}
    {y : BarProtocol Nat (Nat × Nat) Nat Nat × Nat} (h : BarView.gatherAll M Ws b s = some y) :
    ∃ t ∈ M, Ws t b s = some y :=
  List.exists_of_findSome?_eq_some h

/-- **What `ta` and `tb` handed in, together**, when `ta` handed in both entries of `bb` and `tb`
nothing: both entries. -/
theorem gatherAll_AB {ta tb bb : Tid} {Ws : Tid → BW} (hA : Ws ta = WA bb)
    (hB : Ws tb = BarView.empty) : BarView.gatherAll [ta, tb] Ws = WA bb := by
  funext b s
  cases h : WA bb b s <;>
    simp [BarView.gatherAll, hA, hB, h, BarView.empty]

/-- **The share-out of a meeting** (`RdvCarry.meet_split`), for distinct members `ta`, `tb` and
barrier `bb`: the leader's share is everything the attending members handed in, the others'
nothing. It partitions what was handed in: only `ta` hands anything in, at a meeting of `ta` and
`tb`, whose leader is one of them. -/
theorem mSplit {ta tb : Tid} (hab : ta ≠ tb) (bb : Tid) (π : RP) (j : Nat)
    (vals : Tid → List Nat) (Ws : Tid → BW) (_ : j < π.meetings)
    (h : ∀ t ∈ π.live j, mIn ta tb bb π j t (vals t) (Ws t)) :
    ∃ G, BarView.SharesL (π.live j) Ws G ∧
      ∀ t ∈ π.live j, mOut ta tb bb π j t (π.gatherOf j vals) Ws (G t) := by
  have hAB : π.live j = [ta, tb] → Ws ta = WA bb ∧ Ws tb = BarView.empty := fun hl =>
    ⟨by rw [h ta (by rw [hl]; simp)]; simp [hl],
     by rw [h tb (by rw [hl]; simp)]; simp [hab.symm]⟩
  refine ⟨fun t => if lead (π.gatherOf j vals) = t then BarView.gatherAll (π.live j) Ws
    else BarView.empty, ⟨?_, ?_, ?_⟩, fun t _ => ⟨rfl, hAB⟩⟩
  · -- each entry of a share was handed in by an attending member
    intro u _ b s y hy
    dsimp only at hy
    split at hy
    · exact gatherAll_some hy
    · cases hy
  · -- each entry handed in is in the leader's share
    intro t ht b s y hy
    rw [h t ht] at hy
    split at hy
    · rename_i hc
      obtain ⟨-, hl⟩ := hc
      obtain ⟨hA, hB⟩ := hAB hl
      have hg : π.gatherOf j vals = [(ta, vals ta), (tb, vals tb)] := by
        simp [RdvProtocol.gatherOf, hl]
      refine ⟨lead (π.gatherOf j vals), by rw [hg, hl]; exact lead_mem_two _ _ _ _, ?_⟩
      dsimp only
      rw [ite_eq_left rfl, hl, gatherAll_AB hA hB]
      exact hy
    · cases hy
  · -- no entry is in two shares: only the leader's is not empty
    intro u₁ _ u₂ _ hne b s
    by_cases h1 : lead (π.gatherOf j vals) = u₁
    · have h2 : lead (π.gatherOf j vals) ≠ u₂ := fun h2 => hne (h1.symm.trans h2)
      exact .inr (by simp [h2, BarView.empty])
    · exact .inl (by simp [h1, BarView.empty])

/-! ## The specification -/

/-- What thread `i` knows at a control, with view `V`. Main: it is the root; before creating the
barrier, its count is `0` and it holds nothing; before creating the rendezvous, its count is `1`
and it holds both barrier entries; having spawned `n` workers, its count is `n + 2`, and it holds
the barrier entries (`mainB n`) and the rendezvous slots of the workers not spawned yet. A worker
before the meeting: it is `A` or `B`, brings its input, holds its rendezvous slot alone and the
barrier entries it starts with (`wB`). The leader, from the completion to the free: it is elected,
holds the barrier's entries as each step leaves them, and its rendezvous slot has no meeting
ahead. At the end: its value is `1` for the leader and `0` for the other, and no entry or slot of
either kind has work ahead. -/
def IvP (v : Nat → Nat) (i : Tid) (V : SV) : K → Prop
  | .m0 => i = Tid.root ∧ V.2.2.2 = 0 ∧ BNone V.2.1 ∧ NoSlot V.2.2.1
  | .m1 b => i = Tid.root ∧ V.2.2.2 = 1 ∧ b = ch 0 ∧ V.2.1 = WA (ch 0) ∧ NoSlot V.2.2.1
  | .ms b r n => i = Tid.root ∧ n ≤ 2 ∧ V.2.2.2 = n + 2 ∧ b = ch 0 ∧ V.2.1 = mainB n ∧
      Holds (rp v) V.2.2.1 r ([tA, tB].drop n)
  | .w b r y => (i = tA ∨ i = tB) ∧ y = vOf v i ∧ Solo (rp v) V.2.2.1 r i 0 ∧ b = ch 0 ∧
      V.2.1 = wB tA (ch 0) i
  | .cpl b => (i = tA ∨ i = tB) ∧ lead (gath v) = i ∧ b = ch 0 ∧ V.2.1 = WA (ch 0) ∧
      V.2.2.1.Idle
  | .arr b => (i = tA ∨ i = tB) ∧ lead (gath v) = i ∧ b = ch 0 ∧ V.2.1 = W0 (ch 0) 0 ∧
      V.2.2.1.Idle
  | .fr b => (i = tA ∨ i = tB) ∧ lead (gath v) = i ∧ b = ch 0 ∧ V.2.1 = W0 (ch 0) 1 ∧
      V.2.2.1.Idle
  | .fin y => (i = tA ∨ i = tB) ∧ y = (if lead (gath v) = i then 1 else 0) ∧ V.2.1.Idle ∧
      V.2.2.1.Idle

/-- A worker waits for the meeting, its rendezvous slot moved past it and its barrier entries
handed in, to resume as the leader if elected, else at its end; the leader waits for the barrier's
phase, its slot moved past it, to resume at the free. -/
def WtP (v : Nat → Nat) (i : Tid) (V : SV) : Wait TM K Nat → Prop
  | .bar (.rdv (.gathered r _ _ f)) => (i = tA ∨ i = tB) ∧ Solo (rp v) V.2.2.1 r i 1 ∧
      BNone V.2.1 ∧ ∀ g, f g = (if lead g = i then .cpl (ch 0) else .fin 0)
  | .bar (.phase b n c) => c = .fr b ∧ b = ch 0 ∧ n = 0 ∧ V.2.1 = W0 (ch 0) 1 ∧ V.2.2.1.Idle ∧
      lead (gath v) = i ∧ (i = tA ∨ i = tB)
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (v : Nat → Nat) (i : Tid) (_ : Unit) (V : SV) (c : K) : SA :=
  fun _ _ _ => pf (IvP v i V c)

/-- Every thread but main finishes with `1` if it is the leader, `0` if not. -/
def Po (v : Nat → Nat) (i : Tid) (_ : Unit) (y : Nat) : SA :=
  fun _ _ _ => pf (i ≠ Tid.root → y = if lead (gath v) = i then 1 else 0)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (v : Nat → Nat) (i : Tid) (_ : Unit) (V : SV) (w : Wait TM K Nat) : SA :=
  fun _ _ _ => pf (WtP v i V w)

/-- The postcondition of a step: `syncNextAssn` at the default barrier carry and the meetings'
carry `mIn`. -/
abbrev NB (v : Nat → Nat) (i : Tid) (x : Unit) (V : SV) : Next TM TM K Nat → SA :=
  syncNextAssn (Iv v) (Po v) (Wt' v) (fun _ _ _ W => W = BarView.empty) (mIn tA tB (ch 0)) L i
    x V

/-- A step that is a `pure`, from what its precondition gives. -/
theorem triple_pure (v : Nat → Nat) (i : Tid) (x : Unit) (V : SV) (c : K)
    (h : ∀ o s hi r, Iv v i x V c o s hi r → NB v i x V (nxOf v i c) o s hi r) :
    LTriple L ((prog v).step i c) (Iv v i x V c) (NB v i x V) (QEk i) (fun _ => True) :=
  (LTriple.pure (Q := NB v i x V) (nxOf v i c)).conseq h (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h)

/-- **Every step of the program** ends as its assertion says: the creations, the spawns passing
the barrier's entries to `A` and a rendezvous slot to each, the meeting (`A` handing in both
entries, the level rule across kinds: the entries held are of a higher level), the completion, the
arrival (the phase rule, and no meeting ahead), the free (every entry held), the ends. -/
theorem nx_ok (v : Nat → Nat) (i : Tid) (x : Unit) (V : SV) (c : K) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv v i x V c o s hi a) :
    NB v i x V (nxOf v i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | m0 =>
    -- the creation's assertion is asked at the id the pool gives, main's child `0`
    obtain ⟨P, BV, RV, kd⟩ := V
    obtain ⟨rfl, hc, hB, hN⟩ := hp
    change kd = 0 at hc
    subst hc
    exact ⟨trivial, fun _ => ⟨bp, rfl, rfl, ⟨rfl, rfl, rfl, add_wa hB _, hN⟩, ha⟩⟩
  | m1 b =>
    obtain ⟨rfl, hc, rfl, hB, hN⟩ := hp
    exact ⟨trivial, rp v, rfl, rfl,
      ⟨rfl, Nat.zero_le _, by rw [hc], rfl, hB, holds_add (rp v) hN _⟩, ha⟩
  | ms b r n =>
    obtain ⟨rfl, hn2, hc, rfl, hB, hW⟩ := hp
    by_cases hn : n < 2
    · have e : nxOf v Tid.root (.ms (ch 0) r n) =
          .spawn (.w (ch 0) r (v n)) mem₀ fun _ => .ms (ch 0) r (n + 1) := ite_eq_left hn
      rw [e]
      intro _ _
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · -- `A` gets both barrier entries and its rendezvous slot
        obtain ⟨hq, hW', hS⟩ := holds_give (rp v) hW (by simp [tA_ne_tB])
        have hct : Tid.root.child V.2.2.2 = tA := congrArg Tid.root.child hc
        rw [hct]
        exact ⟨(), Perms.empty, WA (ch 0), RdvView.empty.set r tA (some (rp v, 0)),
          Perms.empty_sub _,
          fun _ _ _ h => by rw [hB]; exact h, hq, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2.2 + 1 = _; omega, rfl,
            by rw [hB]; exact without_self _, hW'⟩, ha⟩,
          ⟨⟨Or.inl rfl, by simp [vOf], hS, rfl, (wB_self _ _).symm⟩, rfl⟩⟩
      · -- `B` gets its rendezvous slot only
        obtain ⟨hq, hW', hS⟩ := holds_give (rp v) hW (by simp)
        have hct : Tid.root.child V.2.2.2 = tB := congrArg Tid.root.child hc
        rw [hct]
        exact ⟨(), Perms.empty, BarView.empty, RdvView.empty.set r tB (some (rp v, 0)),
          Perms.empty_sub _, BarView.empty_sub _, hq, a, Res.emp, join_emp a,
          ⟨⟨rfl, by omega, by show V.2.2.2 + 1 = _; omega, rfl,
            by rw [BarView.without_empty, hB]; rfl, hW'⟩, ha⟩,
          ⟨⟨Or.inr rfl, by simp [vOf, tA_ne_tB.symm], hS, rfl, (wB_ne tA_ne_tB.symm).symm⟩,
            rfl⟩⟩
    · have e : nxOf v Tid.root (.ms (ch 0) r n) = .done 0 := ite_eq_right hn
      rw [e]
      obtain rfl : n = 2 := by omega
      exact ⟨⟨by rw [hB]; exact BarView.empty_idle, idle_of_noSlot (noSlot_of_holds _ hW)⟩,
        fun h => absurd rfl h, ha⟩
  | w b r y =>
    obtain ⟨hi, hy, hS, rfl, hV⟩ := hp
    refine ⟨trivial, ?_, V.2.1, fun _ _ _ h => h, by rw [hV]; exact wB_mcarried _ _ i, ?_,
      rp v, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, ?_,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨by rw [hy], rfl⟩,
      fun _ => ⟨⟨hi, solo_set _ hS 1, without_self_none _, fun _ => rfl⟩, ha⟩⟩
    · -- the level rule across kinds: the barrier entries held are of a higher level
      intro π p j hp' _ _ _ _ b' s' π' n' hb' _
      rw [hS.1] at hp'
      cases hp'
      rw [hV] at hb'
      obtain ⟨rfl, -⟩ := wB_inv hb'
      exact Nat.zero_lt_one
    · -- what `A` hands in is what `mIn` asks, at a meeting both members attend
      intro π p j hp' _ _ _ _
      rw [hS.1] at hp'
      cases hp'
      refine ⟨?_, fun _ => rfl⟩
      show V.2.1 = if i = tA ∧ [tA, tB] = [tA, tB] then WA (ch 0) else BarView.empty
      rw [hV]
      simp [wB]
    · rcases hi with h | h <;> simp [h, rp]
  | cpl b =>
    obtain ⟨hi, hl, rfl, hV, hR⟩ := hp
    refine ⟨trivial, ?_, rfl, 0, bp, 0, by rw [hV, bp_rIdx]; simp [WA], Nat.one_pos, rfl,
      (fun _ h => by cases h), Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl,
      ⟨⟨hi, hl, rfl, by rw [hV]; exact wa_spend _, hR⟩, ha⟩⟩
    -- the level rule across kinds: no rendezvous slot has a meeting ahead
    intro _ _ _ _ _ r t π' p h'
    exact π'.above_of_not_ahead (hR r t π' p h') _
  | arr b =>
    obtain ⟨hi, hl, rfl, hV, hR⟩ := hp
    refine ⟨trivial, ?_, rfl, 0, bp, 0, by rw [hV]; simp [W0], Nat.one_pos, Nat.one_pos,
      fun _ => rfl, by rw [hV]; exact w0_levelOk _ _ _, rfl, rfl,
      BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl, BarView.empty, BarView.empty_sub _,
      BarView.empty_carried _, rfl, Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl,
      ⟨⟨rfl, rfl, rfl, by rw [hV, BarView.without_empty]; exact w0_arrive _, hR, hl, hi⟩, ha⟩⟩
    -- the level rule across kinds: no rendezvous slot has a meeting ahead
    intro _ _ _ _ _ r t π' p h'
    exact π'.above_of_not_ahead (hR r t π' p h') _
  | fr b =>
    obtain ⟨hi, hl, rfl, hV, hR⟩ := hp
    exact ⟨trivial, ⟨bp, by rw [hV]; exact w0_holdsAll _⟩,
      ⟨hi, (ite_eq_left hl).symm, by rw [hV]; exact w0_clear_idle _, hR⟩, ha⟩
  | fin y =>
    obtain ⟨_, hy, h1, h2⟩ := hp
    exact ⟨⟨h1, h2⟩, fun _ => hy, ha⟩

/-- **The program's specification** with the combined logic, by its parts, for inputs `v`: the
meetings carry what `mIn` lets a member hand in (`A` both entries of main's child `0`), `mOut`
says what each takes out, and `mSplit` shares it out. -/
def specS (v : Nat → Nat) : SyncSpec (prog v) Unit where
  S := S0
  Inv := Iv v
  Post := Po v
  Wt := Wt' v
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  meetIn := mIn tA tB (ch 0)
  meetOut := mOut tA tB (ch 0)
  meet_split := mSplit tA_ne_tB (ch 0)
  triple i x V c := by
    simp only [withS_S0]
    exact triple_pure v i x V c (nx_ok v i x V c)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := (sep_elim_left ha fun _ h => h.1).elim
  wake _ _ _ _ _ _ _ _ _ _ h := h.1.elim
  leave i x V b n c sl π o s h a hv _ G hG _ ha := by
    -- the barrier's leave: the phase is over, the leader resumes at its free
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨a₁, a₂, hj, ⟨⟨rfl, rfl, rfl, hV, hR, hl, hi⟩, he⟩, hp⟩ := ha
    rw [hV] at hv
    obtain ⟨rfl, -, -, -⟩ := w0_inv hv
    obtain rfl : a₁ = Res.emp := he
    obtain rfl : a = a₂ := Res.Join.emp_left_iff.1 hj
    exact ⟨⟨hi, hl, rfl, hV, hR⟩, hp⟩
  gathered i x V r n val f π j g o s h a hv _ Ws G hG _ ha := by
    -- the meeting's leave: the leader takes both entries and resumes at the completion, the
    -- other takes nothing and resumes at its end
    obtain ⟨a₁, a₂, hj, ⟨⟨hi, hS, hN, hf⟩, he⟩, hp⟩ := ha
    rw [hS.1] at hv
    obtain ⟨rfl, hj1⟩ := Prod.mk.inj (Option.some.inj hv)
    obtain rfl : j = 0 := by omega
    obtain ⟨rfl, hp⟩ := hp
    obtain rfl : a₁ = Res.emp := he
    obtain rfl : a = a₂ := Res.Join.emp_left_iff.1 hj
    obtain ⟨hGe, hWs⟩ := hG
    obtain ⟨hA, hB⟩ := hWs rfl
    have hall : BarView.gatherAll ((rp v).live 0) Ws = WA (ch 0) := gatherAll_AB hA hB
    rw [hall] at hGe
    rw [hf, union_bnone hN, hGe]
    by_cases hl : lead (gath v) = i
    · simp only [ite_eq_left hl]
      exact ⟨⟨hi, hl, rfl, rfl, idle_of_solo _ hS⟩, hp⟩
    · simp only [ite_eq_right hl]
      exact ⟨⟨hi, (ite_eq_right hl).symm, BarView.empty_idle, idle_of_solo _ hS⟩, hp⟩

/-- **The program's specification** at the combined component, with the meetings' carry. -/
def spec (v : Nat → Nat) : SyncPSpec (prog v) Unit (specS v).carry (specS v).rcarry :=
  (specS v).toSyncPSpec

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone, holding no entry or slot and owning nothing. -/
theorem start_inv (v : Nat → Nat) (po : POrc) :
    PInv (spec v) po (Ghost.start fun _ => (), BarGhost.empty, RdvGhost.empty, fun _ => 0) k₀ := by
  refine SyncSpec.init (specS v) po () mem₀_wf ?_
  show own (emp ∗ pf (IvP v Tid.root (Perms.empty, BarView.empty, RdvView.empty, 0) .m0)) mem₀
  rw [emp_sep]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm,
    ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩

/-- **Each worker ends with `1` if the meeting elected it and `0` if not**, under every schedule:
whenever `A` or `B` has finished, unjoined, its result says whether it led. The leader's `1` comes
only after its free, so the leader is the thread that completes the phase and frees the barrier. -/
theorem worker_result (v : Nat → Nat) (po : POrc) {l : List (Ev Nat Unit)}
    {k : Cfg TM TM Nat K Nat} (hr : Reach (prog v) po k₀ l k) {t : Tid} (ht : t = tA ∨ t = tB)
    {th : Thr TM TM Nat K Nat} {y : Nat} (hth : k.get t = some th) (hd : th.status = .done y)
    (hj : th.joined = false) : y = if lead (gath v) = t then 1 else 0 := by
  obtain ⟨_, _, hown⟩ := adequacy_done (spec v) (start_inv v po) hr hth hd hj
  have hne : t ≠ Tid.root := by rcases ht with rfl | rfl <;> exact Tid.child_ne_root _ _
  exact own_elim hown fun _ h => h.1 hne

/-- **No barrier or rendezvous fault, under every schedule.** -/
theorem no_bar_fault (v : Nat → Nat) (po : POrc) {l l' : List (Ev Nat Unit)}
    {k k' : Cfg TM TM Nat K Nat} {i b : Tid} {why : BarFail} (hr : Reach (prog v) po k₀ l k)
    (he : MoveFault (prog v) po k i l' (.bar b why) k') : False :=
  SyncPSpec.no_bar_fault (spec v) (start_inv v po) hr he

-- the election: `B` leads with the larger input, `A` with the larger one or on a tie
#guard lead (gath fun n => n + 10) == tB
#guard lead (gath fun n => 10 - n) == tA
#guard lead (gath fun _ => 5) == tA

-- three schedules: the leader ends with 1, the other with 0
#guard outs (prog fun n => n + 10) k₀ [tA, tB] [] == [some 0, some 1]
#guard outs (prog fun n => 10 - n) k₀ [tA, tB] [2, 1, 0, 2, 1, 0, 1, 2, 1] == [some 1, some 0]
#guard outs (prog fun _ => 5) k₀ [tA, tB] [1, 2, 2, 1, 0, 1, 2, 0, 1] == [some 1, some 0]

/--
info: 'FVM.Tests.Concurrency.PoolLogic.MeetCarry.mSplit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mSplit

/--
info: 'FVM.Tests.Concurrency.PoolLogic.MeetCarry.worker_result' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms worker_result

/--
info: 'FVM.Tests.Concurrency.PoolLogic.MeetCarry.no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_bar_fault

end FVM.Tests.Concurrency.PoolLogic.MeetCarry
