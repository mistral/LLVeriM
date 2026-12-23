import FVM.Tests.GpuKit.LogicSync

/-!
# Tests of `FVM.Libraries.GpuKit.LogicSync` over a geometry: two groups that meet and wait

The launch (`toy v`, for inputs `v`) is the launch of a geometry (`geo`): a grid of two groups of
two threads, each group with one strict barrier and one strict rendezvous, neither keeping exit
order. So the host creates the groups' barriers (its children `0` and `1`), then their rendezvous
(`2` and `3`), and spawns four threads (`4` to `7`); thread `i` is in group `i / 2`. A thread reads
its barrier and its rendezvous off the ids the host records (`Geometry.barsIn`, `Geometry.rdvsIn`)
and its group's members off the geometry (`Geometry.members`). It meets at the rendezvous with its
input `v i`, adds up the gather's payloads, arrives at the barrier (phase `0`, key `[0]`), quits
the rendezvous (`exitQuit`), leaves the barrier (`exitDrop`) and finishes with `some` of the sum.
Nothing is handed in or taken out (`pre` is `emp`): the values travel in the rendezvous's payloads.

The language's part is the thread specification (`tspec v`) and the specification over the geometry
(`tlg v`, a `GeoSyncLaunchSpec`): every barrier has the pool logic test's protocol (`SyncRule.bp`,
level `1`), and group `u`'s rendezvous has the protocol `rp v u` (level `0`), whose members are the
group's. `GeoSyncLaunchSpec.toSyncLaunchSpec` is so instantiated on rendezvous after barriers (the
plan's rendezvous `k` is the host's child `nbars + k`, `Geometry.rdvIdx_eq`), on barrier slots
beside rendezvous slots (`Geometry.slot`), and on a unit past the first (`Geometry.unitOf`,
`Geometry.rdvNum` and `Geometry.members` at group `1`). The launch rule gives, under every
interleaving: no barrier or rendezvous fault, a stuck pool's included (`toy_no_bar_fault`), no join
fault (`toy_no_join_fault`), the host's end with the launch's status (`toy_done_of`), and each
thread's result, its group's sum (`toy_result`). The theorems' axioms are locked.
-/

open FVM.GpuKit

namespace FVM.Tests.GpuKit.LogicSyncGeo

open FVM FVM.Memory FVM.SemM FVM.Concurrency FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀)
open FVM.Tests.Concurrency.PoolLogic.Logic (L SA mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf ch S0 withS_S0 NoSlot idle_of_noSlot Solo
  levelOk_of_solo solo_set idle_of_solo fixedGather fixed_rule)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (tot BNone SV bp BSolo bsolo_proto bsolo_set
  bsolo_levelOk)
open FVM.Tests.GpuKit.LogicSync (bidle_of_bnone noSlot_unset bnone_unset)

/-! ## The geometry -/

/-- **The geometry**: a grid of two groups of two threads; each group has one strict barrier and
one strict rendezvous, neither keeping exit order. -/
def geo : Geometry :=
  ⟨[{ ext := [2], bars := 0, strict := true, exitOrd := false,
      rdvs := 0, rdvStrict := true, rdvExitOrd := false },
    { ext := [2], bars := 1, strict := true, exitOrd := false,
      rdvs := 1, rdvStrict := true, rdvExitOrd := false }]⟩

-- Four threads; two barriers, then two rendezvous.
example : geo.threads = 4 ∧ geo.nbars = 2 ∧ geo.nrdvs = 2 ∧ geo.nobjs = 4 := by decide
#guard geo.barPlan == [{ size := 2, strict := true, exitOrd := false },
  { size := 2, strict := true, exitOrd := false }]
#guard geo.rdvPlan == [{ strict := true, exitOrd := false }, { strict := true, exitOrd := false }]
-- Thread `3`, the second group's second: its id, its group's barrier, rendezvous and members.
#guard geo.tidOf 3 == ch 7 && geo.unitOf 1 3 == 1
#guard geo.bar 1 3 0 == ch 1 && geo.rdv 1 3 0 == ch 3 && geo.rdvNum 1 1 0 == 1
#guard geo.members 1 3 == [geo.tidOf 2, geo.tidOf 3]
-- The plan's second barrier and second rendezvous are the second group's; thread `3` holds slot
-- `1` of that barrier and no slot of the first group's.
#guard geo.barAt 1 == some (1, 1, 0) && geo.rdvAt 1 == some (1, 1, 0)
#guard geo.slot 3 1 == some 1 && geo.slot 3 0 == none
-- On the ids the host records, thread `3` reads the barrier `ch 1` and the rendezvous `ch 3`.
#guard geo.barsIn ((List.range 4).map Tid.root.child) 3 == [ch 1]
#guard geo.rdvsIn ((List.range 4).map Tid.root.child) 3 == [ch 3]

/-- **Thread `i`'s slots of the barriers**: slot `i % 2` of its group's, `i / 2`. -/
theorem slot_eq : ∀ i, i < 4 → ∀ k, k < 2 →
    geo.slot i k = if i / 2 = k then some (i % 2) else none := by decide

/-- Group `u`'s barrier is the plan's barrier `u`. -/
theorem barIdx_eq (u : Nat) : geo.barIdx 1 u 0 = u := by
  show geo.barBase 1 + u * 1 + 0 = u
  have : geo.barBase 1 = 0 := rfl
  omega

/-- Group `u`'s rendezvous is the plan's rendezvous `u`. -/
theorem rdvNum_eq (u : Nat) : geo.rdvNum 1 u 0 = u := by
  show geo.rdvBase 1 + u * 1 + 0 = u
  have : geo.rdvBase 1 = 0 := rfl
  omega

/-- Thread `i`'s barriers among the ids `ids`: entry `i / 2`. -/
theorem barsIn_eq (ids : List Tid) (i : Nat) : geo.barsIn ids i = [ids.getD (i / 2) []] := by
  show [ids.getD (geo.barIdx 1 (geo.unitOf 1 i) 0) default] = _
  rw [show geo.unitOf 1 i = i / 2 from rfl, barIdx_eq]
  rfl

/-- Thread `i`'s rendezvous: its group's. -/
theorem rdvsOf_eq (i : Nat) : geo.rdvsOf i = [geo.rdv 1 i 0] := rfl

/-- **The members of group `u`**, by their ids: the geometry's for the group's first thread. -/
def unitMembers (u : Nat) : List Tid := geo.members 1 (2 * u)

/-- Group `u`'s members are threads `2u` and `2u + 1`. -/
theorem unitMembers_eq (u : Nat) :
    unitMembers u = [geo.tidOf (2 * u), geo.tidOf (2 * u + 1)] := by
  have h : ∀ k, geo.memberTid 1 (2 * u) k = geo.tidOf (2 * u + k) := fun k => by
    show geo.tidOf (2 * u / 2 * 2 + k) = _
    rw [show 2 * u / 2 * 2 = 2 * u by omega]
  show [geo.memberTid 1 (2 * u) 0, geo.memberTid 1 (2 * u) 1] = _
  simp only [h, Nat.add_zero]

/-- Thread `i`'s group's members are group `i / 2`'s. -/
theorem members_eq (i : Nat) : geo.members 1 i = unitMembers (i / 2) := by
  have h : geo.unitOf 1 (2 * (i / 2)) = geo.unitOf 1 i := by
    show 2 * (i / 2) / 2 = i / 2
    omega
  simp only [unitMembers, Geometry.members]
  congr 1
  funext k
  simp only [Geometry.memberTid, h]

/-- A thread among group `u`'s members is in group `u`. -/
theorem unit_of_mem {i u : Nat} (h : geo.tidOf i ∈ unitMembers u) : i / 2 = u := by
  rw [unitMembers_eq] at h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h | h <;> have := geo.tidOf_inj h <;> omega

/-! ## The launch -/

/-- A thread's controls, for barrier `b` and rendezvous `r`. -/
inductive TC where
  /-- meet at `r` with the members `ms`, bringing `y` -/
  | meet (b r : Tid) (ms : List Tid) (y : Nat)
  /-- arrive at `b`, holding `y` -/
  | arrive (b r : Tid) (y : Nat)
  /-- quit `r`, holding `y` -/
  | quit (b r : Tid) (y : Nat)
  /-- leave `b`, holding `y` -/
  | drop (b : Tid) (y : Nat)
  /-- end with `y` -/
  | fin (y : Nat)

/-- **What a thread's step ends in**: the meeting with its group's members, resuming with the sum
of the gather; the arrival at the barrier; the quit of the rendezvous (`exitQuit`); the leave of
the barrier (`exitDrop`); the end with `some` of its value. -/
def nxOf : Tid → TC → Next TM TM TC (Option Nat)
  | _, .meet b r ms y => .block (.bar (.rdv (.meet r [] ms [y] .sync fun g => .arrive b r (tot g))))
  | _, .arrive b r y => .block (.bar (.arrive b [0] (.quit b r y)))
  | _, .quit b r y => exitQuit { bars := [b], rdvs := [r] } .unsync (fun _ => .drop b y) (.drop b y)
  | _, .drop b y => exitDrop { bars := [b] } .unsync (fun _ => .fin y) (.fin y)
  | _, .fin y => .done (some y)

/-- The thread program: pure steps. -/
def tprog : Prog TM TM TErr Nat TC (Option Nat) Unit :=
  { L := L, step := fun i c => pure (nxOf i c), kind := TErr.kind }

/-- **The launch**, for inputs `v`: the geometry's barriers, rendezvous and threads; thread `i`
reads its barrier and its rendezvous off the ids the host records and meets its group's members
with `v i`; the status `none`. -/
def toy (v : Nat → Nat) : Launch TM TM TErr Nat TC (Option Nat) Unit where
  plan := geo.barPlan
  threads := geo.threads
  tp := tprog
  init i ids := .meet ((geo.barsIn ids i).headD .root) ((geo.rdvsIn ids i).headD .root)
    (geo.members 1 i) (v i)
  st _ _ := mem₀
  ok := none
  check := none
  rdvs := geo.rdvPlan

-- The threads' ids are the host's children after the barriers and the rendezvous.
example (v : Nat → Nat) : (toy v).tid 0 = ch 4 ∧ (toy v).tid 3 = ch 7 := ⟨rfl, rfl⟩

-- Thread `3` starts at the second group's barrier and rendezvous, with that group's members.
example (v : Nat → Nat) : (toy v).init 3 ((List.range 4).map Tid.root.child) =
    .meet (ch 1) (ch 3) [ch 6, ch 7] (v 3) := rfl

/-! ## The protocols -/

/-- Thread `t`'s input in group `u`: the group's first thread brings `v (2u)`, the other
`v (2u + 1)`. -/
def vOf (v : Nat → Nat) (u : Nat) (t : Tid) : Nat :=
  if t = geo.tidOf (2 * u) then v (2 * u) else v (2 * u + 1)

/-- Thread `i` brings `v i`. -/
theorem vOf_self (v : Nat → Nat) (i : Nat) : vOf v (i / 2) (geo.tidOf i) = v i := by
  unfold vOf
  by_cases h : i % 2 = 0
  · rw [ite_eq_left (by rw [show 2 * (i / 2) = i by omega])]
    congr 1
    omega
  · rw [ite_eq_right fun he => by have := geo.tidOf_inj he; omega]
    congr 1
    omega

/-- Group `u`'s sum: its two threads' inputs. -/
def usum (v : Nat → Nat) (u : Nat) : Nat := v (2 * u) + v (2 * u + 1)

/-- What group `u`'s meeting gathers: each member's input, in member order. -/
def gath (v : Nat → Nat) (u : Nat) : Gather := fixedGather (unitMembers u) fun t => [vOf v u t]

/-- **What a member computes from the meeting**: its group's sum. -/
theorem tot_gath (v : Nat → Nat) (u : Nat) : tot (gath v u) = usum v u := by
  have hne : geo.tidOf (2 * u + 1) ≠ geo.tidOf (2 * u) := fun h => by
    have := geo.tidOf_inj h; omega
  simp [tot, gath, fixedGather, unitMembers_eq, vOf, hne, usum]

/-- **Group `u`'s rendezvous protocol**: the group's members, one meeting of both, strict, without
exit order, level `0` at its meeting, each member bringing its input; nothing handed in or taken out but the
facts that each brings its input and that the meeting gathers both (`gath v u`). -/
def rp (v : Nat → Nat) (u : Nat) : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := unitMembers u
  meetings := 1
  level _ := 0
  strict := true
  exitOrd := false
  key _ := []
  mem _ := unitMembers u
  pre _ t w := pf (w = [vOf v u t])
  post _ _ g := pf (g = gath v u)
  slots_nodup := geo.members_nodup 1 _
  mem_nodup _ _ := geo.members_nodup 1 _
  mem_slots _ _ _ h := h
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ _ h := fixed_rule h

-- the second group's meeting gathers threads `2` and `3`'s inputs; each member adds them up
#guard gath (fun n => n + 10) 1 == [(ch 6, [12]), (ch 7, [13])]
#guard tot (gath (fun n => n + 10) 1) == 25

/-! ## The threads' specification -/

/-- The combined component over the toy, with unit indices, for the threads' controls. -/
abbrev SG := syncGhost (σ := TM) (μ := TM) (E := Nat) (C := TC) (R := Option Nat)
  (Blk := Nat) (Loc := Nat × Nat) (Cell := Nat) (Info := Nat) Unit

/-- What thread `t` knows at a control, with view `V`: it is a member of some group `u`; before the
meeting, it meets the group's members, brings its input, holds its slot of the group's rendezvous
alone at position `0` and one barrier slot alone at phase `0`; before the arrival, its value is the
group's sum and its rendezvous slot is past the meeting; before the quit, its barrier slot is past
the phase too; before the leave, it holds no rendezvous slot; at its end, no slot of either kind. -/
def IvP (v : Nat → Nat) (t : Tid) (V : SV) : TC → Prop
  | .meet b r ms y => ∃ u, t ∈ unitMembers u ∧ ms = unitMembers u ∧ y = vOf v u t ∧
      Solo (rp v u) V.2.2.1 r t 0 ∧ ∃ s, s < 2 ∧ BSolo V.2.1 b s 0
  | .arrive b r y => ∃ u, t ∈ unitMembers u ∧ y = usum v u ∧ Solo (rp v u) V.2.2.1 r t 1 ∧
      ∃ s, s < 2 ∧ BSolo V.2.1 b s 0
  | .quit b r y => ∃ u, t ∈ unitMembers u ∧ y = usum v u ∧ Solo (rp v u) V.2.2.1 r t 1 ∧
      ∃ s, BSolo V.2.1 b s 1
  | .drop b y => ∃ u, t ∈ unitMembers u ∧ y = usum v u ∧ NoSlot V.2.2.1 ∧ ∃ s, BSolo V.2.1 b s 1
  | .fin y => (∃ u, t ∈ unitMembers u ∧ y = usum v u) ∧ BNone V.2.1 ∧ NoSlot V.2.2.1

/-- A thread waits for its group's meeting, to resume at its arrival with the sum of the gather;
or for the barrier's phase, to resume at its quit with its group's sum. -/
def WtP (v : Nat → Nat) (t : Tid) (V : SV) : Wait TM TC (Option Nat) → Prop
  | .bar (.rdv (.gathered r _ _ f)) => ∃ u, t ∈ unitMembers u ∧ Solo (rp v u) V.2.2.1 r t 1 ∧
      ∃ b s, s < 2 ∧ BSolo V.2.1 b s 0 ∧ ∀ g, f g = .arrive b r (tot g)
  | .bar (.phase b _ c) => ∃ r u, t ∈ unitMembers u ∧ c = .quit b r (usum v u) ∧
      Solo (rp v u) V.2.2.1 r t 1 ∧ ∃ s, BSolo V.2.1 b s 1
  | _ => False

/-- The threads' assertions: what they know, owning nothing. -/
def Iv (v : Nat → Nat) (t : Tid) (_ : Unit) (V : SV) (c : TC) : SA :=
  fun _ _ _ => pf (IvP v t V c)

/-- A thread's result, when it is `some n`, is the sum of a group it is a member of. -/
def Po (v : Nat → Nat) (t : Tid) (_ : Unit) (r : Option Nat) : SA :=
  fun _ _ _ => pf (∀ n, r = some n → ∃ u, t ∈ unitMembers u ∧ n = usum v u)

/-- The threads' assertions when blocked, owning nothing. -/
def Wt' (v : Nat → Nat) (t : Tid) (_ : Unit) (V : SV) (w : Wait TM TC (Option Nat)) : SA :=
  fun _ _ _ => pf (WtP v t V w)

/-- **Every step ends as its assertion says**: the meeting (the level rule across kinds: the
barrier slot held is of a higher level), the arrival (the phase rule, and no meeting ahead), the
quit, the leave, the end. -/
theorem nx_ok (v : Nat → Nat) (i : Tid) (x : Unit) (V : SV) (c : TC) (o : Orc) (s : TM)
    (hi : List Nat) (a : Res Nat (Nat × Nat) Nat Nat) (h : Iv v i x V c o s hi a) :
    nxK SG L (Iv v) (Po v) (Wt' v) i x V (nxOf i c) o s hi a := by
  obtain ⟨hp, ha⟩ := h
  cases c with
  | meet b r ms y =>
    obtain ⟨u, ht, rfl, hy, hS, sl, hsl, hB⟩ := hp
    refine syncRequestAssn_meet_of (carryIn := BarCarry.none.carryIn) ?_
      ⟨rp v u, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, ht,
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl,
      levelOk_of_solo _ hS _, Res.emp, a, Res.Join.emp_left_iff.2 rfl, ⟨by rw [hy], rfl⟩,
      fun _ => ⟨⟨u, ht, solo_set _ hS 1, b, sl, hsl, hB, fun _ => rfl⟩, ha⟩⟩
    -- the level rule across kinds: the barrier slot held is of a higher level
    intro π p _ hp' _ _ _ _ b' s' π' n' hb' _
    rw [hS.1] at hp'
    cases hp'
    rw [bsolo_proto hB hb']
    exact Nat.zero_lt_one
  | arrive b r y =>
    obtain ⟨u, ht, rfl, hR, sl, hsl, hB⟩ := hp
    refine ⟨?_, rfl, sl, bp, 0, hB.1, hsl, Nat.one_pos, fun _ => rfl, bsolo_levelOk hB _, rfl, rfl,
      BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
      BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
      Res.emp, a, Res.Join.emp_left_iff.2 rfl, rfl, ⟨r, u, ht, rfl, hR, sl, bsolo_set hB 1⟩, ha⟩
    -- the level rule across kinds: no rendezvous slot has a meeting ahead
    intro _ _ _ _ _ r' t' π' p h'
    exact π'.above_of_not_ahead (idle_of_solo (rp v u) hR r' t' π' p h') _
  | quit b r y =>
    obtain ⟨u, ht, hy, hS, hB⟩ := hp
    exact ⟨rp v u, 1, hS.1,
      .of_not_ahead fun ⟨_, h1, h2, _⟩ => by simp only [rp] at h2; omega,
      ⟨u, ht, hy, noSlot_unset hS, hB⟩, ha⟩
  | drop b y =>
    obtain ⟨u, ht, hy, hN, sl, hB⟩ := hp
    exact ⟨sl, bp, hB.1, rfl, fun s' hne => hB.2 b s' fun h => hne h.2,
      ⟨⟨u, ht, hy⟩, bnone_unset hB, hN⟩, ha⟩
  | fin y =>
    obtain ⟨⟨u, ht, hy⟩, _⟩ := hp
    exact ⟨fun _ hn => by cases hn; exact ⟨u, ht, hy⟩, ha⟩

/-- **Every step ends as the component allows**: a thread ends holding no slot of either kind. -/
theorem end_ok (v : Nat → Nat) (i : Tid) (V : SV) (c : TC) (h : IvP v i V c) :
    SyncEndOk V (nxOf i c) := by
  cases c with
  | fin y => exact ⟨bidle_of_bnone h.2.1, idle_of_noSlot h.2.2⟩
  | _ => trivial

/-- **The threads' specification**, of the thread program alone, for inputs `v`: the step triples
(`nx_ok`, `end_ok`), stable assertions, the barrier's leave (the thread resumes at its quit) and
the meeting's (it resumes at its arrival with its group's sum). -/
def tspec (v : Nat → Nat) : SyncSpec tprog Unit where
  S := S0
  Inv := Iv v
  Post := Po v
  Wt := Wt' v
  QE _ _ _ _ := fun _ _ _ _ => False
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact (LTriple.pure (Q := syncNextAssn (Iv v) (Po v) (Wt' v)
      (fun _ _ _ W => W = BarView.empty) (fun _ _ _ _ W => W = BarView.empty) L i x V)
      (nxOf i c)).conseq
      (fun o s hi a h => syncNextAssn_of_nxK (end_ok v i V c h.1) (nx_ok v i x V c o s hi a h))
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := sep_elim_left ha fun _ h => False.elim h.1
  wake _ _ _ _ _ _ _ _ _ _ h := False.elim h.1
  leave _ _ _ _ _ _ _ _ _ _ _ _ hv _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨_, _, hj, ⟨⟨r, u, ht, rfl, hR, sl', hB⟩, he⟩, hp⟩ := ha
    obtain rfl := bsolo_proto hB hv
    refine ⟨⟨u, ht, rfl, hR, sl', hB⟩, ?_⟩
    subst he
    rw [Res.Join.emp_left_iff.1 hj]
    exact hp
  gathered _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv _ _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨_, _, hj, ⟨⟨u, ht, hS, b, sl, hsl, hB, hf⟩, he⟩, hp⟩ := ha
    rw [hS.1] at hv
    simp only [Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, -⟩ := hv
    obtain ⟨rfl, hp⟩ := hp
    rw [hf]
    refine ⟨⟨u, ht, tot_gath v u, hS, sl, hsl, hB⟩, ?_⟩
    subst he
    rw [Res.Join.emp_left_iff.1 hj]
    exact hp

/-! ## The launch's specification over the geometry -/

/-- **Thread `i` starts with slot `i % 2` of its group's barrier alone**, at phase `0`, among the
barriers the host hands it. -/
theorem start_bsolo {ids : List Tid} (hlen : ids.length = geo.nobjs)
    (hnd : (ids.take geo.nbars).Nodup) {i : Nat} (hi : i < 4) :
    BSolo (slotView (fun _ => bp) (fun k s => geo.slot i k = some s) (ids.take geo.nbars))
      (ids.getD (i / 2) []) (i % 2) 0 := by
  have hl : (ids.take geo.nbars).length = 2 := by
    rw [List.length_take, hlen]; rfl
  have hk : i / 2 < (ids.take geo.nbars).length := by rw [hl]; omega
  have hlt : i / 2 < ids.length := by rw [hlen]; show i / 2 < 4; omega
  have hb : ids.getD (i / 2) [] = (ids.take geo.nbars)[i / 2] := by
    rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
  rw [hb]
  refine ⟨?_, fun b' s' hne => ?_⟩
  · rw [slotView_getElem _ hnd hk, slot_eq i hi (i / 2) (by omega)]
    simp
  · by_cases hm : b' ∈ ids.take geo.nbars
    · obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hm
      rw [slotView_getElem _ hnd hk', slot_eq i hi k (hl ▸ hk')]
      by_cases hc : i / 2 = k ∧ i % 2 = s'
      · obtain ⟨rfl, rfl⟩ := hc; exact absurd ⟨rfl, rfl⟩ hne
      · have : ¬ ((if i / 2 = k then some (i % 2) else none) = some s') := by
          split <;> simp_all
        simp [this]
    · exact slotView_not_mem _ hm s'

/-- **Thread `i` starts with its own slot of its group's rendezvous alone**, at position `0`, in
the view the host hands it (`rdvSlotView_rdv`): it is no member of the other group's. -/
theorem start_rsolo (v : Nat → Nat) {i : Nat} (hi : i < geo.threads) :
    Solo (rp v (i / 2))
      (rdvSlotView (rp v) ((List.range' geo.nbars geo.nrdvs).map Tid.root.child) (geo.tidOf i))
      (geo.rdv 1 i 0) (geo.tidOf i) 0 := by
  have hk : geo.rdvNum 1 (geo.unitOf 1 i) 0 = i / 2 := rdvNum_eq _
  have hv := rdvSlotView_rdv geo (rp v) (l := 1) (j := 0) (by decide) hi (by decide)
    (by rw [hk]; exact (members_eq i).symm)
  rw [hk] at hv
  refine ⟨by rw [hv]; simp, fun r' t' hne => ?_⟩
  by_cases hr : r' = geo.rdv 1 i 0
  · subst hr
    rw [hv, ite_eq_right fun h => hne ⟨rfl, h⟩]
  · -- another rendezvous: its members are the other group's
    simp only [rdvSlotView, rdvSelView]
    rw [ite_eq_right]
    rintro ⟨hk', hm, rfl⟩
    apply hr
    rw [Geometry.rdv, Geometry.rdvIdx_eq, hk, unit_of_mem hm]
    calc r' = _ := (List.getElem_idxOf hk').symm
      _ = _ := by simp only [List.getElem_map, List.getElem_range', Nat.one_mul]

/-- **The launch's specification over the geometry**: every barrier of protocol `bp`, group `u`'s
rendezvous of protocol `rp v u`, whose members are the group's; no resource. The slots' and the
rendezvous protocols' obligations come from the geometry (`GeoSyncLaunchSpec.toSyncLaunchSpec`). -/
def tlg (v : Nat → Nat) : GeoSyncLaunchSpec (toy v) geo Unit where
  plan_eq := rfl
  rdvs_eq := rfl
  threads_eq := rfl
  threads_pos := by decide
  ts := tspec v
  y _ := ()
  proto _ := bp
  pre _ := emp
  proto_ok l u j hl _ hj := by
    match l with
    | 0 => exact absurd hj (Nat.not_lt_zero j)
    | 1 => exact ⟨rfl, rfl⟩
    | l + 2 => exact absurd hl (by change ¬ l + 2 < 2; omega)
  rproto := rp v
  rproto_ok l i j hl _ hj := by
    match l with
    | 0 => exact absurd hj (Nat.not_lt_zero j)
    | 1 =>
      obtain rfl : j = 0 := by have : j < 1 := hj; omega
      rw [rdvNum_eq]
      exact ⟨(members_eq i).symm, rfl, rfl⟩
    | l + 2 => exact absurd hl (by change ¬ l + 2 < 2; omega)
  start i ids o m a hi hlen hnd hids ha := by
    change pf (IvP v (geo.tidOf i) (Perms.empty,
      slotView (fun _ => bp) (fun k s => geo.slot i k = some s) (ids.take geo.nbars),
      rdvSlotView (rp v) (ids.drop geo.nbars) (geo.tidOf i), 0)
      (.meet ((geo.barsIn ids i).headD .root) ((geo.rdvsIn ids i).headD .root)
        (geo.members 1 i) (v i))) a
    rw [barsIn_eq, geo.rdvsIn_of_drop hi hids, rdvsOf_eq, members_eq, hids]
    refine ⟨⟨i / 2, ?_, rfl, (vOf_self v i).symm, start_rsolo v hi, i % 2,
      Nat.mod_lt _ (by decide), start_bsolo hlen hnd hi⟩, ha⟩
    rw [← members_eq]
    exact geo.tidOf_mem_members 1 hi
  S₀ _ s _ := (tspec v).S (L.get s) ∗ sepAll (List.range 4) fun _ => emp
  QE₀ _ _ _ _ := False
  setup_ok := SyncLaunchSpec.tpure () fun _ _ _ _ h => h

-- Thread `3` holds its own slot of its group's rendezvous `ch 3`, the plan's second, at position
-- `0` (`rdvView_rdv`): a rendezvous after the barriers, of a unit past the first.
example (v : Nat → Nat) (t : Tid) :
    rdvSlotView (tlg v).rproto [ch 2, ch 3] (geo.tidOf 3) (ch 3) t =
      if t = geo.tidOf 3 then some (rp v 1, 0) else none :=
  (tlg v).rdvView_rdv (l := 1) (i := 3) (j := 0) (by decide) (by decide) (by decide) t

-- The plan's second rendezvous has the second group's members (`rproto_at`).
example (v : Nat → Nat) : ((tlg v).rproto 1).slots = [geo.tidOf 2, geo.tidOf 3] := by
  rw [((tlg v).rproto_at (show geo.rdvAt 1 = some (1, 1, 0) by decide)).1]
  decide

-- Thread `3` holds slot `1` of the plan's second barrier, as the launch's specification says.
example (v : Nat → Nat) : (tlg v).toSyncLaunchSpec.slot 3 1 = some 1 := rfl

/-- The host owns `S₀` at the start, whatever its oracle: the launch has no set-up. -/
theorem own_setup (v : Nat → Nat) (o : Orc) :
    own ((tlg v).toSyncLaunchSpec.S₀ o (L.set mem₀ mem₀) []) mem₀ := by
  change own (emp ∗ sepAll [0, 1, 2, 3] fun _ => emp) mem₀
  simp only [sepAll, sep_emp]
  exact ⟨Res.emp, view mem₀, (Res.Join.emp_left_iff.2 rfl).comm, rfl⟩

/-! ## The launch rule -/

/-- **No barrier or rendezvous fault, a stuck pool's included, under every interleaving of the
launch**, from the specification over the geometry. -/
theorem toy_no_bar_fault (v : Nat → Nat) (po : POrc)
    {k k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)} {l l' : List (Ev Nat Unit)} {i b : Tid}
    {why : BarFail} (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    (he : MoveFault (launchProg (toy v)) po k i l' (.bar b why) k') : False :=
  sync_launch_no_bar_fault (tlg v).toSyncLaunchSpec po mem₀ mem₀_wf (own_setup v _) hr he

/-- **No join fault under every interleaving of the launch.** -/
theorem toy_no_join_fault (v : Nat → Nat) (po : POrc)
    {k k' : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)} {l l' : List (Ev Nat Unit)} {i t : Tid}
    (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    {why : JoinFail} (he : MoveFault (launchProg (toy v)) po k i l' (.join t why) k') : False :=
  sync_launch_no_join_fault (tlg v).toSyncLaunchSpec po mem₀ mem₀_wf (own_setup v _) hr he

/-- **The host's end**: once the host has finished, under every interleaving, its status is the
launch's, `none`, and each thread's postcondition, owning nothing, is back beside the shared
resource. -/
theorem toy_done_of (v : Nat → Nat) (po : POrc)
    {k : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)} {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    {th : Thr TM TM Nat (LaunchCtl TC) (Option Nat)} {r : Option Nat}
    (hth : k.get Tid.root = some th) (hd : th.status = .done r) :
    r = none ∧ own ((tspec v).S k.mem ∗ sepAll (List.range 4) fun _ => emp) k.mem :=
  sync_launch_done_of (tlg v).toSyncLaunchSpec (fun _ _ _ _ _ _ _ _ hp => hp.2) po rfl mem₀
    mem₀_wf (own_setup v _) hr hth hd

/-- **Each thread ends with its group's sum**: under every interleaving, thread `i` finished and
not joined, whose result is `some n`, has `n = v (2 * (i / 2)) + v (2 * (i / 2) + 1)`. From the
launch's invariant after the set-up (`sync_launch_start`) and the pool logic's adequacy. -/
theorem toy_result (v : Nat → Nat) (po : POrc)
    {k : Cfg TM TM Nat (LaunchCtl TC) (Option Nat)} {l : List (Ev Nat Unit)}
    (hr : Reach (launchProg (toy v)) po (Cfg.init mem₀ mem₀ .setup) l k)
    {i : Nat} {th : Thr TM TM Nat (LaunchCtl TC) (Option Nat)} {r : Option Nat}
    (hth : k.get (geo.tidOf i) = some th) (hd : th.status = .done r) (hj : th.joined = false)
    {n : Nat} (hn : r = some n) : n = v (2 * (i / 2)) + v (2 * (i / 2) + 1) := by
  rcases sync_launch_start (tlg v).toSyncLaunchSpec po mem₀ mem₀_wf (own_setup v _) hr with
    rfl | ⟨_, _, hck, -, -⟩ | ⟨_, _, _, _, -, h₀, hr'⟩
  · obtain ⟨-, rfl⟩ := init_get_some hth; cases hd
  · cases hck
  · obtain ⟨x, -, hown⟩ :=
      adequacy_done (syncLaunchSpec (tlg v).toSyncLaunchSpec).toSyncPSpec h₀ hr' hth hd hj
    cases x with
    | host =>
      have h1 : r = (toy v).ok := own_elim hown fun _ h => h.1
      rw [hn] at h1; cases h1
    | thread _ =>
      obtain ⟨u, hu, rfl⟩ := own_elim hown fun _ h => h.1 n hn
      rw [unit_of_mem hu]
      rfl

/-! ## Axioms -/

-- No axiom beyond the standard ones.

/--
info: 'FVM.Tests.GpuKit.LogicSyncGeo.toy_no_bar_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_bar_fault

/--
info: 'FVM.Tests.GpuKit.LogicSyncGeo.toy_no_join_fault' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_no_join_fault

/--
info: 'FVM.Tests.GpuKit.LogicSyncGeo.toy_done_of' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_done_of

/--
info: 'FVM.Tests.GpuKit.LogicSyncGeo.toy_result' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toy_result

end FVM.Tests.GpuKit.LogicSyncGeo
