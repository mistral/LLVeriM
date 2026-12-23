import FVM.Tests.Memory.Binding.SyncHandoff
import FVM.Libraries.Memory.Binding.SyncHold

/-!
# A completion handoff through memory, at the barriers' and rendezvous's component

The shape of a copy whose writes a waiting thread reads after a barrier's phase: an agent holding a
completion right writes a cell and completes the phase, and the barrier's member takes the cell out
when it leaves. Over the memory layer's toy (cell `(0,0)`), logging the writes that change a cell
of block 0 (`FVM.Tests.Memory.Binding.LogicRace`'s hook `extW`):

* **main** creates a barrier of one member, not strict, with one completion right of phase 0
  (`cp`); it spawns the agent with a spawn that orders, passing it the right and the cell; it
  arrives at the barrier raising the phase's pending count by 1 and waits; after its leave it
  owns the cell, writes `2` into it and finishes;
* **the agent** writes `1` into the cell and spends the right: a completion that lowers the count by
  1, orders the agent's earlier events before the phase's leaves (`sync`), neither waits nor
  arrives, and hands the cell to the barrier; then it finishes.

The protocol (`cp`, as `FVM.Tests.Concurrency.PoolLogic.TxPool`'s): one slot, one phase, one
right; the member hands in nothing and raises the count by 1, the right lowers it by 1 and hands in
the cell holding 1 (`give`), which the member takes out (`post`). Proved with the combined logic
(`SyncSpec`, `spec`) for every schedule: the start's invariant (`start_inv`); the guard discipline
at the component with no shared resource (`guarded`), the guards' modes (`guardModes`), no reuse
(`noReuse`), and no thread ever waits on a rendezvous request (`adm`), the hypotheses of
`PSpec.race_free_graph_modesK` beside the holders of the component (`syncHoldSplit`). So **the
completion handoff's graphs have no data race** under RC11's and SC's happens-before
(`complete_race_free`): the agent's write and main's are ordered through the completion and
main's leave.
-/

namespace FVM.Tests.Memory.Binding.SyncComplete

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr own_ownPt mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf S0 withS_S0 join_emp NoSlot idle_of_noSlot)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (BW SV SG BNone)
open FVM.Tests.Memory.Binding.LogicRace (Pl Acc extW logged_allowed Keeps Keeps.pure Keeps.bind
  keepsLen_store)
open FVM.Tests.Memory.Binding.SyncHandoff (cl anyc tpure own_anyc Sh gd AdmReq admReq_of NoRdvWait
  noRdvWait_init Reach.noRdvWait no_create)

/-! ## The program -/

/-- The controls: main creates the barrier (`m0`), spawns the agent (`m1 b`), arrives (`m2 b`),
writes the cell and finishes (`m3 b`); the agent writes the cell and completes the phase (`c0 b`),
then finishes (`c1`). -/
inductive K where
  /-- main creates the barrier -/
  | m0
  /-- main spawns the agent, for barrier `b` -/
  | m1 (b : Tid)
  /-- main arrives at `b` -/
  | m2 (b : Tid)
  /-- main writes the cell and finishes -/
  | m3 (b : Tid)
  /-- the agent writes the cell and completes the phase of `b` -/
  | c0 (b : Tid)
  /-- the agent finishes -/
  | c1

/-- One step of a thread. Main's arrival raises the pending count by 1 and waits; the agent's
completion lowers it by 1 and neither waits nor arrives. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.new 1 false (fun b => .m1 b) false)))
  | _, .m1 b => pure (.spawn (.c0 b) mem₀ (fun _ => .m2 b) .sync)
  | _, .m2 b => pure (.block (.bar (.arrive b [] (.m3 b) { kd := .sync, tx := 1 })))
  | _, .m3 _ => acc (.store (0, 0) 2) >>= fun _ => pure (.done 0)
  | _, .c0 b => acc (.store (0, 0) 1) >>= fun _ =>
      pure (.block (.bar (.arrive b [] .c1
        { kd := .sync, tx := -1, wait := false, arrives := false })))
  | _, .c1 => pure (.done 0)

/-- **The program, logging its writes** to block 0. -/
def prog : Prog TM TM TErr Nat K Nat Acc :=
  { L := L, step, ext := extW, kind := TErr.kind }

/-! ## The protocol -/

/-- **The completion protocol**: one slot, one phase, not strict, one completion right. The member
hands in nothing with its arrival and raises the pending count by 1; the right lowers it by 1 and
hands in cell `(0,0)` holding 1, which the member takes out. -/
def cp : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 1
  phases := 1
  level _ := 0
  strict := false
  key _ := []
  pre _ _ := cl 1
  post _ _ := cl 1
  phase_rule _ _ _ h := h
  hand _ _ := emp
  up _ _ := 1
  rights := 1
  down _ _ := 1
  give _ _ := cl 1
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

/-! ## Views -/

/-- A view holding the slot (`0`) and the right (`1`) of `b` at phase 0, and nothing else: the
creator's. -/
def Both (V : BW) (b : Tid) : Prop :=
  V b 0 = some (cp, 0) ∧ V b 1 = some (cp, 0) ∧
    ∀ b' s, ¬ (b' = b ∧ s < 2) → V b' s = none

/-- A view holding entry `j` of `b` alone, at phase `n`. -/
def Solo (V : BW) (b : Tid) (j n : Nat) : Prop :=
  V b j = some (cp, n) ∧ ∀ b' s, ¬ (b' = b ∧ s = j) → V b' s = none

/-- An arrival with slot `0` of `b` alone, at phase 0: the level rule holds, and the slot is alone
at phase 1 after, the last phase's arrival issuing no right (`BarView.arriveSet_last`). -/
theorem arrive_ok {V : BW} {b : Tid} (hS : Solo V b 0 0) :
    V.LevelOk b 0 (cp.level 0) ∧ Solo (V.arriveSet cp b 0 0) b 0 1 := by
  rw [BarView.arriveSet_last (π := cp) (Nat.le_refl _)]
  exact ⟨(fun b' s' _ _ hne h' _ => by rw [hS.2 b' s' hne] at h'; cases h'),
    by simp [BarView.set], fun b' s' h => by simp [BarView.set, h, hS.2 b' s' h]⟩

/-- A completion with entry `j` of `b` alone: no entry after. -/
theorem spend_ok {V : BW} {b : Tid} {j : Nat} (hS : Solo V b j 0) : BNone (V.set b j none) := by
  intro b' s'
  by_cases he : b' = b ∧ s' = j
  · simp [BarView.set, he]
  · simp only [BarView.set, he, ite_false]; exact hS.2 b' s' he

/-- The slot alone, past the barrier's phase: every entry's phases are over. -/
theorem solo_idle {V : BW} {b : Tid} (hS : Solo V b 0 1) : V.Idle := by
  intro b' s' π n h
  by_cases he : b' = b ∧ s' = 0
  · obtain ⟨rfl, rfl⟩ := he; rw [hS.1] at h; cases h; exact Nat.le_refl _
  · rw [hS.2 b' s' he] at h; cases h

/-- A view with no entry has every entry's phases over. -/
theorem idle_of_none {V : BW} (h : BNone V) : V.Idle := fun _ _ _ _ h' => by
  rw [h] at h'; cases h'

/-! ## The specification -/

/-- What a thread knows at a control, with view `V`: main before the creation holds nothing; before
its spawn, the slot and the right; before its arrival, the slot alone; after its leave, the slot
alone, its phase over. The agent holds the right alone before its completion, nothing after. No
rendezvous slot anywhere. -/
def IvP (V : SV) : K → Prop
  | .m0 => BNone V.2.1 ∧ NoSlot V.2.2.1
  | .m1 b => Both V.2.1 b ∧ NoSlot V.2.2.1
  | .m2 b => Solo V.2.1 b 0 0 ∧ NoSlot V.2.2.1
  | .m3 b => Solo V.2.1 b 0 1 ∧ NoSlot V.2.2.1
  | .c0 b => Solo V.2.1 b 1 0 ∧ NoSlot V.2.2.1
  | .c1 => BNone V.2.1 ∧ NoSlot V.2.2.1

/-- What a thread owns at a control: main the cell until it passes it to the agent and from its
leave; the agent the cell until its completion. -/
def Rs : K → MP
  | .m0 | .m1 _ | .m3 _ | .c0 _ => anyc
  | .m2 _ | .c1 => emp

/-- The threads' running assertions. -/
def Iv (_ : Tid) (_ : Unit) (V : SV) (c : K) : SA := fun _ _ _ r => IvP V c ∧ Rs c r

/-- Main waits only for the phase, its slot moved past it, to resume at its write. -/
def WtP (V : SV) : Wait TM K Nat → Prop
  | .bar (.phase b _ c) => (c = .m3 b ∧ Solo V.2.1 b 0 1) ∧ NoSlot V.2.2.1
  | _ => False

/-- The threads' blocked assertions, owning nothing. -/
def Wt' (_ : Tid) (_ : Unit) (V : SV) (w : Wait TM K Nat) : SA := fun _ _ _ => pf (WtP V w)

/-- The threads' postconditions: anything. -/
def Po (_ : Tid) (_ : Unit) (_ : Nat) : SA := fun _ _ _ _ => True

/-- The postcondition of a step. -/
abbrev NB (i : Tid) (x : Unit) (V : SV) : Next TM TM K Nat → SA :=
  syncNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) (fun _ _ _ _ W => W = BarView.empty) L
    i x V

/-- **Every step ends as its assertion says**: the creation, the spawn passing the right and the
cell, main's arrival raising the count, the agent's write and completion handing the cell in,
main's write after its leave, the ends. -/
theorem triple (i : Tid) (x : Unit) (V : SV) (c : K) :
    LTriple L (step i c) (Iv i x V c) (NB i x V) (QEk i) (fun _ => True) := by
  cases c with
  | m0 =>
    refine tpure _ fun o s hi r ⟨⟨hB, hN⟩, hr⟩ =>
      ⟨trivial, fun _ => ⟨cp, rfl, rfl, ⟨⟨?_, ?_, fun b' s' hn => ?_⟩, hN⟩, hr⟩⟩
    · simp [BarView.add, cp]
    · simp [BarView.add, cp]
    · by_cases hb' : b' = i.child V.2.2.2
      · subst hb'
        have : ¬ s' < 2 := fun h => hn ⟨rfl, h⟩
        simp [BarView.add, this, cp]
      · simp only [BarView.add, hb', ite_false]; exact hB b' s'
  | m1 b =>
    refine tpure _ fun o s hi r ⟨⟨⟨h0, h1, ho⟩, hN⟩, hr⟩ => fun _ _ => ?_
    refine ⟨(), Perms.empty, BarView.empty.set b 1 (some (cp, 0)), RdvView.empty,
      Perms.empty_sub _, ?_, ?_, Res.emp, r, Res.Join.emp_left_iff.2 rfl,
      ⟨⟨⟨?_, ?_⟩, ?_⟩, rfl⟩, ⟨⟨⟨?_, ?_⟩, fun _ _ => rfl⟩, hr⟩⟩
    · intro b' s' y hy
      simp only [BarView.set, BarView.empty] at hy
      split at hy
      · rename_i he; obtain ⟨rfl, rfl⟩ := he; cases hy; exact h1
      · cases hy
    · intro _ _ _ hy; cases hy
    · simp [BarView.without, BarView.set, BarView.empty, h0]
    · intro b' s' hn
      by_cases he : b' = b ∧ s' = 1
      · obtain ⟨rfl, rfl⟩ := he; simp [BarView.without, BarView.set]
      · simp only [BarView.without, BarView.set, BarView.empty, he, ite_false,
          Option.isSome_none, Bool.false_eq_true]
        refine ho b' s' fun ⟨hb, hs⟩ => he ⟨hb, ?_⟩
        have : s' ≠ 0 := fun e => hn ⟨hb, e⟩
        omega
    · intro r' t; simp only [RdvView.without, hN r' t]; split <;> rfl
    · simp [BarView.set]
    · intro b' s' h; simp [BarView.set, BarView.empty, h]
  | m2 b =>
    refine tpure _ fun o s hi r ⟨⟨hS, hN⟩, hr⟩ => ⟨trivial, ?_, rfl, 0, cp, 0, hS.1,
      Nat.one_pos, Nat.one_pos, fun _ => rfl, (arrive_ok hS).1, rfl, rfl,
      BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl, BarView.empty,
      BarView.empty_sub _, BarView.empty_carried _, rfl, r, Res.emp, join_emp r, hr,
      ⟨⟨rfl, by rw [BarView.without_empty]; exact (arrive_ok hS).2⟩, hN⟩, rfl⟩
    intro _ _ _ _ _ r' t _ _ h'; rw [hN r' t] at h'; cases h'
  | m3 b =>
    refine LTriple.bind (Q := fun _ _ _ _ r => (cl 2 ∗ pf (IvP V (.m3 b))) r)
      ((store_fr (0, 0) 2 (pf (IvP V (.m3 b))) _ _).conseq
        (fun _ _ _ r ⟨hp, x, hx⟩ => ⟨x, r, Res.emp, join_emp r, hx, hp, rfl⟩)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
    exact tpure _ fun o s hi r ⟨_, _, _, _, ⟨hS, hN⟩, _⟩ =>
      ⟨⟨solo_idle hS, idle_of_noSlot hN⟩, trivial⟩
  | c0 b =>
    refine LTriple.bind (Q := fun _ _ _ _ r => (cl 1 ∗ pf (IvP V (.c0 b))) r)
      ((store_fr (0, 0) 1 (pf (IvP V (.c0 b))) _ _).conseq
        (fun _ _ _ r ⟨hp, x, hx⟩ => ⟨x, r, Res.emp, join_emp r, hx, hp, rfl⟩)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
    refine tpure _ fun o s hi r ⟨a₁, a₂, h12, h1, ⟨hS, hN⟩, h2⟩ =>
      ⟨trivial, ?_, rfl, 0, cp, 0,
      hS.1, Nat.one_pos, rfl, (fun _ h => by cases h), a₁, a₂, h12, h1, ⟨spend_ok hS, hN⟩, h2⟩
    intro _ _ _ _ _ r' t _ _ h'; rw [hN r' t] at h'; cases h'
  | c1 =>
    exact tpure _ fun o s hi r ⟨⟨hB, hN⟩, _⟩ =>
      ⟨⟨idle_of_none hB, idle_of_noSlot hN⟩, trivial⟩

/-- **The completion handoff's specification** with the combined logic. -/
def specS : SyncSpec prog Unit where
  S := S0
  Inv := Iv
  Post := Po
  Wt := Wt'
  QE i _ _ _ := QEk i
  D _ _ := True
  G _ _ _ := True
  triple i x V c := by
    simp only [withS_S0]
    exact triple i x V c
  guar _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  stableInv _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stablePost _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  stableWt _ _ _ _ _ _ _ _ _ _ _ _ _ _ h := h
  join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := (sep_elim_left ha fun _ h => h.1).elim
  wake _ _ _ _ _ _ _ _ _ _ h := h.1.elim
  leave i x V b n c sl π o s h a hv _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨a₁, a₂, hj, ⟨⟨⟨rfl, hS⟩, hN⟩, he⟩, hp⟩ := ha
    obtain rfl : a₁ = Res.emp := he
    obtain rfl : a = a₂ := Res.Join.emp_left_iff.1 hj
    have hsl : sl = 0 := by
      by_cases hne : sl = 0
      · exact hne
      · rw [hS.2 b sl fun h => hne h.2] at hv; cases hv
    subst hsl
    rw [hS.1] at hv; cases hv
    exact ⟨⟨hS, hN⟩, 1, hp⟩
  gathered _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := (sep_elim_left ha fun _ h => h.1).elim

/-- **The completion handoff's specification** at the combined component. -/
def spec : SyncPSpec prog Unit := specS.toSyncPSpec

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- **The invariant at the start**, main alone with the cell, no barrier yet. -/
theorem start_inv (po : POrc) : PInv spec po ((SG K).start ()) k₀ := by
  refine PInv.init spec po () mem₀_wf ?_
  show own (emp ∗ _) mem₀
  rw [emp_sep]
  exact own_mono (fun r h => ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, h⟩) own_anyc

/-! ## The hypotheses of race freedom at the component -/

/-- **The guard discipline at the component**, with no shared resource: every logged access is a
plain write of a cell of block 0, outside `Sh`, allowed by the thread's part (`logged_allowed`),
and no logged access touches the guard (1,0); nothing is taken from or put into the empty shared
resource. -/
theorem guarded : spec.GuardedK Sh gd where
  acc := by
    rintro i x v c o s h as a ⟨hwf, ⟨r, hasr, hin⟩, hS, hI, -⟩ l res s' hrun w hw y hy
    have has : as = Res.emp := hS
    subst has
    obtain rfl : r = a := Res.Join.emp_left_iff.1 hasr
    obtain ⟨hal, y', hy', hy0⟩ :=
      logged_allowed (spec.triple i x v c) (s := s) hwf hin hasr hS hI hrun hw
    rw [hy] at hy'
    cases hy'
    exact ⟨fun hSh => absurd hy0 hSh, fun _ => hal⟩
  gsh _ _ := by show (1 : Nat) ≠ 0; decide
  upd := by
    rintro i x v c o s h as a ⟨hwf, ⟨r, hasr, hin⟩, hS, hI, -⟩ l res s' hrun w hw y - hy -
    obtain ⟨-, y', hy', hy0⟩ :=
      logged_allowed (spec.triple i x v c) (s := s) hwf hin hasr hS hI hrun hw
    rw [hy] at hy'
    cases hy'
    exact absurd hy0 (by simp [gd])
  take := fun _ _ _ _ _ _ _ _ _ hpre _ _ _ _ _ _ hS' _ y _ _ hle hlt => by
    have h1 : _ = Res.emp := hpre.2.2.1
    have h2 : _ = Res.emp := hS'
    subst h1 h2
    simp only [pm_emp] at hle
    grind
  dep := fun _ _ _ _ _ _ _ as _ _ _ _ _ _ _ _ hS' _ y _ _ _ hlt => by
    have h2 : _ = Res.emp := hS'
    subst h2
    have := pm_nonneg as y
    simp only [pm_emp] at hlt
    grind

/-- **The guards' modes act together**: the plain mode is apart from none. -/
theorem guardModes : spec.GuardModesK Sh gd fun _ _ => True :=
  PSpec.GuardModesK.of_noApart spec fun _ _ => rfl

/-- Every step keeps the blocks. -/
theorem step_keepsLen (i : Tid) (c : K) : Keeps TM.len (step i c) := by
  cases c <;> simp only [step]
  · exact Keeps.pure _
  · exact Keeps.pure _
  · exact Keeps.pure _
  · exact (keepsLen_store _ _).bind fun _ => Keeps.pure _
  · exact (keepsLen_store _ _).bind fun _ => Keeps.pure _
  · exact Keeps.pure _

/-- **No reuse**: no move of the program creates a cell, so none reuses one. -/
theorem noReuse (po : POrc) : NoReuse prog po k₀ := by
  intro _ k i l' k' _ hs y hy hy'
  rw [no_create step_keepsLen hs hy] at hy'
  cases hy'

/-- No step returns a rendezvous request. -/
theorem step_noRdv (i : Tid) (c : K) :
    Rets (fun nx : Next TM TM K Nat => ∀ r, nx = .block (.bar r) → AdmReq r) (step i c) := by
  cases c <;> simp only [step]
  · exact Rets.pure fun r h => by
      cases h; exact admReq_of (fun _ h => nomatch h)
  · exact Rets.pure fun r h => by cases h
  · exact Rets.pure fun r h => by
      cases h; exact admReq_of (fun _ h => nomatch h)
  · exact Rets.bind fun _ => Rets.pure fun r h => by cases h
  · exact Rets.bind fun _ => Rets.pure fun r h => by
      cases h; exact admReq_of (fun _ h => nomatch h)
  · exact Rets.pure fun r h => by cases h

/-- **Every request a run's thread waits on is admitted** by the component's holders: none is a
rendezvous request. -/
theorem adm (po : POrc) : ∀ (L : List (Ev Nat Acc)) (k : Cfg TM TM Nat K Nat) (i : Tid)
    (th : Thr TM TM Nat K Nat) (r : BarReq K), Reach prog po k₀ L k → k.get i = some th →
    th.status = .blocked (.bar r) → AdmReq r :=
  fun _ _ i th r hr hth hst =>
    (Reach.noRdvWait step_noRdv (noRdvWait_init _ _ _) hr) i th hth r hst

/-! ## Race freedom of the completion handoff's graphs -/

/-- **The completion handoff's graphs have no data race**, under RC11's happens-before and SC's:
every graph of a run whose events are the run's (`labsOf`) and whose updates read the last write
before them (`RfLast`). The agent's write of the cell and main's are ordered through the barrier:
the agent's write precedes its completion, a synchronising operation on the phase, which precedes
main's leave of the phase, which precedes main's write (`PSpec.race_free_graph_modesK` at the
component's holders, `syncHoldSplit`). -/
theorem complete_race_free {O : Type} (po : POrc) {Lf : List (Ev Nat Acc)}
    {kf : Cfg TM TM Nat K Nat} (hr : Reach prog po k₀ Lf kf) (obs : Nat → Option O) {n : Nat}
    (hn : ∀ e ∈ Lf, e.1.enc < n) {G : Graph Pl (Nat × Nat) Nat O}
    (hthr : G.thr = (List.range n).map (labsOf obs Lf)) (hrf : RfLast obs Lf G)
    {rs : RE Pl (Nat × Nat) Nat O} (hrs : RsChain rs) :
    ¬ G.Racy ((RC11.hb rs).den G) ∧ ¬ G.Racy ((SC.cat : Cat Pl (Nat × Nat) Nat O).hb.den G) :=
  spec.race_free_graph_modesK syncHoldSplit guarded guardModes (adm po) (start_inv po)
    (noReuse po) hr obs hn hthr hrf hrs

end FVM.Tests.Memory.Binding.SyncComplete
