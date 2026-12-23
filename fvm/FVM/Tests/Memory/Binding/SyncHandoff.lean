import FVM.Tests.Concurrency.PoolLogic.SyncRule
import FVM.Tests.Memory.Binding.LogicRace
import FVM.Libraries.Memory.Binding.LogicRaceAt
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Spec
import FVM.Libraries.Memory.Binding.SyncHold

/-!
# A barrier handoff through memory, at the barriers' and rendezvous's component

The program, over the memory layer's toy (cell `(0,0)`), logging the writes that change a cell of
block 0 (`FVM.Tests.Memory.Binding.LogicRace`'s hook `extW`):

* **main** creates a strict barrier of two members (one phase, key `[0]`), keeps slot 0 and spawns
  `B` with slot 1 and no cell; it writes `1` into `(0,0)`, arrives at the barrier handing the cell
  in, and, once the phase completes, finishes;
* **`B`** arrives at the barrier, handing in nothing, and once the phase completes takes the cell
  out, writes `2` into it and finishes.

The protocol (`bp`): slot 0 hands in the cell, slot 1 takes it out. Proved with the combined logic
(`SyncSpec`, `spec`), for every schedule: the start's invariant (`start_inv`); the guard discipline
at the component with no shared resource (`guarded`: every logged access is a plain write of a cell
of block 0, allowed by the thread's part; the guard `(1,0)` is never accessed), the guards' modes
(`guardModes`), no reuse (`noReuse`), and no thread ever waits on a rendezvous request (`adm`,
`Reach.noRdvWait`), the hypotheses of `PSpec.race_free_graph_modesK` beside the holders of
the component (`syncHoldSplit`). So **the handoff's graphs have no data race** under RC11's and SC's
happens-before (`handoff_race_free`): the two threads' writes of the cell are ordered through the
barrier.
-/

namespace FVM.Tests.Memory.Binding.SyncHandoff

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  FVM.Tests.Core.Memory.Toy
  MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr own_ownPt mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf ch S0 withS_S0 join_emp NoSlot idle_of_noSlot)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (BW SV SG BNone)
open FVM.Tests.Memory.Binding.LogicRace (Pl Acc extW mem_extW logged_allowed Keeps Keeps.pure
  Keeps.bind keepsLen_store)

/-! ## The program -/

/-- The controls: main creates the barrier (`m0`), spawns `B` (`m1 b`), writes and arrives
(`m2 b`), finishes (`m3`); `B` arrives (`w b`), then writes and finishes (`wb`). -/
inductive K where
  /-- main creates the barrier -/
  | m0
  /-- main spawns `B`, for barrier `b` -/
  | m1 (b : Tid)
  /-- main writes the cell and arrives at `b` -/
  | m2 (b : Tid)
  /-- main finishes -/
  | m3
  /-- `B` arrives at `b` -/
  | w (b : Tid)
  /-- `B` writes the cell and finishes -/
  | wb

/-- One step of a thread. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.new 2 true (fun b => .m1 b) true)))
  | _, .m1 b => pure (.spawn (.w b) mem₀ fun _ => .m2 b)
  | _, .m2 b => acc (.store (0, 0) 1) >>= fun _ => pure (.block (.bar (.arrive b [0] .m3)))
  | _, .m3 => pure (.done 0)
  | _, .w b => pure (.block (.bar (.arrive b [0] .wb)))
  | _, .wb => acc (.store (0, 0) 2) >>= fun _ => pure (.done 0)

/-- **The program, logging its writes** to block 0. -/
def prog : Prog TM TM TErr Nat K Nat Acc :=
  { L := L, step, ext := extW, kind := TErr.kind }

/-! ## The protocol -/

/-- Cell `(0,0)` holding `x`, in full. -/
abbrev cl (x : Nat) : MP := cellPt (0, 0) Perm.full x

/-- Cell `(0,0)` at any value. -/
def anyc : MP := fun r => ∃ x, cl x r

/-- What slot `s` hands in at phase `n`: slot 0 the cell holding `1` at phase 0. -/
def preH : Nat → Nat → MP
  | 0, 0 => cl 1
  | _, _ => emp

/-- What slot `s` takes out at phase `n`: slot 1 the cell at phase 0. -/
def postH : Nat → Nat → MP
  | 0, 1 => cl 1
  | _, _ => emp

/-- **The handoff's protocol**: two slots, one phase of key `[0]`, strict; slot 0 hands in the cell
holding `1`, slot 1 takes it out. -/
def bp : BarProtocol Nat (Nat × Nat) Nat Nat where
  slots := 2
  phases := 1
  level _ := 0
  strict := true
  key _ := [0]
  pre := preH
  post := postH
  phase_rule n hn a ha := by
    obtain rfl : n = 0 := by omega
    have e : List.range 2 = [0, 1] := rfl
    rw [e] at ha ⊢
    simp only [sepAll, preH, postH, sep_emp, emp_sep] at ha ⊢
    exact ha

/-! ## Views -/

/-- `W` holds both slots of barrier `b`, at phase 0, and nothing else: main after the creation. -/
def BBoth (W : BW) (b : Tid) : Prop :=
  ∀ b' s, W b' s = if b' = b ∧ s < 2 then some (bp, 0) else none

/-- `W` holds slot `s` of barrier `b` alone, at phase `n`. -/
def BSolo (W : BW) (b : Tid) (s n : Nat) : Prop :=
  W b s = some (bp, n) ∧ ∀ b' s', ¬ (b' = b ∧ s' = s) → W b' s' = none

/-- A slot alone, moved to phase `n'`. -/
theorem bsolo_set {W : BW} {b : Tid} {s n : Nat} (hS : BSolo W b s n) (n' : Nat) :
    BSolo (W.set b s (some (bp, n'))) b s n' :=
  ⟨by simp [BarView.set], fun b' s' h => by
    simp only [BarView.set, ite_eq_right h]; exact hS.2 b' s' h⟩

/-- **An arrival at the only phase** moves the slot alone to phase 1: the last phase's arrival
issues no completion right (`BarView.arriveSet_last`). -/
theorem arrive_solo {W : BW} {b : Tid} {s : Nat} (hS : BSolo W b s 0) :
    BSolo (W.arriveSet bp b s 0) b s 1 := by
  rw [BarView.arriveSet_last (π := bp) (Nat.le_refl _)]
  exact bsolo_set hS 1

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

/-- What thread `i` knows at a control, with view `V`: main before the creation holds no slot;
before its spawn, both slots; before its arrival, slot 0 alone; `B` before its arrival slot 1
alone; at the end every slot's phases are over. No rendezvous slot anywhere. -/
def IvP (V : SV) : K → Prop
  | .m0 => BNone V.2.1 ∧ NoSlot V.2.2.1
  | .m1 b => BBoth V.2.1 b ∧ NoSlot V.2.2.1
  | .m2 b => BSolo V.2.1 b 0 0 ∧ NoSlot V.2.2.1
  | .m3 => V.2.1.Idle ∧ V.2.2.1.Idle
  | .w b => BSolo V.2.1 b 1 0 ∧ NoSlot V.2.2.1
  | .wb => V.2.1.Idle ∧ V.2.2.1.Idle

/-- What a thread owns at a control: the cell, until main hands it in and from when `B` takes it
out. -/
def Rs : K → MP
  | .m0 | .m1 _ | .m2 _ | .wb => anyc
  | .m3 | .w _ => emp

/-- The threads' running assertions. -/
def Iv (_ : Tid) (_ : Unit) (V : SV) (c : K) : SA := fun _ _ _ r => IvP V c ∧ Rs c r

/-- A thread waits only for the barrier's phase, its slot moved past it: main to finish, `B` to
write. -/
def WtP (V : SV) : Wait TM K Nat → Prop
  | .bar (.phase b _ c) =>
    ((c = .m3 ∧ BSolo V.2.1 b 0 1) ∨ (c = .wb ∧ BSolo V.2.1 b 1 1)) ∧ NoSlot V.2.2.1
  | _ => False

/-- The threads' blocked assertions, owning nothing. -/
def Wt' (_ : Tid) (_ : Unit) (V : SV) (w : Wait TM K Nat) : SA := fun _ _ _ => pf (WtP V w)

/-- The threads' postconditions: anything. -/
def Po (_ : Tid) (_ : Unit) (_ : Nat) : SA := fun _ _ _ _ => True

/-- The postcondition of a step. -/
abbrev NB (i : Tid) (x : Unit) (V : SV) : Next TM TM K Nat → SA :=
  syncNextAssn Iv Po Wt' (fun _ _ _ W => W = BarView.empty) (fun _ _ _ _ W => W = BarView.empty) L
    i x V

/-- A step that is a `pure`, from what its precondition gives. -/
theorem tpure {α : Type} (a : α) {P : SA} {Q : α → SA}
    {QE : SEAssn Nat (Nat × Nat) Nat Nat TErr TM Nat} {D : DivPost Nat}
    (h : ∀ o s hi r, P o s hi r → Q a o s hi r) :
    LTriple L (pure a : SemM TErr TM Nat α) P Q QE D :=
  (LTriple.pure (Q := Q) a).conseq h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

/-- **Every step ends as its assertion says**: the creation, the spawn passing slot 1, the write
and the arrival handing the cell in, `B`'s arrival handing in nothing, `B`'s write, the ends. -/
theorem triple (i : Tid) (x : Unit) (V : SV) (c : K) :
    LTriple L (step i c) (Iv i x V c) (NB i x V) (QEk i) (fun _ => True) := by
  cases c with
  | m0 =>
    refine tpure _ fun o s hi r ⟨⟨hB, hN⟩, hr⟩ =>
      ⟨trivial, fun _ => ⟨bp, rfl, rfl, ⟨?_, hN⟩, hr⟩⟩
    intro b' s
    by_cases h : b' = i.child V.2.2.2
    · subst h; by_cases hs : s < 2 <;> simp [BarView.add, bp, hs]
    · simp [BarView.add, h, hB b' s]
  | m1 b =>
    refine tpure _ fun o s hi r ⟨⟨hB, hN⟩, hr⟩ => fun _ _ => ?_
    refine ⟨(), Perms.empty, BarView.empty.set b 1 (some (bp, 0)), RdvView.empty,
      Perms.empty_sub _, ?_, ?_, r, Res.emp, join_emp r, ⟨⟨⟨?_, ?_⟩, ?_⟩, hr⟩,
      ⟨⟨⟨?_, ?_⟩, fun _ _ => rfl⟩, rfl⟩⟩
    · intro b' s y hy
      simp only [BarView.set, BarView.empty] at hy
      split at hy
      · rename_i h; obtain ⟨rfl, rfl⟩ := h; cases hy; rw [hB]; simp
      · cases hy
    · intro _ _ _ hy; cases hy
    · simp only [BarView.without, BarView.set, BarView.empty, hB b 0]; simp
    · intro b' s' h
      simp only [BarView.without, BarView.set, BarView.empty, hB b' s']
      by_cases h1 : b' = b
      · subst h1
        by_cases h2 : s' = 1
        · subst h2; simp
        · have : s' ≠ 0 := fun e => h ⟨rfl, e⟩
          simp [h2]; omega
      · simp [h1]
    · intro r' t; simp only [RdvView.without, hN r' t]; split <;> rfl
    · simp [BarView.set]
    · intro b' s' h
      show (if b' = b ∧ s' = 1 then _ else _) = none
      rw [ite_eq_right h]; rfl
  | m2 b =>
    refine LTriple.bind (Q := fun _ _ _ _ r => (cl 1 ∗ pf (IvP V (.m2 b))) r)
      ((store_fr (0, 0) 1 (pf (IvP V (.m2 b))) _ _).conseq
        (fun _ _ _ r ⟨hp, x, hx⟩ => ⟨x, r, Res.emp, join_emp r, hx, hp, rfl⟩)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
    refine tpure _ fun o s hi r ⟨a₁, a₂, h12, h1, ⟨hS, hN⟩, h2⟩ =>
      ⟨trivial, ?_, rfl, 0, bp, 0, hS.1, by decide, Nat.zero_lt_one, fun _ => rfl,
        bsolo_levelOk hS _, rfl, rfl, BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl,
        BarView.empty, BarView.empty_sub _, BarView.empty_carried _, rfl,
        a₁, a₂, h12, h1,
        ⟨Or.inl ⟨rfl, by rw [BarView.without_empty]; exact arrive_solo hS⟩, hN⟩, h2⟩
    intro _ _ _ _ _ r' t _ _ h'; rw [hN r' t] at h'; cases h'
  | m3 =>
    exact tpure _ fun o s hi r ⟨hp, _⟩ => ⟨hp, trivial⟩
  | w b =>
    refine tpure _ fun o s hi r ⟨⟨hS, hN⟩, hr⟩ => ⟨trivial, ?_, rfl, 1, bp, 0, hS.1,
      by decide, Nat.zero_lt_one, fun _ => rfl, bsolo_levelOk hS _, rfl, rfl,
      BarProtocol.arrAsks_of_plain _ _ _ _ _ rfl rfl rfl, BarView.empty,
      BarView.empty_sub _, BarView.empty_carried _, rfl, Res.emp, r, Res.Join.emp_left_iff.2 rfl,
      rfl, ⟨Or.inr ⟨rfl, by rw [BarView.without_empty]; exact arrive_solo hS⟩, hN⟩, hr⟩
    intro _ _ _ _ _ r' t _ _ h'; rw [hN r' t] at h'; cases h'
  | wb =>
    refine LTriple.bind (Q := fun _ _ _ _ r => (cl 2 ∗ pf (IvP V .wb)) r)
      ((store_fr (0, 0) 2 (pf (IvP V .wb)) _ _).conseq
        (fun _ _ _ r ⟨hp, x, hx⟩ => ⟨x, r, Res.emp, join_emp r, hx, hp, rfl⟩)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
    exact tpure _ fun o s hi r ⟨_, _, _, _, hp, _⟩ => ⟨hp, trivial⟩

/-- **The handoff's specification** with the combined logic. -/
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
    obtain ⟨a₁, a₂, hj, ⟨⟨hc, hN⟩, he⟩, hp⟩ := ha
    obtain rfl : a₁ = Res.emp := he
    obtain rfl : a = a₂ := Res.Join.emp_left_iff.1 hj
    rcases hc with ⟨rfl, hS⟩ | ⟨rfl, hS⟩
    · have hsl : sl = 0 := by
        by_cases hne : sl = 0
        · exact hne
        · rw [hS.2 b sl fun h => hne h.2] at hv; cases hv
      subst hsl
      rw [hS.1] at hv; cases hv
      exact ⟨⟨bsolo_idle hS, idle_of_noSlot hN⟩, hp⟩
    · have hsl : sl = 1 := by
        by_cases hne : sl = 1
        · exact hne
        · rw [hS.2 b sl fun h => hne h.2] at hv; cases hv
      subst hsl
      rw [hS.1] at hv; cases hv
      exact ⟨⟨bsolo_idle hS, idle_of_noSlot hN⟩, 1, hp⟩
  gathered _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := (sep_elim_left ha fun _ h => h.1).elim

/-- **The handoff's specification** at the combined component. -/
def spec : SyncPSpec prog Unit := specS.toSyncPSpec

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- Main owns the cell at the start. -/
theorem own_anyc : own anyc mem₀ := by
  have ho := own_ownPt mem₀ (· = (0, 0)) (fun _ => 0) (by rintro l rfl; rfl)
  rw [← cellPt_eq_ownPt] at ho
  exact own_mono (fun r h => ⟨0, h⟩) ho

/-- **The invariant at the start**, main alone with the cell, no barrier yet. -/
theorem start_inv (po : POrc) : PInv spec po ((SG K).start ()) k₀ := by
  refine PInv.init spec po () mem₀_wf ?_
  show own (emp ∗ _) mem₀
  rw [emp_sep]
  exact own_mono (fun r h => ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, h⟩) own_anyc

/-! ## The hypotheses of race freedom at the component -/

/-- The cells accessed only atomically: every cell outside block 0. -/
def Sh : Nat × Nat → Prop := fun y => y.1 ≠ 0

/-- Every cell's guard: cell (1,0), outside block 0, which no step accesses. -/
def gd : Nat × Nat → Nat × Nat := fun _ => (1, 0)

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
  · exact (keepsLen_store _ _).bind fun _ => Keeps.pure _
  · exact Keeps.pure _
  · exact Keeps.pure _
  · exact (keepsLen_store _ _).bind fun _ => Keeps.pure _

/-- **No move creates a cell**, for a program over the toy, logging its writes, whose steps keep
the blocks: a step
keeps them, a join, a wake-up or a barrier move keeps the memory. -/
theorem no_create {C : Type} {st : Tid → C → SemM TErr TM Nat (Next TM TM C Nat)}
    (hp : ∀ i c, Keeps TM.len (st i c)) {po : POrc} {k k' : Cfg TM TM Nat C Nat} {i : Tid}
    {l' : List (Ev Nat Acc)}
    (hs : MoveOk { L := L, step := st, ext := extW, kind := TErr.kind } po k i l' k')
    {y : Nat × Nat} (hy : cell? k.mem y = none) : cell? k'.mem y = none := by
  cases hs.cases with
  | step _ _ hr _ => exact cell_none_of_len (hp _ _ _ _ _ _ _ hr) hy
  | join => exact hy
  | wake => exact hy
  | detach => simpa using hy
  | bar _ _ hb =>
    obtain ⟨-, -, -, -, hm, -⟩ := Cfg.barMove_ok hb
    rw [hm]; exact hy

/-- **No reuse**: no move of the program creates a cell, so none reuses one. -/
theorem noReuse (po : POrc) : NoReuse prog po k₀ := by
  intro _ k i l' k' _ hs y hy hy'
  rw [no_create step_keepsLen hs hy] at hy'
  cases hy'

/-- **The requests the component's holders admit** (`syncHoldSplit`'s `Adm`): any but a rendezvous
request. -/
def AdmReq {C : Type} (r : BarReq C) : Prop :=
  ∀ q, r ≠ .rdv q

/-- **No thread waits on a request the holders do not admit**: no thread is blocked on a
rendezvous request. -/
def NoRdvWait {C : Type} (k : Cfg TM TM Nat C Nat) : Prop :=
  ∀ t th, k.get t = some th → ∀ r, th.status = .blocked (.bar r) → AdmReq r

/-- A request that is not a rendezvous request is admitted. -/
theorem admReq_of {C : Type} {r : BarReq C} (h₁ : ∀ q, r ≠ .rdv q) : AdmReq r :=
  h₁

/-- A wait for a barrier's phase is admitted. -/
theorem admReq_phase {C : Type} (b : Tid) (n : Nat) (c : C) : AdmReq (.phase b n c) :=
  admReq_of (fun _ h => nomatch h)

/-- No step returns a rendezvous request. -/
theorem step_noRdv (i : Tid) (c : K) :
    Rets (fun nx : Next TM TM K Nat => ∀ r, nx = .block (.bar r) → AdmReq r) (step i c) := by
  cases c <;> simp only [step]
  · exact Rets.pure fun r h => by
      cases h; exact admReq_of (fun _ h => nomatch h)
  · exact Rets.pure fun r h => by cases h
  · exact Rets.bind fun _ => Rets.pure fun r h => by
      cases h; exact admReq_of (fun _ h => nomatch h)
  · exact Rets.pure fun r h => by cases h
  · exact Rets.pure fun r h => by
      cases h; exact admReq_of (fun _ h => nomatch h)
  · exact Rets.bind fun _ => Rets.pure fun r h => by cases h

/-- A configuration whose threads are another's but thread `i`, updated to an entry waiting on no
request the holders do not admit, has no thread waiting on one when the other has none. -/
theorem noRdv_upd {C : Type} {k k₁ k' : Cfg TM TM Nat C Nat} {i : Tid}
    {th₁ : Thr TM TM Nat C Nat}
    (hk : NoRdvWait k) (hid : th₁.id = i)
    (hst : ∀ r, th₁.status = .blocked (.bar r) → AdmReq r)
    (hthr : k'.thr = (k₁.upd i th₁).thr) (hk₁ : k₁.thr = k.thr) : NoRdvWait k' := by
  intro t u hu r hr
  have e : k'.get t = (k₁.upd i th₁).get t := by simp only [Cfg.get, hthr]
  rw [e, Cfg.get_upd _ hid] at hu
  split at hu
  · cases hg : k₁.get i <;> rw [hg] at hu <;> cases hu
    exact hst r hr
  · have e' : k₁.get t = k.get t := by simp only [Cfg.get, hk₁]
    rw [e'] at hu
    exact hk t u hu r hr

/-- **A barrier move on an admitted request** leaves no thread waiting on a request the holders
do not admit: the mover resumes, or waits for its phase. -/
theorem barMove_noRdv {C : Type} {k k' : Cfg TM TM Nat C Nat} {i : Tid}
    {th : Thr TM TM Nat C Nat} {r : BarReq C} {l : List (Ev Nat Acc)} (hk : NoRdvWait k)
    (hr : AdmReq r)
    (hth : k.get i = some th) (hb : k.barMove (ε := TErr) i th r = some (.ret l (.ok (), k'))) :
    NoRdvWait k' := by
  have hid : th.id = i := Cfg.get_id hth
  cases r with
  | new n s f eo =>
    simp only [Cfg.barMove, Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, -, rfl⟩ := hb
    refine noRdv_upd hk ?_ ?_ rfl rfl
    · exact hid
    · intro r h; cases h
  | arrive b key c opt =>
    simp only [Cfg.barMove] at hb
    split at hb
    · cases hb
    · split at hb
      · cases hb
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        refine noRdv_upd hk ?_ ?_ rfl rfl
        · exact hid
        · intro r h
          simp only [ArrOpt.after] at h
          split at h
          · cases h; exact admReq_phase _ _ _
          · cases h
  | phase b n c =>
    simp only [Cfg.barMove] at hb
    split at hb
    · cases hb
    · split at hb
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        refine noRdv_upd hk ?_ ?_ rfl rfl
        · exact hid
        · intro r h; cases h
      · split at hb <;> cases hb
  | drop b kd c =>
    simp only [Cfg.barMove] at hb
    split at hb
    · cases hb
    · split at hb
      · cases hb
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        refine noRdv_upd hk ?_ ?_ rfl rfl
        · exact hid
        · intro r h; cases h
  | test b sel f =>
    simp only [Cfg.barMove] at hb
    split at hb
    · cases hb
    · split at hb
      · cases hb
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        refine noRdv_upd hk ?_ ?_ rfl rfl
        · exact hid
        · intro r h; cases h
  | free b c =>
    simp only [Cfg.barMove] at hb
    split at hb
    · cases hb
    · split at hb
      · cases hb
      · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq] at hb
        obtain ⟨-, -, rfl⟩ := hb
        refine noRdv_upd hk ?_ ?_ rfl rfl
        · exact hid
        · intro r h; cases h
  | rdv q => exact absurd rfl (hr q)

/-- **A move of a program whose steps return only admitted requests** keeps no thread waiting on
a request the holders do not admit. -/
theorem stepCase_noRdv {C : Type} {p : Prog TM TM TErr Nat C Nat Acc}
    (hp : ∀ i c,
      Rets (fun nx : Next TM TM C Nat => ∀ r, nx = .block (.bar r) → AdmReq r) (p.step i c))
    {po : POrc} {k k' : Cfg TM TM Nat C Nat} {i : Tid} {l : List (Ev Nat Acc)}
    (h : StepCase p po k i l k') (hk : NoRdvWait k) : NoRdvWait k' := by
  cases h with
  | @step th c l₁ nx s' hth hst hrun _ =>
    have hnx := hp i c _ _ _ _ _ hrun
    intro t u h r hr
    rw [Cfg.get_after p k hth] at h
    split at h
    · cases h
      cases nx with
      | block w =>
        simp only [Next.status, Status.blocked.injEq] at hr; subst hr; exact hnx r rfl
      | _ => simp [Next.status] at hr
    · cases hg : k.get t with
      | some v => rw [hg] at h; cases h; exact hk t _ hg r hr
      | none =>
        rw [hg, Option.none_or] at h
        obtain ⟨-, hm⟩ := Next.find?_child h
        cases nx <;> simp [Next.child] at hm
        subst hm; cases hr
  | @join th u t f v hth hst hu hus _ =>
    intro t' w h r hr
    rw [Cfg.get_wake k _ hth hu (join_ne hth hst hu hus)] at h
    split at h
    · cases h; cases hr
    · split at h
      · cases h; rw [hus] at hr; cases hr
      · exact hk t' w h r hr
  | @wake th q c hth _ _ =>
    intro t' w h r hr
    rw [Cfg.get_unblock k _ hth] at h
    split at h
    · cases h; cases hr
    · exact hk t' w h r hr
  | @detach th u t c hth hst hu _ _ =>
    intro t' w h r hr
    rw [Cfg.get_detachT k _ hth hu] at h
    split at h
    · cases h; cases hr
    · split at h
      · cases h; exact hk t u hu r hr
      · exact hk t' w h r hr
  | bar hth hst hb =>
    exact barMove_noRdv hk (hk _ _ hth _ hst) hth hb

/-- **A start with one thread, running**, has no thread waiting. -/
theorem noRdvWait_init {C : Type} (m s₀ : TM) (c₀ : C) :
    NoRdvWait (Cfg.init (E := Nat) (R := Nat) m s₀ c₀) := by
  intro t th h r hr
  simp only [Cfg.init, Cfg.get, List.find?_cons, List.find?_nil] at h
  split at h <;> cases h
  cases hr

/-- **No run of a program whose steps return only admitted requests leaves a thread waiting on a
request the holders do not admit**, from a start with none. -/
theorem Reach.noRdvWait {C : Type} {p : Prog TM TM TErr Nat C Nat Acc}
    (hp : ∀ i c,
      Rets (fun nx : Next TM TM C Nat => ∀ r, nx = .block (.bar r) → AdmReq r) (p.step i c))
    {po : POrc} {k₀ : Cfg TM TM Nat C Nat} (h0 : NoRdvWait k₀) {L : List (Ev Nat Acc)}
    {k : Cfg TM TM Nat C Nat} (h : Reach p po k₀ L k) : NoRdvWait k := by
  induction h with
  | refl => exact h0
  | tail _ hs ih => exact stepCase_noRdv hp hs.cases ih

/-- **Every request a run's thread waits on is admitted** by the component's holders: none is a
rendezvous request. -/
theorem adm (po : POrc) : ∀ (L : List (Ev Nat Acc)) (k : Cfg TM TM Nat K Nat) (i : Tid)
    (th : Thr TM TM Nat K Nat) (r : BarReq K), Reach prog po k₀ L k → k.get i = some th →
    th.status = .blocked (.bar r) → AdmReq r :=
  fun _ _ i th r hr hth hst =>
    (Reach.noRdvWait step_noRdv (noRdvWait_init _ _ _) hr) i th hth r hst

/-! ## Race freedom of the handoff's graphs -/

/-- **The handoff's graphs have no data race**, under RC11's happens-before and SC's: every graph
of a run whose events are the run's (`labsOf`) and whose updates read the last write before them
(`RfLast`). Main's write of the cell and `B`'s are ordered through the barrier: main's write
precedes its arrival, which precedes `B`'s leave of the phase, which precedes `B`'s write
(`PSpec.race_free_graph_modesK` at the component's holders, `syncHoldSplit`, from the guard
discipline, the guards' modes, the admitted requests, the start's invariant and no reuse). -/
theorem handoff_race_free {O : Type} (po : POrc) {Lf : List (Ev Nat Acc)}
    {kf : Cfg TM TM Nat K Nat} (hr : Reach prog po k₀ Lf kf) (obs : Nat → Option O) {n : Nat}
    (hn : ∀ e ∈ Lf, e.1.enc < n) {G : Graph Pl (Nat × Nat) Nat O}
    (hthr : G.thr = (List.range n).map (labsOf obs Lf)) (hrf : RfLast obs Lf G)
    {rs : RE Pl (Nat × Nat) Nat O} (hrs : RsChain rs) :
    ¬ G.Racy ((RC11.hb rs).den G) ∧ ¬ G.Racy ((SC.cat : Cat Pl (Nat × Nat) Nat O).hb.den G) :=
  spec.race_free_graph_modesK syncHoldSplit guarded guardModes (adm po) (start_inv po)
    (noReuse po) hr obs hn hthr hrf hrs

end FVM.Tests.Memory.Binding.SyncHandoff
