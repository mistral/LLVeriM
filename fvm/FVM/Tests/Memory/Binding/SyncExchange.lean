import FVM.Tests.Concurrency.PoolLogic.SyncRule
import FVM.Tests.Memory.Binding.LogicRace
import FVM.Libraries.Memory.Binding.LogicRaceAt
import FVM.Libraries.Concurrency.PoolLogic.SyncRule.Spec
import FVM.Libraries.Memory.Binding.SyncHold

/-!
# A rendezvous exchange through memory, at the barriers' and rendezvous's component

The program, over the memory layer's toy (cell `(0,0)`), logging the writes that change a cell of
block 0 (`FVM.Tests.Memory.Binding.LogicRace`'s hook `extW`):

* **main** (`A`) creates a strict rendezvous of members `A` and `B` with one meeting, keeps its own
  slot and spawns `B` with `B`'s slot and no cell; it writes `1` into `(0,0)` and meets, handing
  the cell in, and once the meeting has gathered, finishes;
* **`B`** meets, handing in nothing; once the meeting has gathered it takes the cell out, writes `2`
  into it and finishes.

The protocol (`xp`): `A` hands in the cell holding `1`, `B` takes it out; the meeting rule is a
reassociation. Proved with the combined logic (`SyncSpec`, `spec`), for every schedule: the start's
invariant (`start_inv`); the guard discipline at the component with no shared resource
(`guarded`: every logged access is a plain write of a cell of block 0, allowed by the thread's
part; the guard `(1,0)` is never accessed), the guards' modes (`guardModes`) and no reuse
(`noReuse`), the hypotheses of the race freedom of a run's graph at the component. So **the
exchange's graphs have no data race** under RC11's and SC's happens-before (`exchange_race_free`,
`SyncPSpec.race_free_graph_modes'`, whose holders admit rendezvous moves): the two threads' writes
of the cell are ordered through the meeting.
-/

namespace FVM.Tests.Memory.Binding.SyncExchange

open Lean.Order Std.WP
open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels
  FVM.Tests.Core.Memory.Toy MemModel MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA QEk store_fr own_ownPt mem₀_wf)
open FVM.Tests.Concurrency.PoolLogic.RdvRule (pf ch S0 withS_S0 join_emp NoSlot idle_of_noSlot
  Solo Holds holds_add holds_give idle_of_solo levelOk_of_solo solo_set RW)
open FVM.Tests.Concurrency.PoolLogic.SyncRule (BW SV SG BNone)
open FVM.Tests.Memory.Binding.LogicRace (Pl Acc extW logged_allowed Keeps Keeps.pure Keeps.bind
  keepsLen_store)

/-! ## The program -/

/-- Thread `A`: main. -/
abbrev tA : Tid := Tid.root

/-- Thread `B`: main's child `1`, after the rendezvous. -/
abbrev tB : Tid := ch 1

/-- `A` and `B` are distinct. -/
theorem tB_ne_tA : tB ≠ tA := Tid.child_ne_root _ _

/-- The controls: main creates the rendezvous (`m0`), spawns `B` (`m1 r`), writes and meets
(`m2 r`), finishes (`m3`); `B` meets (`w r`), then writes and finishes (`wb`). -/
inductive K where
  /-- main creates the rendezvous -/
  | m0
  /-- main spawns `B`, for rendezvous `r` -/
  | m1 (r : Tid)
  /-- main writes the cell and meets at `r` -/
  | m2 (r : Tid)
  /-- main finishes -/
  | m3
  /-- `B` meets at `r` -/
  | w (r : Tid)
  /-- `B` writes the cell and finishes -/
  | wb

/-- One step of a thread. Both meet with member list `[A, B]` and no payload. -/
def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.block (.bar (.rdv (.new true (fun r => .m1 r) true))))
  | _, .m1 r => pure (.spawn (.w r) mem₀ fun _ => .m2 r)
  | _, .m2 r => acc (.store (0, 0) 1) >>= fun _ =>
      pure (.block (.bar (.rdv (.meet r [] [tA, tB] [] .sync fun _ => .m3))))
  | _, .m3 => pure (.done 0)
  | _, .w r => pure (.block (.bar (.rdv (.meet r [] [tA, tB] [] .sync fun _ => .wb))))
  | _, .wb => acc (.store (0, 0) 2) >>= fun _ => pure (.done 0)

/-- **The program, logging its writes** to block 0. -/
def prog : Prog TM TM TErr Nat K Nat Acc :=
  { L := L, step, ext := extW, kind := TErr.kind }

/-! ## The protocol -/

/-- Cell `(0,0)` holding `x`, in full. -/
abbrev cl (x : Nat) : MP := cellPt (0, 0) Perm.full x

/-- Cell `(0,0)` at any value. -/
def anyc : MP := fun r => ∃ x, cl x r

/-- What member `t` hands in: `A` the cell holding `1`, `B` nothing. -/
def xpre (t : Tid) : MP := if t = tA then cl 1 else emp

/-- What member `t` takes out: `B` the cell holding `1`, `A` nothing. -/
def xpost (t : Tid) : MP := if t = tB then cl 1 else emp

/-- What the two members hand in is the cell. -/
theorem pre_both : sepAll [tA, tB] xpre = cl 1 := by
  have e1 : xpre tA = cl 1 := by simp [xpre]
  have e2 : xpre tB = emp := by simp [xpre, tB_ne_tA]
  simp only [sepAll, e1, e2, sep_emp]

/-- What the two members take out is the cell. -/
theorem post_both : sepAll [tA, tB] xpost = cl 1 := by
  have e1 : xpost tA = emp := by simp [xpost, tB_ne_tA.symm]
  have e2 : xpost tB = cl 1 := by simp [xpost]
  simp only [sepAll, e1, e2, sep_emp, emp_sep]

/-- **The exchange's protocol**: members `A` and `B`, one meeting of both, strict and keeping exit
order, level `0`; `A` hands in the cell holding `1`, `B` takes it out. -/
def xp : RdvProtocol Nat (Nat × Nat) Nat Nat where
  slots := [tB, tA]
  meetings := 1
  level _ := 0
  strict := true
  exitOrd := true
  key _ := []
  mem _ := [tA, tB]
  pre _ t _ := xpre t
  post _ t _ := xpost t
  slots_nodup := by simp [tB_ne_tA]
  mem_nodup _ _ := by simp [tB_ne_tA.symm]
  mem_slots _ _ t ht := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢; exact ht.symm
  uniform _ _ _ _ _ _ _ h := h
  level_mono _ _ _ _ _ _ _ := Nat.le_refl _
  rule _ _ _ a ha := by
    have h1 : sepAll [tA, tB] xpre a := ha
    show sepAll [tA, tB] xpost a
    rw [pre_both] at h1
    rw [post_both]
    exact h1

/-! ## Views -/

/-- A slot alone, given by `Holds` of one slot. -/
theorem solo_of_holds {W : RW} {r t : Tid} (h : Holds xp W r [t]) : Solo xp W r t 0 :=
  ⟨by rw [h]; simp, fun r' t' hne => by
    rw [h]; simp only [List.mem_singleton]; simp [hne]⟩

/-- A view with no barrier slot has every barrier slot's phases over. -/
theorem bidle_of_none {W : BW} (h : BNone W) : W.Idle := fun _ _ _ _ h' => by
  rw [h] at h'; cases h'

/-! ## The specification -/

/-- What thread `i` knows at a control, with view `V`: main is the root; before the creation its
count is `0` and it holds no slot; before its spawn, its count is `1` and it holds both rendezvous
slots; before its meeting, its own slot alone; `B` before its meeting holds its slot alone; at the
end no slot has a meeting ahead. No barrier slot anywhere. -/
def IvP (i : Tid) (V : SV) : K → Prop
  | .m0 => i = tA ∧ V.2.2.2 = 0 ∧ NoSlot V.2.2.1 ∧ BNone V.2.1
  | .m1 r => i = tA ∧ V.2.2.2 = 1 ∧ Holds xp V.2.2.1 r [tB, tA] ∧ BNone V.2.1
  | .m2 r => i = tA ∧ Solo xp V.2.2.1 r tA 0 ∧ BNone V.2.1
  | .m3 => V.2.1.Idle ∧ V.2.2.1.Idle
  | .w r => i = tB ∧ Solo xp V.2.2.1 r tB 0 ∧ BNone V.2.1
  | .wb => V.2.1.Idle ∧ V.2.2.1.Idle

/-- What a thread owns at a control: main the cell until it hands it in; `B` the cell after the
meeting. -/
def Rs : K → MP
  | .m0 | .m1 _ | .m2 _ | .wb => anyc
  | .m3 | .w _ => emp

/-- The threads' running assertions. -/
def Iv (i : Tid) (_ : Unit) (V : SV) (c : K) : SA := fun _ _ _ r => IvP i V c ∧ Rs c r

/-- A thread waits only for the meeting, its slot moved past it: main to finish, `B` to write. -/
def WtP (i : Tid) (V : SV) : Wait TM K Nat → Prop
  | .bar (.rdv (.gathered r _ _ f)) =>
    ((i = tA ∧ Solo xp V.2.2.1 r tA 1 ∧ ∀ g, f g = .m3) ∨
      (i = tB ∧ Solo xp V.2.2.1 r tB 1 ∧ ∀ g, f g = .wb)) ∧ BNone V.2.1
  | _ => False

/-- The threads' blocked assertions, owning nothing. -/
def Wt' (i : Tid) (_ : Unit) (V : SV) (w : Wait TM K Nat) : SA := fun _ _ _ => pf (WtP i V w)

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

/-- **Every step ends as its assertion says**: the creation, the spawn passing `B`'s slot, `A`'s
write and meeting handing the cell in, `B`'s meeting handing in nothing, `B`'s write, the ends. -/
theorem triple (i : Tid) (x : Unit) (V : SV) (c : K) :
    LTriple L (step i c) (Iv i x V c) (NB i x V) (QEk i) (fun _ => True) := by
  cases c with
  | m0 =>
    refine tpure _ fun o s hi r ⟨⟨hi', hc, hN, hB⟩, hr⟩ =>
      ⟨trivial, xp, rfl, rfl, ⟨hi', by rw [hc], ?_, hB⟩, hr⟩
    subst hi'
    rw [hc]
    exact holds_add xp hN _
  | m1 r =>
    refine tpure _ fun o s hi a ⟨⟨hi', hc, hW, hB⟩, ha⟩ => fun _ _ => ?_
    subst hi'
    obtain ⟨hq, hW', hS⟩ := holds_give xp hW (by simp [tB_ne_tA])
    rw [hc]
    refine ⟨(), Perms.empty, BarView.empty, RdvView.empty.set r tB (some (xp, 0)),
      Perms.empty_sub _, ?_, hq, a, Res.emp, join_emp a,
      ⟨⟨rfl, solo_of_holds hW', ?_⟩, ha⟩, ⟨⟨rfl, hS, fun _ _ => rfl⟩, rfl⟩⟩
    · intro _ _ _ hy; cases hy
    · intro b s
      simp only [BarView.without, BarView.empty, Option.isSome_none, Bool.false_eq_true,
        ite_false]
      exact hB b s
  | m2 r =>
    refine LTriple.bind (Q := fun _ _ _ _ a => (cl 1 ∗ pf (IvP i V (.m2 r))) a)
      ((store_fr (0, 0) 1 (pf (IvP i V (.m2 r))) _ _).conseq
        (fun _ _ _ a ⟨hp, y, hy⟩ => ⟨y, a, Res.emp, join_emp a, hy, hp, rfl⟩)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
    refine tpure _ fun o s hi a ⟨a₁, a₂, h12, h1, ⟨hi', hS, hB⟩, h2⟩ => ?_
    subst hi'
    refine ⟨trivial, syncRequestAssn_meet_of (carryIn := fun _ _ _ W => W = BarView.empty) ?_
      ⟨xp, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, by simp [xp],
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl, levelOk_of_solo _ hS _, a₁, a₂, h12,
      ?_, fun _ => ⟨⟨Or.inl ⟨rfl, solo_set _ hS 1, fun _ => rfl⟩, hB⟩, h2⟩⟩⟩
    · intro _ _ _ _ _ _ _ _ b s _ _ hb _; rw [hB b s] at hb; cases hb
    · show xpre tA a₁
      simpa [xpre] using h1
  | m3 =>
    exact tpure _ fun o s hi a ⟨hp, _⟩ => ⟨hp, trivial⟩
  | w r =>
    refine tpure _ fun o s hi a ⟨⟨hi', hS, hB⟩, ha⟩ => ?_
    subst hi'
    refine ⟨trivial, syncRequestAssn_meet_of (carryIn := fun _ _ _ W => W = BarView.empty) ?_
      ⟨xp, 0, 0, hS.1, Nat.le_refl _, Nat.zero_lt_one, by simp [xp],
      fun _ _ h => absurd h (Nat.not_lt_zero _), rfl, rfl, levelOk_of_solo _ hS _, Res.emp, a,
      Res.Join.emp_left_iff.2 rfl, ?_,
      fun _ => ⟨⟨Or.inr ⟨rfl, solo_set _ hS 1, fun _ => rfl⟩, hB⟩, ha⟩⟩⟩
    · intro _ _ _ _ _ _ _ _ b s _ _ hb _; rw [hB b s] at hb; cases hb
    · show xpre tB Res.emp
      simp [xpre, tB_ne_tA]; rfl
  | wb =>
    refine LTriple.bind (Q := fun _ _ _ _ a => (cl 2 ∗ pf (IvP i V .wb)) a)
      ((store_fr (0, 0) 2 (pf (IvP i V .wb)) _ _).conseq
        (fun _ _ _ a ⟨hp, y, hy⟩ => ⟨y, a, Res.emp, join_emp a, hy, hp, rfl⟩)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)) fun _ => ?_
    exact tpure _ fun o s hi a ⟨_, _, _, _, hp, _⟩ => ⟨hp, trivial⟩

/-- **The exchange's specification** with the combined logic. -/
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
  leave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha := (sep_elim_left ha fun _ h => h.1).elim
  gathered i x V r n val f π j g o s h a hv _ _ G hG _ ha := by
    obtain rfl : G = BarView.empty := hG
    rw [BarView.union_empty]
    obtain ⟨a₁, a₂, hj, ⟨⟨hc, hB⟩, he⟩, hp⟩ := ha
    obtain rfl : a₁ = Res.emp := he
    obtain rfl : a = a₂ := Res.Join.emp_left_iff.1 hj
    rcases hc with ⟨rfl, hS, hf⟩ | ⟨rfl, hS, hf⟩
    · rw [hS.1] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, hj1⟩ := hv
      obtain rfl : j = 0 := by omega
      rw [hf]
      refine ⟨⟨bidle_of_none hB, idle_of_solo xp hS⟩, ?_⟩
      have : xpost tA a := hp
      show emp a
      simpa [xpost, tB_ne_tA.symm] using this
    · rw [hS.1] at hv
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, hj1⟩ := hv
      obtain rfl : j = 0 := by omega
      rw [hf]
      refine ⟨⟨bidle_of_none hB, idle_of_solo xp hS⟩, 1, ?_⟩
      have : xpost tB a := hp
      simpa [xpost] using this

/-- **The exchange's specification** at the combined component. -/
def spec : SyncPSpec prog Unit := specS.toSyncPSpec

/-- The start: main alone. -/
def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

/-- Main owns the cell at the start. -/
theorem own_anyc : own anyc mem₀ := by
  have ho := own_ownPt mem₀ (· = (0, 0)) (fun _ => 0) (by rintro l rfl; rfl)
  rw [← cellPt_eq_ownPt] at ho
  exact own_mono (fun r h => ⟨0, h⟩) ho

/-- **The invariant at the start**, main alone with the cell, no rendezvous yet. -/
theorem start_inv (po : POrc) : PInv spec po ((SG K).start ()) k₀ := by
  refine PInv.init spec po () mem₀_wf ?_
  show own (emp ∗ _) mem₀
  rw [emp_sep]
  exact own_mono (fun r h => ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, h⟩) own_anyc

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

/-- **No move creates a cell**: a step keeps the blocks, a join, a wake-up or a barrier or
rendezvous move keeps the memory. -/
theorem no_create {po : POrc} {k k' : Cfg TM TM Nat K Nat} {i : Tid} {l' : List (Ev Nat Acc)}
    (hs : MoveOk prog po k i l' k') {y : Nat × Nat} (hy : cell? k.mem y = none) :
    cell? k'.mem y = none := by
  cases hs.cases with
  | step _ _ hr _ => exact cell_none_of_len (step_keepsLen _ _ _ _ _ _ _ hr) hy
  | join => exact hy
  | wake => exact hy
  | detach => simpa using hy
  | bar _ _ hb =>
    obtain ⟨-, -, -, -, hm, -⟩ := Cfg.barMove_ok hb
    rw [hm]; exact hy

/-- **No reuse**: no move of the program creates a cell, so none reuses one. -/
theorem noReuse (po : POrc) : NoReuse prog po k₀ := by
  intro _ k i l' k' _ hs y hy hy'
  rw [no_create hs hy] at hy'
  cases hy'

/-! ## Race freedom of the exchange's graphs -/

/-- **The exchange's graphs have no data race**, under RC11's happens-before and SC's: every graph
of a run whose events are the run's (`labsOf`) and whose updates read the last write before them
(`RfLast`). `A`'s write of the cell and `B`'s are ordered through the rendezvous: `A`'s write
precedes its meeting, which precedes `B`'s gathering of the round, which precedes `B`'s write
(`SyncPSpec.race_free_graph_modes'`, at the holders of both kinds, from the guard discipline, the
guards' modes, the start's invariant and no reuse). -/
theorem exchange_race_free {O : Type} (po : POrc) {Lf : List (Ev Nat Acc)}
    {kf : Cfg TM TM Nat K Nat} (hr : Reach prog po k₀ Lf kf) (obs : Nat → Option O) {n : Nat}
    (hn : ∀ e ∈ Lf, e.1.enc < n) {G : Graph Pl (Nat × Nat) Nat O}
    (hthr : G.thr = (List.range n).map (labsOf obs Lf)) (hrf : RfLast obs Lf G)
    {rs : RE Pl (Nat × Nat) Nat O} (hrs : RsChain rs) :
    ¬ G.Racy ((RC11.hb rs).den G) ∧ ¬ G.Racy ((SC.cat : Cat Pl (Nat × Nat) Nat O).hb.den G) :=
  spec.race_free_graph_modes' guarded guardModes (start_inv po) (noReuse po) hr obs hn hthr hrf
    hrs

end FVM.Tests.Memory.Binding.SyncExchange
