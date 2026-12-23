import FVM.Libraries.Memory.Binding.DRF.GraphAny
import FVM.Tests.Memory.Binding.RaceVal
import FVM.Tests.Memory.Binding.DRF.Check

/-!
# Tests of `FVM.Libraries.Memory.Binding.UpdNone`: updates that read no write

C11's modes (`Mo`), location `0`, no initialising thread: every update below reads no write. The
rule is taken over RC11's happens-before with the C++20 release sequence, racing reads measured
with it (`Ok`).

* **The lost update, SC** (`lostU`): threads `0` and `1` each update location `0` (SC), both
  reading no write, thread `0`'s coherence-before thread `1`'s. With every update atomic,
  coherence-only rejects it (`lostU_not_all`); with every source joint, the two updates read no
  write and are read in two parts, so coherence-only accepts it (`lostU_any`): that is the gap the
  rule closes. Thread `1`'s update does not race (`lostU_not_racy`) and its coherence-immediate
  predecessor is thread `0`'s; in the graph where it reads it (`lostU_readPred`) the SC update
  synchronises with it (`lostUPred_hb`), so the rule rejects the graph (`lostU_not_ok`).
* **Two relaxed updates** (`lostUMono`): the same with relaxed modes. Reading its predecessor
  synchronises with nothing, no write happens before thread `1`'s update in that graph
  (`lostUMonoPred_no_hb`), and the rule accepts the graph (`lostUMono_ok`): both updates read no
  write, as they may.
* **One thread** (`oneT`): an update after a write it is coherence-after reads no write; such a
  graph is rejected by coherence (`oneT_not_coh`), and on one-thread graphs with no `po ; com`
  two-cycle the rule asks nothing (`UpdNoneOk.of_oneThread`, `oneU_ok`).
* **Not closed under prefixes** (`cutW`): an SC update that reads no write, coherence-after an SC
  write and then a relaxed one, each in a thread of its own. Its coherence-immediate predecessor
  is the relaxed write, reading it synchronises with nothing, and the rule accepts the graph
  (`cutW_ok`). Cutting the relaxed write leaves a closed prefix (`cutW_closed`, `cutW_restrict`)
  where the predecessor is the SC write, which synchronises with the update once read, so the
  rule rejects it (`cutP_not_ok`, `not_prefixClosed`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.UpdNone

open FVM.Concurrency FVM.Concurrency.Graph
  FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Concurrency.Graph (rfOf)
open _root_.FVM.Memory.Binding.RaceVal (hbRows hbOk hb_spec evs_spec not_racyRead_of_check)
open _root_.FVM.Memory.Binding.DRF (raceFreeA_of_check scModes_of_check)

/-- The rule over RC11's happens-before with the C++20 release sequence. -/
abbrev Ok (G : Gr) : Prop := G.UpdNoneOk (RC11.hb RC11.rs20).den (racyOf (RC11.hb RC11.rs20).den)

/-- No groups: every event is an access of its own. -/
abbrev noGrp : Mo → Option Nat := fun _ => none

/-! ## Test support -/

/-- **`readPred` of a graph from lists with no source**, whose only coherence edge is from `p` to
an update `u` that reads no write and does not race: `u` reads `p`. -/
theorem readPred_mkG {thr : Thr} {coL : List (Eid × Eid)} {racy : Eid → Prop} {u p : Eid}
    (hu : (mkG thr [] coL : Gr).UpdNone racy u) (hp : (mkG thr [] coL : Gr).CoImm p u)
    (hco : ∀ a b, (a, b) ∈ coL → a = p ∧ b = u) :
    (mkG thr [] coL : Gr).readPred racy = mkG thr [(u, p)] coL := by
  refine readPred_eq (fun u' p' _ hp' => ?_) (fun e he => ?_)
  · obtain ⟨rfl, rfl⟩ := hco _ _ hp'.1
    simp [rfOf]
  · by_cases h : e = u
    · subst h; exact absurd hp (he p hu)
    · simp [rfOf, h, mkG]

/-- **No happens-before at all** between events of a graph from lists, when the rows say so. -/
theorem no_hb_of_check {thr : Thr} {rfL coL : List (Eid × Eid)} {rs : RE Mo Nat Nat Empty}
    (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL rs = true)
    (h : allBelow (mkG thr rfL coL : Gr).events.length (fun i =>
      allBelow (mkG thr rfL coL : Gr).events.length fun j =>
        !bget (hbRows thr rfL coL rs) i j) = true)
    {a b : Eid} (ha : (mkG thr rfL coL : Gr).mem a) (hb : (mkG thr rfL coL : Gr).mem b) :
    ¬ (RC11.hb rs).den (mkG thr rfL coL : Gr) a b := by
  obtain ⟨i, hi, rfl⟩ := exists_evAt (evs_spec _ ha)
  obtain ⟨j, hj, rfl⟩ := exists_evAt (evs_spec _ hb)
  intro hab
  have := allBelow_iff.mp (allBelow_iff.mp h i hi) j hj
  rw [(hb_spec hw hok i j hi hj).mpr hab] at this
  cases this

/-! ## The lost update, SC -/

/-- Threads `0` and `1` each update location `0` (SC), reading no write; thread `0`'s update is
coherence-before thread `1`'s. -/
abbrev lostU : Gr := mkG [[.upd .sc 0 0 1], [.upd .sc 0 0 2]] [] [(⟨0, 0⟩, ⟨1, 0⟩)]

/-- The same, thread `1`'s update reading thread `0`'s. -/
abbrev lostUPred : Gr := mkG [[.upd .sc 0 0 1], [.upd .sc 0 0 2]] [(⟨1, 0⟩, ⟨0, 0⟩)]
  [(⟨0, 0⟩, ⟨1, 0⟩)]

theorem lostU_wf : lostU.Wf := wfB_iff.mp (by decide +kernel)

/-- **With every update atomic, coherence-only rejects the lost update**: thread `1`'s update
reads no write and has a write coherence-before it. -/
theorem lostU_not_all : ¬ (Coh.cat RC11.rs20 : Cat Mo Nat Nat Empty).cons .anyValue lostU :=
  not_cons_of_checkPair (by decide +kernel) (by decide +kernel)

/-- **With every source joint, coherence-only accepts it**: both updates read no write, so both are
read in two parts. -/
theorem lostU_any :
    (Coh.catJ noGrp (fun _ => 0) RC11.rs20 JointRel.any : Cat Mo Nat Nat Empty).cons .anyValue
      lostU :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- Thread `1`'s update does not race: both updates are SC. -/
theorem lostU_not_racy : ¬ lostU.RacyRead ((RC11.hb RC11.rs20).den lostU) ⟨1, 0⟩ :=
  not_racyRead_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem lostU_updNone : lostU.UpdNone (racyOf (RC11.hb RC11.rs20).den lostU) ⟨1, 0⟩ :=
  ⟨⟨_, rfl, rfl⟩, rfl, lostU_not_racy⟩

theorem lostU_coImm : lostU.CoImm ⟨0, 0⟩ ⟨1, 0⟩ :=
  ⟨by simp [mkG], fun x h1 h2 => by simp_all [mkG]⟩

/-- **The graph where thread `1`'s update reads its predecessor** is `lostUPred`. -/
theorem lostU_readPred : lostU.readPred (racyOf (RC11.hb RC11.rs20).den lostU) = lostUPred :=
  readPred_mkG lostU_updNone lostU_coImm fun a b h => by simp_all

/-- **There thread `0`'s update synchronises with thread `1`'s**: an SC write read by an SC
update. -/
theorem lostUPred_hb : (RC11.hb RC11.rs20).den lostUPred ⟨0, 0⟩ ⟨1, 0⟩ :=
  .single (.inr (RC11.sw_of_rf (RC11.rs20_refl rfl rfl) rfl rfl rfl rfl rfl rfl rfl))

/-- **The rule rejects the lost update**: thread `0`'s update happens before thread `1`'s once
thread `1`'s reads it. -/
theorem lostU_not_ok : ¬ Ok lostU := fun h =>
  h ⟨1, 0⟩ ⟨0, 0⟩ lostU_updNone lostU_coImm ⟨0, 0⟩ (by decide) ⟨_, rfl, rfl⟩
    ⟨0, rfl, rfl⟩ (lostU_readPred ▸ lostUPred_hb)

/-! ## Two relaxed updates -/

/-- Threads `0` and `1` each update location `0` (relaxed), reading no write; thread `0`'s update
is coherence-before thread `1`'s. -/
abbrev lostUMono : Gr := mkG [[.upd .rlx 0 0 1], [.upd .rlx 0 0 2]] [] [(⟨0, 0⟩, ⟨1, 0⟩)]

/-- The same, thread `1`'s update reading thread `0`'s. -/
abbrev lostUMonoPred : Gr := mkG [[.upd .rlx 0 0 1], [.upd .rlx 0 0 2]] [(⟨1, 0⟩, ⟨0, 0⟩)]
  [(⟨0, 0⟩, ⟨1, 0⟩)]

/-- With every source joint, coherence-only accepts it, as it does the SC one. -/
theorem lostUMono_any :
    (Coh.catJ noGrp (fun _ => 0) RC11.rs20 JointRel.any : Cat Mo Nat Nat Empty).cons .anyValue
      lostUMono :=
  cons_of_check (by decide +kernel) (by decide +kernel)

theorem lostUMono_not_racy : ¬ lostUMono.RacyRead ((RC11.hb RC11.rs20).den lostUMono) ⟨1, 0⟩ :=
  not_racyRead_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **Reading its predecessor, thread `1`'s update synchronises with nothing**: no event happens
before another. -/
theorem lostUMonoPred_no_hb {a b : Eid} (ha : lostUMonoPred.mem a) (hb : lostUMonoPred.mem b) :
    ¬ (RC11.hb RC11.rs20).den lostUMonoPred a b :=
  no_hb_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) ha hb

/-- **The rule accepts two relaxed updates that read no write**: no write happens before thread
`1`'s update in the graph where it reads thread `0`'s. -/
theorem lostUMono_ok : Ok lostUMono := by
  intro u p hu hp w _ hw _ hhb
  have hco := hp.1
  simp only [mkG, List.mem_singleton, Prod.mk.injEq] at hco
  obtain ⟨rfl, rfl⟩ := hco
  have hrp : lostUMono.readPred (racyOf (RC11.hb RC11.rs20).den lostUMono) = lostUMonoPred :=
    readPred_mkG hu hp fun a b h => by simp_all
  rw [hrp] at hhb
  exact lostUMonoPred_no_hb (mem_of_isW hw) (by decide) hhb

/-- Thread `1`'s update is one the rule constrains: it reads no write, does not race, and has a
coherence-immediate predecessor. -/
example : lostUMono.UpdNone (racyOf (RC11.hb RC11.rs20).den lostUMono) ⟨1, 0⟩ ∧
    lostUMono.CoImm ⟨0, 0⟩ ⟨1, 0⟩ :=
  ⟨⟨⟨_, rfl, rfl⟩, rfl, lostUMono_not_racy⟩, by simp [mkG], fun x h1 h2 => by simp_all [mkG]⟩

/-! ## One thread -/

/-- One thread: a write of location `0`, then an update of it that reads no write, coherence-after
the write. -/
abbrev oneT : Gr := mkG [[.wr .sc 0 1, .upd .sc 0 0 2]] [] [(⟨0, 0⟩, ⟨0, 1⟩)]

/-- **Coherence rejects it**: the write happens before the update, which reads no write. -/
theorem oneT_not_coh :
    ¬ (Coh.catJ noGrp (fun _ => 0) RC11.rs20 JointRel.any : Cat Mo Nat Nat Empty).cons .anyValue
      oneT :=
  not_cons_of_checkPair (by decide +kernel) (by decide +kernel)

/-- One thread: an update of location `0` that reads no write, then a write of it, coherence-after
the update. -/
abbrev oneU : Gr := mkG [[.upd .sc 0 0 2, .wr .sc 0 1]] [] [(⟨0, 0⟩, ⟨0, 1⟩)]

/-- **On one thread the rule asks nothing** (`UpdNoneOk.of_oneThread`): coherence-only with every
source joint has no `po ; com` two-cycle. -/
theorem oneU_ok : Ok oneU := by
  have hc : (Coh.catJ noGrp (fun _ => 0) RC11.rs20 JointRel.any : Cat Mo Nat Nat Empty).cons
      .anyValue oneU :=
    cons_of_check (by decide +kernel) (by decide +kernel)
  have hW : oneU.Wf := wfB_iff.mp (by decide +kernel)
  refine UpdNoneOk.of_oneThread hW (Coh.noPoComJ hW hc) (t := 0) fun e he => ?_
  obtain ⟨t, i⟩ := e
  rcases t with _ | t
  · rfl
  · simp [Graph.mem, Graph.lab, mkG] at he

/-! ## Not closed under prefixes -/

/-- Thread `0` updates location `0` (SC), reading no write; thread `1` writes it (SC), thread `2`
too (relaxed); coherence: thread `1`'s write, thread `2`'s, the update. -/
abbrev cutW : Gr := mkG [[.upd .sc 0 0 1], [.wr .sc 0 5], [.wr .rlx 0 6]] []
  [(⟨1, 0⟩, ⟨2, 0⟩), (⟨2, 0⟩, ⟨0, 0⟩), (⟨1, 0⟩, ⟨0, 0⟩)]

/-- The same, the update reading its coherence-immediate predecessor, thread `2`'s write. -/
abbrev cutWPred : Gr := mkG [[.upd .sc 0 0 1], [.wr .sc 0 5], [.wr .rlx 0 6]] [(⟨0, 0⟩, ⟨2, 0⟩)]
  [(⟨1, 0⟩, ⟨2, 0⟩), (⟨2, 0⟩, ⟨0, 0⟩), (⟨1, 0⟩, ⟨0, 0⟩)]

/-- The prefix of `cutW` without thread `2`'s write. -/
abbrev cutP : Gr := mkG [[.upd .sc 0 0 1], [.wr .sc 0 5], []] [] [(⟨1, 0⟩, ⟨0, 0⟩)]

/-- The lengths of that prefix: thread `2` empty, the others whole. -/
def cutN : Nat → Nat := fun t => if t = 2 then 0 else 1

theorem cutW_wf : cutW.Wf := wfB_iff.mp (by decide +kernel)

/-- `cutW` is consistent under coherence-only with every source joint. -/
theorem cutW_any :
    (Coh.catJ noGrp (fun _ => 0) RC11.rs20 JointRel.any : Cat Mo Nat Nat Empty).cons .anyValue
      cutW :=
  cons_of_check (by decide +kernel) (by decide +kernel)

theorem cutW_co {a b : Eid} (h : cutW.co a b) :
    (a = ⟨1, 0⟩ ∧ b = ⟨2, 0⟩) ∨ (a = ⟨2, 0⟩ ∧ b = ⟨0, 0⟩) ∨ (a = ⟨1, 0⟩ ∧ b = ⟨0, 0⟩) := by
  simpa [mkG] using h

/-- **Reading its predecessor, the update synchronises with nothing**: no event happens before
another. -/
theorem cutWPred_no_hb {a b : Eid} (ha : cutWPred.mem a) (hb : cutWPred.mem b) :
    ¬ (RC11.hb RC11.rs20).den cutWPred a b :=
  no_hb_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel) ha hb

/-- **The rule accepts `cutW`**: its update's coherence-immediate predecessor is relaxed, and
reading it synchronises with nothing. -/
theorem cutW_ok : Ok cutW := by
  intro u p hu hp w _ hw _ hhb
  have hrp : cutW.readPred (racyOf (RC11.hb RC11.rs20).den cutW) = cutWPred := by
    refine readPred_eq (fun u' p' hu' hp' => ?_) (fun e he => ?_)
    · rcases cutW_co hp'.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨l, hl, hU⟩ := hu'.1
        simp [mkG, Graph.lab] at hl; subst hl; simp [Lab.isU] at hU
      · simp [rfOf]
      · exact absurd (hp'.2 ⟨2, 0⟩ (by simp [mkG]) (by simp [mkG])) id
    · by_cases h : e = ⟨0, 0⟩
      · subst h
        have hnr : ¬ cutW.RacyRead ((RC11.hb RC11.rs20).den cutW) ⟨0, 0⟩ :=
          not_racyRead_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)
        exact absurd ⟨by simp [mkG], fun x h1 h2 => by
          rcases cutW_co h1 with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ <;> simp_all [mkG]⟩
          (he ⟨2, 0⟩ ⟨⟨_, rfl, rfl⟩, rfl, hnr⟩)
      · simp [rfOf, h, mkG]
  rw [hrp] at hhb
  exact cutWPred_no_hb (mem_of_isW hw) (mem_of_isW hu.isR_isW.2) hhb

/-- Cutting thread `2`'s write keeps a closed prefix: no event of `cutW` is after another in
`po ∪ rf`. -/
theorem cutW_closed : cutW.PorfClosed cutN := by
  intro a b h _
  rcases h with h | h
  · have ⟨ha, hb⟩ := mem_of_poStep h
    have key : ∀ e, cutW.mem e → e = ⟨0, 0⟩ ∨ e = ⟨1, 0⟩ ∨ e = ⟨2, 0⟩ := by
      rintro ⟨t, i⟩ he
      rcases t with _ | _ | _ | t <;> rcases i with _ | i <;> simp_all [Graph.mem, Graph.lab, mkG]
    rcases key a ha with rfl | rfl | rfl <;> rcases key b hb with rfl | rfl | rfl <;>
      first | (simp [cutN]; done) | exact absurd h (by decide)
  · simp [Graph.rfE, mkG, rfOf] at h

/-- That prefix is `cutP`. -/
theorem cutW_restrict : cutW.restrict cutN = cutP := by
  simp only [Graph.restrict, mkG]
  congr 1
  · funext r; simp [rfOf]
  · funext a b
    apply propext
    constructor
    · rintro ⟨h, ha, hb⟩
      rcases cutW_co h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [cutN]
    · intro h; simp at h; obtain ⟨rfl, rfl⟩ := h; simp [cutN]

theorem cutP_updNone : cutP.UpdNone (racyOf (RC11.hb RC11.rs20).den cutP) ⟨0, 0⟩ :=
  ⟨⟨_, rfl, rfl⟩, rfl,
    not_racyRead_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

theorem cutP_coImm : cutP.CoImm ⟨1, 0⟩ ⟨0, 0⟩ := ⟨by simp [mkG], fun x h1 h2 => by simp_all [mkG]⟩

/-- **The rule rejects `cutP`**: there the update's coherence-immediate predecessor is thread
`1`'s SC write, which synchronises with it once read. -/
theorem cutP_not_ok : ¬ Ok cutP := fun h =>
  h ⟨0, 0⟩ ⟨1, 0⟩ cutP_updNone cutP_coImm ⟨1, 0⟩ (by decide) ⟨_, rfl, rfl⟩ ⟨0, rfl, rfl⟩
    ((readPred_mkG cutP_updNone cutP_coImm fun a b h => by simp_all) ▸
      .single (.inr (RC11.sw_of_rf (RC11.rs20_refl rfl rfl) rfl rfl rfl rfl rfl rfl rfl)))

/-- **The rule is not closed under prefixes**: it accepts `cutW`, well-formed, and rejects its
closed prefix `cutP`. -/
theorem not_prefixClosed :
    Ok cutW ∧ cutW.Wf ∧ cutW.PorfClosed cutN ∧ ¬ Ok (cutW.restrict cutN) :=
  ⟨cutW_ok, cutW_wf, cutW_closed, cutW_restrict ▸ cutP_not_ok⟩

end FVM.Tests.Memory.Binding.UpdNone
