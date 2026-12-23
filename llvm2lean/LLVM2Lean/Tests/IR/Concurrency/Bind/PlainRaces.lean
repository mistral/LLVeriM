import LLVM2Lean.Tests.IR.Concurrency.Bind.CohDefault
import LLVM2Lean.IR.Concurrency.Bind.PlainRaces

/-!
# Theorem B at LLVM's default (`IR/Concurrency/Bind/PlainRaces.lean`)

* **Plain load buffering** (`plbL`): the shape of `lbL` (`CohDefault.lean`) with plain `i8` loads
  and stores, as the race rule logs it: each load races with the other thread's store, so it reads
  poison from no write. The default accepts it (`plb_default`: the logged graph is its own accepted
  revaluation, its reads reading each location's initial value). Its graph has no atomic read and
  no fence (P0, `plb_noAtomicReads`, `plb_noScFence`), so the default and its RC11 variant judge it
  alike (`llvmDefault_wcons_iff_rc11_of_noAtomicReads`, `plb_agree`): the RC11 variant accepts it
  too (`plb_rc11`).
* **`monotonic` load buffering** (`lbL`) is outside P0 (`lb_not_p0`): its loads are atomic, and
  there the two disagree (`lb_disagree`).
* **No access-mate condition**: with every source joint, Theorem B's classification of the
  updates off the racing reads holds of every graph (`JointRel.updLocal_any`), so the per-log form
  takes (H1)–(H3) alone (`llvmDefault_wcons_iff_rc11_of_plainRaces`).
-/

namespace LLVM2Lean.Tests.IR.Concurrency.Bind.PlainRaces

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races
open LLVM2Lean.Tests.IR.Concurrency.Bind.Key (graphL graph_eq' b8)
open LLVM2Lean.Tests.IR.Concurrency.Bind.CohDefault (bD bDR xL yL lbL lb_default lb_not_rc11
  wcons_coh_of rlxM updNoneOk_of_updFirstL)

/-- **Plain load buffering, as the race rule logs it**: the spawns, then `[0]`'s plain load of
`@x` (group `0`, poison from no write) and plain store of `1` to `@y` (group `1`, key `1`), then
`[1]`'s plain load of `@y` (group `2`) and plain store of `1` to `@x` (group `3`, key `1`). -/
def plbL : BLog Event :=
  let rx : BReq (List Byte) := .read .na 0 xL
  let wy : BReq Unit := .write .na 1 yL [b8 1]
  let ry : BReq (List Byte) := .read .na 2 yL
  let wx : BReq Unit := .write .na 3 xL [b8 1]
  let c : List BCh := [(.poison, none)]
  [([], .spawn [0]), ([], .spawn [1])] ++ tagAccs [0] (rx.accs c) ++ tagAccs [0] (wy.accs [1]) ++
    tagAccs [1] (ry.accs c) ++ tagAccs [1] (wx.accs [1])

/-- The default's graph of a log, for the tests' observation. -/
theorem llvmDefaultGraph_eq (L : BLog Event) :
    llvmDefaultGraph (O := Empty) (fun _ : Event => none) L = graphL L :=
  graph_eq' _ _ L

/-- A property every label of the threads has, every label of the graph has. -/
theorem all_labs {G : Graph ByteMode ByteLoc Byte Empty}
    {p : Lab ByteMode ByteLoc Byte Empty → Bool} (h : G.thr.all (·.all p) = true) {e : Eid}
    {l : Lab ByteMode ByteLoc Byte Empty} (hl : G.lab e = some l) : p l = true := by
  simp only [Graph.lab, Option.bind_eq_some_iff] at hl
  obtain ⟨ls, hls, hl⟩ := hl
  simp only [List.all_eq_true] at h
  exact h ls (List.mem_of_getElem? hls) l (List.mem_of_getElem? hl)

/-- **P0: no atomic read in plain load buffering.** -/
theorem plb_noAtomicReads :
    (llvmDefaultGraph (O := Empty) (fun _ : Event => none) plbL).NoAtomicReads := by
  intro e l hl hR
  rw [llvmDefaultGraph_eq] at hl
  have := all_labs (p := fun l => !l.isR || (!l.md ModeClass.atomic && !l.isU))
    (by decide +kernel) hl
  simp only [hR, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this

/-- **P0: no fence in plain load buffering.** -/
theorem plb_noScFence : (llvmDefaultGraph (O := Empty) (fun _ : Event => none) plbL).NoScFence := by
  intro e l hl hF
  rw [llvmDefaultGraph_eq] at hl
  have := all_labs (p := fun l => !l.isF) (by decide +kernel) hl
  simp [hF] at this

/-- **The default and its RC11 variant judge plain load buffering alike.** -/
theorem plb_agree : bD.WCons plbL ↔ bDR.WCons plbL :=
  llvmDefault_wcons_iff_rc11_of_noAtomicReads plb_noAtomicReads plb_noScFence

/-- **The default accepts plain load buffering**: every read of the log names no source and reads
poison, the initial value of its byte, so the logged graph, which coherence-only through updates
read in two parts accepts, is its own accepted revaluation. -/
theorem plb_default : bD.WCons plbL := by
  obtain ⟨hWf, hpre, hfin⟩ := wcons_coh_of (L := plbL) (by decide +kernel) (by decide +kernel)
  have e : bD.graph plbL = graphL plbL := graph_eq' _ _ _
  refine llvmDefault_wcons.mpr ⟨(llvmPoison_wcons (race := (llvmRaceRule RC11.rs20))).mpr
    (Binding.raceVal_wcons.mpr ⟨hWf, fun r hr => ?_, _, hWf, Graph.RevalAt.refl _ _, hpre, hfin⟩),
    e ▸ updNoneOk_of_updFirstL (by decide +kernel)⟩
  have hall : ∀ e ∈ (graphL plbL).events, (graphL plbL).isR e →
      (graphL plbL).rf e = none ∧
        ((graphL plbL).lab e).any (fun l => decide (l.rval? = some Byte.poison)) = true := by
    decide +kernel
  have hR := hr.1
  rw [graph_eq'] at hR ⊢
  obtain ⟨hn, hv⟩ := hall r ((Graph.mem_events r).mpr (Graph.mem_of_has hR)) hR
  refine ⟨hn, ?_⟩
  cases hl : (graphL plbL).lab r with
  | none => simp [hl] at hv
  | some l => exact ⟨l, rfl, (by simpa [hl] using hv : l.rval? = some Byte.poison)⟩

/-- **So the RC11 variant accepts it too.** -/
theorem plb_rc11 : bDR.WCons plbL := plb_agree.mp plb_default

/-- **`monotonic` load buffering is outside P0**: its loads are atomic reads, and the two judge it
differently (`lb_default`, `lb_not_rc11`). -/
theorem lb_not_p0 : ¬ (llvmDefaultGraph (O := Empty) (fun _ : Event => none) lbL).NoAtomicReads :=
  fun h => lb_not_rc11 ((llvmDefault_wcons_iff_rc11_of_noAtomicReads h (by
    intro e l hl hF
    rw [llvmDefaultGraph_eq] at hl
    have := all_labs (p := fun l => !l.isF) (by decide +kernel) hl
    simp [hF] at this)).mp lb_default)

/-- **With every source joint no access-mate condition is needed**: the updates off the racing
reads are classified alike whatever races, on every graph. -/
example (G : Graph ByteMode ByteLoc Byte Empty) (S : Eid → Prop) :
    (JointRel.any : JointRel ByteMode ByteLoc Byte Empty).UpdLocal G S :=
  JointRel.updLocal_any

end LLVM2Lean.Tests.IR.Concurrency.Bind.PlainRaces
