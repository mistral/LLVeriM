import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.Views

/-!
# A thread's labels in the graph, automata over labels

A graph event is a pool thread's label (`graph_lab_of_mem`, `thr_graph`: `tlLabs_enc` for any split
model), and an automaton over labels reads the pool's events through their labels
(`ThreadAuto.comap`, `ThreadAuto.reads_comap`), so FVM's
run lemma (`RunJ.accepts`, `Pool/Automaton.lean`), read per thread, speaks of the graph. Two facts
are not stated here, both being facts of the per-move views (`ThreadWalk/Views.lean`): a group's
labels are contiguous on their thread, and the set-up's views (`initModule`: plain writes of the
globals' bytes, no mark, no atomic access).
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

namespace LLVM2Lean.IR.ThreadWalk

variable {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O) (race : LlvmRule O)
  (obs : Event → Option O)

/-- **Thread `t`'s labels** in the graph of `L` (`tlLabs_enc`, generalised to any split model). -/
def labsOf (L : List (Ev Event BAcc)) (t : Tid) : List (BLab O) :=
  (L.filterMap (selThr t)).filterMap (llvmBinding sm race obs).plab

/-- **A pool thread's graph thread holds its labels** (`tlLabs_enc`, for any split model). -/
theorem thr_graph (L : List (Ev Event BAcc)) (t : Tid) :
    (((llvmBinding sm race obs).graph L).thr[Tid.enc t]?).getD [] = labsOf sm race obs L t := by
  simp only [Binding.graph, poolGraph]
  rw [thr_poolLabels_nthr]
  simp only [Binding.mlog, projThr, labsOf]
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨u, a⟩ := e
    by_cases h : u = t
    · subst h
      simp [selThr, List.filterMap_cons, ih]
    · have hne : Tid.enc u ≠ Tid.enc t := fun h' => h (Tid.enc_inj h')
      simp [selThr, h, hne, ih]

/-- **The graph's events are the threads' labels**: every event of the graph is on the graph
thread of some pool thread `t`, labelled by `t`'s `idx`-th label. -/
theorem graph_lab_of_mem (L : List (Ev Event BAcc)) {e : Eid}
    (he : e ∈ ((llvmBinding sm race obs).graph L).events) :
    ∃ t : Tid, e.tid = (llvmBinding sm race obs).thr t ∧
      ((llvmBinding sm race obs).graph L).lab e = (labsOf sm race obs L t)[e.idx]? := by
  have hm := (Graph.mem_events (G := (llvmBinding sm race obs).graph L) e).mp he
  have hlab : ((llvmBinding sm race obs).graph L).lab e =
      ((((llvmBinding sm race obs).graph L).thr[e.tid]?).getD [])[e.idx]? := by
    unfold Graph.lab; cases ((llvmBinding sm race obs).graph L).thr[e.tid]? <;> simp
  have hne : ((((llvmBinding sm race obs).graph L).thr[e.tid]?).getD []) ≠ [] := by
    intro h; rw [Graph.mem, hlab, h] at hm; simp at hm
  have hex : ∃ t : Tid, e.tid = Tid.enc t := by
    simp only [Binding.graph, poolGraph] at hne
    rw [thr_poolLabels_nthr] at hne
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    simp only [List.mem_filterMap, projThr, Binding.mlog, List.mem_filter, List.mem_map] at hx
    obtain ⟨a, ⟨⟨b, hb, rfl⟩, hbe⟩, -⟩ := hx
    exact ⟨b.1, (by simpa using hbe : b.1.enc = e.tid).symm⟩
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ht, ?_⟩
  rw [hlab, ht]
  exact congrArg (·[e.idx]?) (thr_graph sm race obs L t)

/-- **The graph thread of a pool thread names it** (`Tid.enc` is injective). -/
theorem thr_inj {t t' : Tid} (h : (llvmBinding sm race obs).thr t = (llvmBinding sm race obs).thr t') :
    t = t' := Tid.enc_inj h

end LLVM2Lean.IR.ThreadWalk
