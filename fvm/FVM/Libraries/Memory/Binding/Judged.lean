import FVM.Libraries.Memory.Binding.Basic
import FVM.Libraries.Concurrency.PoolGraph.Judged

/-!
# The graph of a binding's judged run

A binding reads a log through its own labels (`Binding.plab`: modes through `Binding.mode`, threads
through `Binding.thr`); the pool reads it through `PoolEv.lab`, at the guessing memory's modes and
the threads' codes. For a binding whose threads are the codes (`thr = Tid.enc`, its default), the
log's graph has the labels of the pool's graph of the run with the modes mapped
(`Binding.graph_thr_eq_mapMd`), and program order and the causal edges read no mode
(`Graph.po_mapMd`, `Graph.cau_mapMd`), so the two graphs have the same program order and causal
edges (`Binding.graph_po_eq`, `Binding.graph_cau_eq`). The pool's graph of a judged run has them
acyclic together (`RunJ.poolRunGraph_po_cau_acyclic`), and so does the log's graph
(`RunJ.graph_po_cau_acyclic`), from the start of a launch (`Cfg.init`).
-/

namespace FVM.Concurrency

open FVM FVM.Memory

section MapMd

variable {Md X V O Md' : Type} {f : Md → Md'}

/-- **Program order reads no mode.** Provisional. -/
theorem Graph.po_mapMd (G : Graph Md X V O) : (G.mapMd f).po = G.po := by
  have h : (RE.po : RE Md' X V O).comap f = RE.po := by
    simp only [RE.po, RE.poStep, RE.comap, RE.poStepB_mapMd]
  rw [← RE.den_po (G := G.mapMd f), ← RE.den_comap, h, RE.den_po]

/-- **The causal edges read no mode.** Provisional. -/
theorem Graph.cau_mapMd (G : Graph Md X V O) : (G.mapMd f).cau = G.cau := by
  have h : (RE.cau : RE Md' X V O).comap f = RE.cau := by
    simp only [RE.cau, RE.comap, RE.cauB_mapMd]
  rw [← RE.den_cau (G := G.mapMd f), ← RE.den_comap, h, RE.den_cau]

/-- **Graphs with the same labels have the same causal edges.** Provisional. -/
theorem Graph.cau_eq_of_lab {G H : Graph Md X V O} (h : G.lab = H.lab) : G.cau = H.cau := by
  unfold Graph.cau; rw [h]

end MapMd

section Labels

variable {Md X V O Md' P : Type}

/-- **Labelling through a map of labels is labelling, then mapping.** Provisional. -/
theorem labelRun_mapLab (lab : P → Option (Lab Md X V O)) (g : Lab Md X V O → Lab Md' X V O)
    (L : List (Nat × P)) :
    labelRun (fun p => (lab p).map g) L = (labelRun lab L).map fun q => (q.1, g q.2) := by
  simp only [labelRun, List.map_filterMap]
  congr 1
  funext q
  cases lab q.2 <;> rfl

/-- **A thread's projection of a mapped run is its projection, mapped.** Provisional. -/
theorem LabRun.proj_map (r : LabRun Md X V O) (g : Lab Md X V O → Lab Md' X V O) (t : Nat) :
    LabRun.proj (r.map fun q => (q.1, g q.2)) t = (r.proj t).map g := by
  induction r with
  | nil => rfl
  | cons q r ih =>
    simp only [LabRun.proj, List.map_cons, List.filterMap_cons, selThr] at ih ⊢
    by_cases hq : q.1 = t <;> simp [hq, ih]

end Labels

end FVM.Concurrency

namespace FVM.Memory.Binding

open FVM FVM.Concurrency FVM.Memory

namespace Binding

variable {Q : Type → Type} {Err E Md X V O : Type} (b : Binding Q Err E Md X V O)

/-- **A binding whose threads are the codes labels an event as the pool does, its mode mapped.**
Provisional. -/
theorem plab_eq_mapMd (hthr : b.thr = Tid.enc) (e : PoolEv E (Access X V b.AMd)) :
    b.plab e = (PoolEv.lab b.obs e).map (Lab.mapMd b.mode) := by
  unfold plab
  rw [hthr]
  cases e with
  | ev e =>
    simp only [PoolEv.labVia, PoolEv.lab]
    cases b.obs e <;> rfl
  | badJoin t why => cases why <;> rfl
  | rdv r e => cases e <;> rfl
  | test b n m => cases m <;> rfl
  | _ => rfl

/-- **The log at the model's threads is the log numbered by the codes.** Provisional. -/
theorem mlog_eq (hthr : b.thr = Tid.enc) (L : List (Ev E (Access X V b.AMd))) :
    b.mlog L = numLog L := by
  simp only [mlog, numLog, hthr]
  rfl

variable [DecidableEq X]

/-- **The log's graph has the pool's graph's labels, modes mapped**, for a binding whose threads
are the codes. Provisional. -/
theorem graph_thr_eq_mapMd (hthr : b.thr = Tid.enc) (L : List (Ev E (Access X V b.AMd))) :
    (b.graph L).thr =
      ((poolRunGraph b.obs b.rsrc b.wkey L (numThr (b.mlog L))).mapMd b.mode).thr := by
  have hp : b.plab = fun e => (PoolEv.lab b.obs e).map (Lab.mapMd b.mode) :=
    funext (b.plab_eq_mapMd hthr)
  simp only [graph, poolRunGraph, poolGraph, poolLabels, LabRun.graph, Graph.mapMd, hp,
    labelRun_mapLab, List.map_map, b.mlog_eq hthr]
  congr 1
  funext t
  simp [LabRun.proj_map]

/-- **The log's graph and the pool's graph of the run have one program order.** Provisional. -/
theorem graph_po_eq (hthr : b.thr = Tid.enc) (L : List (Ev E (Access X V b.AMd))) :
    (b.graph L).po = (poolRunGraph b.obs b.rsrc b.wkey L (numThr (b.mlog L))).po := by
  rw [← Graph.po_mapMd (f := b.mode)]
  exact Graph.po_eq_of_lab (by unfold Graph.lab; rw [b.graph_thr_eq_mapMd hthr])

/-- **and the same causal edges.** Provisional. -/
theorem graph_cau_eq (hthr : b.thr = Tid.enc) (L : List (Ev E (Access X V b.AMd))) :
    (b.graph L).cau = (poolRunGraph b.obs b.rsrc b.wkey L (numThr (b.mlog L))).cau := by
  rw [← Graph.cau_mapMd (f := b.mode)]
  exact Graph.cau_eq_of_lab (by unfold Graph.lab; rw [b.graph_thr_eq_mapMd hthr])

end Binding

end FVM.Memory.Binding

namespace FVM.Concurrency

open FVM FVM.Memory FVM.Memory.Binding

/-- **The graph of a judged run of a launch has acyclic program order and causal edges together**,
for a binding whose threads are the codes and a judge that keeps a sublist of a faulting move's
events (`Judge.ubAlways keep drop`): the pool's graph of the run has them so
(`RunJ.poolRunGraph_po_cau_acyclic`, from `Cfg.init_shapeInv` and `Cfg.init_objsOk`), and the
log's graph has the same (`Binding.graph_po_eq`, `Binding.graph_cau_eq`). -/
theorem RunJ.graph_po_cau_acyclic {Q : Type → Type} {Err E Md X V O : Type} [DecidableEq X]
    (b : Binding Q Err E Md X V O) (hthr : b.thr = Tid.enc) {σ μ ε C R : Type}
    {J : Judge σ μ ε E C R (Access X V b.AMd)} {p : Prog σ μ ε E C R (Access X V b.AMd)}
    {po : POrc} {m : μ} {s₀ : σ} {c₀ : C} {L : List (Ev E (Access X V b.AMd))}
    {A : List (Tid × Fault ε)} (h : RunJ J p po (Cfg.init m s₀ c₀) L A)
    (hJ : ∀ k i f l l', J k i f l l' → l'.Sublist l) :
    Acyclic (Rel.union (b.graph L).po (b.graph L).cau) := by
  have := @b.keyLT
  have := @b.keyDec
  rw [b.graph_po_eq hthr, b.graph_cau_eq hthr, b.mlog_eq hthr]
  exact h.poolRunGraph_po_cau_acyclic (Cfg.init_shapeInv m s₀ c₀) (Cfg.init_objsOk m s₀ c₀) hJ
    b.obs b.rsrc b.wkey

end FVM.Concurrency
