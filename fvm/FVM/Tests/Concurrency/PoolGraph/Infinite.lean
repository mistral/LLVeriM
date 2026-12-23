import FVM.Libraries.Concurrency.PoolGraph.Infinite
import FVM.Tests.Concurrency.PoolGraph.Basic

/-!
# Tests of `FVM.Libraries.Concurrency.PoolGraph.Infinite`

* the graph of a finite run read as a stream is the finite graph (`streamIG_ofList`), on the
  message-passing run of `FVM.Tests.Concurrency.PoolGraph.Basic`, with spawns, reads-from and
  coherence;
* the graph of an infinite stream: thread `0`'s `i`-th labelled event is the stream's `i`-th;
* a graph model as a model of pool runs: on a pool run with a spawn, a join, a write with a key and
  a read naming it, a porf-acyclic model judges the run as on its graph
  (`GraphModel.runModel_fin`).
-/

namespace FVM.Tests.Concurrency.PoolGraph.Infinite

open FVM FVM.Concurrency Graph FVM.Tests.Concurrency.PoolGraph.Basic

/-- **On the message-passing run, the stream graph is the finite graph.** -/
example : streamIG lab src key (Str.ofList mp₁) = IG.ofGraph G₁ :=
  streamIG_ofList lab src key mp₁ (by decide)

/-- An infinite run of thread `0`: observable events `0, 1, 2, …`. -/
def obsStream : Str (Nat × PE) := fun n => some (0, (some (.obs n), none, none))

theorem evStr_obs : evStr lab obsStream 0 = obsStream.map Prod.snd :=
  Str.filterMap_of_total (fun n h => by simp [obsStream] at h) fun n p hp => by
    simp only [obsStream, Option.some.injEq] at hp
    subst hp; rfl

example : labStr lab obsStream 0 5 = some (.obs 5) := by
  simp [labStr, evStr_obs, Str.map, obsStream, Basic.lab]

/-! ## A graph model as a model of pool runs -/

/-- A model that only asks `po ∪ rf` to be acyclic. -/
def porfModel : GraphModel Nat (Nat × Nat) Nat Nat where
  cons G := Acyclic G.porf
  hb G := G.po

instance : porfModel.PrefixClosed where
  restrict _ n _ _ hc :=
    acyclic_porf_iff.mpr (Acyclic.mono (porfStep_restrict n) (acyclic_porf_iff.mp hc))

theorem porfModel_readsEvents : ReadsEvents porfModel.cons := by
  intro G H hl hr _ h
  have : H.porf = G.porf := by
    unfold Graph.porf Graph.rfE; rw [po_eq_of_lab hl.symm, hr]
  show Acyclic H.porf
  rw [this]; exact h

/-- A pool run over a logging memory: the main thread writes `x := 1` with key `1` and spawns
thread `[0]` (code `1`), which reads `x = 1` naming the key `1` as its source; the main thread
joins it. -/
def spawnRead : List (Ev Nat (Access (Nat × Nat) Nat Nat)) :=
  [([], .mem (.write (0, 0) 1 1)), ([], .spawn [0]), ([0], .mem (.read (0, 0) 1 1)),
    ([], .join [0])]

/-- **The run, judged as a run, is judged on its graph.** -/
example : porfModel.runModel some some some (.fin spawnRead) ↔
    (poolRunGraph some some some spawnRead 2).Wf ∧
      porfModel.cons (poolRunGraph some some some spawnRead 2) :=
  GraphModel.runModel_fin porfModel porfModel_readsEvents some some some spawnRead (by decide)

#guard (poolRunGraph (Md := Nat) (X := Nat × Nat) (V := Nat) (O := Nat) some some some
  spawnRead 2).rf ⟨1, 0⟩ == some ⟨0, 0⟩

end FVM.Tests.Concurrency.PoolGraph.Infinite
