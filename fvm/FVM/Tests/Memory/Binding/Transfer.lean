import FVM.Libraries.Memory.Binding.Transfer
import FVM.Libraries.Memory.WeakModels.C11Ord

/-!
# Tests of `FVM.Libraries.Memory.Binding.Transfer`

A toy language with modes of its own, `Tm` (`plain`, `seqcst`), and RC11 over them as its model,
gets DRF-SC from RC11's over C11's orderings (`Option C11Ord`) along the map of its modes `toC11`
(`plain` to a plain access, `seqcst` to a sequentially consistent one):

* `toC11_preserves`: the map keeps the classification of modes, so RC11 accepts a graph exactly
  when it accepts its image (`RC11.cons11_mapMd`): the mapping's soundness.
* `toy_drf`: for a program over C11's orderings whose label functions are the toy program's mapped
  (`MapLabs`), the toy program's SC executions with no race of either kind in their images give
  every execution of it that RC11 accepts, with SC modes in its image, no race in its image, and SC
  (`ProgDrfSc.of_mapMd_image`, from `drf_scA` through `GraphProg.progDrfSc`).
* `msg`, `msg_image`, `msg_back`: a two-thread graph over the toy's modes, its image, and the graph
  `Graph.exists_mapMd_eq` builds back from the image over the toy's labels.
-/

namespace FVM.Tests.Memory.Binding.Transfer

open FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-- **The toy language's modes**: a plain access and a sequentially consistent one. -/
inductive Tm where
  /-- a plain access -/
  | plain
  /-- a sequentially consistent access -/
  | seqcst
  deriving DecidableEq

/-- `seqcst` is atomic, releases, acquires and is sequentially consistent; `plain` is none. -/
instance : ModeClass Tm where
  atomic m := m == .seqcst
  rel m := m == .seqcst
  acq m := m == .seqcst
  sc m := m == .seqcst

/-- A sequentially consistent mode is atomic, releases and acquires. -/
instance : ScLaws Tm := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- A sequentially consistent ordering is atomic, releases and acquires. -/
instance : ScLaws (Option C11Ord) where
  sc_atomic m h := by cases m with
    | none => cases h
    | some o => rfl
  sc_rel m h := by cases m with
    | none => cases h
    | some o => cases o <;> first | rfl | cases h
  sc_acq m h := by cases m with
    | none => cases h
    | some o => cases o <;> first | rfl | cases h

/-- **The map of modes**: `plain` to a plain access, `seqcst` to a sequentially consistent one. -/
def toC11 : Tm → Option C11Ord
  | .plain => none
  | .seqcst => some .seqCst

/-- **The map keeps the classification of modes.** -/
theorem toC11_preserves : ModeClass.Preserves toC11 where
  atomic := by funext m; cases m <;> rfl
  rel := by funext m; cases m <;> rfl
  acq := by funext m; cases m <;> rfl
  sc := by funext m; cases m <;> rfl
  apart m m' := by cases m <;> cases m' <;> rfl

variable {X V O : Type} [DecidableEq X] {src : Sourceless}

/-- **DRF-SC for the toy language from RC11's along the map of its modes**: the mapping's
soundness is `RC11.cons11_mapMd`, and the race freedom and conclusion are read through the map. -/
theorem toy_drf (P : (Eid → Option (Lab Tm X V O)) → Prop) (Q : GraphProg (Option C11Ord) X V O)
    (hQ : Q.runs = MapLabs toC11 P) :
    ProgDrfSc P ((SC.cat : Cat Tm X V O).cons src)
      (fun G => (RC11.cat11 : Cat Tm X V O).cons src G ∧ (G.mapMd toC11).ScModes)
      (fun G => (G.mapMd toC11).RaceFreeA RC11.rs11)
      (fun G => (G.mapMd toC11).RaceFreeA RC11.rs11 ∧
        (SC.cat : Cat (Option C11Ord) X V O).cons src (G.mapMd toC11)) := by
  have hS := Q.progDrfSc (src := src) rs11_lock.toRsOk
  rw [hQ] at hS
  exact ProgDrfSc.of_mapMd_image hS fun G _ _ h =>
    ⟨(RC11.cons11_mapMd toC11_preserves src G).mpr h.1, h.2⟩

/-- **Message passing over the toy's modes**: thread `0` writes `x := 1` plainly and `f := 1`
sequentially consistently; thread `1` reads `f = 1` and `x = 1` likewise. -/
def msg : Graph Tm Nat Nat Empty :=
  ⟨[[.wr .plain 0 1, .wr .seqcst 1 1], [.rd .seqcst 1 1, .rd .plain 0 1]],
    fun e => if e = ⟨1, 0⟩ then some ⟨0, 1⟩ else if e = ⟨1, 1⟩ then some ⟨0, 0⟩ else none,
    fun _ _ => False⟩

/-- **Its image** has the same events, with plain accesses and sequentially consistent ones. -/
theorem msg_image : (msg.mapMd toC11).thr =
    [[.wr none 0 1, .wr (some .seqCst) 1 1], [.rd (some .seqCst) 1 1, .rd none 0 1]] := rfl

/-- **The image's labels are the graph's mapped**, so the graph built back from the image over the
toy's labels has them and maps to the image. -/
theorem msg_back : ∃ G : Graph Tm Nat Nat Empty, G.lab = msg.lab ∧
    G.mapMd toC11 = msg.mapMd toC11 :=
  Graph.exists_mapMd_eq (Graph.lab_mapMd toC11 msg)

/-- **Well-formedness and SC are read on the image** (`Graph.wf_mapMd_iff`, `SC.cons_mapMd_iff`). -/
example : (msg.mapMd toC11).Wf ↔ msg.Wf := Graph.wf_mapMd_iff

end FVM.Tests.Memory.Binding.Transfer
