import FVM.Tests.Concurrency.Graph.Litmus

/-!
# Tests of `FVM.Libraries.Concurrency.Graph.Construct`

The construction theorem on litmus graphs, with sequential consistency
(`FVM.Tests.Concurrency.Graph.sc`):
* message passing (MP): the sequentially consistent outcome is well-formed and SC-consistent, so
  it is built; the weak outcome has an SC cycle, so it is not;
* store buffering (SB): the weak outcome (both reads see `0`) has an SC cycle;
* load buffering (LB): the weak outcome (both reads see the other thread's later write) has a
  `po ∪ rf` cycle, so it is built under no model at all;
* spawn and join: a write before `spawn 3` is program-ordered before a read after `join 3` in
  another thread, whether thread `3` has an event or not (the spawn-join edge `sjE`), so SC rejects
  the stale read and accepts the fresh one.
Thread `0` initialises `x` (location `0`) and `y` (location `1`) and spawns thread `1`, which
spawns thread `2`.
-/

namespace FVM.Tests.Concurrency.Graph.Construct

open FVM.Concurrency Graph FVM.Tests.Concurrency.Graph

/-! ## Message passing -/

/-- The weak outcome `a = 1, b = 0`: the data read sees the initial write. -/
abbrev mpWeak : Gr := mk (mpThr 1 0) [(⟨2, 0⟩, ⟨1, 2⟩), (⟨2, 1⟩, ⟨0, 0⟩)] coMP

#guard check (mpThr 1 0) [(⟨2, 0⟩, ⟨1, 2⟩), (⟨2, 1⟩, ⟨0, 0⟩)] coMP

/-- The SC outcome (`FVM.Tests.Concurrency.Graph.mpOk`, SC-consistent) is built. -/
example : Built sc mpOk := (built_iff_sc mpOk).mpr ⟨mpOk_wf, mpOk_sc⟩

/-- The SC cycle of the weak outcome: `x := 1 →po y := 1 →rf a := y →po b := x →fr x := 1`. -/
theorem mpWeak_not_sc : ¬ sc.cons mpWeak := by
  rintro ⟨-, -, hac, -⟩
  have e1 : scRel mpWeak ⟨1, 1⟩ ⟨1, 2⟩ := .inl (.single
      (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
  have e2 : scRel mpWeak ⟨1, 2⟩ ⟨2, 0⟩ := .inr (.inl (by decide))
  have e3 : scRel mpWeak ⟨2, 0⟩ ⟨2, 1⟩ := .inl (.single
      (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
  have e4 : scRel mpWeak ⟨2, 1⟩ ⟨1, 1⟩ :=
    .inr (.inr (.inr ⟨by decide, ⟨0, 0⟩, by decide, by decide⟩))
  exact hac _ (.tail (.tail (.tail (.single e1) e2) e3) e4)

/-- So the weak outcome is not built under SC. -/
example : ¬ Built sc mpWeak := fun h => mpWeak_not_sc h.wf_cons.2

/-! ## Store buffering -/

/-- SB with both reads seeing `0`: `spawn 2; x := 1; a := y ∥ y := 1; b := x`. -/
abbrev sbWeak : Gr :=
  mk [init, [.spawn 2, .wr () 0 1, .rd () 1 0], [.wr () 1 1, .rd () 0 0]]
    [(⟨1, 2⟩, ⟨0, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)] [(⟨0, 0⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨2, 0⟩)]

#guard check [init, [.spawn 2, .wr () 0 1, .rd () 1 0], [.wr () 1 1, .rd () 0 0]]
    [(⟨1, 2⟩, ⟨0, 1⟩), (⟨2, 1⟩, ⟨0, 0⟩)] [(⟨0, 0⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨2, 0⟩)]

/-- The SC cycle: `x := 1 →po a := y →fr y := 1 →po b := x →fr x := 1`. -/
example : ¬ sc.cons sbWeak := by
  rintro ⟨-, -, hac, -⟩
  have e1 : scRel sbWeak ⟨1, 1⟩ ⟨1, 2⟩ := .inl (.single
      (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
  have e2 : scRel sbWeak ⟨1, 2⟩ ⟨2, 0⟩ :=
    .inr (.inr (.inr ⟨by decide, ⟨0, 1⟩, by decide, by decide⟩))
  have e3 : scRel sbWeak ⟨2, 0⟩ ⟨2, 1⟩ := .inl (.single
      (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)))
  have e4 : scRel sbWeak ⟨2, 1⟩ ⟨1, 1⟩ :=
    .inr (.inr (.inr ⟨by decide, ⟨0, 0⟩, by decide, by decide⟩))
  exact hac _ (.tail (.tail (.tail (.single e1) e2) e3) e4)

/-! ## Load buffering -/

/-- LB with both reads seeing `1`: `spawn 2; a := x; y := 1 ∥ b := y; x := 1`. -/
abbrev lbWeak : Gr :=
  mk [init, [.spawn 2, .rd () 0 1, .wr () 1 1], [.rd () 1 1, .wr () 0 1]]
    [(⟨1, 1⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨1, 2⟩)] [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 2⟩)]

#guard check [init, [.spawn 2, .rd () 0 1, .wr () 1 1], [.rd () 1 1, .wr () 0 1]]
    [(⟨1, 1⟩, ⟨2, 1⟩), (⟨2, 0⟩, ⟨1, 2⟩)] [(⟨0, 0⟩, ⟨2, 1⟩), (⟨0, 1⟩, ⟨1, 2⟩)]

/-- The `po ∪ rf` cycle `a := x →po y := 1 →rf b := y →po x := 1 →rf a := x`: no model builds
the load-buffering outcome. -/
example (m : GraphModel Unit Nat Nat Empty) : ¬ Built m lbWeak := by
  intro h
  apply h.porfStep_acyclic ⟨1, 1⟩
  have e1 : lbWeak.porfStep ⟨1, 1⟩ ⟨1, 2⟩ := .inl
      (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩))
  have e2 : lbWeak.porfStep ⟨1, 2⟩ ⟨2, 0⟩ := .inr (by decide)
  have e3 : lbWeak.porfStep ⟨2, 0⟩ ⟨2, 1⟩ := .inl
      (Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩))
  have e4 : lbWeak.porfStep ⟨2, 1⟩ ⟨1, 1⟩ := .inr (by decide)
  exact .tail (.tail (.tail (.single e1) e2) e3) e4

/-! ## The scope of the test SC

A read of a location thread `0` does not write has no source, so no value makes it SC-consistent
(`FVM.Tests.Concurrency.Graph.sc` asks every read for a source; the source semantics gives it an
undefined value). -/

example (v : Nat) : ¬ sc.cons (mk [[.spawn 1], [.rd () 0 v]] [] []) := by
  rintro ⟨-, hsrc, -⟩
  have := hsrc ⟨1, 0⟩ ⟨.rd () 0 v, rfl, rfl⟩
  simp [mk, rfOf] at this

/-! ## Spawn and join: a joined thread with no event

Thread `1` spawns `2`, writes `x := 1`, then spawns `3`; thread `2` joins `3`, then reads `x`;
thread `3` runs `t3`. Every execution has `x := 1` before `spawn 3`, before `3` ends, before
`join 3` returns, before the read: under SC the read sees `1`. -/

/-- The threads, the read returning `v`, thread `3` running `t3`. -/
def thrJ (t3 : List Lbl) (v : Nat) : List (List Lbl) :=
  [init, [.spawn 2, .wr () 0 1, .spawn 3], [.join 3, .rd () 0 v], t3]

def coJ : List (Eid × Eid) := [(⟨0, 0⟩, ⟨1, 1⟩)]

/-- The stale read: it reads the initial write. -/
abbrev staleJ (t3 : List Lbl) : Gr := mk (thrJ t3 0) [(⟨2, 1⟩, ⟨0, 0⟩)] coJ
/-- The fresh read: it reads `x := 1`. -/
abbrev freshJ (t3 : List Lbl) : Gr := mk (thrJ t3 1) [(⟨2, 1⟩, ⟨1, 1⟩)] coJ

#guard check (thrJ [] 0) [(⟨2, 1⟩, ⟨0, 0⟩)] coJ && check (thrJ [.fence ()] 0) [(⟨2, 1⟩, ⟨0, 0⟩)] coJ

/-- **The write is program-ordered before the read when thread `3` has no event**: through the
spawn-join edge `spawn 3 → join 3`. -/
theorem staleJ_po : (staleJ []).po ⟨1, 1⟩ ⟨2, 1⟩ := by
  have s1 : (staleJ []).poStep ⟨1, 1⟩ ⟨1, 2⟩ :=
      Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)
  have s2 : (staleJ []).poStep ⟨1, 2⟩ ⟨2, 0⟩ :=
      Graph.poStep_iff_union.mpr (.inr (.inr (.inr (.inl ⟨3, by decide, by decide⟩))))
  have s3 : (staleJ []).poStep ⟨2, 0⟩ ⟨2, 1⟩ :=
      Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)
  exact .tail (.tail (.single s1) s2) s3

/-- So SC rejects the stale read when thread `3` has no event … -/
theorem staleJ_empty_not_sc : ¬ sc.cons (staleJ []) := by
  rintro ⟨-, -, hac, -⟩
  have hfr : scRel (staleJ []) ⟨2, 1⟩ ⟨1, 1⟩ :=
    .inr (.inr (.inr ⟨by decide, ⟨0, 0⟩, by decide, by decide⟩))
  exact hac _ (.tail (.single (.inl staleJ_po)) hfr)

/-- … and when it has one (a fence), through the thread-creation and join edges. -/
theorem staleJ_fence_not_sc : ¬ sc.cons (staleJ [.fence ()]) := by
  rintro ⟨-, -, hac, -⟩
  have s1 : (staleJ [.fence ()]).poStep ⟨1, 1⟩ ⟨1, 2⟩ :=
      Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)
  have s2 : (staleJ [.fence ()]).poStep ⟨1, 2⟩ ⟨3, 0⟩ :=
      Graph.poStep_iff_union.mpr (.inr (.inl ⟨by decide, by decide⟩))
  have s3 : (staleJ [.fence ()]).poStep ⟨3, 0⟩ ⟨2, 0⟩ :=
      Graph.poStep_iff_union.mpr (.inr (.inr (.inl ⟨by decide, by decide⟩)))
  have s4 : (staleJ [.fence ()]).poStep ⟨2, 0⟩ ⟨2, 1⟩ :=
      Graph.poStep_iff_union.mpr (.inl ⟨rfl, by decide, by decide⟩)
  have hfr : scRel (staleJ [.fence ()]) ⟨2, 1⟩ ⟨1, 1⟩ :=
    .inr (.inr (.inr ⟨by decide, ⟨0, 0⟩, by decide, by decide⟩))
  exact hac _ (.tail (.single (.inl (.tail (.tail (.tail (.single s1) s2) s3) s4))) hfr)

/-- The fresh read is SC-consistent, with or without an event in thread `3` (ranks: thread `0`,
thread `1`, thread `3`, then thread `2`), so it is built. -/
example : Built sc (freshJ []) :=
  (built_iff_sc _).mpr ⟨(check_sound (by decide : check (thrJ [] 1) [(⟨2, 1⟩, ⟨1, 1⟩)] coJ)).1,
    sc_of_checks (base := [0, 3, 6, 9]) (by decide) (by decide)⟩

example : Built sc (freshJ [.fence ()]) :=
  (built_iff_sc _).mpr ⟨(check_sound
      (by decide : check (thrJ [.fence ()] 1) [(⟨2, 1⟩, ⟨1, 1⟩)] coJ)).1,
    sc_of_checks (base := [0, 3, 7, 6]) (by decide) (by decide)⟩

end FVM.Tests.Concurrency.Graph.Construct
