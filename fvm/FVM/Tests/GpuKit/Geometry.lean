import FVM.Libraries.GpuKit.Geometry

/-!
# Tests of `FVM.Libraries.GpuKit.Geometry`

A three-level launch: a grid of two units of a middle level (clusters, say), each of two groups,
each of two by two threads; the middle level has one barrier per unit, not strict, and each group
two strict barriers. The places, the per-dimension coordinates, the barriers' order and ids, the
threads' ids and the place read back from a thread's number. The coordinate of a place at a level
in general, and a grid of groups of threads (`placeOf_two`). Rendezvous at two levels, two per
unit at one, the levels' strictness and exit order differing: their order after the barriers,
their ids, the host's plan, and the ids each thread reads off those the host recorded.
-/

open FVM.GpuKit

namespace FVM.Tests.GpuKit.Geometry

open FVM.Concurrency

/-- Two middle units of two groups of two by two threads; one barrier per middle unit, not strict,
two per group. -/
def g : Geometry :=
  ⟨[.plain [2],
    { ext := [2], bars := 1, strict := false, exitOrd := false, rdvStrict := false,
      rdvExitOrd := false },
    { ext := [2, 2], bars := 2, strict := true, exitOrd := false, rdvStrict := false,
      rdvExitOrd := false }]⟩

#guard g.threads == 16 && (List.range 4).map g.unitThreads == [16, 8, 4, 1]
#guard (List.range 3).map g.units == [1, 2, 4]
-- Thread 5: middle unit 0, its group 1, its thread 1; the group's coordinates `x = 1, y = 0`.
#guard g.placeOf 5 == [0, 1, 1] && g.placeOf 15 == [1, 1, 3] && g.placeOf 0 == [0, 0, 0]
#guard Level.dims [2, 2] 1 == [1, 0] && Level.dims [2, 2] 2 == [0, 1]
#guard Level.dims [4, 2, 3] 9 == [1, 0, 1]
-- The barriers: the middle level's two, then the groups' eight; the threads after them.
#guard (List.range 4).map g.barBase == [0, 0, 2, 10] && g.nbars == 10
#guard g.barsOf 5 == [[0], [4], [5]] && g.barsOf 12 == [[1], [8], [9]]
-- The same barriers among ids the host recorded after seven children of its own.
#guard g.barsIn ((List.range g.nbars).map fun k => Tid.root.child (k + 7)) 5 == [[7], [11], [12]]
#guard g.barsIn ((List.range g.nbars).map fun k => Tid.root.child (k + 7)) 12 == [[8], [15], [16]]
example : g.barsIn ((List.range g.nbars).map Tid.root.child) 5 = g.barsOf 5 :=
  g.barsIn_range (by decide)
#guard g.bar 2 5 1 == Tid.root.child 5 && g.tidOf 5 == Tid.root.child 15
#guard g.barPlan.length == g.nbars
#guard g.barPlan.take 3 ==
  [{ size := 8, strict := false, exitOrd := false },
    { size := 8, strict := false, exitOrd := false },
    { size := 4, strict := true, exitOrd := false }]
-- The place of a thread's number: its place after the prefix; the host's and a barrier's, `other`.
#guard g.geo [7] [] (g.tidOf 5).enc == [7, 0, 1, 1]
#guard g.geo [7] [] Tid.root.enc == [] && g.geo [7] [] (Tid.root.child 3).enc == []
#guard g.geo [7] [] (Tid.root.child 26).enc == []

/-! ## Rendezvous per unit -/

/-- Two groups of two units of four threads: a barrier per group, a rendezvous per unit of four.
-/
def gw : Geometry :=
  ⟨[.plain [2],
    { ext := [2], bars := 1, strict := true, exitOrd := false, rdvStrict := false,
      rdvExitOrd := false },
    { ext := [4], strict := false, exitOrd := false, rdvs := 1, rdvStrict := true,
      rdvExitOrd := false }]⟩

-- The rendezvous follow the barriers, one per unit of four, strict without exit order; then the
-- threads.
#guard gw.nbars == 2 && gw.nrdvs == 4 && gw.nobjs == 6
#guard gw.barsOf 5 == [[0]] && gw.rdvsOf 5 == [[3]] && gw.tidOf 5 == [11]
#guard gw.rdvPlan == List.replicate 4 ({ strict := true, exitOrd := false } : RdvNew)
-- Read off the ids the host recorded after three children of its own, as the barriers are.
#guard gw.rdvsIn ((List.range gw.nobjs).map fun k => Tid.root.child (k + 3)) 5 == [[6]]
#guard gw.barsIn ((List.range gw.nobjs).map fun k => Tid.root.child (k + 3)) 5 == [[3]]
example : gw.rdvsIn ((List.range gw.nobjs).map Tid.root.child) 5 = gw.rdvsOf 5 :=
  gw.rdvsIn_range (by decide)
-- A unit's members by their index in it: thread 5 is the second of the unit of threads 4 to 7.
#guard gw.members 2 5 == [[10], [11], [12], [13]] && gw.memberTid 2 5 1 == gw.tidOf 5
#guard gw.geo [] [9] (gw.tidOf 5).enc == [0, 1, 1] && gw.geo [] [9] (Tid.root.child 5).enc == [9]
-- With no rendezvous declared, the threads follow the barriers, as before.
#guard g.nrdvs == 0 && g.rdvPlan == [] && g.tidOf 5 == Tid.root.child (g.nbars + 5)

/-! ## The coordinates of a place -/

/-- A grid of three groups of 128 threads, sixteen barriers per group. -/
def g2 : Geometry :=
  ⟨[.plain [3],
    { ext := [128], bars := 16, strict := true, exitOrd := false, rdvStrict := false,
      rdvExitOrd := false }]⟩

#guard g2.placeOf 300 == [2, 44] && g2.placeOf 127 == [0, 127]
-- Coordinate `l`: `i / unitThreads (l + 1) % size`; at the middle level, thread 13's unit 1.
example : (g.placeOf 13)[1]? = some (13 / g.unitThreads 2 % (g.level 1).size) :=
  g.placeOf_getElem? 13 (by decide)
example : (g.placeOf 13)[1]? = some 1 := by decide
-- Two levels: thread `n` is thread `n % 128` of group `n / 128`.
example (n : Nat) (hn : n < g2.threads) : g2.placeOf n = [n / 128, n % 128] := by
  simpa using g2.placeOf_two rfl hn

/-! ## A level without barriers or rendezvous -/

/-- A grid of two plain units of three threads each. -/
def gp : Geometry := ⟨[.plain [2], .plain [3]]⟩

#guard gp.threads == 6 && gp.placeOf 4 == [1, 1] && (Level.plain [2, 3]).size == 6
-- The host creates nothing for a plain level, and its threads are its first children.
#guard gp.barPlan == [] && gp.rdvPlan == [] && gp.nobjs == 0 && gp.tidOf 4 == Tid.root.child 4
example : gp.rdvPlan = [] ∧ gp.nobjs = gp.nbars := gp.rdvPlan_nil fun l => by
  match l with
  | 0 | 1 | _ + 2 => rfl
/-- `gw` with every flag of its outer plain level set: flags that describe no object. -/
def gwSet : Geometry :=
  ⟨{ Level.plain [2] with
      strict := true, exitOrd := true, rdvStrict := true, rdvExitOrd := true } :: gw.levels.drop 1⟩

-- The flags of a level without objects reach no plan: `gwSet` plans `gw`'s objects.
#guard gwSet != gw && gwSet.barPlan == gw.barPlan && gwSet.rdvPlan == gw.rdvPlan

/-! ## Rendezvous at two levels -/

/-- Two middle units of two groups of three threads. Each middle unit has a barrier, not strict,
and two rendezvous, strict without exit order; each group two barriers, strict with exit order,
and one rendezvous, not strict, with exit order. -/
def gr : Geometry := ⟨[
  .plain [2],
  { ext := [2], bars := 1, strict := false, exitOrd := false, rdvs := 2, rdvStrict := true,
    rdvExitOrd := false },
  { ext := [3], bars := 2, strict := true, exitOrd := true, rdvs := 1, rdvStrict := false,
    rdvExitOrd := true }]⟩

-- Ten barriers, then eight rendezvous: the middle level's four from index 10, two per unit, then
-- the groups' four from index 14, one per group; the threads from 18.
#guard gr.threads == 12 && (List.range 3).map gr.units == [1, 2, 4]
#guard gr.nbars == 10 && gr.nrdvs == 8 && gr.nobjs == 18
#guard (List.range 4).map gr.rdvBase == [0, 0, 4, 8]
#guard gr.rdvIdx 1 0 0 == 10 && gr.rdvIdx 1 1 1 == 13 && gr.rdvIdx 2 0 0 == 14
#guard gr.rdvIdx 2 3 0 == 17
-- Thread 7: middle unit 1, its group 0 (group 2 of the grid), its thread 1.
#guard gr.placeOf 7 == [1, 0, 1] && gr.tidOf 7 == Tid.root.child 25
#guard gr.rdv 1 7 0 == Tid.root.child 12 && gr.rdv 1 7 1 == Tid.root.child 13
#guard gr.rdv 2 7 0 == Tid.root.child 16
#guard gr.rdvsOf 7 == [[12], [13], [16]] && gr.rdvsOf 0 == [[10], [11], [14]]
#guard gr.rdvsOf 11 == [[12], [13], [17]] && gr.barsOf 7 == [[1], [6], [7]]
-- The plan: the middle level's four, strict without exit order, then the groups' four, not
-- strict, with exit order; thread 7's group's rendezvous is the groups' third.
#guard gr.rdvPlan == List.replicate 4 ({ strict := true, exitOrd := false } : RdvNew) ++
  List.replicate 4 ({ strict := false, exitOrd := true } : RdvNew)
#guard gr.rdvPlan[gr.rdvIdx 2 2 0 - gr.nbars]? == some { strict := false, exitOrd := true }
-- Read off the ids the host recorded after five children of its own; with none, `rdvsOf`'s, for
-- every thread.
#guard gr.rdvsIn ((List.range gr.nobjs).map fun k => Tid.root.child (k + 5)) 7 ==
  [[17], [18], [21]]
#guard gr.rdvsIn ((List.range gr.nobjs).map fun k => Tid.root.child (k + 5)) 0 ==
  [[15], [16], [19]]
#guard (List.range gr.threads).all fun i =>
  gr.rdvsIn ((List.range gr.nobjs).map Tid.root.child) i == gr.rdvsOf i
-- The members of thread 7's middle unit, threads 6 to 11; a rendezvous's number is no place.
#guard gr.members 1 7 == (List.range 6).map (fun k => Tid.root.child (24 + k))
#guard gr.memberTid 1 7 1 == gr.tidOf 7
#guard gr.geo [] [9] (gr.tidOf 7).enc == [1, 0, 1] && gr.geo [] [9] (Tid.root.child 17).enc == [9]

end FVM.Tests.GpuKit.Geometry
