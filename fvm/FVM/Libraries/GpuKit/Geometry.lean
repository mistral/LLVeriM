import FVM.Libraries.Concurrency.Pool.Basic

/-!
# A launch's geometry: levels, places and the barriers of each level

A GPU kernel's launch arranges its threads in a **hierarchy of levels**: the grid holds units of
the next level (groups of thread groups, say), each of those holds units of the next, and the
innermost level's units hold the threads. Each level has an **extent per dimension**: how many
units of the next level (or threads, for the innermost) one of its units holds along each
dimension. Which levels a launch has, how many dimensions each counts and which of its sizes are
fixed are the language's choice; the library reads only the list (`Geometry`).

* **The threads, flat.** The host spawns the threads in one linear order, outermost level first
  (`Geometry.threads`): thread `i`'s coordinate at a level is the index of its unit of the next
  level within its unit of that level (at the innermost level, its own index in its unit), and its
  **place** (`Geometry.placeOf`) is the list of those coordinates, outermost first, the shape the
  scopes of a memory model read (a scope level `s` includes the threads whose first `s`
  coordinates agree, those of one unit of level `s`: `Geometry.placeOf_take_eq_iff`). A coordinate
  splits into one per dimension, the first dimension fastest (`Level.dims`).
* **Barriers per level.** A level may give each of its units several barriers (`Level.bars`), each
  expecting every thread of its unit, each with the strictness and the exit order the level gives
  them. The host creates them before any thread, level by level, unit by unit, barrier by barrier
  (`Geometry.barPlan`, `hostCreateN`), so that, when it has created nothing before, barrier `j` of
  thread `i`'s unit at level `l` is the host's child `Geometry.barIdx` (`Geometry.bar`), and
  thread `i` its child `Geometry.nobjs + i` (`Geometry.tidOf`).
* **Rendezvous per level.** A level may also give each of its units rendezvous objects
  (`Level.rdvs`), whose members are the unit's threads, named at each meeting: for a language
  whose threads meet in groups at collective operations, either a level whose units are the small
  groups, when they tile the unit outside them, or one rendezvous per larger unit whose meetings
  name a small group's members, each with the strictness and the exit order the level gives; a
  thread's end quits it (`exitQuit`). The host creates them after every barrier, in the
  barriers' order (`Geometry.rdvPlan`, `hostCreateAll`); each thread reads its own off the ids the
  host records (`Geometry.rdvsIn`), and names a unit's members by their index in it
  (`Geometry.memberTid`).
* **The place of a thread number.** A pool graph numbers a thread by its id's code (`Tid.enc`);
  `Geometry.geo` reads the place back from that number, so that a language that stamps each access
  with its thread's place stamps it with the geometry's (docs: GPU kernel launches, "Places in the
  graph").

The language supplies the levels, their extents and their barriers, and reads a thread's special
coordinates off its place; the library fixes the spawn order, the barriers' order and their ids.
-/

namespace FVM.GpuKit

open FVM.Concurrency

/-- **One level of a launch's hierarchy**: the extent of one of its units along each dimension (how
many units of the next level, or threads for the innermost level, it holds), the barriers and
rendezvous each of its units has, and how they behave. The four flags have no default: the language
chooses them for a level with barriers or rendezvous, as it does at the host's creation
(`hostCreate`); a level with neither has nothing to be strict about and is `Level.plain`. -/
structure Level where
  /-- The extent of one unit along each dimension, the first dimension fastest: it holds
  `ext.foldr (· * ·) 1` units of the next level (`Level.size`). -/
  ext : List Nat
  /-- The number of barriers each unit of the level has, each expecting every thread of the unit
  (`0`: none). -/
  bars : Nat := 0
  /-- Whether the level's barriers are strict, the language's choice: when `true`, the arrivals of
  one phase must agree on their key, and a pool stuck with a thread waiting at the barrier faults;
  when `false`, the barrier ignores keys (docs: pool, "The barrier object"). -/
  strict : Bool
  /-- Whether the level's barriers keep exit order, the language's choice: when `true`, a thread's
  end while the phase has arrivals, or an arrival after it, is a fault; when `false`, the
  end counts as the thread's arrival at the phase it ends in, unless it arrived in it, and at every
  later phase (`exitDrop`). -/
  exitOrd : Bool
  /-- The number of rendezvous objects each unit of the level has (`0`: none), each for meetings
  of the unit's threads (`Rdv`). -/
  rdvs : Nat := 0
  /-- Whether the level's rendezvous are strict, the language's choice: when `true`, two pending
  arrivals whose member lists share a thread that has not quit must agree on their key and members,
  and a pool stuck with a thread waiting at the rendezvous faults; when `false`, an arrival that
  differs waits for its own meeting. -/
  rdvStrict : Bool
  /-- Whether the level's rendezvous keep exit order, the language's choice: when `true`, an arrival
  whose member list names a thread that has quit, or a quit while an arrival pends at a meeting that
  lists the quitting thread, is a fault; when `false`, a quit (`exitQuit`) counts as the thread's
  arrival at every meeting it is a member of. -/
  rdvExitOrd : Bool
  deriving DecidableEq, Repr, Inhabited

namespace Level

/-- **A level without barriers or rendezvous**, of extents `ext`: its units hold the units of the
next level, and nothing to wait at. Its four flags describe objects it does not have, so no verdict
reads them: the host creates no barrier and no rendezvous for it (`Geometry.barPlan`,
`Geometry.rdvPlan`). They are `false`. A level with barriers or rendezvous is a structure instance
that spells its flags, not an update of this one. -/
def plain (ext : List Nat) : Level :=
  { ext, bars := 0, strict := false, exitOrd := false, rdvs := 0, rdvStrict := false,
    rdvExitOrd := false }

/-- **A plain level's extents** are those it was given. -/
@[simp] theorem plain_ext (ext : List Nat) : (plain ext).ext = ext := rfl

/-- **A plain level has no barriers.** -/
@[simp] theorem plain_bars (ext : List Nat) : (plain ext).bars = 0 := rfl

/-- **A plain level has no rendezvous.** -/
@[simp] theorem plain_rdvs (ext : List Nat) : (plain ext).rdvs = 0 := rfl

/-- **The units of the next level one unit of this level holds**: the product of its extents. -/
def size (lv : Level) : Nat := lv.ext.foldr (· * ·) 1

/-- **A unit's index along each dimension** from its linear index `c` in its parent, the first
dimension fastest: `c % e₀`, then `c / e₀ % e₁`, and so on. -/
def dims : List Nat → Nat → List Nat
  | [], _ => []
  | e :: es, c => c % e :: dims es (c / e)

end Level

/-- **A launch's geometry**: its levels, outermost first. The grid is one unit of the outermost
level; the innermost level's units hold the threads. -/
structure Geometry where
  /-- The levels, outermost first. -/
  levels : List Level
  deriving DecidableEq, Repr, Inhabited

/-- **The threads in one unit of each level of `ls`'s outermost**: the product of the sizes of the
levels of `ls`. -/
def below (ls : List Level) : Nat := ls.foldr (fun lv n => lv.size * n) 1

/-- **The coordinates of the thread of flat index `i`** under the levels `ls`, outermost first: at
each level, the index of its unit of the next level within its unit of that level (at the
innermost level, its own index in its unit), which is `i` divided by the threads of one unit of
the next level, modulo the level's size. -/
def placeIn : List Level → Nat → List Nat
  | [], _ => []
  | lv :: ls, i => (i / below ls % lv.size) :: placeIn ls i

namespace Geometry

/-- **The threads of the grid**: the product of every level's size. -/
def threads (g : Geometry) : Nat := below g.levels

/-- **The threads of one unit of level `l`**: the product of the sizes of level `l` and the levels
inside it; the grid's threads at level `0`, `1` past the innermost level. -/
def unitThreads (g : Geometry) (l : Nat) : Nat := below (g.levels.drop l)

/-- **The units of level `l` in the grid**: the product of the sizes of the levels outside it. -/
def units (g : Geometry) (l : Nat) : Nat := below (g.levels.take l)

/-- **Thread `i`'s place**: its coordinates, one per level, outermost first (`placeIn`). Scope
level `s` at this place includes the threads whose first `s` coordinates agree, those of the same
unit of level `s` (`placeOf_take_eq_iff`); distinct threads of the grid have distinct places
(`placeOf_inj`). -/
def placeOf (g : Geometry) (i : Nat) : List Nat := placeIn g.levels i

/-- **The index of thread `i`'s unit of level `l`** among all the units of that level, in the
host's order: `i` divided by the threads of one unit. -/
def unitOf (g : Geometry) (l i : Nat) : Nat := i / g.unitThreads l

/-- **The level `l` of the geometry**; past the innermost, the default level (no extent, no
barriers). -/
def level (g : Geometry) (l : Nat) : Level := g.levels.getD l default

/-- **The index of level `l`'s first barrier** in the host's order: the barriers of the levels
outside it, each level's units times its barriers per unit. -/
def barBase (g : Geometry) (l : Nat) : Nat :=
  ((List.range l).map fun k => g.units k * (g.level k).bars).sum

/-- **The barriers the host creates**: those of every level. -/
def nbars (g : Geometry) : Nat := g.barBase g.levels.length

/-- **The host's index of barrier `j` of unit `u` of level `l`**: level `l`'s first barrier's, then
`u` units of `(g.level l).bars` barriers, then `j`. -/
def barIdx (g : Geometry) (l u j : Nat) : Nat := g.barBase l + u * (g.level l).bars + j

/-- **The pool id of barrier `j` of thread `i`'s unit of level `l`**: the host's child of that
index, when the host created nothing before its barriers. For `i < threads` and
`j < (level l).bars`; past them it names another unit's barrier, or another object. -/
def bar (g : Geometry) (l i j : Nat) : Tid := Tid.root.child (g.barIdx l (g.unitOf l i) j)

/-- **Thread `i`'s barriers**, every level's, outermost level first, each level's in order: the
barriers a thread leaves at its end (`exitDrop`). -/
def barsOf (g : Geometry) (i : Nat) : List Tid :=
  (List.range g.levels.length).flatMap fun l => (List.range (g.level l).bars).map (g.bar l i)

/-- **Thread `i`'s barriers among the ids the host recorded**: in `barsOf`'s order, entry
`barIdx l (unitOf l i) j` of `bars` for barrier `j` of its unit of level `l` (`default` past
`bars`, the host's own id `Tid.root`). A language reads them off the ids the launch hands each
thread; when the host created
nothing before its barriers, they are `barsOf`'s (`barsIn_range`). -/
def barsIn (g : Geometry) (bars : List Tid) (i : Nat) : List Tid :=
  (List.range g.levels.length).flatMap fun l =>
    (List.range (g.level l).bars).map fun j => bars.getD (g.barIdx l (g.unitOf l i) j) default

/-- **The index of level `l`'s first rendezvous** among the rendezvous the host creates: those of
the levels outside it, each level's units times its rendezvous per unit. -/
def rdvBase (g : Geometry) (l : Nat) : Nat :=
  ((List.range l).map fun k => g.units k * (g.level k).rdvs).sum

/-- **The rendezvous the host creates**: those of every level. -/
def nrdvs (g : Geometry) : Nat := g.rdvBase g.levels.length

/-- **The objects the host creates before its threads**: its barriers, then its rendezvous. -/
def nobjs (g : Geometry) : Nat := g.nbars + g.nrdvs

/-- **The host's index of rendezvous `j` of unit `u` of level `l`**: after every barrier, level
`l`'s first rendezvous's, then `u` units of `(g.level l).rdvs` rendezvous, then `j`. -/
def rdvIdx (g : Geometry) (l u j : Nat) : Nat := g.nbars + g.rdvBase l + u * (g.level l).rdvs + j

/-- **The pool id of rendezvous `j` of thread `i`'s unit of level `l`**: the host's child of that
index, when the host created nothing before its barriers. For `i < threads` and
`j < (level l).rdvs`; past them it names another unit's rendezvous, or a thread. -/
def rdv (g : Geometry) (l i j : Nat) : Tid := Tid.root.child (g.rdvIdx l (g.unitOf l i) j)

/-- **Thread `i`'s rendezvous**, every level's, outermost level first, each level's in order: the
rendezvous a thread quits at its end (`exitQuit`). -/
def rdvsOf (g : Geometry) (i : Nat) : List Tid :=
  (List.range g.levels.length).flatMap fun l => (List.range (g.level l).rdvs).map (g.rdv l i)

/-- **Thread `i`'s rendezvous among the ids the host recorded**, as `barsIn` reads its barriers: in
`rdvsOf`'s order, entry `rdvIdx l (unitOf l i) j` of `ids` for rendezvous `j` of its unit of level
`l` (`default`, the host's own id `Tid.root`, past `ids`). When the host created nothing before
its barriers, they are `rdvsOf`'s
(`rdvsIn_range`). -/
def rdvsIn (g : Geometry) (ids : List Tid) (i : Nat) : List Tid :=
  (List.range g.levels.length).flatMap fun l =>
    (List.range (g.level l).rdvs).map fun j => ids.getD (g.rdvIdx l (g.unitOf l i) j) default

/-- **The pool id of thread `i`**: the host's child after its barriers and rendezvous, when the
host created nothing before them. -/
def tidOf (g : Geometry) (i : Nat) : Tid := Tid.root.child (g.nobjs + i)

/-- **Thread `k` of thread `i`'s unit of level `l`**: the pool id (`tidOf`) of the unit's thread of
index `k` within it, so that a language names a unit's members, a rendezvous meeting's say, by
their indices. Thread `i` itself is the unit's thread `i % unitThreads l` (`memberTid_self`). For
`k < unitThreads l` it is one of the unit's `members` (`memberTid_mem_members`); past that, a
thread of the next unit, or past the grid. -/
def memberTid (g : Geometry) (l i k : Nat) : Tid := g.tidOf (g.unitOf l i * g.unitThreads l + k)

/-- **The threads of thread `i`'s unit of level `l`**, in index order (`memberTid`). -/
def members (g : Geometry) (l i : Nat) : List Tid :=
  (List.range (g.unitThreads l)).map (g.memberTid l i)

/-- **The place of a thread number**, as a pool graph numbers threads (`Tid.enc`): `pre` followed
by thread `i`'s place for the number of `g.tidOf i`, `i` a thread of the grid; `other` for any
other number (the host's, a barrier's, a rendezvous's, a thread the launch did not spawn). `pre`
is the language's coordinates outside the grid (a device, say). -/
def geo (g : Geometry) (pre other : List Nat) (n : Nat) : List Nat :=
  match Tid.dec n with
  | [k] =>
    if g.nobjs ≤ k ∧ k - g.nobjs < g.threads then pre ++ g.placeOf (k - g.nobjs) else other
  | _ => other

end Geometry

/-- **What the host passes to create one barrier** (`BarReq.new`): the members it expects, whether
it is strict, whether it keeps exit order. Neither flag has a default: the language chooses them
(`Level.strict`, `Level.exitOrd`). -/
structure BarNew where
  /-- The members the barrier expects. -/
  size : Nat
  /-- Whether the barrier is strict: when `true`, the arrivals of one phase must agree on their key
  (`Bar.strict`). -/
  strict : Bool
  /-- Whether the barrier keeps exit order: when `true`, a member's end is a fault while the
  phase has arrivals; when `false`, it counts as the member's arrival (`Bar.exitOrd`). -/
  exitOrd : Bool
  deriving DecidableEq, Repr, Inhabited

/-- **What the host passes to create one rendezvous** (`RdvReq.new`): whether it is strict, whether
it keeps exit order. Its members are named at each meeting, not at its creation. Neither flag has a
default: the language chooses them (`Level.rdvStrict`, `Level.rdvExitOrd`). -/
structure RdvNew where
  /-- Whether the rendezvous is strict: when `true`, two pending arrivals whose member lists share a
  thread that has not quit must agree on their key and members (`Rdv.strict`, `Rdv.clash`). -/
  strict : Bool
  /-- Whether the rendezvous keeps exit order: when `true`, an arrival whose member list names a
  thread that has quit, or a quit while an arrival pends at a meeting that lists the quitting
  thread, is a fault; when `false`, a quit counts as the member's arrival (`Rdv.exitOrd`). -/
  exitOrd : Bool
  deriving DecidableEq, Repr, Inhabited

namespace Geometry

/-- **The rendezvous the host creates after its barriers, in order**: level by level, outermost
first, unit by unit, then each unit's rendezvous, with its level's strictness and exit order. -/
def rdvPlan (g : Geometry) : List RdvNew :=
  (List.range g.levels.length).flatMap fun l =>
    List.replicate (g.units l * (g.level l).rdvs)
      { strict := (g.level l).rdvStrict, exitOrd := (g.level l).rdvExitOrd }

/-- **The barriers the host creates, in order**: level by level, outermost first, unit by unit,
then each unit's barriers, each expecting the threads of one unit of its level, with its level's
strictness and exit order. -/
def barPlan (g : Geometry) : List BarNew :=
  (List.range g.levels.length).flatMap fun l =>
    List.replicate (g.units l * (g.level l).bars)
      { size := g.unitThreads l, strict := (g.level l).strict, exitOrd := (g.level l).exitOrd }

/-- **Entry `l` of `f` in the concatenation of `f 0`, …, `f (n - 1)`**: entry `k` of `f l` sits
after the entries of `f 0`, …, `f (l - 1)`. -/
theorem getElem?_flatMap_range {α : Type} :
    ∀ (f : Nat → List α) (n l k : Nat), l < n → k < (f l).length →
      ((List.range n).flatMap f)[((List.range l).map fun j => (f j).length).sum + k]? = (f l)[k]?
  | f, n + 1, 0, k, _, hk => by
    rw [List.range_succ_eq_map, List.flatMap_cons]
    simp [List.getElem?_append_left hk]
  | f, n + 1, l + 1, k, hl, hk => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.range_succ_eq_map, List.map_cons,
      List.sum_cons, List.flatMap_map, List.map_map, Nat.add_assoc,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact getElem?_flatMap_range (fun j => f (j + 1)) n l k (by omega) hk

/-- **The host creates as many barriers as the geometry counts.** -/
theorem barPlan_length (g : Geometry) : g.barPlan.length = g.nbars := by
  simp [barPlan, nbars, barBase, List.length_flatMap]

/-- **The host creates as many rendezvous as the geometry counts.** -/
theorem rdvPlan_length (g : Geometry) : g.rdvPlan.length = g.nrdvs := by
  simp [rdvPlan, nrdvs, rdvBase, List.length_flatMap]

/-- **A geometry that declares no rendezvous has none to create**, and its threads follow its
barriers, as before rendezvous. -/
theorem rdvPlan_nil {g : Geometry} (h : ∀ l, (g.level l).rdvs = 0) :
    g.rdvPlan = [] ∧ g.nobjs = g.nbars := by
  have h0 : ∀ n, ((List.range n).map fun _ => (0 : Nat)).sum = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, ih]
  exact ⟨by simp [rdvPlan, h], by simp [nobjs, nrdvs, rdvBase, h, h0]⟩

/-- **Barrier `j` of unit `u` of level `l` is the plan's entry `barIdx l u j`**: it expects the
threads of one unit of level `l`, with the level's strictness and exit order. So, when the host has
created nothing before its barriers, the pool id `Geometry.bar l i j` names a barrier made for the
unit of level `l` that thread `i` is in. -/
theorem barPlan_barIdx (g : Geometry) {l u j : Nat} (hl : l < g.levels.length)
    (hu : u < g.units l) (hj : j < (g.level l).bars) :
    g.barPlan[g.barIdx l u j]? =
      some { size := g.unitThreads l, strict := (g.level l).strict,
             exitOrd := (g.level l).exitOrd } := by
  have hk : u * (g.level l).bars + j < g.units l * (g.level l).bars := by
    have := Nat.mul_le_mul_right (g.level l).bars (Nat.succ_le_of_lt hu)
    rw [Nat.succ_mul] at this
    omega
  have h := getElem?_flatMap_range (fun l => List.replicate (g.units l * (g.level l).bars)
    ({ size := g.unitThreads l, strict := (g.level l).strict,
       exitOrd := (g.level l).exitOrd } : BarNew)) g.levels.length l (u * (g.level l).bars + j) hl
    (by simpa using hk)
  simp only [List.length_replicate] at h
  rw [barPlan, barIdx, barBase, Nat.add_assoc, h, List.getElem?_replicate]
  simp [hk]

/-- **A place has one coordinate per level.** -/
theorem placeOf_length (g : Geometry) (i : Nat) : (g.placeOf i).length = g.levels.length := by
  unfold placeOf
  induction g.levels with
  | nil => rfl
  | cons lv ls ih => simp [placeIn, ih]

end Geometry

/-! ### The coordinates of a place -/

/-- **Coordinate `l` of a place under the levels `ls`**: `i` divided by the threads of one unit of
the level inside level `l`, modulo level `l`'s size. -/
theorem placeIn_getElem? : ∀ (ls : List Level) (i l : Nat), l < ls.length →
    (placeIn ls i)[l]? = some (i / below (ls.drop (l + 1)) % (ls.getD l default).size)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | lv :: ls, i, 0, _ => by simp [placeIn]
  | lv :: ls, i, l + 1, h => by
    simp only [placeIn, List.getElem?_cons_succ, List.drop_succ_cons, List.getD_cons_succ]
    exact placeIn_getElem? ls i l (by simpa using h)

namespace Geometry

/-- **Thread `i`'s coordinate at level `l`**, the index of its unit of level `l + 1` within its unit
of level `l` (at the innermost level, its own index in its unit): `i` divided by the threads of one
unit of level `l + 1`, modulo level `l`'s size. -/
theorem placeOf_getElem? (g : Geometry) (i : Nat) {l : Nat} (hl : l < g.levels.length) :
    (g.placeOf i)[l]? = some (i / g.unitThreads (l + 1) % (g.level l).size) :=
  placeIn_getElem? g.levels i l hl

/-- **Thread `i`'s coordinate at level `l`**, indexed: `placeOf_getElem?`. -/
theorem placeOf_getElem (g : Geometry) (i : Nat) {l : Nat} (hl : l < (g.placeOf i).length) :
    (g.placeOf i)[l] = i / g.unitThreads (l + 1) % (g.level l).size := by
  have h := g.placeOf_getElem? i (l := l) (by rwa [placeOf_length] at hl)
  rw [List.getElem?_eq_getElem hl] at h
  exact Option.some.inj h

/-- **Groups of threads, one level outside them**: in a grid of groups of `group.size` threads,
thread `n` of the grid is thread `n % group.size` of group `n / group.size`. -/
theorem placeOf_two {g : Geometry} {grid group : Level} (hg : g.levels = [grid, group]) {n : Nat}
    (hn : n < g.threads) : g.placeOf n = [n / group.size, n % group.size] := by
  have ht : g.threads = grid.size * group.size := by simp [threads, hg, below]
  rw [ht, Nat.mul_comm] at hn
  simp [placeOf, hg, placeIn, below, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn)]

end Geometry

/-- **A level of one dimension of extent `e` holds `e` units.** -/
@[simp] theorem Level.size_single (e b r : Nat) (st eo rst reo : Bool) :
    ({ ext := [e], bars := b, strict := st, exitOrd := eo, rdvs := r, rdvStrict := rst,
       rdvExitOrd := reo } : Level).size = e := by
  simp [Level.size]

/-- **One dimension**: a unit's index along it is its linear index modulo the extent. -/
@[simp] theorem Level.dims_single (e c : Nat) : Level.dims [e] c = [c % e] := rfl

/-! ### The units of a level and the barriers of the plan -/

/-- **The threads below levels split anywhere**: those below the outer part times those below the
inner part. -/
theorem below_append (a b : List Level) : below (a ++ b) = below a * below b := by
  induction a with
  | nil => simp [below]
  | cons lv ls ih =>
    show lv.size * below (ls ++ b) = lv.size * below ls * below b
    rw [ih, Nat.mul_assoc]

namespace Geometry

/-- **The grid's threads are the units of level `l` times the threads of one.** -/
theorem threads_eq (g : Geometry) (l : Nat) : g.threads = g.units l * g.unitThreads l := by
  rw [threads, units, unitThreads, ← below_append, List.take_append_drop]

/-- **A thread of the grid is in one of level `l`'s units.** -/
theorem unitOf_lt (g : Geometry) {l i : Nat} (hi : i < g.threads) : g.unitOf l i < g.units l := by
  rw [threads_eq g l, Nat.mul_comm] at hi
  exact Nat.div_lt_of_lt_mul hi

/-- **In a grid with a thread, every unit has threads.** -/
theorem unitThreads_pos (g : Geometry) (l : Nat) (h : 0 < g.threads) : 0 < g.unitThreads l :=
  Nat.pos_of_ne_zero fun h0 => by
    rw [threads_eq g l, h0, Nat.mul_zero] at h; exact absurd h (by decide)

/-- **Level `l`'s barriers follow those of the levels outside it**: its units times its barriers
per unit. -/
theorem barBase_succ (g : Geometry) (l : Nat) :
    g.barBase (l + 1) = g.barBase l + g.units l * (g.level l).bars := by
  simp [barBase, List.range_succ]

/-- The barriers of the outer levels come first. -/
theorem barBase_mono (g : Geometry) {l l' : Nat} (h : l ≤ l') : g.barBase l ≤ g.barBase l' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [barBase_succ]; omega

/-- **Barrier `j` of unit `u` of level `l` is among level `l`'s barriers.** -/
theorem barIdx_lt (g : Geometry) {l u j : Nat} (hu : u < g.units l) (hj : j < (g.level l).bars) :
    g.barIdx l u j < g.barBase (l + 1) := by
  have := Nat.mul_le_mul_right (g.level l).bars (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at this
  rw [barBase_succ, barIdx]
  omega

/-- **`barsIn_range` among more ids**: any first `n ≥ nbars` children of the host, its rendezvous
after its barriers say (`nobjs`), hold thread `i`'s barriers at the same entries. -/
theorem barsIn_range_of_le (g : Geometry) {i n : Nat} (hi : i < g.threads) (hn : g.nbars ≤ n) :
    g.barsIn ((List.range n).map Tid.root.child) i = g.barsOf i := by
  simp only [barsIn, barsOf, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun l hl =>
    List.map_congr_left fun j hj => ?_)
  rw [List.mem_range] at hl hj
  have hk : g.barIdx l (g.unitOf l i) j < n :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (g.barIdx_lt (g.unitOf_lt hi) hj) (g.barBase_mono hl))
      hn
  simp [List.getD_eq_getElem?_getD, hk, bar]

/-- **The host's first children, read per thread, are `barsOf`'s**: thread `i`'s barriers among
the ids `Tid.root.child k`, `k < nbars`, are `barsOf i`. For a thread of the grid only: past it,
`barIdx` leaves its level's barriers (another level's index, or `nbars` and beyond). -/
theorem barsIn_range (g : Geometry) {i : Nat} (hi : i < g.threads) :
    g.barsIn ((List.range g.nbars).map Tid.root.child) i = g.barsOf i :=
  g.barsIn_range_of_le hi (Nat.le_refl _)

/-- **Level `l`'s rendezvous follow those of the levels outside it**: its units times its
rendezvous per unit. -/
theorem rdvBase_succ (g : Geometry) (l : Nat) :
    g.rdvBase (l + 1) = g.rdvBase l + g.units l * (g.level l).rdvs := by
  simp [rdvBase, List.range_succ]

/-- `rdvBase` grows with the level. -/
theorem rdvBase_mono (g : Geometry) {l l' : Nat} (h : l ≤ l') : g.rdvBase l ≤ g.rdvBase l' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rdvBase_succ]; omega

/-- **Rendezvous `j` of unit `u` of level `l` is among level `l`'s rendezvous**, after every
barrier. -/
theorem rdvIdx_lt (g : Geometry) {l u j : Nat} (hu : u < g.units l) (hj : j < (g.level l).rdvs) :
    g.rdvIdx l u j < g.nbars + g.rdvBase (l + 1) := by
  have := Nat.mul_le_mul_right (g.level l).rdvs (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at this
  rw [rdvBase_succ]
  simp only [rdvIdx]
  omega

/-- **The host's first children, read per thread, are `rdvsOf`'s**: thread `i`'s rendezvous among
the ids `Tid.root.child k`, `k < nobjs` (the barriers, then the rendezvous), are `rdvsOf i`, as
`barsIn_range` reads its barriers. For a thread of the grid only. -/
theorem rdvsIn_range (g : Geometry) {i : Nat} (hi : i < g.threads) :
    g.rdvsIn ((List.range g.nobjs).map Tid.root.child) i = g.rdvsOf i := by
  simp only [rdvsIn, rdvsOf, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun l hl =>
    List.map_congr_left fun j hj => ?_)
  rw [List.mem_range] at hl hj
  have hk : g.rdvIdx l (g.unitOf l i) j < g.nobjs :=
    Nat.lt_of_lt_of_le (g.rdvIdx_lt (g.unitOf_lt hi) hj)
      (Nat.add_le_add_left (g.rdvBase_mono hl) _)
  simp [List.getD_eq_getElem?_getD, hk, rdv]

/-- **Thread `i` is its unit's thread `i % unitThreads l`.** -/
theorem memberTid_self (g : Geometry) (l i : Nat) :
    g.memberTid l i (i % g.unitThreads l) = g.tidOf i := by
  simp only [memberTid, unitOf]
  rw [Nat.div_add_mod']

/-- **Distinct threads have distinct ids.** -/
theorem tidOf_inj (g : Geometry) {i i' : Nat} (h : g.tidOf i = g.tidOf i') : i = i' := by
  simp only [tidOf, Tid.child_inj] at h
  omega

/-- **A unit has one member per thread**, distinct. -/
theorem members_nodup (g : Geometry) (l i : Nat) : (g.members l i).Nodup :=
  List.Pairwise.map (g.memberTid l i)
    (fun _ _ hne h => hne (by have := g.tidOf_inj h; omega)) List.nodup_range

/-- **A thread of the grid is among the members of its unit of every level.** -/
theorem tidOf_mem_members (g : Geometry) (l : Nat) {i : Nat} (hi : i < g.threads) :
    g.tidOf i ∈ g.members l i :=
  List.mem_map.2 ⟨i % g.unitThreads l,
    List.mem_range.2 (Nat.mod_lt _ (g.unitThreads_pos l (Nat.lt_of_le_of_lt (Nat.zero_le _) hi))),
    g.memberTid_self l i⟩

/-- **A barrier of the plan is one level's, one unit's, one index's**: `barIdx` is injective on
the barriers the geometry has. -/
theorem barIdx_inj (g : Geometry) {l u j l' u' j' : Nat} (hu : u < g.units l)
    (hj : j < (g.level l).bars) (hu' : u' < g.units l') (hj' : j' < (g.level l').bars)
    (h : g.barIdx l u j = g.barIdx l' u' j') : l = l' ∧ u = u' ∧ j = j' := by
  have hl : l = l' := by
    rcases Nat.lt_trichotomy l l' with hlt | heq | hgt
    · have := g.barIdx_lt hu hj
      have := g.barBase_mono (show l + 1 ≤ l' by omega)
      have : g.barBase l' ≤ g.barIdx l' u' j' := by simp only [barIdx]; omega
      omega
    · exact heq
    · have := g.barIdx_lt hu' hj'
      have := g.barBase_mono (show l' + 1 ≤ l by omega)
      have : g.barBase l ≤ g.barIdx l u j := by simp only [barIdx]; omega
      omega
  subst hl
  simp only [barIdx, Nat.add_assoc, Nat.add_left_cancel_iff] at h
  have hB : 0 < (g.level l).bars := by omega
  have hu2 := congrArg (· / (g.level l).bars) h
  have hj2 := congrArg (· % (g.level l).bars) h
  simp only [Nat.mul_comm u, Nat.mul_comm u', Nat.mul_add_div hB, Nat.mul_add_mod,
    Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at hu2 hj2
  omega

/-- **The barrier at the plan's entry `k`**: its level, its unit's index among that level's units,
and its index among its unit's barriers; `none` past the plan (`barAt_barIdx`, `barAt_some`). -/
def barAt (g : Geometry) (k : Nat) : Option (Nat × Nat × Nat) :=
  (List.range g.levels.length).findSome? fun l =>
    if g.barBase l ≤ k ∧ k < g.barBase (l + 1) then
      some (l, (k - g.barBase l) / (g.level l).bars, (k - g.barBase l) % (g.level l).bars)
    else none

/-- **What `barAt` finds is a barrier of the geometry**, at the plan's entry it was asked. -/
theorem barAt_some {g : Geometry} {k l u j : Nat} (h : g.barAt k = some (l, u, j)) :
    l < g.levels.length ∧ u < g.units l ∧ j < (g.level l).bars ∧ k = g.barIdx l u j := by
  obtain ⟨l', hl', hf⟩ := List.exists_of_findSome?_eq_some h
  split at hf
  · rename_i hk
    simp only [Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl, rfl⟩ := hf
    rw [barBase_succ] at hk
    have hd := Nat.div_add_mod (k - g.barBase l') (g.level l').bars
    have hB : 0 < (g.level l').bars :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hk; omega
    refine ⟨List.mem_range.1 hl', Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega),
      Nat.mod_lt _ hB, ?_⟩
    simp only [barIdx]
    rw [Nat.mul_comm] at hd
    omega
  · cases hf

/-- **Every entry of the plan is found.** -/
theorem barAt_exists {g : Geometry} {k : Nat} (hk : k < g.nbars) :
    ∃ l u j, g.barAt k = some (l, u, j) := by
  have hlev : ∀ n, k < g.barBase n →
      ∃ l, l < n ∧ g.barBase l ≤ k ∧ k < g.barBase (l + 1) := by
    intro n
    induction n with
    | zero => intro h; simp [barBase] at h
    | succ n ih =>
      intro h
      by_cases h' : k < g.barBase n
      · obtain ⟨l, hl, h1⟩ := ih h'; exact ⟨l, by omega, h1⟩
      · exact ⟨n, by omega, by omega, h⟩
  obtain ⟨l, hl, hb⟩ := hlev _ hk
  cases h : g.barAt k with
  | some t => exact ⟨t.1, t.2.1, t.2.2, rfl⟩
  | none =>
    rw [barAt, List.findSome?_eq_none_iff] at h
    have := h l (List.mem_range.2 hl)
    simp [hb] at this

/-- **`barAt` reads `barIdx` back.** -/
theorem barAt_barIdx (g : Geometry) {l u j : Nat} (hl : l < g.levels.length) (hu : u < g.units l)
    (hj : j < (g.level l).bars) : g.barAt (g.barIdx l u j) = some (l, u, j) := by
  obtain ⟨l', u', j', h⟩ := barAt_exists (g := g) (k := g.barIdx l u j)
    (Nat.lt_of_lt_of_le (g.barIdx_lt hu hj) (g.barBase_mono hl))
  obtain ⟨-, hu', hj', he⟩ := barAt_some h
  obtain ⟨rfl, rfl, rfl⟩ := g.barIdx_inj hu hj hu' hj' he
  exact h

/-- **Thread `i`'s slot of the plan's barrier `k`**: its index among the threads of its unit, when
`k` is a barrier of thread `i`'s unit of some level; `none` otherwise. So thread `i` holds slot
`i % unitThreads l` of every barrier of its unit of level `l` (`slot_barIdx`), and each slot of
each barrier is one thread's (`slot_inj`, `slot_all`). -/
def slot (g : Geometry) (i k : Nat) : Option Nat :=
  match g.barAt k with
  | some (l, u, _) => if g.unitOf l i = u then some (i % g.unitThreads l) else none
  | none => none

/-- **A thread's slot, unfolded**: a barrier of its unit of some level, its index in the unit. -/
theorem slot_eq_some {g : Geometry} {i k s : Nat} :
    g.slot i k = some s ↔
      ∃ l u j, g.barAt k = some (l, u, j) ∧ g.unitOf l i = u ∧ s = i % g.unitThreads l := by
  unfold slot
  constructor
  · intro h
    split at h
    · rename_i l u j hb
      split at h
      · cases h; exact ⟨l, u, j, hb, by assumption, rfl⟩
      · cases h
    · cases h
  · rintro ⟨l, u, j, hb, rfl, rfl⟩
    simp [hb]

/-- **Thread `i` holds slot `i % unitThreads l` of each barrier of its unit of level `l`.** -/
theorem slot_barIdx (g : Geometry) {l i j : Nat} (hl : l < g.levels.length) (hi : i < g.threads)
    (hj : j < (g.level l).bars) :
    g.slot i (g.barIdx l (g.unitOf l i) j) = some (i % g.unitThreads l) :=
  slot_eq_some.2 ⟨l, _, j, g.barAt_barIdx hl (g.unitOf_lt hi) hj, rfl, rfl⟩

/-- **No two threads hold one slot.** -/
theorem slot_inj (g : Geometry) {i i' k s : Nat} (h : g.slot i k = some s)
    (h' : g.slot i' k = some s) : i = i' := by
  obtain ⟨l, u, j, hb, hu, hs⟩ := slot_eq_some.1 h
  obtain ⟨l', u', j', hb', hu', hs'⟩ := slot_eq_some.1 h'
  rw [hb] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl, rfl⟩ := hb'
  have h1 := Nat.div_add_mod i (g.unitThreads l)
  have h2 := Nat.div_add_mod i' (g.unitThreads l)
  simp only [unitOf] at hu hu'
  rw [hu] at h1
  rw [hu'] at h2
  omega

/-- **Every slot of a barrier of the plan is a thread's**: slot `s` of barrier `j` of unit `u` of
level `l` is thread `u * unitThreads l + s`'s. -/
theorem slot_all (g : Geometry) {k l u j s : Nat} (hb : g.barAt k = some (l, u, j))
    (hs : s < g.unitThreads l) : ∃ i, i < g.threads ∧ g.slot i k = some s := by
  obtain ⟨-, hu, -, -⟩ := barAt_some hb
  have hT : 0 < g.unitThreads l := by omega
  refine ⟨u * g.unitThreads l + s, ?_, slot_eq_some.2 ⟨l, u, j, hb, ?_, ?_⟩⟩
  · have := Nat.mul_le_mul_right (g.unitThreads l) (Nat.succ_le_of_lt hu)
    rw [Nat.succ_mul] at this
    rw [threads_eq g l]
    omega
  · simp only [unitOf, Nat.mul_comm u, Nat.mul_add_div hT, Nat.div_eq_of_lt hs, Nat.add_zero]
  · simp only [Nat.mul_comm u, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

/-- **A thread's slots are of barriers of the plan, below their sizes.** -/
theorem slot_lt (g : Geometry) {i k s : Nat} (hpos : 0 < g.threads) (h : g.slot i k = some s) :
    ∃ l u j, g.barAt k = some (l, u, j) ∧ k < g.nbars ∧ s < g.unitThreads l := by
  obtain ⟨l, u, j, hb, -, rfl⟩ := slot_eq_some.1 h
  obtain ⟨hl, hu, hj, rfl⟩ := barAt_some hb
  exact ⟨l, u, j, hb, Nat.lt_of_lt_of_le (g.barIdx_lt hu hj) (g.barBase_mono hl),
    Nat.mod_lt _ (g.unitThreads_pos l hpos)⟩

end Geometry

end FVM.GpuKit
