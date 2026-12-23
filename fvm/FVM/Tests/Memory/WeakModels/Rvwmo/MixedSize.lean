import FVM.Libraries.Concurrency.Model.NoTear
import FVM.Tests.Concurrency.Model.Check
import FVM.Tests.Memory.WeakModels.RvwmoSupport

/-!
# Tests of `FVM.Libraries.Memory.WeakModels.Rvwmo`: mixed sizes

RVWMO over whole accesses (`Rvwmo.catAcc`) against RVWMO per location (`Rvwmo.cat`) and no tearing,
on accesses of several cells. The shapes here are those of the validation
`FVM.Validations.Memory.WeakModels.MixedSize`, which compares their every state with herd7.

* **Modes** (`MMd`): an access or fence kind with its dependencies (`RvMd`), the access's group
  (`0` for none, `grp`), its extent in cells and the cell's position in it. Modes of different
  extents are apart (read only by `NoTearJ`). `W g x vs` writes the values `vs` to the cells
  `x, x + 1, …` as access `g`, one event per cell; `R g x vs` reads them.
* **Shapes** `ms1`–`ms5`, `ms7`, `ms4nf`: cells stand for the halves of a 32-bit word (`0` low, `1`
  high), a word access is two events, a half access one; thread `0` writes `0` to both cells, then
  spawns the others; every write has its own value per half (`0x1111`, `0x2222`, `0x3333`), so a
  read's value names its source. `states` lists the states a model allows: the word read and the
  final word, for each read value and each write that comes last at each cell. `accObs` lifts only
  RVWMO's communication edges, for the validation's comparison.
* **The theorems applied**: with no groups RVWMO over accesses is RVWMO (`cons_catAcc_of_none`, on
  `ms4G`); on `ms3G` the read access sees the word write's low half
  (`Rvwmo.sees_of_catAcc`); on `ms5G`'s whole read, its sources are one access
  (`Rvwmo.untorn_of_catAcc`).
* **Per location, RVWMO admits torn reads** (`ms1_perCell`, `ms4G_perCell`, `ms5_perCell`,
  `ms7G_perCell`): each forbidden over accesses (`ms1`'s states, `ms4G_not_acc`; `ms5` and `ms7`
  in the validation).
* **No tearing fails both ways**: with every access untorn it rejects `ms2G`, a word read whose
  halves come from two half writes, which RVWMO over accesses accepts (`ms2G_not_noTear`); it
  accepts `ms4G`, a word read that takes the new low half and misses the high half written before
  it behind a write-write fence, which RVWMO over accesses rejects (`ms4G_noTear`). Without the
  fence, the same reads-from and coherence are consistent over accesses (`ms4nfG_acc`), and no
  tearing accepts them too (`ms4nfG_noTear`): a check that reads labels, reads-from and coherence,
  but not program order or fences, cannot be exact.
  `NoTearJ`, with accesses of different extents apart, accepts `ms7G`, whose read takes the word
  write's low half and the high half that the word write overwrote (`ms7G_noTearJ`).
-/

open FVM.Memory.WeakModels

open FVM.Concurrency.Check (not_holds_of_check verdict Allowed allowed_of_verdict)

namespace FVM.Tests.Memory.WeakModels.Rvwmo.MixedSize

open FVM.Concurrency FVM.Concurrency.Graph FVM.Concurrency.RE FVM.Tests.Concurrency.Model
open FVM.Concurrency.Check
open FVM.Tests.Memory.WeakModels.Rvwmo

/-! ## Modes and threads -/

/-- a mode: an access or fence kind with its dependencies, the access's group, its extent in cells
and the cell's position in it -/
structure MMd where
  /-- the kind, the dependencies and the pairing, as RVWMO reads them -/
  rv : RvMd
  /-- the access's group, `0` for none -/
  g : Nat
  /-- the access's extent, in cells -/
  ext : Nat
  /-- the cell's position in its access -/
  pos : Nat
  deriving DecidableEq, Repr

/-- The kind's classification; modes of different extents are apart. -/
instance : ModeClass MMd where
  atomic m := ModeClass.atomic m.rv
  rel m := ModeClass.rel m.rv
  acq m := ModeClass.acq m.rv
  sc m := ModeClass.sc m.rv
  apart m m' := m.ext != m'.ext
  orders m := ModeClass.orders m.rv
  excl m := ModeClass.excl m.rv
  deps m := ModeClass.deps m.rv
  pair? m := ModeClass.pair? m.rv

/-- the access group of a mode -/
def grp (m : MMd) : Option Nat := if m.g = 0 then none else some m.g

abbrev L := Lab MMd Nat Nat Empty
abbrev Thr := List (List L)

/-- the mode of position `i` of an access of `n` cells, of group `g`, kind `k`, citing `deps` -/
def md (g n i : Nat) (k : RvK := .plain) (deps : List (DepKind × Nat) := []) : MMd :=
  ⟨⟨k, deps, none⟩, g, n, i⟩

/-- access `g` writes `vs` to the cells `x, x + 1, …`, one event per cell -/
def W (g x : Nat) (vs : List Nat) (k : RvK := .plain) (deps : List (DepKind × Nat) := []) :
    List L :=
  vs.mapIdx fun i v => .wr (md g vs.length i k deps) (x + i) v

/-- access `g` reads `vs` from the cells `x, x + 1, …`, one event per cell -/
def R (g x : Nat) (vs : List Nat) (k : RvK := .plain) (deps : List (DepKind × Nat) := []) :
    List L :=
  vs.mapIdx fun i v => .rd (md g vs.length i k deps) (x + i) v

/-- a fence of kind `k` -/
def F (k : RvK) : L := .fence (md 0 0 0 k)

/-- `fence w,w` -/
def fww : RvK := .fence false true false true
/-- `fence rw,rw` -/
def frwK : RvK := .fence true true true true

/-- thread `0`: `0` to the cells `0 … n-1`, with no group, then spawn threads `1..k` -/
def initN (n k : Nat) : List L :=
  (List.range n).map (fun x => .wr (md 0 1 0) x 0) ++ (List.range k).map (.spawn ·.succ)

#guard W 1 0 [1, 2] == [.wr (md 1 2 0) 0 1, .wr (md 1 2 1) 1 2]
#guard (md 0 0 0 fww : MMd).rv.k == .fence false true false true
#guard grp (md 0 1 0) == none && grp (md 3 2 1) == some 3

abbrev acc : Cat MMd Nat Nat Empty := Rvwmo.catAcc grp
abbrev perCell : Cat MMd Nat Nat Empty := Rvwmo.cat

/-! ## Shapes over the halves of a word -/

/-- MS1: one word write, one word read `(a, b)` -/
def ms1 (a b : Nat) : Thr := [initN 2 2, W 1 0 [0x1111, 0x2222], R 2 0 [a, b]]
/-- MS2: a half write to each half, one word read -/
def ms2 (a b : Nat) : Thr := [initN 2 3, W 1 0 [0x1111], W 2 1 [0x2222], R 3 0 [a, b]]
/-- MS3: a word write, a half write to the low half, one word read -/
def ms3 (a b : Nat) : Thr :=
  [initN 2 3, W 1 0 [0x3333, 0x3333], W 2 0 [0x1111], R 3 0 [a, b]]
/-- MS4: the high half, `fence w,w`, the low half; one word read -/
def ms4 (a b : Nat) : Thr :=
  [initN 2 2, W 1 1 [0x2222] ++ [F fww] ++ W 2 0 [0x1111], R 3 0 [a, b]]
/-- MS4 without its fence -/
def ms4nf (a b : Nat) : Thr := [initN 2 2, W 1 1 [0x2222] ++ W 2 0 [0x1111], R 3 0 [a, b]]
/-- MS5: two word writes, one word read -/
def ms5 (a b : Nat) : Thr :=
  [initN 2 3, W 1 0 [0x1111, 0x1111], W 2 0 [0x2222, 0x2222], R 3 0 [a, b]]
/-- MS7: a word write, a half write to the high half, one word read -/
def ms7 (a b : Nat) : Thr :=
  [initN 2 3, W 1 0 [0x3333, 0x3333], W 2 1 [0x1111], R 3 0 [a, b]]

/-! ## The states a model allows -/

/-- the coherence pairs that make `f` the last of the writes `ws` to its cell -/
def lastOf (ws : List (Eid × Nat)) (f : Eid × Nat) : List (Eid × Eid) :=
  (ws.filter (·.1 != f.1)).map (·.1, f.1)

/-- **The states of a shape that `c` allows**: the word read (`b` high, `a` low) and the final
word, for each value the read may take at each cell and each write that comes last at each cell.
`lo` and `hi` are the writes to each cell with their values, the initial one first. -/
def states (c : Cat MMd Nat Nat Empty) (thr : Nat → Nat → Thr) (lo hi : List (Eid × Nat)) :
    List (Nat × Nat) :=
  lo.flatMap fun (_, a) => hi.flatMap fun (_, b) => (lo.drop 1).flatMap fun fl =>
    (hi.drop 1).filterMap fun fh =>
      if verdict (thr a b) .forbidden c (lastOf lo fl ++ lastOf hi fh) = some true then
        some (a + 0x10000 * b, fl.2 + 0x10000 * fh.2)
      else none

/-- the same states, in any order -/
def sameStates (s t : List (Nat × Nat)) : Bool := s.all t.contains && t.all s.contains

/-! The writes to each cell of each shape, with their values, the initial one first. -/

def ms1lo : List (Eid × Nat) := [(⟨0, 0⟩, 0), (⟨1, 0⟩, 0x1111)]
def ms1hi : List (Eid × Nat) := [(⟨0, 1⟩, 0), (⟨1, 1⟩, 0x2222)]
def ms2lo : List (Eid × Nat) := [(⟨0, 0⟩, 0), (⟨1, 0⟩, 0x1111)]
def ms2hi : List (Eid × Nat) := [(⟨0, 1⟩, 0), (⟨2, 0⟩, 0x2222)]
def ms3lo : List (Eid × Nat) := [(⟨0, 0⟩, 0), (⟨1, 0⟩, 0x3333), (⟨2, 0⟩, 0x1111)]
def ms3hi : List (Eid × Nat) := [(⟨0, 1⟩, 0), (⟨1, 1⟩, 0x3333)]
def ms4lo : List (Eid × Nat) := [(⟨0, 0⟩, 0), (⟨1, 2⟩, 0x1111)]
def ms4hi : List (Eid × Nat) := [(⟨0, 1⟩, 0), (⟨1, 0⟩, 0x2222)]
def ms4nflo : List (Eid × Nat) := [(⟨0, 0⟩, 0), (⟨1, 1⟩, 0x1111)]
def ms5lo : List (Eid × Nat) := [(⟨0, 0⟩, 0), (⟨1, 0⟩, 0x1111), (⟨2, 0⟩, 0x2222)]
def ms5hi : List (Eid × Nat) := [(⟨0, 1⟩, 0), (⟨1, 1⟩, 0x1111), (⟨2, 1⟩, 0x2222)]
def ms7lo : List (Eid × Nat) := [(⟨0, 0⟩, 0), (⟨1, 0⟩, 0x3333)]
def ms7hi : List (Eid × Nat) := [(⟨0, 1⟩, 0), (⟨1, 1⟩, 0x3333), (⟨2, 0⟩, 0x1111)]

/-- **RVWMO with only its communication edges lifted over accesses**: coherence, external
reads-from and from-reads lifted, preserved program order kept per cell. -/
abbrev accObs : Cat MMd Nat Nat Empty where
  axs := [.acyclic Rvwmo.coh, .acyclic (union (liftAccess grp (union co (union rfe frAll)))
    Rvwmo.ppo), .empty (inter rmw (seq fre coe)), .irrefl atomicity]
  hb := plus (union Rvwmo.ppo rfe)

/-- Per location, RVWMO admits both torn reads of MS1; over accesses, neither. -/
theorem ms1_perCell : Allowed .forbidden perCell (ms1 0x1111 0) [] :=
  allowed_of_verdict (by decide +kernel)
#guard sameStates (states perCell ms1 ms1lo ms1hi)
  [(0, 0x22221111), (0x1111, 0x22221111), (0x22220000, 0x22221111), (0x22221111, 0x22221111)]
#guard sameStates (states acc ms1 ms1lo ms1hi) [(0, 0x22221111), (0x22221111, 0x22221111)]

/-- Per location, the read of MS5 takes one half from each word write. -/
theorem ms5_perCell : Allowed .forbidden perCell (ms5 0x2222 0x1111) [] :=
  allowed_of_verdict (by decide +kernel)

/-! ## Graphs: per location, over accesses, and no tearing -/

/-- MS2: the read takes its low half from one half write and its high half from the other -/
abbrev ms2G : Graph MMd Nat Nat Empty :=
  mkG (ms2 0x1111 0x2222) [(⟨3, 0⟩, ⟨1, 0⟩), (⟨3, 1⟩, ⟨2, 0⟩)] [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩)]

theorem ms2G_acc : acc.cons .forbidden ms2G := cons_of_check (by decide +kernel) (by decide +kernel)

/-- **No tearing rejects a graph that RVWMO over accesses accepts**: one untorn read, sources of
two untorn accesses. -/
theorem ms2G_not_noTear : ¬ ms2G.NoTear grp MMd.pos := fun h =>
  absurd (h ⟨3, 0⟩ ⟨3, 1⟩ (3, 3, 0) (1, 1, 0) (2, 2, 0) (by decide) (by decide) (by decide)
    (by decide)) (by decide)

/-- MS4: the read sees the later low half and misses the earlier high half -/
def ms4rf : List (Eid × Eid) := [(⟨2, 0⟩, ⟨1, 2⟩), (⟨2, 1⟩, ⟨0, 1⟩)]
abbrev ms4G : Graph MMd Nat Nat Empty :=
  mkG (ms4 0x1111 0) ms4rf [(⟨0, 0⟩, ⟨1, 2⟩), (⟨0, 1⟩, ⟨1, 0⟩)]

theorem ms4G_wf : ms4G.Wf := wfB_iff.mp (by decide +kernel)
theorem ms4G_perCell : perCell.cons .forbidden ms4G :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem ms4G_not_acc : ¬ acc.cons .forbidden ms4G := fun h =>
  not_holds_of_check (ax := .acyclic (liftAccess grp Rvwmo.main)) (by decide +kernel)
    (by decide +kernel) (h.2.2 _ (.tail _ (.head _)))

/-- **With no groups, RVWMO over accesses is RVWMO**: on `ms4G`, it then accepts the graph. -/
example : (Rvwmo.catAcc (fun _ : MMd => (none : Option Nat))).cons .forbidden ms4G :=
  (Rvwmo.cons_catAcc_of_none ms4G_wf (fun _ => rfl) _).mpr ms4G_perCell

/-- No tearing on a graph from lists, when every read of `rfL` reads from a write of no untorn
access or of the access `h`, checked on `rfL`. -/
theorem noTear_of_rfL {thr : Thr} {rfL coL : List (Eid × Eid)} {h : Nat × Nat × Int}
    (hc : rfL.all (fun p => ((mkG thr rfL coL).srcAcc grp MMd.pos p.1).all (· == h)) = true) :
    (mkG thr rfL coL).NoTear grp MMd.pos := by
  have key : ∀ e g, (mkG thr rfL coL).srcAcc grp MMd.pos e = some g → g = h := by
    intro e g he
    cases hrf : (mkG thr rfL coL).rf e with
    | none => simp [Graph.srcAcc, hrf] at he
    | some v =>
      have := List.all_eq_true.mp hc _ (FVM.Concurrency.Graph.mem_of_rfOf hrf)
      simpa [he] using this
  exact fun e e' _ g g' _ _ hs hs' => (key e g hs).trans (key e' g' hs').symm

/-- **No tearing accepts a graph that RVWMO over accesses rejects**: one source is the initial
write, of no group. -/
theorem ms4G_noTear : ms4G.NoTear grp MMd.pos := noTear_of_rfL (h := (2, 1, 2)) (by decide)

/-- MS4 without its fence: the same reads-from and coherence (thread `1`'s low half is its
second event) -/
abbrev ms4nfG : Graph MMd Nat Nat Empty :=
  mkG (ms4nf 0x1111 0) [(⟨2, 0⟩, ⟨1, 1⟩), (⟨2, 1⟩, ⟨0, 1⟩)] [(⟨0, 0⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩)]

/-- **Without the fence, the graph is consistent over accesses**, and no tearing accepts it too. -/
theorem ms4nfG_acc : acc.cons .forbidden ms4nfG :=
  cons_of_check (by decide +kernel) (by decide +kernel)
theorem ms4nfG_noTear : ms4nfG.NoTear grp MMd.pos := noTear_of_rfL (h := (2, 1, 1)) (by decide)

/-- MS7: the read takes the word write's low half and the half write's high half, which the word
write overwrote -/
def ms7rf : List (Eid × Eid) := [(⟨3, 0⟩, ⟨1, 0⟩), (⟨3, 1⟩, ⟨2, 0⟩)]
abbrev ms7G : Graph MMd Nat Nat Empty :=
  mkG (ms7 0x3333 0x1111) ms7rf
    [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨2, 0⟩), (⟨2, 0⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

theorem ms7G_perCell : perCell.cons .forbidden ms7G :=
  cons_of_check (by decide +kernel) (by decide +kernel)

/-- **No tearing among joint sources (extents apart) accepts a graph that RVWMO over accesses
rejects**: the only joint source of the read is the word write, the half write being apart. -/
theorem ms7G_noTearJ : ms7G.NoTearJ grp MMd.pos := by
  have key : ∀ e h, ms7G.jsrc grp MMd.pos e = some h → h = (1, 1, 0) := by
    intro e h he
    cases hrf : ms7G.rf e with
    | none => simp [Graph.jsrc, hrf] at he
    | some v =>
      have hm : (e, v) ∈ ms7rf := FVM.Concurrency.Graph.mem_of_rfOf hrf
      simp only [ms7rf, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : ms7G.jsrc grp MMd.pos ⟨3, 0⟩ = some (1, 1, 0) := by decide
        rw [h1] at he; exact (Option.some.inj he).symm
      · have h2 : ms7G.jsrc grp MMd.pos ⟨3, 1⟩ = none := by decide
        rw [h2] at he; cases he
  exact fun e e' _ h h' _ _ hs hs' => (key e h hs).trans (key e' h' hs').symm

/-! ## Single-copy atomicity applied -/

/-- MS3: the read takes the half write's low half and the word write's high half, the half write
coherence-after the word write -/
abbrev ms3G : Graph MMd Nat Nat Empty :=
  mkG (ms3 0x1111 0x3333) [(⟨3, 0⟩, ⟨2, 0⟩), (⟨3, 1⟩, ⟨1, 1⟩)]
    [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨2, 0⟩), (⟨1, 0⟩, ⟨2, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩)]

theorem ms3G_wf : ms3G.Wf := wfB_iff.mp (by decide +kernel)
theorem ms3G_acc : acc.cons .forbidden ms3G := cons_of_check (by decide +kernel) (by decide +kernel)

/-- The read's high half reads the word write (thread `1`), so its low half sees the word write's
low half: here through the half write, coherence-after it. -/
example : ms3G.Sees ⟨3, 0⟩ ⟨1, 0⟩ :=
  Rvwmo.sees_of_catAcc (x := ⟨3, 0⟩) (y := ⟨3, 1⟩) (w' := ⟨1, 1⟩) ms3G_wf ms3G_acc
    (den_optSame.mpr (.inr (den_sameAccess.mpr ⟨_, _, rfl, rfl, rfl, 3, rfl, rfl⟩))) rfl
    (by decide) (den_optSame.mpr (.inr (den_sameAccess.mpr ⟨_, _, rfl, rfl, rfl, 1, rfl, rfl⟩)))
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨0, rfl, rfl⟩

/-- MS5: the read takes both halves from the second word write, coherence-after the first -/
abbrev ms5G : Graph MMd Nat Nat Empty :=
  mkG (ms5 0x2222 0x2222) [(⟨3, 0⟩, ⟨2, 0⟩), (⟨3, 1⟩, ⟨2, 1⟩)]
    [(⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 0⟩, ⟨2, 0⟩), (⟨1, 0⟩, ⟨2, 0⟩), (⟨0, 1⟩, ⟨1, 1⟩),
      (⟨0, 1⟩, ⟨2, 1⟩), (⟨1, 1⟩, ⟨2, 1⟩)]

theorem ms5G_wf : ms5G.Wf := wfB_iff.mp (by decide +kernel)
theorem ms5G_acc : acc.cons .forbidden ms5G := cons_of_check (by decide +kernel) (by decide +kernel)

/-- Its two sources are one access. -/
example : (opt (sameAccess grp) : RE MMd Nat Nat Empty).den ms5G ⟨2, 0⟩ ⟨2, 1⟩ :=
  Rvwmo.untorn_of_catAcc (x := ⟨3, 0⟩) (y := ⟨3, 1⟩) (w₁' := ⟨2, 1⟩) (w₂' := ⟨2, 0⟩) ms5G_wf
    ms5G_acc (den_optSame.mpr (.inr (den_sameAccess.mpr ⟨_, _, rfl, rfl, rfl, 3, rfl, rfl⟩)))
    rfl rfl (by decide) (by decide)
    (den_optSame.mpr (.inr (den_sameAccess.mpr ⟨_, _, rfl, rfl, rfl, 2, rfl, rfl⟩)))
    (den_optSame.mpr (.inr (den_sameAccess.mpr ⟨_, _, rfl, rfl, rfl, 2, rfl, rfl⟩)))
    ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ ⟨1, rfl, rfl⟩ ⟨0, rfl, rfl⟩

end FVM.Tests.Memory.WeakModels.Rvwmo.MixedSize
