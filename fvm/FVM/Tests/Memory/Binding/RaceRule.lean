import FVM.Libraries.Memory.Binding.RaceRule
import FVM.Tests.Memory.Binding.RaceVal
import FVM.Tests.Concurrency.Model.Cat

/-!
# Tests of `FVM.Libraries.Memory.Binding.RaceRule`: what a race does

Three graphs of the graph models' modes (`Mo`; `FVM.Tests.Concurrency.Model`), each with a thread
that spawns two more:

* **A plain race** (`GP`): thread `1` writes `x := 1` plainly, thread `2` reads `x` plainly with no
  source; and a read that joins two racing writers (`GJ`), racing though ordered after both writes,
  since the writes it may see race with each other (`racy_join`). Under the race rule of C11's shape
  (`RaceRule.raceVal`) the read is racing, as `Graph.RacyRead` says on RC11's happens-before
  (`racy_c11`, through the bridge); a rule with less order counts it too (`racy_anti`,
  `RacyReadR.anti`); under no races (`RaceRule.none`) nothing races and the model is unchanged
  (`not_racy_none`); a rule of C11's shape that makes every race undefined behaviour has a race
  error of kind `ub` (`raceErr_ub`), the race rule none (`no_raceErr_raceVal`).
* **Thread numbers in `together`** (`GNS` of the model tests: a relaxed read and a relaxed write of
  `x` in threads `1` and `2`, unordered): under C11's shape two atomic accesses act together, so
  they do not race (`gns_not_race_c11`); under a rule whose atomic accesses act together only
  within one thread (a one-thread scope, `single`), they race (`gns_race_single`).
* **Bookkeeping accesses** (`GB`): threads `1` and `2` write the pseudo-location `9` plainly,
  unordered. They race under the race rule (`gb_race`), and not once the rule exempts the accesses
  to `9` (`gb_not_race_exempt`, `RaceRule.exempt`).

**Flags** (`Cat.FlagErr`): the model tests' SC with a flag raised by a sourceless read
(`scFlag`): mapped to `unsupported`, `GNS` raises that error, from a prefix too; mapped to `none`,
nothing; `G0` raises none.
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.RaceRule

open FVM FVM.Memory FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model (Mo Thr Gr GNS nsThr GNS_wf G0 scFlag srcFlag GNS_raises G0_not_raises GNS_frNone)
open FVM.Concurrency.Check (mkG wfB wfB_iff evAt bget)
open _root_.FVM.Memory.Binding.RaceVal (hbRows hbOk hb_spec racyRead_of_check)

/-! ## Unordered events, decided -/

/-- **Two listed events RC11's happens-before orders neither way**, read off its rows. -/
theorem unordered_of_check {thr : Thr} {rfL coL : List (Eid × Eid)}
    {rs : RE Mo Nat Nat Empty} (hw : wfB thr rfL coL = true) (hok : hbOk thr rfL coL rs = true)
    {i j : Nat} (hi : i < (mkG thr rfL coL).events.length)
    (hj : j < (mkG thr rfL coL).events.length)
    (h1 : bget (hbRows thr rfL coL rs) i j = false)
    (h2 : bget (hbRows thr rfL coL rs) j i = false) :
    ¬ (RC11.hb rs).den (mkG thr rfL coL) (evAt (mkG thr rfL coL).events i)
        (evAt (mkG thr rfL coL).events j) ∧
      ¬ (RC11.hb rs).den (mkG thr rfL coL) (evAt (mkG thr rfL coL).events j)
        (evAt (mkG thr rfL coL).events i) :=
  ⟨fun h => (by rw [(hb_spec hw hok i j hi hj).mpr h] at h1; cases h1),
    fun h => (by rw [(hb_spec hw hok j i hj hi).mpr h] at h2; cases h2)⟩

/-- a racing read's label: it reads `7` -/
abbrev ok : Lab Mo Nat Nat Empty → Prop := Lab.ReadsVal 7

/-- the race rule of C11's shape, C++11 release sequence -/
abbrev rv : RaceRule Mo Nat Nat Empty := RaceRule.raceVal RC11.rs11 ok

/-- No two modes of `Mo` are apart, so their apartness is symmetric. -/
instance : ModeClass.ApartSymm Mo := .of_noApart fun _ _ => rfl

/-- It is symmetric and of C11's shape. -/
example : rv.Symm ∧ rv.C11 RC11.rs11 :=
  ⟨RaceRule.raceVal_symm _ _, RaceRule.raceVal_c11 _ _⟩

/-- A rule of C11's shape with a symmetric error is symmetric. -/
example : rv.Symm := (RaceRule.raceVal_c11 RC11.rs11 ok).symm fun _ _ => rfl

/-- So is no races. -/
example : (RaceRule.none : RaceRule Mo Nat Nat Empty).Symm := RaceRule.none_symm

/-- **The rule's two readings of a racing read**: its value is the instance's for the race rule,
the model's under no races. -/
example : rv.read = .inst (fun _ _ => ok) ∧ (RaceRule.none : RaceRule Mo Nat Nat Empty).read =
    .model := ⟨rfl, rfl⟩

/-! ## A plain race -/

/-- Thread `1` writes `x := 1` plainly; thread `2` reads `x = 0` plainly, with no source. -/
def pThr : Thr := [[.spawn 1, .spawn 2], [.wr .na 0 1], [.rd .na 0 0]]

abbrev GP : Gr := mkG pThr [] []

/-- **The read is racing under the race rule**: it is under RC11's happens-before
(`Graph.RacyRead`, decided), and the rule is of C11's shape. -/
theorem racy_c11 : GP.RacyReadR rv ⟨2, 0⟩ :=
  (RaceRule.raceVal_c11 _ _).racyReadR_iff.mpr
    (racyRead_of_check (thr := pThr) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Threads `1` and `2` write `x := 1` and `x := 2` plainly; thread `0` joins both, then reads
`x` plainly, with no source. -/
def jThr : Thr :=
  [[.spawn 1, .spawn 2, .join 1, .join 2, .rd .na 0 0], [.wr .na 0 1], [.wr .na 0 2]]

/-- the coherence of `jThr` -/
def jCo : List (Eid × Eid) := [(⟨1, 0⟩, ⟨2, 0⟩)]

abbrev GJ : Gr := mkG jThr [] jCo

/-- **A read ordered after both racing writes is racing**: the joins order each write before the
read, but the writes race with each other and the read may see either (`Graph.MaySee`). -/
theorem racy_join : GJ.RacyReadR rv ⟨0, 4⟩ :=
  (RaceRule.raceVal_c11 _ _).racyReadR_iff.mpr
    (racyRead_of_check (thr := jThr) (coL := jCo) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))

/-- **With less order it is racing too** (`RacyReadR.anti`): here no order at all. -/
theorem racy_anti : GP.RacyReadR { rv with hb := fun _ _ _ => False } ⟨2, 0⟩ :=
  RacyReadR.anti (r := rv) (r' := { rv with hb := fun _ _ _ => False }) (fun _ _ _ _ h => h)
    (fun _ _ h => False.elim h) racy_c11

/-- **Under no races nothing is racing**, and the model under the rule is the model. -/
theorem not_racy_none : ¬ GP.RacyReadR RaceRule.none ⟨2, 0⟩ ∧
    (SC.split .anyValue : SplitModel Mo Nat Nat Empty).underRule RaceRule.none =
      SC.split .anyValue :=
  ⟨fun ⟨_, _, _, _, _, h⟩ => not_raceR_none h, rfl⟩

/-- A racing read whose rule makes every race an error has a race error. -/
theorem raceErr_of_racy {G : Gr} {r : RaceRule Mo Nat Nat Empty} {rd : Eid} {k : ErrKind}
    (h : G.RacyReadR r rd) (he : ∀ l l', r.err l l' = some k) : G.RaceErr r k :=
  let ⟨_, a, b, _, _, hab⟩ := h
  let ⟨la, lb, ha, hb, _⟩ := hab.2.2.2.1
  ⟨a, b, la, lb, hab, ha, hb, he la lb⟩

/-- **Races as undefined behaviour**: C11's shape, the model's values, every race an error of kind
`ub`. Its races are the race rule's. -/
abbrev ubRule : RaceRule Mo Nat Nat Empty := RaceRule.c11 RC11.rs11 .model fun _ _ => some .ub

theorem raceErr_ub : GP.RaceErr ubRule .ub :=
  raceErr_of_racy (r := ubRule) racy_c11 fun _ _ => rfl

/-- **The race rule makes no race an error.** -/
theorem no_raceErr_raceVal (k : ErrKind) : ¬ GP.RaceErr rv k := not_raceErr fun _ _ => rfl

/-! ## Thread numbers in `together` -/

/-- **A one-thread scope**: the race rule, two atomic accesses acting together only when they are
of one thread. -/
abbrev single : RaceRule Mo Nat Nat Empty :=
  { rv with together := fun t l t' l' => decide (t = t') && rv.together t l t' l' }

/-- The read of thread `1` and the write of thread `2` of `GNS` are unordered. -/
theorem gns_unordered : ¬ (RC11.hb RC11.rs11).den GNS ⟨1, 0⟩ ⟨2, 0⟩ ∧
    ¬ (RC11.hb RC11.rs11).den GNS ⟨2, 0⟩ ⟨1, 0⟩ := by
  have h := unordered_of_check (thr := nsThr) (rfL := []) (coL := []) (rs := RC11.rs11)
    (i := 2) (j := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e2 : evAt GNS.events 2 = ⟨1, 0⟩ := by decide +kernel
  have e3 : evAt GNS.events 3 = ⟨2, 0⟩ := by decide +kernel
  rw [e2, e3] at h
  exact h

/-- **Under C11's shape two atomic accesses act together**: the relaxed read and write do not
race. -/
theorem gns_not_race_c11 : ¬ GNS.RaceR rv ⟨1, 0⟩ ⟨2, 0⟩ := by
  rintro ⟨-, -, -, ⟨la, lb, ha, hb, ht⟩, -⟩
  have ha' : GNS.lab ⟨1, 0⟩ = some (.rd .rlx 0 5) := by decide +kernel
  have hb' : GNS.lab ⟨2, 0⟩ = some (.wr .rlx 0 1) := by decide +kernel
  rw [ha] at ha'; cases ha'; rw [hb] at hb'; cases hb'
  cases ht

/-- **Under a one-thread scope they race**: different threads, unordered. -/
theorem gns_race_single : GNS.RaceR single ⟨1, 0⟩ ⟨2, 0⟩ :=
  ⟨by decide, ⟨0, rfl, rfl⟩, .inr ⟨_, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩, gns_unordered.1,
    gns_unordered.2⟩

/-! ## Bookkeeping accesses -/

/-- Threads `1` and `2` write the pseudo-location `9` plainly, `1`'s write first in coherence. -/
def bThr : Thr := [[.spawn 1, .spawn 2], [.wr .na 9 1], [.wr .na 9 2]]

/-- the coherence of `bThr` -/
def bCo : List (Eid × Eid) := [(⟨1, 0⟩, ⟨2, 0⟩)]

abbrev GB : Gr := mkG bThr [] bCo

/-- the bookkeeping accesses: those to `9` -/
def bk (l : Lab Mo Nat Nat Empty) : Bool := l.loc? == some 9

/-- **The two writes race under the race rule**: both plain, unordered. -/
theorem gb_race : GB.RaceR rv ⟨1, 0⟩ ⟨2, 0⟩ := by
  have h := unordered_of_check (thr := bThr) (rfL := []) (coL := bCo) (rs := RC11.rs11)
    (i := 2) (j := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e2 : evAt GB.events 2 = ⟨1, 0⟩ := by decide +kernel
  have e3 : evAt GB.events 3 = ⟨2, 0⟩ := by decide +kernel
  rw [e2, e3] at h
  exact ⟨by decide, ⟨9, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl⟩, h.1, h.2⟩

/-- **Exempted, they do not**: the rule that exempts the accesses to `9` makes them act
together. -/
theorem gb_not_race_exempt : ¬ GB.RaceR (rv.exempt bk) ⟨1, 0⟩ ⟨2, 0⟩ :=
  not_raceR_of_exempts (rv.exempt_exempts bk) ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩

/-- Exempting keeps the rule symmetric. -/
example : (rv.exempt bk).Symm := (RaceRule.raceVal_symm _ _).exempt bk

/-! ## Flags -/

/-- the flag of a sourceless read, mapped to `unsupported` -/
def fe (f : Flag Mo Nat Nat Empty) : Option ErrKind :=
  if f.name = "sourceless" then some .unsupported else none

/-- **`GNS` raises the flag, and so an error of kind `unsupported`.** -/
theorem gns_flagErr : scFlag.FlagErr fe GNS .unsupported := ⟨srcFlag, GNS_raises, rfl⟩

/-- **From a prefix too** (`Cat.FlagErr.of_restrict`): the prefix of `GNS` with one event per
thread raises it. -/
example : scFlag.FlagErr fe GNS .unsupported :=
  Cat.FlagErr.of_restrict (n := fun _ => 1) ⟨srcFlag, ⟨List.mem_singleton.mpr rfl,
    fun h => h ⟨1, 0⟩ ⟨2, 0⟩ ⟨by decide, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩⟩, rfl⟩

/-- **A flag mapped to `none` is only reported.** -/
example (k : ErrKind) : ¬ scFlag.FlagErr (fun _ => none) GNS k := fun ⟨_, _, h⟩ => nomatch h

/-- **`G0` raises none.** -/
example (k : ErrKind) : ¬ scFlag.FlagErr fe G0 k := fun ⟨f, ⟨hf, hr⟩, _⟩ => by
  rw [List.mem_singleton.mp hf] at hr
  exact G0_not_raises ⟨List.mem_singleton.mpr rfl, hr⟩

end FVM.Tests.Memory.Binding.RaceRule
