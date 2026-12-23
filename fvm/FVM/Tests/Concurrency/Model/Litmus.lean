import FVM.Libraries.Concurrency.Model.Litmus
import FVM.Libraries.Concurrency.Model.SC

/-!
# Tests of `FVM.Libraries.Concurrency.Model.Litmus`

Two small programs under SC: message passing (`mpThr a b`, thread `0` writes `x := 1`, then
`y := 1`; thread `1` reads `y = a`, then `x = b`), and two writes to one location with a read
(`corThr`). A `#guard` per definition of the module, and an example per main theorem: SC allows
message passing's outcome `a = b = 1`, and forbids `a = 1, b = 0` when every read has a source
(under `anyValue` the read of `y` may have none and still read `1`), both decided; it allows the
read of `x := 1` with `x := 1` coherence-before `x := 2`, and forbids it with the writes the other
way.
-/

open FVM.Concurrency.Check (verdict Allowed allowed_of_verdict not_allowed_of_verdict)
open FVM.Concurrency.Check.Litmus (choose pairsOf bare valEqB readsOf rfOpts rfChoices wpairs coChoices coReqB judge judge_eq judgeAll verdictOf judge_true)

namespace FVM.Tests.Concurrency.Model.Litmus

open FVM.Concurrency Graph FVM.Concurrency.Check FVM.Concurrency.Check.Litmus

abbrev Lb := Lab Unit Nat Nat Empty

/-- Message passing, locations `x = 0` and `y = 1`: thread `0` writes `x := 1`, then `y := 1`;
thread `1` reads `y = a`, then `x = b`. No thread writes initial values. -/
def mpThr (a b : Nat) : List (List Lb) := [[.wr () 0 1, .wr () 1 1], [.rd () 1 a, .rd () 0 b]]

/-- Thread `0` writes `x := 1`, then `x := 2`; thread `1` reads `x = 1`. -/
def corThr : List (List Lb) := [[.wr () 0 1, .wr () 0 2], [.rd () 0 1]]

abbrev sc : Cat Unit Nat Nat Empty := SC.cat

-- The choices: one option per element, and pairs.
#guard choose [1, 2] (fun a => [a, a + 10]) == [[1, 2], [1, 12], [11, 2], [11, 12]]
#guard choose ([] : List Nat) (fun a => [a]) == [[]]
#guard pairsOf [0, 1, 2] == [(0, 1), (0, 2), (1, 2)]

-- Reads, their sources and the coherence choices.
#guard (bare (mpThr 1 1)).events == [⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩]
#guard readsOf (mpThr 1 1) == [⟨1, 0⟩, ⟨1, 1⟩]
#guard valEqB (mpThr 1 1) ⟨1, 0⟩ ⟨0, 1⟩ && !valEqB (mpThr 1 0) ⟨1, 1⟩ ⟨0, 0⟩
#guard rfOpts (mpThr 1 1) .anyValue ⟨1, 0⟩ == [none, some (⟨1, 0⟩, ⟨0, 1⟩)]
#guard rfOpts (mpThr 1 0) .forbidden ⟨1, 1⟩ == []
#guard rfChoices (mpThr 1 1) .forbidden == [[(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 0⟩)]]
#guard (rfChoices (mpThr 1 1) .anyValue).length == 4
#guard wpairs (mpThr 1 1) == [] && wpairs corThr == [(⟨0, 0⟩, ⟨0, 1⟩)]
#guard coChoices corThr == [[(⟨0, 0⟩, ⟨0, 1⟩)], [(⟨0, 1⟩, ⟨0, 0⟩)]]

-- Judgements and verdicts.
#guard coReqB [(⟨0, 0⟩, ⟨0, 1⟩)] [(⟨0, 0⟩, ⟨0, 1⟩)] && !coReqB [(⟨0, 1⟩, ⟨0, 0⟩)] [(⟨0, 0⟩, ⟨0, 1⟩)]
#guard judge (mpThr 1 1) .anyValue sc [] [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 0⟩)] [] == some true
#guard judge (mpThr 1 0) .anyValue sc [] [(⟨1, 0⟩, ⟨0, 1⟩)] [] == some false
#guard judgeAll (mpThr 1 1) .forbidden sc [] == [some true]
#guard verdictOf [] == some false && verdictOf [some false, some true, none] == some true
#guard verdictOf [some false, none, some true] == none
#guard verdict (mpThr 1 1) .anyValue sc [] == some true
#guard verdict (mpThr 1 0) .forbidden sc [] == some false
-- Under `anyValue` the read of `y` may have no source and still read `1`.
#guard verdict (mpThr 1 0) .anyValue sc [] == some true
#guard verdict corThr .forbidden sc [(⟨0, 0⟩, ⟨0, 1⟩)] == some true
#guard verdict corThr .forbidden sc [(⟨0, 1⟩, ⟨0, 0⟩)] == some false

example (rfL coL : List (Eid × Eid)) :
    judge corThr .forbidden sc [] rfL coL =
      if coReqB [] coL && wfB corThr rfL coL && valB (mkG corThr rfL coL) (bare corThr).events &&
          srcB (mkG corThr rfL coL) (bare corThr).events .forbidden then
        if okB (bare corThr) (mkG corThr rfL coL) (coOf coL) (bare corThr).events sc then
          some (sc.axs.all
            (holdsB (bare corThr) (mkG corThr rfL coL) (coOf coL) (bare corThr).events))
        else none
      else some false :=
  judge_eq _ _ _ _ _ _

/-- A choice judged consistent is a consistent graph. -/
example : sc.cons .anyValue (mkG (mpThr 1 1) [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 0⟩)] []) :=
  (judge_true (c := sc) (src := .anyValue) (coReq := []) (by decide +kernel)).2.2

/-- SC allows message passing's outcome `a = b = 1`, decided. -/
example : Allowed .anyValue sc (mpThr 1 1) [] := allowed_of_verdict (by decide +kernel)

/-- SC forbids message passing's outcome `a = 1, b = 0` when every read has a source, decided. -/
example : ¬ Allowed .forbidden sc (mpThr 1 0) [] := not_allowed_of_verdict (by decide +kernel)

/-- SC allows the read of `x := 1` with `x := 1` coherence-before `x := 2`. -/
example : Allowed .forbidden sc corThr [(⟨0, 0⟩, ⟨0, 1⟩)] := allowed_of_verdict (by decide +kernel)

/-- SC forbids it with `x := 2` coherence-before `x := 1`. -/
example : ¬ Allowed .forbidden sc corThr [(⟨0, 1⟩, ⟨0, 0⟩)] :=
  not_allowed_of_verdict (by decide +kernel)

end FVM.Tests.Concurrency.Model.Litmus
