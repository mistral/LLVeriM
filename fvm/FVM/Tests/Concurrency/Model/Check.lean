import FVM.Libraries.Concurrency.Model.Check
import FVM.Libraries.Concurrency.Model.Litmus
import FVM.Libraries.Concurrency.Model.SC

/-!
# Tests of `FVM.Libraries.Concurrency.Model.Check`

* **The checker on small graphs** (`FVM.Tests.Concurrency.Model.Check`): message passing with its
  SC outcome (`mp`) and its weak outcome (`mpWeak`, whose read of `x` has no source), and a read
  that a later write in coherence follows (`cor`). A `#guard` per definition of the module, and an
  example per main theorem: SC accepts the first graph and rejects the second, both decided, and
  one axiom holds on the first and fails on the second (`holds_of_check`, `not_holds_of_check`).
* **Former names** (`FVM.Tests.Concurrency.Model`): the checks of one axiom (`holds_of_check`,
  `not_holds_of_check`), now `Model.Check`'s, and the litmus verdicts (`verdict`, `Allowed`,
  `allowed_of_verdict`, `not_allowed_of_verdict` and the enumeration and judgement of
  `FVM.Concurrency.Check.Litmus`), now `Model.Litmus`'s, exported here under the names they had in
  this module, for the tests that use them.
-/

namespace FVM.Tests.Concurrency.Model.Check

open FVM.Concurrency Graph FVM.Concurrency.Check

/-! ## The checker on small graphs -/

abbrev Lb := Lab Unit Nat Nat Empty

/-- Message passing, locations `x = 0` and `y = 1`: thread `0` writes `x := 1`, then `y := 1`;
thread `1` reads `y = a`, then `x = b`. No thread writes initial values. -/
def mpThr (a b : Nat) : List (List Lb) := [[.wr () 0 1, .wr () 1 1], [.rd () 1 a, .rd () 0 b]]

/-- The SC outcome: both reads take thread `0`'s writes. -/
abbrev mp : Graph Unit Nat Nat Empty := mkG (mpThr 1 1) [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 0⟩)] []

/-- The weak outcome: the read of `y` takes `y := 1`; the read of `x` has no source, and reads `0`.
-/
abbrev mpWeak : Graph Unit Nat Nat Empty := mkG (mpThr 1 0) [(⟨1, 0⟩, ⟨0, 1⟩)] []

/-- Thread `0` writes `x := 1`, then `x := 2`; thread `1` reads `x = 1`. -/
def corThr : List (List Lb) := [[.wr () 0 1, .wr () 0 2], [.rd () 0 1]]

/-- The read takes `x := 1`, which coherence puts before `x := 2`. -/
abbrev cor : Graph Unit Nat Nat Empty := mkG corThr [(⟨1, 0⟩, ⟨0, 0⟩)] [(⟨0, 0⟩, ⟨0, 1⟩)]

abbrev sc : Cat Unit Nat Nat Empty := SC.cat

-- Rows of bits: `0 → 1 → 2 → 3` is `[2, 4, 8, 0]`.
#guard bits 3 (fun j => j != 1) == 5
#guard bmat 2 (fun i j => decide (i < j)) == [2, 0]
#guard bget [2, 0] 0 1 && !bget [2, 0] 1 0
#guard anyBelow 3 (· == 2) && !anyBelow 2 (· == 2)
#guard allBelow 3 (· < 3) && !allBelow 4 (· < 3)
#guard row [2, 0] 0 == 2 && row [2, 0] 5 == 0
#guard rows 3 (· * 2) == [0, 2, 4]
#guard orRows 5 [1, 2, 4] == 5
#guard bor 2 [1, 0] [2, 0] == [3, 0]
#guard band 2 [3, 1] [2, 1] == [2, 1]
#guard bseq [2, 4, 8, 0] [2, 4, 8, 0] == [4, 8, 0, 0]
#guard bsq [2, 4, 8, 0] == [6, 12, 8, 0]
#guard biter 2 bsq [2, 4, 8, 0] == [14, 12, 8, 0]
#guard bclo 4 [2, 4, 8, 0] == [14, 12, 8, 0]
#guard bclosed [14, 12, 8, 0] [2, 4, 8, 0] && !bclosed [2, 4, 8, 0] [2, 4, 8, 0]
example : IR 2 [2, 0] 0 1 := ⟨by decide, by decide, rfl⟩
example : ¬ IR 2 [2, 0] 1 0 := fun h => absurd h.2.2 (by decide)

-- The relations of a graph, decided.
#guard evAt mp.events 2 == ⟨1, 0⟩ && evAt mp.events 9 == ⟨0, 0⟩
#guard labB mp (fun _ la _ lb => la.isW && lb.isR) ⟨0, 1⟩ ⟨1, 0⟩
#guard isRB mp ⟨1, 0⟩ && !isRB mp ⟨0, 0⟩
#guard isWB mp ⟨0, 0⟩ && !isWB mp ⟨1, 0⟩
#guard sameLocB mp ⟨0, 0⟩ ⟨1, 1⟩ && !sameLocB mp ⟨0, 0⟩ ⟨1, 0⟩
#guard eidB ⟨1, 0⟩ ⟨1, 0⟩ && !eidB ⟨1, 0⟩ ⟨0, 1⟩
#guard rfB mp ⟨0, 1⟩ ⟨1, 0⟩ && !rfB mp ⟨0, 0⟩ ⟨1, 0⟩
#guard frB cor (coOf [(⟨0, 0⟩, ⟨0, 1⟩)]) ⟨1, 0⟩ ⟨0, 1⟩ && !frB cor (coOf []) ⟨1, 0⟩ ⟨0, 1⟩
#guard frNoneB mpWeak mpWeak ⟨1, 1⟩ ⟨0, 0⟩ && !frNoneB mp mp ⟨1, 1⟩ ⟨0, 0⟩
#guard !noCo ⟨0, 0⟩ ⟨0, 1⟩

-- The rows of expressions: program order within thread `0`, and reads-from.
#guard bget (ev mp mp (coOf []) mp.events (RE.po : RE Unit Nat Nat Empty)) 0 1
#guard !bget (ev mp mp (coOf []) mp.events (RE.po : RE Unit Nat Nat Empty)) 0 2
#guard bget (ev mp mp (coOf []) mp.events (.rf : RE Unit Nat Nat Empty)) 1 2
#guard evOk mp mp (coOf []) mp.events (.plus .rf : RE Unit Nat Nat Empty)
#guard statB (RE.po : RE Unit Nat Nat Empty) && !statB (.rf : RE Unit Nat Nat Empty)
#guard evB mp mp (coOf []) mp.events SC.ord ==
  (ev mp mp (coOf []) mp.events SC.ord, evOk mp mp (coOf []) mp.events SC.ord)
#guard evS mp mp (coOf []) mp.events SC.ord ==
  (ev mp mp (coOf []) mp.events SC.ord, evOk mp mp (coOf []) mp.events SC.ord)

-- Axioms and consistency: SC accepts `mp` and rejects `mpWeak`, by its acyclic axiom.
#guard holdsB mp mp (coOf []) mp.events (.acyclic SC.ord)
#guard !holdsB mpWeak mpWeak (coOf []) mpWeak.events (.acyclic SC.ord)
#guard axOk mp mp (coOf []) mp.events (.acyclic SC.ord)
#guard axS mpWeak mpWeak (coOf []) mpWeak.events (.acyclic SC.ord) == (false, true)
#guard valB mp mp.events && !valB (mkG (mpThr 2 1) [(⟨1, 0⟩, ⟨0, 1⟩)] []) mp.events
#guard srcB mpWeak mpWeak.events .anyValue && !srcB mpWeak mpWeak.events .forbidden
#guard okB mp mp (coOf []) mp.events sc
#guard consB mp mp (coOf []) mp.events .anyValue sc
#guard !consB mpWeak mpWeak (coOf []) mpWeak.events .anyValue sc
#guard checkB mp mp (coOf []) mp.events .anyValue sc
#guard !checkB mpWeak mpWeak (coOf []) mpWeak.events .anyValue sc

-- Graphs from lists.
#guard (mpThr 1 1 == mp.thr) && mp.rf ⟨1, 0⟩ == some ⟨0, 1⟩ && mp.rf ⟨0, 0⟩ == none
#guard coOf [(⟨0, 0⟩, ⟨0, 1⟩)] ⟨0, 0⟩ ⟨0, 1⟩ && !coOf [(⟨0, 0⟩, ⟨0, 1⟩)] ⟨0, 1⟩ ⟨0, 0⟩
#guard wfB (mpThr 1 1) [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 0⟩)] []
#guard !wfB (mpThr 1 1) [(⟨1, 0⟩, ⟨1, 1⟩)] []
#guard wfB corThr [(⟨1, 0⟩, ⟨0, 0⟩)] [(⟨0, 0⟩, ⟨0, 1⟩)] && !wfB corThr [(⟨1, 0⟩, ⟨0, 0⟩)] []

theorem mp_wf : mp.Wf := wfB_iff.mp (by decide +kernel)
theorem mpWeak_wf : mpWeak.Wf := wfB_iff.mp (by decide +kernel)

example : mp.co ⟨0, 0⟩ ⟨0, 1⟩ ↔ False := by
  rw [← coOf_iff]; decide

example : cor.co ⟨0, 0⟩ ⟨0, 1⟩ := (coOf_iff _ _).mp (by decide)

/-- The rows of program order are its denotation: `ev_spec` on `mp`. -/
example : (RE.po : RE Unit Nat Nat Empty).den mp (evAt mp.events 0) (evAt mp.events 1) :=
  (ev_spec rfl mp_wf (coOf_iff (rfL := [(⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨0, 0⟩)]))
    (fun e he => (mem_events e).mpr he) RE.po (by decide +kernel) 0 1 (by decide) (by decide)).mp
    (by decide +kernel)

example : evS mp mp (coOf []) mp.events SC.ord =
    (ev mp mp (coOf []) mp.events SC.ord, evOk mp mp (coOf []) mp.events SC.ord) :=
  evS_eq _

example : checkB mp mp (coOf []) mp.events .anyValue sc =
    (okB mp mp (coOf []) mp.events sc && consB mp mp (coOf []) mp.events .anyValue sc) :=
  checkB_eq _ _ _ _ _ _

/-- SC accepts the SC outcome, decided. -/
example : sc.cons .anyValue mp := cons_of_check (by decide +kernel) (by decide +kernel)

/-- SC rejects the weak outcome, decided: the decision is exact (`consB_iff`). -/
example : ¬ sc.cons .anyValue mpWeak := fun h =>
  absurd ((consB_iff rfl mpWeak_wf (coOf_iff (rfL := [(⟨1, 0⟩, ⟨0, 1⟩)]))
    (fun e he => (mem_events e).mpr he) (by decide +kernel)).mpr h) (by decide +kernel)

/-- SC rejects the weak outcome, from its closure checks and its failed consistency check. -/
example : ¬ sc.cons .anyValue mpWeak :=
  not_cons_of_check (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The same, from both checks as one pair. -/
example : ¬ sc.cons .anyValue mpWeak :=
  not_cons_of_checkPair (by decide +kernel) (by decide +kernel)

/-- SC's acyclic axiom holds on the SC outcome, decided. -/
example : (Ax.acyclic SC.ord : Ax Unit Nat Nat Empty).holds mp :=
  holds_of_check (by decide +kernel) (by decide +kernel)

/-- SC's acyclic axiom fails on the weak outcome, decided. -/
example : ¬ (Ax.acyclic SC.ord : Ax Unit Nat Nat Empty).holds mpWeak :=
  not_holds_of_check (by decide +kernel) (by decide +kernel)

end FVM.Tests.Concurrency.Model.Check
