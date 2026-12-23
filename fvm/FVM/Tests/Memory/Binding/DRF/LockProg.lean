import FVM.Libraries.Memory.Binding.DRF.LockRule
import FVM.Tests.Memory.Binding.DRF.LockOut

/-!
# Tests of `DRF.LockProg` and `DRF.LockRule`: the order transfers from SC executions

The program of `peek` (`FVM.Tests.Memory.Binding.DRF.LockOut`): thread `1` writes `z := 1` (SC),
then takes `m` (an acquire update of the lock word, which does not release); thread `2` reads `m`
with acquire, then reads `z` (SC). Its RC11 execution `peek` (thread `2` sees `m` taken and `z = 0`)
is RC11-consistent, race-free, in the fragment of locks, and not ordered (`peek_not_ord`). Every
read of the program acquires, so it is receptive at no read (`peekProg`: P2 holds vacuously); its
runs are closed under closed prefixes (P1).

* **DRF-SC with locks for programs** (`drf_sc_lockProg`) then says that some SC execution of the
  program has a conflict (`peek_prog_conflict`): the prefix of `peek` without the read of `z`
  (`peekPre_witness`), found by the prefix route, not by re-choosing coherence.
* **Under the race rule** (`drf_sc_lockRuleA`): `peek` has no racing read, so the rule is RC11,
  and some SC execution of the program under the rule has a conflict (`peek_rule_conflictA`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

namespace FVM.Tests.Memory.Binding.DRF.LockProg

open FVM FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels
open FVM.Concurrency.Check
open FVM.Tests.Memory.Binding.DRF

/-- **The label functions of `peek`'s program**: thread `0` initialises `z` and `m` and spawns;
thread `1` writes `z := 1` (SC) and takes `m`; thread `2` reads `m` (acquire) and `z` (SC), any
values. -/
def peekRuns (F : Eid → Option L) : Prop :=
  ∀ e l, F e = some l →
    (e = ⟨0, 0⟩ ∧ l = .wr .na 2 0) ∨ (e = ⟨0, 1⟩ ∧ l = .wr .na 3 0) ∨
      (e = ⟨0, 2⟩ ∧ l = .spawn 1) ∨ (e = ⟨0, 3⟩ ∧ l = .spawn 2) ∨
      (e = ⟨1, 0⟩ ∧ l = .wr .sc 2 1) ∨ (e = ⟨1, 1⟩ ∧ l = .upd .acq 3 0 1) ∨
      (e = ⟨2, 0⟩ ∧ ∃ v, l = .rd .acq 3 v) ∨ (e = ⟨2, 1⟩ ∧ ∃ v, l = .rd .sc 2 v)

/-- **`peek`'s program**: closed under closed prefixes, and receptive at no read, since each of its
reads acquires. -/
def peekProg : LockProg Mo Nat Nat Empty where
  runs := peekRuns
  closed _ _ hr _ _ := fun e l hl => hr e l (lab_of_restrict hl).2
  recv L m l hL hm _ _ hR hna := by
    exfalso
    rcases hL m l hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
      ⟨-, v, rfl⟩ | ⟨-, v, rfl⟩ <;> cases hR <;> cases hna

theorem peek_runs : peekRuns peek.lab := by
  rintro ⟨t, k⟩ l hl
  rcases t with _ | _ | _ | t <;> rcases k with _ | _ | _ | _ | k <;>
    simp [Graph.lab, mkG, zmThr, initW] at hl <;> subst hl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, 1, rfl⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, 0, rfl⟩))))))

theorem peek_wf : peek.Wf := wfB_iff.mp (by decide +kernel)

/-- `peek` is in the fragment of locks with no gate read. -/
theorem peek_lock' : peek.LockSync ordM (fun _ => False) := by
  have : (· ∈ ([] : List Eid)) = fun _ => False := funext fun _ => by simp
  rw [← this]; exact peek_lock

theorem peek_not_ord' : ¬ peek.OrdFree RC11.rs11 ordM (fun _ => False) := by
  have : (· ∈ ([] : List Eid)) = fun _ => False := funext fun _ => by simp
  rw [← this]; exact peek_not_ord

/-- **Some SC execution of `peek`'s program has a conflict** (`drf_sc_lockProg`): `peek` is an
RC11 execution of it in the fragment that is not ordered. -/
theorem peek_prog_conflict : ¬ peekProg.ScLockFree RC11.rs11 ordM .forbidden := fun hdrf =>
  peek_not_ord' (drf_sc_lockProg peekProg rs11_lock hdrf peek_runs peek_wf peek_rc11
    peek_lock').1.ordFree

/-- **The same with conflicts of either kind counted** (`drf_sc_lockProgA`, in the general fragment
of locks). -/
theorem peek_prog_conflictA : ¬ peekProg.ScLockFreeA RC11.rs11 ordM .forbidden := fun hdrf =>
  peek_not_ord' (drf_sc_lockProgA peekProg rs11_lock hdrf peek_runs peek_wf peek_rc11
    peek_lock'.toLockModes).1.ordFree

/-- **Some SC execution of `peek`'s program under the race rule has a conflict of either kind**
(`drf_sc_lockRuleA`): `peek` has no race, so RC11 under the rule accepts it; no apart-freedom of
the program's SC executions is assumed. -/
theorem peek_rule_conflictA (ok : L → Prop) :
    ¬ peekProg.ScRuleLockFreeA ((SC.cat : Cat Mo Nat Nat Empty).cons .forbidden) RC11.rs11 ordM
      ok := fun hdrf =>
  have hno := peek_free.not_racyRead_of (Graph.apartFree_of (fun _ _ => rfl) _)
  peek_not_ord' (drf_sc_lockRuleA peekProg rs11_lock hdrf peek_runs peek_wf
    ((raceValOk_iff (Cat.readsEvents _ _) peek_wf hno).mpr peek_rc11) peek_lock'.toLockModes
    hno).1.ordFree

end FVM.Tests.Memory.Binding.DRF.LockProg
