import FVM.Tests.Memory.Binding.DRF.Program

/-!
# Tests of `FVM.Libraries.Memory.Binding.DRF.Receptive`: which reads a program makes receptive

A straight-line program (`slProg`) takes any value at every read, atomic ones included, since an
instruction that reads names no value (`slProg_receptive`). By default a program makes only its
plain reads receptive (`slProg_rcv`); `slProgAll` makes every read receptive, its law on plain
reads discharged by the field's default proof. DRF-SC applies to it as to `slProg`
(`sbW_not_rc11_all`), and the default class follows from the wider one (`Receptive.mono`).
-/

open FVM.Memory.Binding FVM.Memory.WeakModels

open _root_.FVM.Memory.Binding.DRF (scSync_of_check)

namespace FVM.Tests.Memory.Binding.DRF.Receptive

open FVM.Concurrency Graph
open FVM.Tests.Concurrency.Model FVM.Tests.Memory.WeakModels FVM.Tests.Memory.Binding.DRF
open FVM.Concurrency.Check

/-- **Every read of a straight-line program is receptive.** -/
theorem slProg_receptive (code : List (List Ins)) :
    Receptive (slProg code).runs fun l => l.isR = true := by
  intro L m l hL hlm _ _ hR _ v
  have h := hL m l hlm
  cases hi : insAt code m with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    cases i with
    | rd md x =>
      cases l with
      | rd md' x' v' =>
        simp only [Option.any_some, Ins.gives, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨.rd md' x' v, ⟨rfl, rfl, rfl⟩, fun e l' he => ?_⟩
        by_cases hem : e = m
        · subst hem; simp only [↓reduceIte, Option.some.injEq] at he; subst he
          simp [hi, Ins.gives]
        · simp only [hem, ↓reduceIte] at he; exact hL e l' he
      | _ => simp [Ins.gives] at h
    | wr md x v' =>
      simp only [Option.any_some, Ins.gives, beq_iff_eq] at h
      subst h; cases hR

/-- **A straight-line program receptive at every read**: `rcv` selects every read; the law that
plain reads are among them is the field's default proof. -/
def slProgAll (code : List (List Ins)) : GraphProg Mo Nat Nat Empty where
  runs := (slProg code).runs
  closed := (slProg code).closed
  rcv l := l.isR = true
  recv := slProg_receptive code

/-- By default only plain reads are receptive: an SC read is not. -/
theorem slProg_rcv : ¬ (slProg sbCode).rcv (.rd .sc 0 0) := fun h => nomatch h

example : (slProg sbCode).rcv (.rd .na 0 0) := rfl

/-- every read of `slProgAll` is receptive, an SC one included -/
example : (slProgAll sbCode).rcv (.rd .sc 0 0) := rfl

/-- the default class from the wider one -/
example : Receptive (slProg sbCode).runs (slProg sbCode).rcv :=
  (slProg_receptive sbCode).mono fun _ hR _ => hR

/-- **DRF-SC for the program receptive at every read**: the weak store buffering outcome is
RC11-inconsistent, as for `slProg` (`sbW_not_rc11`). -/
theorem sbW_not_rc11_all : ¬ rc11.cons .anyValue sbWG := fun hc =>
  (not_cons_of_checkPair (c := sc) (src := .anyValue) (by decide +kernel) (by decide +kernel))
    (drf_sc11 (slProgAll sbCode) sb_drf (runs_of_check (by decide +kernel))
      (wfB_iff.mp (by decide +kernel)) hc (scSync_of_check (by decide +kernel))).2

end FVM.Tests.Memory.Binding.DRF.Receptive
