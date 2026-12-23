import Equiv.Whole.LibCallLawExamples

/-!
# The positive half of route C's `declFix` contrast

Follow-up to `LibCallLawExamples.declFix_needed`. There, on `puts.ll`'s
real post-`initModule` state at the zero oracle, `@main`'s entry segment run raw at the bottom
approximant `X := bot` (`GlueF1.entryL`) diverges at the `@puts` call. Here the same segment under
`declFix` (`GlueF4.entryL4`, which answers declarations by `Module.call`) at the same `X := bot`
returns from `@main` with output exactly `hi\n` (kernel evaluation). Together, `declFix_contrast`
shows on one real segment that `declFix` is what makes the run clause hold at `X := bot`.

Standard axioms only.
-/

namespace Equiv.Whole.LibCallLawDeclFix

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole.ExamplesRunF4 Equiv.Whole.GlueF4
open Equiv.Whole.LibCallLawExamples

/-- `declFix` with a declaration's `Module.call` unfolded once: the callee's frame set-up, then one
step of its frame loop (`callBig_unfold`, `iter_unfold`). The kernel cannot unfold the
`partial_fixpoint` `callBig`, but a library call's frame step (`envStep`) ends the call at once,
so this form evaluates. -/
def declFixU (m : Module) (X : CallTarget → M Ret) (c : CallTarget) : M Ret :=
  haveI : Who := Who.main
  match c.code with
  | .decl _ => (sem {} m).init c >>= fun fr =>
      bigStep (sem {} m) (callBig (sem {} m)) fr >>=
        kont (iter (bigStep (sem {} m) (callBig (sem {} m))))
  | _ => X c

/-- `declFixU` is `declFix`. -/
theorem declFix_eq_U (m : Module) (X : CallTarget → M Ret) : declFix m X = declFixU m X := by
  funext c
  obtain ⟨code, vs, tys, site⟩ := c
  cases code with
  | decl d =>
    show (haveI : Who := Who.main; Module.call {} m _) = _
    simp only [declFixU, Module.call]
    rw [callBig_unfold]
    congr 1; funext fr; rw [iter_unfold]
  | _ => rfl

set_option maxRecDepth 100000 in
/-- **The `declFix` run at the bottom approximant returns**: from `puts.ll`'s post-`initModule`
state, `@main`'s entry segment run under `declFix F4_putsM bot` (`GlueF4.entryL4`) returns from
the function (`.ok (.inr r)`) with events exactly `[out 1 "hi\n"]` (kernel evaluation, through
`declFix_eq_U`). The fuel `n` only sets `SegL.fuel`, not `.run`, so the check covers every `n`. -/
theorem entryL4_bot_ret {s1 : St}
    (hi : (haveI : Who := Who.main;
      (initModule F4_putsM : M Unit).run Orc.zero { mem := Mem.empty } = .ret [] (.ok (), s1)))
    (n : Nat) :
    ∃ r s2, (entryL4 F4_putsM Orc.zero 0 F4_putsM.funcs[0] [] s1 n).run (fun _ => SemM.bot) =
      .ret [Event.out 1 [104, 105, 10]] (.ok (.inr r), s2) := by
  have h : (haveI : Who := Who.main;
      match (initModule F4_putsM : M Unit).run Orc.zero { mem := Mem.empty } with
      | .ret [] (.ok (), s1) =>
        (match Equiv.Whole.GlueF1.blockL F4_putsM Orc.zero 0 F4_putsM.funcs[0]
            (0, (([] : List Val).toArray)) (enterSt {} 0 (F4_putsM.funcs[0].attrs.meet {}) s1)
            (declFixU F4_putsM (fun _ => SemM.bot)) with
         | .ret l (.ok (.inr _), _) => decide (l = [Event.out 1 [104, 105, 10]])
         | _ => false)
      | _ => false) = true := by decide +kernel
  rw [hi] at h
  simp only at h
  split at h
  · rename_i l r s2 heq
    simp only [decide_eq_true_eq] at h
    subst h
    refine ⟨r, s2, ?_⟩
    show Equiv.Whole.GlueF1.blockL _ _ _ _ _ _ (declFix F4_putsM _) = _
    rw [declFix_eq_U]
    exact heq
  · cases h

/-- **Route C's contrast on one real segment**: on `puts.ll`'s real post-`initModule` state at the
zero oracle, at the bottom approximant `X := bot` and every fuel `n`, `@main`'s entry segment run
raw (`GlueF1.entryL`) diverges, while the same segment under `declFix` (`GlueF4.entryL4`) returns
with output `hi\n`. -/
theorem declFix_contrast : ∃ s1 : St, (haveI : Who := Who.main;
    (initModule F4_putsM : M Unit).run Orc.zero { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
    ∀ n, (∃ l, (Equiv.Whole.GlueF1.entryL F4_putsM Orc.zero 0 F4_putsM.funcs[0] [] s1 n).run
        (fun _ => SemM.bot) = .div l) ∧
      (∃ r s2, (entryL4 F4_putsM Orc.zero 0 F4_putsM.funcs[0] [] s1 n).run (fun _ => SemM.bot) =
        .ret [Event.out 1 [104, 105, 10]] (.ok (.inr r), s2)) := by
  obtain ⟨s1, hi⟩ := init_puts_o0
  exact ⟨s1, hi, fun n => ⟨entryL_bot_div hi n, entryL4_bot_ret hi n⟩⟩

end Equiv.Whole.LibCallLawDeclFix
