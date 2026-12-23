import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef

/-! # D-0018: `!tbaa` (DIFFERENCES.md)

Program `differences/D-0018.ll`, with the target lines `ll_def` requires; the rest is
unchanged (comments dropped). Form: whole program, as D-0001.

- LLVM2Lean's side is proved, in two parts, because LLVM2Lean judges alias metadata beside the
  run (`IR/AliasMd/Judge.lean`, the default `exact` run, llvm2lean `Interp.lean:286-300`):
  (1) the run itself, at `Orc.zero`, returns `i32 9` (`IR.runAt`, through the fuelled driver and
  `Exec.runAt_of_done`, `decide +kernel`); (2) the alias judgement of `@main`'s call (`AAOkAt`, at
  the exact configuration, with the module's table `prog.aa`) fails: a reachable state has
  violations, all `noalias` pairs (the `int` and `short` tags, on the bytes of the `alloca`;
  c46feed:7595-7600). The walk of the judgement is evaluated in the kernel.
- What is proved is "the judgement fails (UB or pending unsupported)", not the tier. At v0.3.1 a
  `noalias` pair is UB (`AATier.ub`, llvm2lean IR/AliasMd/Tiers.lean:43-55) when a tagged load
  reads a byte whose last write is a tagged store, or when it is between two loads or stores
  (`AACls.ubPair`, R26), so this program's store/store pair is UB; a pair with a call's access is
  pending unsupported (:62). The UB tier is **executable evidence only**: `llvm2lean-run` reports
  `tbaa: an access (tag !8) to byte 0…` at v0.3.1 (`tbaa: a load (tag !5) …` at an earlier commit), and
  `#eval (runExactP SemCfg.exact prog prog.aa (Exec.callSetup prog mainFn []) Orc.zero 1000).2.2.cur.cls.ub?.isSome`
  gives `true` (`decide +kernel` does not reduce it, because of the HashMap index).
- Vellvm's side is proved by symbolic execution of `TopLevel.interpreter`: `obs_D0018` (`Equiv/Sim/Examples/D0018.lean`).
-/

namespace Equiv.Differences.D0018
open LLVM2Lean FVM LLVM2Lean.IR

ll_def prog "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @f(ptr %p, ptr %q) noinline {
  store i32 1, ptr %p, align 4, !tbaa !5
  store i16 9, ptr %q, align 2, !tbaa !8
  %v = load i32, ptr %p, align 4, !tbaa !5
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32, align 4
  %r = call i32 @f(ptr %a, ptr %a)
  ret i32 %r
}
!3 = !{!\"omnipotent char\", !4, i64 0}
!4 = !{!\"Simple C/C++ TBAA\"}
!5 = !{!6, !6, i64 0}
!6 = !{!\"int\", !3, i64 0}
!7 = !{!\"short\", !3, i64 0}
!8 = !{!7, !7, i64 0}
"

-- The control (rule 6): `@f` on two distinct `alloca`s.
ll_def progControl "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @f(ptr %p, ptr %q) noinline {
  store i32 1, ptr %p, align 4, !tbaa !5
  store i16 9, ptr %q, align 2, !tbaa !8
  %v = load i32, ptr %p, align 4, !tbaa !5
  ret i32 %v
}
define i32 @main() {
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  %r = call i32 @f(ptr %a, ptr %b)
  ret i32 %r
}
!3 = !{!\"omnipotent char\", !4, i64 0}
!4 = !{!\"Simple C/C++ TBAA\"}
!5 = !{!6, !6, i64 0}
!6 = !{!\"int\", !3, i64 0}
!7 = !{!\"short\", !3, i64 0}
!8 = !{!7, !7, i64 0}
"

/-- `@main` is function 1. -/
abbrev mainFn : FnId := 1

/-- The returned value of a finished run of the fuelled driver, if it returned. -/
def retOf : Exec.Halt Event MCfg MEnd × Unit → Option Val
  | (.done _ (.ok (.ret v), _), _) => some v
  | _ => none

/-- Whether a finished run of the fuelled driver ended in UB. -/
def isUB : Exec.Halt Event MCfg MEnd × Unit → Bool
  | (.done _ (.error (.ub _), _), _) => true
  | _ => false

theorem retOf_some {r : Exec.Halt Event MCfg MEnd × Unit} {v : Val} (h : retOf r = some v) :
    ∃ out s, r = (.done out (.ok (.ret v), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok rr =>
      cases rr with
      | ret w => simp only [retOf, Option.some.injEq] at h; subst h; exact ⟨out, s, rfl⟩
      | _ => simp [retOf] at h
    | error _ => simp [retOf] at h
  | _ => simp [retOf] at h

theorem isUB_true {r : Exec.Halt Event MCfg MEnd × Unit} (h : isUB r = true) :
    ∃ out why s, r = (.done out (.error (.ub why), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok _ => simp [isUB] at h
    | error o =>
      cases o with
      | ub why => exact ⟨out, why, s, rfl⟩
      | _ => simp [isUB] at h
  | _ => simp [isUB] at h

set_option maxRecDepth 100000

/-- The run of `prog`, evaluated in the kernel: without the judgement, it returns `i32 9`. -/
theorem prog_run : retOf (Exec.run {} prog (Exec.callSetup prog mainFn []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 9)) := by decide +kernel

/-- **LLVM2Lean, the run**: at the entry point the run returns `i32 9`. -/
theorem D0018_llvm2lean_run :
    ∃ evs s, runAt {} prog mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 9))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some prog_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} prog mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-! ## The alias judgement -/

/-- The run is the main thread's. -/
local instance : Who := Who.main

/-- The call `@main()`. -/
def mainCall : CallTarget := { code := .fn mainFn, args := [] }

/-- The start of the judged run (the module has no globals, so the initial state is `St.init`). -/
abbrev x0 : MCfg := (.call mainCall [], St.init)

/-- The judgement's walk: up to `n` completed machine steps from `(x, h)`, folding each step's
record as `AAReach` does. -/
def walk (T : AATable) : Nat → MCfg → AAState → MCfg × AAState
  | 0, x, h => (x, h)
  | n + 1, x, h =>
    match SemM.machineStep (sem SemCfg.exact prog) Orc.zero x with
    | (_, .inl x') => walk T n x' (h.step T (AARec.of T prog Orc.zero x))
    | (_, .inr _) => (x, h)

/-- The walk stays among the reachable pairs. -/
theorem walk_reach (T : AATable) : ∀ (n : Nat) (x : MCfg) (h : AAState),
    AAReach SemCfg.exact prog T Orc.zero x0 {} x h →
    AAReach SemCfg.exact prog T Orc.zero x0 {} (walk T n x h).1 (walk T n x h).2
  | 0, _, _, hr => hr
  | n + 1, x, h, hr => by
    unfold walk
    split
    · next es x' heq => exact walk_reach T n _ _ (.step hr heq)
    · exact hr

/-- Whether a violation is a `noalias` pair (UB or pending unsupported, by Tiers.lean:43-68). -/
def isNoaliasPair (v : AAViol) : Bool :=
  match v.what with
  | .pair _ _ _ _ .noalias => true
  | _ => false

/-- The walk's violations, evaluated in the kernel: there are some, and all are `noalias` pairs. -/
theorem walk_viol : let vs := (walk prog.aa 1000 x0 {}).2.viol
    vs.isEmpty = false ∧ vs.all isNoaliasPair = true := by decide +kernel

/-- **LLVM2Lean, the judgement**: the alias judgement of `@main()` fails, by `noalias` pairs
(the tier, UB, is executable evidence only; see the module doc). -/
theorem D0018_llvm2lean_aa : ¬ AAOkAt SemCfg.exact prog prog.aa mainCall St.init {} :=
  not_aaOk_of_reach (walk_reach prog.aa 1000 x0 {} .start) (by
    intro h; have := walk_viol.1; simp only [h] at this; simp at this)

/-! ## The control -/

/-- The run of `progControl`, evaluated in the kernel: it returns `i32 1`. -/
theorem progControl_run : retOf (Exec.run {} progControl (Exec.callSetup progControl mainFn [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 1)) := by decide +kernel

/-- **LLVM2Lean**, the control's run: `i32 1` at the entry point. -/
theorem D0018_llvm2lean_control :
    ∃ evs s, runAt {} progControl mainFn [] Orc.zero = .ret evs (.ok (.ret (.int 32 (.val 1))), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some progControl_run
  exact ⟨out.toList, s, Exec.runAt_of_done {} progControl mainFn [] Orc.zero _ 1000 () () out _ hr⟩

/-- The judgement's walk on `progControl` (the same walk as `walk`, on the control). -/
def walkC (T : AATable) : Nat → MCfg → AAState → MCfg × AAState
  | 0, x, h => (x, h)
  | n + 1, x, h =>
    match SemM.machineStep (sem SemCfg.exact progControl) Orc.zero x with
    | (_, .inl x') => walkC T n x' (h.step T (AARec.of T progControl Orc.zero x))
    | (_, .inr _) => (x, h)

/-- The control's walk, evaluated in the kernel, records no violation (on the two distinct
`alloca`s the tags never meet). This is the walk only: `AAOkAt` on the control is not claimed. -/
theorem walkC_viol : (walkC progControl.aa 1000 x0 {}).2.viol.isEmpty = true := by decide +kernel

end Equiv.Differences.D0018
