import LLVM2Lean

/-! # Extraction lemmas for the whole-program statements of the entries

The form of D0001.lean: a run of the fuelled driver `Exec.run` from `Exec.callSetup`, at a
fixed oracle, is evaluated in the kernel through a `Bool`/`Option` test (`decide +kernel`), and
`Exec.runAt_of_done` carries a finished run to the entry point `IR.runAt`. The tests are kept small
so that the elaborator never unfolds the run; the lemmas below turn a test's answer back into the
shape of the run.
-/

namespace Equiv.Differences.MemKit
open LLVM2Lean FVM LLVM2Lean.IR

/-- The returned value of a finished run of the fuelled driver, if it returned. -/
def retOf : Exec.Halt Event MCfg MEnd × Unit → Option Val
  | (.done _ (.ok (.ret v), _), _) => some v
  | _ => none

/-- The rule a finished run of the fuelled driver violated, if it ended in UB. -/
def ubOf : Exec.Halt Event MCfg MEnd × Unit → Option String
  | (.done _ (.error (.ub why), _), _) => some why
  | _ => none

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

theorem ubOf_some {r : Exec.Halt Event MCfg MEnd × Unit} {why : String} (h : ubOf r = some why) :
    ∃ out s, r = (.done out (.error (.ub why), s), ()) := by
  obtain ⟨h1, ⟨⟩⟩ := r
  cases h1 with
  | done out y =>
    obtain ⟨e, s⟩ := y
    cases e with
    | ok _ => simp [ubOf] at h
    | error o =>
      cases o with
      | ub w => simp only [ubOf, Option.some.injEq] at h; subst h; exact ⟨out, s, rfl⟩
      | _ => simp [ubOf] at h
  | _ => simp [ubOf] at h

/-- A run that returns `v` within its fuel is `runAt`'s return of `v`. -/
theorem runAt_ret {m : Module} {f : FnId} {args : List Val} {o : Orc} {fuel : Nat} {v : Val}
    (h : retOf (Exec.run {} m (Exec.callSetup m f args) o (fun _ _ _ => ()) fuel ()) = some v) :
    ∃ evs s, runAt {} m f args o = .ret evs (.ok (.ret v), s) := by
  obtain ⟨out, s, hr⟩ := retOf_some h
  exact ⟨out.toList, s, Exec.runAt_of_done {} m f args o _ fuel () () out _ hr⟩

/-- A run that ends in UB `why` within its fuel is `runAt`'s UB `why`. -/
theorem runAt_ub {m : Module} {f : FnId} {args : List Val} {o : Orc} {fuel : Nat} {why : String}
    (h : ubOf (Exec.run {} m (Exec.callSetup m f args) o (fun _ _ _ => ()) fuel ()) = some why) :
    ∃ evs s, runAt {} m f args o = .ret evs (.error (.ub why), s) := by
  obtain ⟨out, s, hr⟩ := ubOf_some h
  exact ⟨out.toList, s, Exec.runAt_of_done {} m f args o _ fuel () () out _ hr⟩

/-- The arguments of `int main(int, char**)` in the statements: `argc = 1`, `argv` null (the
programs read neither). -/
def argsI32 : List Val := [.int 32 (.val 1), .ptr (.val Ptr.null)]

/-- The same for `main(i64, ptr)` (Vellvm's test memcasts.ll). -/
def argsI64 : List Val := [.int 64 (.val 1), .ptr (.val Ptr.null)]

end Equiv.Differences.MemKit
