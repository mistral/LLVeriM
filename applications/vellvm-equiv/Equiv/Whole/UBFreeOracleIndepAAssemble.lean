import Equiv.Whole.UBFreeOracleIndepBM4
import Equiv.Whole.UBFreeOracleIndepARoute
import Equiv.Whole.FnF4PtrLocalProofExamples

/-!
# Oracle independence (A), step (d): the assembly

`ubfreeL_of_zero_of` proves `UBFreeOracleIndep.ubfreeL_of_zero_stmt` (no
`NoDynAlloc`) from one named hypothesis, `RunMAStmt`: the machine run of `sem {} m` from `main`'s
call, after the set-up, at a `LibOk` oracle `o` and at `Orc.zero`, from renamed states (`StRen`),
ends in `oom` on one side or in related ends (`ResRelU Eq`: the same result, outcomes up to
`OutRel`).

The proof is (B)'s `ubfreeL_of_zero_noalloc_of` (`UBFreeOracleIndepBM4`) with share G's
`RunMStmt` replaced by `RunMAStmt`: `startL_inv`, the set-up renaming `setup_ren` (it needs only
`InitsBlind`, from `InF4`), then the machine run. (B)'s `InvB` set-up facts (`setup_memJ`,
`InvB.of_ren`) are not used here; they belong to the proof of `RunMAStmt`.

`RunMAStmt` is the (A) analogue of (B)'s `RunMStmt` at the root call. It differs in three ways:
* no `NoDynAlloc`/`NoDynAllocL`: alloca, malloc and free are steps of the run;
* the end states carry no invariant (`InvB`'s `MemJ` assumes no stack frame and no heap);
* the oracle `o` is `LibOk` (malloc's success answer, step (c3)).
Its proof is the remaining part of (A): induction on `ReachL` (`UBFreeOracleIndepAReach`)
with the invariant `invOwn4_stmt` (`UBFreeOracleIndepARoute`) and the
step simulations (c1) `check_ren` without `AllAlive`, (c2) `MemJ4`,
(c3) allocation steps, (c4) pop, with side facts (`UBFreeOracleIndepAAux`:
`ReachL x → x.2.mem.Wf ∧ GlobOk x.2`; `UBFreeOracleIndepARootOff`: malloc'd roots at offset 0). That composition
is not in this file.

Rule 6:
* instance: every premise of `RunMAStmt` and of `ubfreeL_of_zero_stmt` other than the two zero-run
  facts holds on `fn_call_ptr_local.ll` (an `alloca` whose address is passed to a callee), where
  (B)'s `NoDynAlloc` fails (`premises_local`, `not_noDynAlloc_local`), so (A) covers it and (B)
  does not;
* mutation: `UBFreeOracleIndep.not_ubfreeL_oa`: without `Setting` (`oracle_addr.ll` observes an
  address) the conclusion fails at a `LibOk` oracle while both zero-run premises hold.
-/

namespace Equiv.Whole.UBFreeOracleIndepAAssemble
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole.UBFreeOracleIndepB
set_option autoImplicit false

/-- The machine run of `main`'s call `c` (the second half of `mainRun`). -/
def rootRun (m : Module) (c : CallTarget) : M Ret :=
  haveI : Who := Who.main
  FVM.runM (sem {} m) (.call c rootStack)

/-- **(A), machine level** (the remaining part of (A)): in the setting of `ubfreeL_of_zero_stmt`,
after `main`'s set-up has returned the same call `c` at a `LibOk` oracle `o` (state `t`) and at
`Orc.zero` (state `t'`, renamed: `StRen t t'`), the machine run from `.call c rootStack` at `o`
ends in `oom`, or the zero run does, or the zero run ends with the same events and a related
result (`ResRelU Eq`). -/
def RunMAStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), UBFreeF4.Setting p m file →
    UBFreeOracleIndep.NoWrapGep p →
    ∀ (f : FnId) (args : M (List Val)), Equiv.Whole.startL m file = some (f, args) →
    ∀ (o : Orc), LibOk m file o →
    ∀ (l : List Event) (c : CallTarget) (t t' : St),
      (Equiv.Whole.mainSetupG m f args).run o St.init = .ret l (.ok c, t) →
      (Equiv.Whole.mainSetupG m f args).run Orc.zero St.init = .ret l (.ok c, t') →
      StRen t t' →
      ∀ (l₂ : List Event) (r : Except Outcome Ret) (u : St),
        (rootRun m c).run o t = .ret l₂ (r, u) →
        r = .error .oom ∨
          (∃ l' u', (rootRun m c).run Orc.zero t' =
            .ret l' (.error .oom, u')) ∨
          ∃ r' u', (rootRun m c).run Orc.zero t' =
            .ret l₂ (r', u') ∧ ResRelU Eq r r'

/-- **(A), step (d)**: `ubfreeL_of_zero_stmt` from `RunMAStmt`. -/
theorem ubfreeL_of_zero_of (hR : RunMAStmt) : UBFreeOracleIndep.ubfreeL_of_zero_stmt := by
  intro p m file hs hw hz hoom f args hst o ho evs why s hrun
  obtain ⟨fn, hfn, hname, ha⟩ := startL_inv hst
  have hb : InitsBlind m := initsBlind_of_inF4 hs.1 hs.2.2.1
  have hUB := runL_ub hrun
  have hz' : ∀ l e t, (mainRun m f args).run Orc.zero
        St.init = .ret l (.error e, t) → OutRel (.ub why) e → False := by
    intro l e t h he
    rcases he with he | ⟨w, w', -, rfl⟩
    · subst he; exact hz f args hst l why t (runL_of_error h)
    · exact hz f args hst l w' t (runL_of_error h)
  have hoom' : ∀ l t, (mainRun m f args).run Orc.zero
        St.init = .ret l (.error .oom, t) → False :=
    fun l t h => hoom f args hst l t (runL_of_error h)
  unfold mainRun at hUB
  rw [run_bind] at hUB
  cases hset : (Equiv.Whole.mainSetupG m f args).run o St.init with
  | div d => rw [hset] at hUB; cases hUB
  | ret l₁ p₁ =>
    obtain ⟨r₁, t₁⟩ := p₁
    rcases setup_ren hb f (RS.mainArgsL ha) o Orc.zero hset with h | ⟨l', t', h⟩ | ⟨r', t', h, hr, ht⟩
    · subst h; rw [hset] at hUB; simp at hUB
    · exact hoom' l' t' (by unfold mainRun; exact run_bind_error h)
    · rw [hset] at hUB
      cases r₁ with
      | error e =>
        simp at hUB
        obtain ⟨rfl, rfl, rfl⟩ := hUB
        cases r' with
        | ok _ => exact hr.elim
        | error e' =>
          cases hr
          exact hz' _ _ _ (by unfold mainRun; exact run_bind_error h) (.inl rfl)
      | ok c =>
        cases r' with
        | error _ => exact hr.elim
        | ok c' =>
          cases hr
          simp only [T.ret_bind] at hUB
          obtain ⟨l₂, hm, -⟩ := T.prepend_eq_ret hUB
          rcases hR p m file hs hw f args hst o ho l₁ c t₁ t' hset h ht l₂ _ s hm with
            h1 | ⟨l'', t'', h1⟩ | ⟨r'', t'', h1, hr1⟩
          · cases h1
          · exact hoom' (l₁ ++ l'') t'' (by unfold mainRun; rw [run_bind_ok h]; exact (congrArg (T.prepend l₁) h1).trans rfl)
          · cases r'' with
            | ok _ => exact hr1.elim
            | error e'' =>
              exact hz' (l₁ ++ l₂) e'' t'' (by unfold mainRun; rw [run_bind_ok h]; exact (congrArg (T.prepend l₁) h1).trans rfl) hr1

/-! ## Rule 6, instance: an `alloca` program (B) does not cover -/

open Equiv.Whole.FnF4PtrLocalExamples in
/-- `fn_call_ptr_local.ll` has an `alloca` (`@main`'s, passed to `@wr9`): (B)'s `NoDynAlloc` fails. -/
theorem not_noDynAlloc_local : ¬ UBFreeOracleIndep.NoDynAlloc localP := by
  unfold UBFreeOracleIndep.NoDynAlloc; decide +kernel

open Equiv.Whole.FnF4PtrLocalExamples in
/-- On `fn_call_ptr_local.ll`, the premises of `RunMAStmt` and `ubfreeL_of_zero_stmt` up to the
oracle hold: `Setting`, `NoWrapGep`, `startL` (`main` is function 2, no argument) and `LibOk` at
`Orc.zero`. -/
theorem premises_local :
    UBFreeF4.Setting localP localM FnF4PtrLocalProofExamples.file ∧
      UBFreeOracleIndep.NoWrapGep localP ∧
      Equiv.Whole.startL localM FnF4PtrLocalProofExamples.file = some (2, pure []) ∧
      LibOk localM FnF4PtrLocalProofExamples.file Orc.zero :=
  ⟨FnF4PtrLocalProofExamples.setting_local,
    by unfold UBFreeOracleIndep.NoWrapGep; decide +kernel,
    FnF4PtrLocalProofExamples.start_local, Equiv.Whole.libOk_zero _ _⟩

/-! ## Rule 6, mutation: `UBFreeOracleIndep.not_ubfreeL_oa` (`oracle_addr.ll`, outside `Setting`) -/

end Equiv.Whole.UBFreeOracleIndepAAssemble
