import FVM.Tests.Concurrency.PoolLogic.Logic
import FVM.Libraries.Concurrency.PoolLogic.Simple
import FVM.Libraries.Concurrency.PoolLogic.VCGen

/-!
# Tests of the simpler front end to the pool logic

* `PSpec.transport` on the fork/join of `FVM.Tests.Concurrency.PoolLogic.Logic`
  (`ForkJoin`): the same steps with a logging hook that reports every step's memory, specified
  by the specification of the program without it; its start's invariant is the original's, by
  definition, and `main`'s result carries over: `main_resultL` reads off the transported
  postcondition the original's numbers (`v = 2130`, the cells holding `10` and `20`).
* An `SSpec` on the toy memory: `main` spawns a child with a cell, the child writes `7` into it
  and finishes, `main` joins it and gets the cell back with `7` (`nxA_spawn`, `joinTo`). Its
  `PSpec` (`toPSpec`) gives `main`'s result in every interleaving.
* The executor's label sets tag no deprecated alias, and `lvcgen_unfold` tags `MProp.lift`: an
  `attribute` command naming an old name tags its alias, silently, and the entailments then keep
  the new name folded (`lift` in an earlier release's namespace move).
-/

namespace FVM.Tests.Concurrency.PoolLogic.Simple

open FVM FVM.SemM FVM.Memory FVM.Concurrency FVM.Tests.Core.Memory.Toy MProp
open FVM.Tests.Concurrency.Pool.Toy (mem₀ acc)
open FVM.Tests.Concurrency.PoolLogic.Logic (L MP SA store_fr mem₀_wf own_ownPt
  cell_of_viewPart)

/-! ## Transport -/

namespace Transport

open FVM.Tests.Concurrency.PoolLogic.Logic.ForkJoin

/-- The fork/join with a logging hook: every step reports the memory it leaves. -/
def progL : Prog TM TM TErr Nat K Nat TM :=
  { L := L, step, ext := fun _ m' => [m'], kind := TErr.kind }

def specL : PSpec progL Role := spec.transport progL rfl rfl

/-- The start's invariant is the original's. -/
theorem start_invL (po : POrc) : PInv specL po g₀ k₀ := start_inv po

/-- **`main`'s result**, for the program with the logging hook: the original's
(`ForkJoin.main_result`), `2130` with the two cells holding `10` and `20`, read off the
transported postcondition, which is the original's. -/
theorem main_resultL (po : POrc) {l : List (Ev Nat TM)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach progL po k₀ l k) {th : Thr TM TM Nat K Nat} {v : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) :
    v = 2130 ∧ TM.cell k.mem (0, 0) = some 10 ∧ TM.cell k.mem (0, 1) = some 20 := by
  obtain ⟨x, hx, hown⟩ := adequacy_done specL (start_invL po) hr hth hd hj
  obtain rfl : x = .main := hx (by decide)
  obtain ⟨b, c, hjn, hv, a₁, a₂, h12, h₁, h₂⟩ := hown
  have hin := ViewPart.split h12 ⟨c, hjn⟩
  exact ⟨hv, cell_of_viewPart hin.1 h₁, cell_of_viewPart hin.2 h₂⟩

end Transport

/-! ## A specification on the owned memory -/

namespace Hand

/-- `main`: `m0` spawns the child, `m1 t` joins it, `m2 r` finishes with `r`; the child: `c0`
writes `7` into the cell (0,0), `c1` finishes with `1`. -/
inductive K where
  | m0
  | m1 (t : Tid)
  | m2 (r : Nat)
  | c0
  | c1

def step : Tid → K → SemM TErr TM Nat (Next TM TM K Nat)
  | _, .m0 => pure (.spawn .c0 mem₀ fun t => .m1 t)
  | _, .m1 t => pure (.block (.join t fun r => .m2 r))
  | _, .m2 r => pure (.done r)
  | _, .c0 => acc (.store (0, 0) 7) >>= fun _ => pure (.cont .c1)
  | _, .c1 => pure (.done 1)

def prog : Prog TM TM TErr Nat K Nat Unit := { L := L, step, kind := TErr.kind }

inductive Role where
  | main
  | child

abbrev cell (x : Nat) : MP := cellPt (0, 0) Perm.full x

def Iv : Tid → Role → Perms Role → K → MP
  | _, .main, _, .m0 => fun r => ∃ x, cell x r
  | _, .main, P, .m1 t => fun r => P t = some .child ∧ emp r
  | _, .main, _, .m2 v => fun r => v = 1 ∧ cell 7 r
  | _, .child, _, .c0 => fun r => ∃ x, cell x r
  | _, .child, _, .c1 => cell 7
  | _, _, _, _ => fun _ => False

def Po : Tid → Role → Nat → MP
  | _, .main, v => fun r => v = 1 ∧ cell 7 r
  | _, .child, v => fun r => v = 1 ∧ cell 7 r

def Jn : Tid → Role → Perms Role → Tid → (Nat → K) → MP
  | _, .main, P, t, f => joinTo P t f .child (fun r => .m2 r) emp
  | _, _, _, _, _ => fun _ => False

abbrev StepT (i : Tid) (x : Role) (P : Perms Role) (c : K) : Prop :=
  LTriple L (step i c) (withS L (fun _ => emp) (MProp.lift (Iv i x P c)))
    (fun nx => withS L (fun _ => emp) (nxS L Iv Po Jn i x P nx))
    (fun _ _ _ _ => False) (fun _ => True)

theorem withS_emp' {P : SA} {o : Orc} {s : TM} {h : List Nat} {r : Res Nat (Nat × Nat) Nat Nat} :
    withS L (fun _ => emp) P o s h r ↔ P o s h r := by
  show (emp ∗ P o s h) r ↔ _
  rw [emp_sep]

theorem triple_c0 (i : Tid) (P : Perms Role) : StepT i .child P .c0 :=
  LTriple.bind_ret ((store_fr (0, 0) 7 emp _ _).pre
    fun _ _ _ _ h => let ⟨x, hx⟩ := withS_emp'.1 h; ⟨x, by rw [sep_emp]; exact hx⟩)
    fun _ _ _ _ _ h => withS_emp'.2 (by rw [sep_emp] at h; exact h)

def spec : SSpec prog Role where
  S _ := emp
  Inv := Iv
  Post := Po
  Jn := Jn
  QE _ := fun _ _ _ _ => False
  triple i x P c := by
    cases x <;> cases c
    case main.m0 => exact LTriple.retS fun _ _ _ _ h => nxA_spawn Role.child fun _ _ _ =>
      ⟨Res.emp, _, Res.Join.emp_left_iff.2 rfl, ⟨Perms.add_self _ _ _, rfl⟩, h⟩
    case main.m1 t => exact LTriple.retS fun _ _ _ _ ⟨hP, he⟩ => ⟨⟨_, hP⟩, ⟨hP, fun _ => rfl⟩, he⟩
    case main.m2 v => exact LTriple.retS fun _ _ _ _ h => h
    case child.c0 => exact triple_c0 i P
    case child.c1 => exact LTriple.retS fun _ _ _ _ h => ⟨rfl, h⟩
    all_goals exact LTriple.of_falseS fun _ _ _ _ h => h
  join i x P t f xt v a hxt h := by
    cases x with
    | main =>
      refine joinTo_join hxt h fun a h => ?_
      rw [emp_sep] at h
      exact h
    | child => exact (sep_elim_left h fun _ h => h).elim

def k₀ : Cfg TM TM Nat K Nat := Cfg.init mem₀ mem₀ .m0

def g₀ : Ghost Role := Ghost.start fun _ => .main

theorem start_inv (po : POrc) : PInv spec.toPSpec po g₀ k₀ :=
  spec.init po .main mem₀_wf (own_mono (fun r h => ⟨Res.emp, r, Res.Join.emp_left_iff.2 rfl, rfl,
    0, by show cellPt (0, 0) Perm.full 0 r; rw [cellPt_eq_ownPt]; exact h⟩)
    (own_ownPt mem₀ (· = (0, 0)) (fun _ => 0) (fun _ h => by subst h; rfl)))

/-- **`main` gets the child's cell with `7` and its result `1`**, in every interleaving: the
cell comes back through the join (`joinTo`, `joinTo_join`), and the memory holds `7` there. -/
theorem main_result (po : POrc) {l : List (Ev Nat Unit)} {k : Cfg TM TM Nat K Nat}
    (hr : Reach prog po k₀ l k) {th : Thr TM TM Nat K Nat} {v : Nat}
    (hth : k.get .root = some th) (hd : th.status = .done v) (hj : th.joined = false) :
    v = 1 ∧ TM.cell k.mem (0, 0) = some 7 := by
  obtain ⟨x, hx, hown⟩ := spec.adequacy_done (start_inv po) hr hth hd hj
  obtain rfl : x = .main := hx (by simp [k₀, Cfg.init])
  obtain ⟨b, c, hjn, hv, hb⟩ := hown
  exact ⟨hv, Res.cell_of_join hjn hb.1⟩

end Hand

/- The executor's label sets name current declarations: no deprecated alias, and `MProp.lift`
in `lvcgen_unfold` (docs: pool logic, "Symbolic execution of a step"). -/
run_meta do
  let env ← Lean.getEnv
  for attr in [`lvcgen_unfold, `lspec, `lspec_pres] do
    for n in ← Lean.labelled attr do
      if Lean.Linter.isDeprecated env n then
        throwError "{attr} tags the deprecated alias {n}"
  unless (← Lean.labelled `lvcgen_unfold).contains ``FVM.Memory.MProp.lift do
    throwError "lvcgen_unfold does not tag FVM.Memory.MProp.lift"

end FVM.Tests.Concurrency.PoolLogic.Simple
