import Equiv.Whole.StartLinkRel
import Equiv.Whole.ArgvStrEq
import Equiv.Whole.ArgvStrStepKit
import Equiv.Whole.WalkPin4Call
import Equiv.Whole.StartLinkWfLink
import Equiv.Whole.UBFreeOracleIndepBM4

/-!
# R-init's exception cells: `StRen.zArgv` at the init pair

The obligations created by `Cut.argv` for `StartLinkRInitAF.rel_init_stmt`: R-init picks
`Z := zInit (Cut.ofLink m lm)`:
* `zArgv_zInit`: the `StRen.zArgv` field at the init pair, for any `Cut`;
* `zInit_of_tyB` / `zInit_of_startL_B`: shape B (`main : i32 (i32, ptr)`) gives `Z = argvZ c.argvArr`,
  the `Z` of `memRen_argv`;
* `zInit_of_tyA` / `zInit_of_startL_notB`: any other `main` (shape A, `i32 ()`) gives `Z = []`, the
  `Z` of `MemInit` / `memRen_initModule`.

**Inverting the unlinked set-up**: from a normal return of
`mainSetupG m f args` at `startL`'s `main`,
* `unlinkedSetupA` (`main : tyA`): the call target is `main` with no argument and the state is
  `initModule`'s;
* `unlinkedSetupB` (`main : tyB`): `initModule` returns `s0`, then `argvSetupL`'s two allocations
  succeed (`memRen_argv_stmt`'s `hAU0`/`hAU1`), the target is `main (1, arr)` and the state is
  `argvSetupL_run`'s.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkRInitZArgv
set_option autoImplicit false

/-- **R-init's exception cells**: the `argv` terminator cells in shape B, none otherwise. -/
def zInit (c : Cut) : List (BlockId × Nat) := if c.argv then argvZ c.argvArr else []

/-- **`StRen.zArgv` at R-init**: every cell of `zInit c` is an `argv` terminator cell of a shape-B
cut. -/
theorem zArgv_zInit (c : Cut) : ∀ x ∈ zInit c, c.argv = true ∧ x ∈ argvZ c.argvArr := by
  intro x hx
  unfold zInit at hx
  cases h : c.argv with
  | true => rw [h] at hx; exact ⟨rfl, hx⟩
  | false => rw [h] at hx; simp at hx

theorem zInit_of_argv {c : Cut} (h : c.argv = true) : zInit c = argvZ c.argvArr := by
  simp [zInit, h]

theorem zInit_of_not_argv {c : Cut} (h : c.argv = false) : zInit c = [] := by
  simp [zInit, h]

/-- **Shape B**: `main : i32 (i32, ptr)` gives `zInit = argvZ c.argvArr`. -/
theorem zInit_of_tyB {m : Module} (lm : Module) {f : FnId} {main : Func}
    (h : Start.mainOf? m = some (f, main)) (ht : main.ty = ⟨[.int 32, .ptr], .int 32, false⟩) :
    zInit (Cut.ofLink m lm) = argvZ (Cut.ofLink m lm).argvArr :=
  zInit_of_argv (Cut.argv_of_tyB lm h ht)

/-- **Shape A**: `main : i32 ()` gives `zInit = []`. -/
theorem zInit_of_tyA {m : Module} (lm : Module) {f : FnId} {main : Func}
    (h : Start.mainOf? m = some (f, main)) (ht : main.ty = ⟨[], .int 32, false⟩) :
    zInit (Cut.ofLink m lm) = [] :=
  zInit_of_not_argv (Cut.argv_of_tyA lm h ht)

/-- **Shape B at `startL`'s `main`** (the `mainArgsL` branch that runs `argvSetupL`). -/
theorem zInit_of_startL_B {m : Module} (lm : Module) {file : String} {f : FnId}
    {args : M (List Val)} (hs : startL m file = some (f, args)) {fn : Func}
    (hfn : m.funcs[f]? = some fn) (ht : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) :
    zInit (Cut.ofLink m lm) = argvZ (Cut.ofLink m lm).argvArr := by
  apply zInit_of_argv
  rw [Cut.argv_of_startL lm hs hfn, ht]; rfl

/-- **Not shape B at `startL`'s `main`** (`mainArgsL`'s other branch, no `argv` block):
`zInit = []`. -/
theorem zInit_of_startL_notB {m : Module} (lm : Module) {file : String} {f : FnId}
    {args : M (List Val)} (hs : startL m file = some (f, args)) {fn : Func}
    (hfn : m.funcs[f]? = some fn) (ht : fn.ty ≠ ⟨[.int 32, .ptr], .int 32, false⟩) :
    zInit (Cut.ofLink m lm) = [] := by
  apply zInit_of_not_argv
  rw [Cut.argv_of_startL lm hs hfn]
  exact beq_false_of_ne ht

/-! ## Inverting the unlinked set-up -/

section Setup
open Equiv.Whole.WalkPin4Call (run_bind_inv)
open Equiv.Whole.StartLinkWf (tyA tyB)

/-- `mainArgsL`'s arguments at `tyA`. -/
theorem args_of_tyA {file : String} {fn : Func} {args : M (List Val)}
    (ha : mainArgsL file fn = .ok args) (ht : fn.ty = tyA) : args = pure [] := by
  unfold mainArgsL at ha
  rw [ht] at ha
  split at ha
  · rename_i h; exact absurd h (by decide)
  · have h2 : (Except.ok (pure []) : Except String (M (List Val))) = Except.ok args := ha
    cases h2; rfl

/-- `mainArgsL`'s arguments at `tyB`. -/
theorem args_of_tyB {file : String} {fn : Func} {args : M (List Val)}
    (ha : mainArgsL file fn = .ok args) (ht : fn.ty = tyB) :
    args = (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) := by
  unfold mainArgsL at ha
  rw [ht] at ha
  split at ha
  · cases ha; rfl
  · rename_i h; exact absurd (by decide) h

/-- **The unlinked set-up, shape A** (target (4)). -/
theorem unlinkedSetupA {m : Module} {file : String} {f : FnId} {args : M (List Val)} {fn : Func}
    {o : Orc} {l : List Event} {cU : CallTarget} {sU : St}
    (hs : startL m file = some (f, args)) (hfn : m.funcs[f]? = some fn) (ht : fn.ty = tyA)
    (h : (mainSetupG m f args).run o St.init = .ret l (.ok cU, sU)) :
    cU = ⟨.fn f, [], [], {}⟩ ∧
      (haveI : Who := Who.main; (initModule m : M Unit)).run o St.init = .ret l (.ok (), sU) := by
  letI : Who := Who.main
  obtain ⟨fn', hfn', -, ha⟩ := Equiv.Whole.UBFreeOracleIndepB.startL_inv hs
  rw [hfn] at hfn'; cases hfn'
  have hargs := args_of_tyA ha ht
  subst hargs
  unfold mainSetupG at h
  obtain ⟨u, s1, l1, l2, h1, h2, hl⟩ := run_bind_inv h
  obtain ⟨vs, s2, l3, l4, h3, h4, hl2⟩ := run_bind_inv h2
  rw [SemM.run_pure] at h3 h4
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h3 h4
  obtain ⟨rfl, rfl, rfl⟩ := h3
  obtain ⟨rfl, rfl, rfl⟩ := h4
  cases u
  exact ⟨rfl, by rw [hl, hl2]; simpa using h1⟩

/-- **The unlinked set-up, shape B** (target (5)): `memRen_argv_stmt`'s `hAU0`/`hAU1`
from the unlinked run's own success. -/
theorem unlinkedSetupB {m : Module} {file : String} {f : FnId} {args : M (List Val)} {fn : Func}
    {o : Orc} {l : List Event} {cU : CallTarget} {sU : St}
    (hs : startL m file = some (f, args)) (hfn : m.funcs[f]? = some fn) (ht : fn.ty = tyB)
    (h : (mainSetupG m f args).run o St.init = .ret l (.ok cU, sU)) :
    ∃ (s0 : St) (strU : Ptr) (m1U : Mem) (arrU : Ptr) (m2U : Mem),
      (haveI : Who := Who.main; (initModule m : M Unit)).run o St.init = .ret l (.ok (), s0) ∧
      s0.mem.allocGlobal (file.toUTF8.toList.length + 1) 8 false (o.int s0.ticks.int) =
        .ok (strU, m1U) ∧
      (m1U.writeBytes strU.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes file)).allocGlobal 16 8 false
        (o.int (s0.ticks.int + 1)) = .ok (arrU, m2U) ∧
      cU = ⟨.fn f, [.int 32 (.val 1), .ptr (.val arrU)], [], {}⟩ ∧
      sU = (HasTicks.bump (HasTicks.bump s0 .int) .int).setMem
        (m2U.writeBytes arrU.blk 0 (encode .ptr (.ptr (.val strU)) ++ List.replicate 8 (Byte.ofBits 0))) := by
  letI : Who := Who.main
  obtain ⟨fn', hfn', -, ha⟩ := Equiv.Whole.UBFreeOracleIndepB.startL_inv hs
  rw [hfn] at hfn'; cases hfn'
  have hargs := args_of_tyB ha ht
  subst hargs
  unfold mainSetupG at h
  obtain ⟨u, s0, l1, l2, h1, h2, hl⟩ := run_bind_inv h
  cases u
  obtain ⟨vs, s1, l3, l4, h3, h4, hl2⟩ := run_bind_inv h2
  rw [SemM.run_pure] at h4
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h4
  obtain ⟨rfl, rfl, rfl⟩ := h4
  obtain ⟨v, s2, l5, l6, h5, h6, hl3⟩ := run_bind_inv h3
  rw [SemM.run_pure] at h6
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h6
  obtain ⟨rfl, rfl, rfl⟩ := h6
  -- the two allocations, from `argvSetupL`'s own success
  have h5' := h5
  unfold Equiv.Sim.L.argvSetupL at h5'
  obtain ⟨c1, t1, _, _, hc1, h7, _⟩ := run_bind_inv h5'
  simp only [FVM.chooseInt, FVM.SemM.run_choose] at hc1
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hc1
  obtain ⟨_, rfl, rfl⟩ := hc1
  obtain ⟨str, t2, _, _, hstr, h8, _⟩ := run_bind_inv h7
  rw [run_liftMem] at hstr
  cases e1 : (HasTicks.bump s0 ChoiceKind.int).mem.allocGlobal (file.toUTF8.toList.length + 1) 8 false
      (o.get ChoiceKind.int (HasTicks.tick s0 ChoiceKind.int)) with
  | error e => rw [e1] at hstr; simp at hstr
  | ok p1 =>
  obtain ⟨strU, m1U⟩ := p1
  rw [e1] at hstr
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hstr
  obtain ⟨_, rfl, rfl⟩ := hstr
  obtain ⟨u, t3, _, _, hw, h9, _⟩ := run_bind_inv h8
  rw [run_memWrite] at hw
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, true_and] at hw
  obtain ⟨_, rfl⟩ := hw
  obtain ⟨c2, t4, _, _, hc2, h10, _⟩ := run_bind_inv h9
  simp only [FVM.chooseInt, FVM.SemM.run_choose] at hc2
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hc2
  obtain ⟨_, rfl, rfl⟩ := hc2
  obtain ⟨arr, t5, _, _, harr, _, _⟩ := run_bind_inv h10
  rw [run_liftMem] at harr
  have e1' : s0.mem.allocGlobal (file.toUTF8.toList.length + 1) 8 false (o.int s0.ticks.int) =
      .ok (strU, m1U) := e1
  cases e2 : (m1U.writeBytes strU.blk 0 (Equiv.Ops.MemInvLateExamples.strBytes file)).allocGlobal 16 8
      false (o.int (s0.ticks.int + 1)) with
  | error e =>
    exfalso
    split at harr
    · rename_i heq
      exact absurd (heq.symm.trans e2) (by simp)
    · simp at harr
  | ok p2 =>
  obtain ⟨arrU, m2U⟩ := p2
  rw [Equiv.Whole.ArgvStrEq.argvSetupL_run file o s0 e1' e2] at h5
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h5
  obtain ⟨rfl, rfl, rfl⟩ := h5
  refine ⟨s0, strU, m1U, arrU, m2U, ?_, e1', e2, rfl, rfl⟩
  rw [hl, hl2, hl3]; simpa using h1

end Setup

end Equiv.Whole.StartLinkRInitZArgv

#print axioms Equiv.Whole.StartLinkRInitZArgv.zArgv_zInit
#print axioms Equiv.Whole.StartLinkRInitZArgv.zInit_of_startL_B
#print axioms Equiv.Whole.StartLinkRInitZArgv.zInit_of_startL_notB
#print axioms Equiv.Whole.StartLinkRInitZArgv.zInit_of_tyA
#print axioms Equiv.Whole.StartLinkRInitZArgv.unlinkedSetupA
#print axioms Equiv.Whole.StartLinkRInitZArgv.unlinkedSetupB
