import Equiv.Whole.UBFreeOracleIndepARootOffFn
import Equiv.Whole.UBFreeOracleIndepAStackExamples
import Equiv.Whole.RelEntryExamples
import Equiv.Corr.FragmentExamples

/-!
# Reached instances of the open arms

One reached instance of each
arm of `FnStepCase0` that was stated as a named Prop (`CallArm0`, `InstArm0`, `JumpArm0`), with
every premise of `ArmCase0 sel` met, so that `sel` together with `ReachL` is not vacuous.

Program: the corpus F4 program `stage0/fidelity/recurse.ll` (`@f` recursive, `@main` calls
`@f(1000)`), file `"recurse.ll"`, zero oracle (`LibOk`), witnesses `recurseW` (`CorrWith`). The set-up
and `k` machine steps are kernel-run (`armAtB`); the next machine step continues (`.inl`), which gives
`fnStep`'s `.ok` run and `execK`'s `.inl` successor, the last two premises of `ArmCase0`.

* `callArm0_reached`: `k = 1`, `@main`'s frame at `%r = call i32 @f(i32 1000)` (`CallArm0`).
* `instArm0_reached`: `k = 3`, `@f`'s frame at `%c = icmp eq i32 %n, 0` (`InstArm0`: not a call,
  not an `alloca`).
* `jumpArm0_reached`: `k = 4`, `@f`'s frame past block 0's last instruction, at
  `br i1 %c, label %z, label %s` (`JumpArm0`, `condBr`).

`RootOff0W` at these frames holds without the invariant: `recurse.ll` has no `malloc` root
(`mallocRootsD d = []`) and no declaration (`recurseM.decls.size = 0`), so `rootOff0W_of_noRoots`
discharges it. The instances are therefore about the arms' shapes and reachability, not about roots;
the root content of each arm is in its proof.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepARootOffFnExamples

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepARootOff
open Equiv.Whole.UBFreeOracleIndepARootOffFn
open Equiv.Whole.UBFreeOracleIndepAStackExamples (stepsK reach_stepsK)
open Equiv.Corr.Examples (recurseM)
open Equiv.Corr.FragmentExamples (recurseP lower_recurse)
open Equiv.Whole.RelEntryExamples (recurseW corrWith_recurse)

set_option autoImplicit false

/-! ## `RootOff0W` without roots or declarations -/

/-- **`RootOff0W` holds at every configuration** of a module without declarations, at a program
without `malloc` roots: every clause is about a root slot or a call of the declaration `free`. -/
theorem rootOff0W_of_noRoots {P : Equiv.Corr.VProg} {ws : List Equiv.Corr.FnWit} {m : Module}
    (hR : ∀ d ∈ P.m_definitions, Equiv.Corr.mallocRootsD d = []) (hD : m.decls.size = 0)
    (x : MCfg) : RootOff0W P ws m x := by
  have hd : ∀ d, m.decls[d]? = none := fun d =>
    Array.getElem?_eq_none (by rw [hD]; exact Nat.zero_le _)
  obtain ⟨c, s⟩ := x
  refine ⟨fun fr _ => ?_, ?_, ?_⟩
  · cases fr with
    | fn fr =>
      intro d hdef n i _ hi
      rw [hR d (List.mem_of_getElem? hdef)] at hi
      cases hi
    | env e =>
      intro _ dc hdc
      rw [hd] at hdc
      cases hdc
  · cases c with
    | call cc st =>
      intro d _ dc hdc
      rw [hd] at hdc
      cases hdc
    | exec _ _ => trivial
    | ret _ _ => trivial
  · cases c with
    | call _ _ => trivial
    | exec _ _ => trivial
    | ret r st =>
      cases r with
      | ret v =>
        cases st with
        | nil => trivial
        | cons f st =>
          cases f with
          | fn fr =>
            intro d hdef i _ hi
            rw [hR d (List.mem_of_getElem? hdef)] at hi
            cases hi
          | env _ => trivial
      | unwind _ => trivial

/-! ## A reached instance of an arm -/

/-- **A reached instance of the arm `sel`**: every premise of `ArmCase0 sel` at one frame of the
run of `main` (`f`, `args`) of `m` at `o`, for the program `p` and the witnesses `ws`. -/
def ArmReached (sel : Func → Block → FnFrame → Prop) (p : Equiv.Fragment.Prog)
    (ws : List Equiv.Corr.FnWit) (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) : Prop :=
  InSetting0 p ws m f args o ∧
    ∃ fr st s, ReachL m f args o (.exec (.fn fr) st, s) ∧
      RootOff0W (Equiv.Corr.lower p) ws m (.exec (.fn fr) st, s) ∧
      ∃ fn b, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧ sel fn b fr ∧
        ∃ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s') ∧
          ∃ x', FVM.execK st y = .inl x'

/-- `true` when the set-up and `k` machine steps reach a function frame whose function and block
exist and satisfy `sel`, and the next machine step continues. -/
def armAtB (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) (k : Nat)
    (sel : Func → Block → FnFrame → Bool) : Bool :=
  match (mainSetupG m f args).run o St.init with
  | .ret _ (.ok c, s) =>
    match stepsK m o k (.call c rootStack, s) with
    | some (.exec (.fn fr) st, s1) =>
      match m.funcs[fr.fn]? with
      | some fn =>
        match fn.blocks[fr.blk]? with
        | some b =>
          sel fn b fr && match machineT {} m o (.exec (.fn fr) st, s1) with
            | .ret _ (.inl _) => true
            | _ => false
        | none => false
      | none => false
    | _ => false
  | _ => false

/-- **From a kernel-checked `armAtB`**: a reached frame in the arm, with `fnStep`'s `.ok` run and an
`.inl` successor (all of `ArmReached` but the setting and `RootOff0W`). -/
theorem armReach_of_armAtB {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {k : Nat}
    {selB : Func → Block → FnFrame → Bool} {sel : Func → Block → FnFrame → Prop}
    (hsel : ∀ fn b fr, selB fn b fr = true → sel fn b fr) (h : armAtB m f args o k selB = true) :
    ∃ fr st s, ReachL m f args o (.exec (.fn fr) st, s) ∧
      ∃ fn b, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧ sel fn b fr ∧
        ∃ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s') ∧
          ∃ x', FVM.execK st y = .inl x' := by
  unfold armAtB at h
  split at h
  · rename_i l0 c s0 hr
    split at h
    · rename_i fr st s1 hk
      have hx := reach_stepsK k (.start hr) hk
      split at h
      · rename_i fn hfn
        split at h
        · rename_i b hb
          simp only [Bool.and_eq_true] at h
          obtain ⟨hs, hm⟩ := h
          split at hm
          · rename_i l x' hmt
            have h1 := machineT_inl hmt
            simp only at h1
            obtain ⟨y, h2, h3⟩ := run_map_ok h1
            exact ⟨fr, st, s1, hx, fn, b, hfn, hb, hsel _ _ _ hs, l, y, x'.2, h2, x'.1, h3⟩
          · cases hm
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## `recurse.ll` -/

theorem setting_recurse : UBFreeF4.Setting recurseP recurseM "recurse.ll" :=
  ⟨by decide +kernel, by decide +kernel, Equiv.Corr.FragmentExamples.corrP_recurse,
    by unfold FileOk; decide +kernel,
    GlueF3.argcFileOk_of_main0 (f := 1) (fn := recurseM.funcs[1]'(by decide +kernel)) _
      (by decide +kernel) (by rfl) (by rfl)⟩

theorem inSetting0_recurse :
    InSetting0 recurseP recurseW recurseM 1 (pure []) Orc.zero :=
  ⟨"recurse.ll", setting_recurse,
    Equiv.Whole.Glue.startL_main0 (fn := recurseM.funcs[1]'(by decide +kernel)) (by decide +kernel)
      (by rfl) (by rfl),
    libOk_zero _ _, lower_recurse ▸ corrWith_recurse⟩

theorem noRoots_recurse :
    ∀ d ∈ (Equiv.Corr.lower recurseP).m_definitions, Equiv.Corr.mallocRootsD d = [] := by
  rw [lower_recurse]; decide +kernel

theorem decls_recurse : recurseM.decls.size = 0 := by decide +kernel

theorem armReached_recurse {k : Nat} {selB : Func → Block → FnFrame → Bool}
    {sel : Func → Block → FnFrame → Prop} (hsel : ∀ fn b fr, selB fn b fr = true → sel fn b fr)
    (h : armAtB recurseM 1 (pure []) Orc.zero k selB = true) :
    ArmReached sel recurseP recurseW recurseM 1 (pure []) Orc.zero := by
  obtain ⟨fr, st, s, hx, rest⟩ := armReach_of_armAtB hsel h
  exact ⟨inSetting0_recurse, fr, st, s, hx,
    rootOff0W_of_noRoots noRoots_recurse decls_recurse _, rest⟩

/-! ### The selectors, as Booleans -/

def callB (_ : Func) (b : Block) (fr : FnFrame) : Bool :=
  match b.insts[fr.pc]? with
  | some (.call _) => true
  | _ => false

def instB (_ : Func) (b : Block) (fr : FnFrame) : Bool :=
  match b.insts[fr.pc]? with
  | some (.call _) => false
  | some (.alloca ..) => false
  | some _ => true
  | none => false

def jumpB (_ : Func) (b : Block) (fr : FnFrame) : Bool :=
  b.insts[fr.pc]?.isNone && match b.term with
    | .br _ => true
    | .condBr .. => true
    | .switch .. => true
    | _ => false

theorem callB_sel (fn : Func) (b : Block) (fr : FnFrame) (h : callB fn b fr = true) :
    ∃ c, b.insts[fr.pc]? = some (.call c) := by
  unfold callB at h
  split at h
  · rename_i c hc; exact ⟨c, hc⟩
  · cases h

theorem instB_sel (fn : Func) (b : Block) (fr : FnFrame) (h : instB fn b fr = true) :
    ∃ i, b.insts[fr.pc]? = some i ∧ (∀ c, i ≠ .call c) ∧
      ∀ t cw count al sd, i ≠ .alloca t cw count al sd := by
  unfold instB at h
  split at h
  · cases h
  · cases h
  · rename_i i hc ha hi
    exact ⟨i, hi, fun c hc' => hc c hc', fun t cw count al sd ha' => ha t cw count al sd ha'⟩
  · cases h

theorem jumpB_sel (fn : Func) (b : Block) (fr : FnFrame) (h : jumpB fn b fr = true) :
    b.insts[fr.pc]? = none ∧
      ((∃ j, b.term = .br j) ∨ (∃ c t e, b.term = .condBr c t e) ∨
        ∃ w c dflt cs, b.term = .switch w c dflt cs) := by
  unfold jumpB at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨hn, ht⟩ := h
  refine ⟨hn, ?_⟩
  split at ht
  · rename_i j hj; exact .inl ⟨j, hj⟩
  · rename_i c t e hj; exact .inr (.inl ⟨c, t, e, hj⟩)
  · rename_i w c dflt cs hj; exact .inr (.inr ⟨w, c, dflt, cs, hj⟩)
  · cases ht

/-! ### The instances -/

set_option maxRecDepth 100000

theorem callAt_recurse : armAtB recurseM 1 (pure []) Orc.zero 1 callB = true := by decide +kernel
theorem instAt_recurse : armAtB recurseM 1 (pure []) Orc.zero 3 instB = true := by decide +kernel
theorem jumpAt_recurse : armAtB recurseM 1 (pure []) Orc.zero 4 jumpB = true := by decide +kernel

/-- **Reached instance of `CallArm0`**: `@main` at `%r = call i32 @f(i32 1000)`. -/
theorem callArm0_reached :
    ArmReached (fun _ b fr => ∃ c, b.insts[fr.pc]? = some (.call c))
      recurseP recurseW recurseM 1 (pure []) Orc.zero :=
  armReached_recurse callB_sel callAt_recurse

/-- **Reached instance of `InstArm0`**: `@f` at `%c = icmp eq i32 %n, 0`. -/
theorem instArm0_reached :
    ArmReached (fun _ b fr => ∃ i, b.insts[fr.pc]? = some i ∧ (∀ c, i ≠ .call c) ∧
        ∀ t cw count al sd, i ≠ .alloca t cw count al sd)
      recurseP recurseW recurseM 1 (pure []) Orc.zero :=
  armReached_recurse instB_sel instAt_recurse

/-- **Reached instance of `JumpArm0`**: `@f` at `br i1 %c, label %z, label %s`. -/
theorem jumpArm0_reached :
    ArmReached (fun _ b fr => b.insts[fr.pc]? = none ∧
        ((∃ j, b.term = .br j) ∨ (∃ c t e, b.term = .condBr c t e) ∨
          ∃ w c dflt cs, b.term = .switch w c dflt cs))
      recurseP recurseW recurseM 1 (pure []) Orc.zero :=
  armReached_recurse jumpB_sel jumpAt_recurse

end Equiv.Whole.UBFreeOracleIndepARootOffFnExamples
