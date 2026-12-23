import Equiv.Whole.NoFrag4Boundary
import Equiv.Whole.NoFrag4CallExamples
import Equiv.Sim.CallF3Examples

/-!
# Rule 6 for `NoFrag4Boundary`

* instance `argBlockOk_a`/`noFrag4_callEntry4_a`: `CallF3Examples`' call `@g(ptr %a)` (`d0021n`),
  `%a` holding allocation 3 mapped to block 5 (`KeepExamples.μ3`), memory `AllocaExamples.mTop`:
  `argBlockOk_of_opd`'s every premise is discharged (`EnvRel` and `LocalsLive` from
  `CallF3Examples`, `GlobalsLive4` vacuous in a module without globals, `ArgsRel` built from
  `OpdRel.loc`, the fragment checks by the kernel), and `noFrag4_callEntry4` gives the callee frame's
  `NoFrag4` for any callee and caller state;
* instance `argc_noFrag4_mainPosArgc`: `noFrag4_mainPosArgc` at argc's `@main(i32, ptr)` with the
  `NoFragG` of `NoFrag4CallExamples.argc_noFragG_mainSetupL`;
* mutation `argc_argv_not_argBlockOk` (the `NotArgv` premise): on argc's run, the caller locals
  `LocalsLive4Examples.lA` satisfy `NoFrag4` excluding `argv` (`argc_noFrag4`), and the operand
  `%argv` reads `argv`'s pointer `(8, some [1])` by `atomVal4`; its allocation is not `ArgBlockOk`
  under `μ5`. So `argBlockOk_of_opd` is false without `hxa`: passing `argv` on is excluded by F4's
  `argvUnused`, not by `NoFrag4`;
* mutation `not_argBlockOk_a5` (the caller's `NoFrag4`): with the fragment byte in `%a`'s block 5
  instead of block 4, `%a`'s allocation is not `ArgBlockOk`.
-/

namespace Equiv.Whole.NoFrag4BoundaryExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Sim.InstrF4Mem (NoFrag4)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomVal4)
open Equiv.Whole.NoFrag4Call (ArgBlockOk)
open Equiv.Whole.NoFrag4Boundary
open Equiv.Sim.CallF3.Examples (M xa sc Γ l ρ s₀)
open Equiv.Sim.InstrF3.KeepExamples (μ3 p3)

/-- The operand `%a` at `ptr`. -/
def ea : exp dtyp := .EXP_Ident (.ID_Local xa)
/-- The argument list of `@g(ptr %a)`. -/
def argsA : List ((dtyp × exp dtyp) × List param_attr) := [((.DTYPE_Base .DTYPE_Pointer, ea), [])]
/-- LLVM2Lean's argument: slot 0. -/
def asA : List LLVM2Lean.IR.Arg := [⟨.ptr 0, .loc 0, {}⟩]

/-- A fragment byte of a pointer into block 4 at block 4, offset 0. -/
def fb : Byte := .frag ⟨4, 0, []⟩ 0 0
/-- `AllocaExamples.mTop` with that fragment byte: block 5 (`%a`'s) holds none. -/
def mF : Mem := { Equiv.Sim.InstrF3.AllocaExamples.mTop with contents := (∅ : Mem.Contents).insert (4, 0) fb }
/-- The caller's LLVM2Lean state. -/
def sF : St := { mem := mF }

theorem byteAt_mF (b : BlockId) (o : Nat) (q : Ptr) (j : Fin 8) (as : AddrSpace)
    (h : mF.byteAt b o = .frag q j as) : b = 4 := by
  unfold Mem.byteAt mF at h
  rw [Std.ExtTreeMap.getD_insert] at h
  split at h
  · rename_i he
    have := Std.LawfulEqCmp.eq_of_compare (cmp := Mem.keyCmp) he
    cases this; rfl
  · cases h

theorem hL4 : LocalsLive4 μ3 mF none l ρ := by
  refine LocalsLive4.of3 ⟨?_, Equiv.Sim.CallF3.Examples.hL.2⟩
  intro x v hx hex p hp
  rcases Equiv.Sim.CallF3.Examples.hL.1 x v hx hex p hp with h | h
  · exact .inl h
  · exact .inr h

theorem hG4 : GlobalsLive4 μ3 M Maps.empty sF := by
  intro g gl hg
  have : M.globals.size = 0 := by decide +kernel
  have := (Array.getElem?_eq_some_iff.mp hg).1
  omega

/-- The caller locals `%a ↦ p3` (allocation 3, block 5) satisfy `NoFrag4` at `sF`: the only
fragment byte is in block 4. -/
theorem hN4 : NoFrag4 μ3 sF none l := by
  intro b o q j as hf
  have hb := byteAt_mF b o q j as hf
  subst hb
  refine ⟨fun g pl hg => by simp [sF] at hg, fun x v hx _ p hp addr aid base hpe hab => ?_⟩
  rw [Equiv.Sim.CallF3.Examples.l, Equiv.Sim.RMLaw.lookup_add] at hx
  split at hx
  · cases hx; cases hp; cases hpe
    simp [μ3] at hab
  · exact absurd hx (by simp [Maps.lookup, Maps.empty, Vellvm.Syntax.RawIdMaps.RM.find,
      Vellvm.Syntax.RawIdMaps.RM.empty])

theorem hArgs : Equiv.Corr.ArgsRel M sc [] argsA asA :=
  .cons ⟨[], [], rfl, Equiv.Corr.PAttrRel.nil _, Equiv.Corr.PAttrRel.nil _⟩ rfl Equiv.Bridge.TyRel.ptr
    (.loc rfl) .nil

theorem hFA : argsA.all (fun p => Equiv.Corr.tatomD4 [] p.1 && Equiv.Corr.opdPtrOkD p.1) = true := by
  decide +kernel

theorem hCA : ∀ a ∈ asA, Opd.check M Γ a.val a.ty = .ok () := by
  intro a ha
  simp only [asA, List.mem_singleton] at ha
  subst ha
  decide +kernel

theorem hmA : argsA.mapM (fun p => atomVal4 l Maps.empty (some p.1.1) p.1.2) = some [p3] := by
  simp only [argsA, List.mapM_cons, List.mapM_nil, ea, atomVal4_local]
  rw [Equiv.Sim.CallF3.Examples.l, Equiv.Sim.RMLaw.lookup_add_eq]
  rfl

/-- **Instance**: `argBlockOk_of_opd` at `%a`: allocation 3 (block 5) is `ArgBlockOk` at `sF`. -/
theorem argBlockOk_a : ArgBlockOk μ3 sF 3 :=
  argBlockOk_of_opd (ex := none) (gl := []) (e := ea) (p := .loc 0) (t := .ptr 0) Equiv.Sim.CallF3.Examples.hE hL4 hG4 hN4
    Equiv.Bridge.TyRel.ptr (.loc rfl) (by decide +kernel) (by decide +kernel)
    (fun h => absurd h (by decide)) (fun _ h => by cases h) (by decide +kernel)
    (atomVal4_local _ _ _ _ |>.trans (by rw [Equiv.Sim.CallF3.Examples.l, Equiv.Sim.RMLaw.lookup_add_eq]; rfl))
    16 3 .base

/-- **Instance**: `noFrag4_callEntry4` at the call `@g(ptr %a)`, for any caller state and callee. -/
theorem noFrag4_callEntry4_a (st1 : Vellvm.Semantics.InterpretationStack.FusedS) (dfg : Equiv.Corr.VDef) :
    NoFrag4 μ3 sF (Equiv.Corr.argvOf dfg)
      (Equiv.Sim.VInstr.locals (Equiv.Sim.VInstr.callSt st1 dfg (Equiv.Sim.Call.callArgs argsA [p3]))) :=
  noFrag4_callEntry4 Equiv.Sim.CallF3.Examples.hE hL4 hG4 hN4 hArgs hFA
    (fun p hp => by simp only [argsA, List.mem_singleton] at hp; subst hp; exact fun h => absurd h (by decide))
    (fun _ _ _ h => by cases h) hCA hmA st1 dfg

/-- **Instance**: `noFrag4_mainPosArgc` at argc's `@main(i32, ptr)`, from the `NoFragG` of its
`mainSetupL` run. -/
theorem argc_noFrag4_mainPosArgc : ∃ pl sL,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL Equiv.Ops.MemInvInitF4Examples2.mA 0 "todo" :
      M CallTarget)).run Equiv.Ops.MemInvInitF4Examples.o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    ∀ (μ : Equiv.Bridge.MemMap) b0 s0 pv, NoFrag4 μ sL (Equiv.Corr.argvOf NoFrag4CallExamples.dfA)
      (Equiv.Sim.VInstr.locals (GlueF3.mainPosArgc NoFrag4CallExamples.dfA b0 s0 pv).st) := by
  obtain ⟨pl, sL, hrun, hG⟩ := NoFrag4CallExamples.argc_noFragG_mainSetupL
  exact ⟨pl, sL, hrun, fun μ b0 s0 pv => noFrag4_mainPosArgc hG NoFrag4CallExamples.dfA
    NoFrag4CallExamples.dfA_name NoFrag4CallExamples.dfA_args b0 s0 pv⟩

/-- **Mutation** (the caller's `NoFrag4`): with the fragment byte moved into `%a`'s block 5, the
same argument's allocation is not `ArgBlockOk`; `NoFrag4 μ3 _ none l` fails there too, by
`argBlockOk_of_local`. -/
theorem not_argBlockOk_a5 :
    ¬ ArgBlockOk μ3 { mem := { Equiv.Sim.InstrF3.AllocaExamples.mTop with
      contents := (∅ : Mem.Contents).insert (5, 0) fb } } 3 := fun h =>
  h 5 16 (by simp [μ3]) 0 _ _ _ (by
    unfold Mem.byteAt; rw [Std.ExtTreeMap.getD_insert_self]; rfl)

open Equiv.Sim.LocalsLive4Examples (argcRun μ5 lA argv)

/-- **Mutation** (`NotArgv`): on argc's run, the caller locals `lA` satisfy `NoFrag4` excluding
`argv`, and `%argv` reads `argv`'s pointer; but its allocation (1, block 5 under `μ5`) is not
`ArgBlockOk`. `argBlockOk_of_opd`'s conclusion fails at `e = %argv`, whose only missing premise is
`NotArgv (some argv) %argv`. -/
theorem argc_argv_not_argBlockOk : ∃ sL : St, (∃ pl,
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL Equiv.Sim.LocalsLive4Examples.mA 0 "todo" :
      M CallTarget)).run Equiv.Sim.LocalsLive4Examples.o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) ∧
    NoFrag4 μ5 sL (some argv) lA ∧
    atomVal4 lA Maps.empty (some (.DTYPE_Base .DTYPE_Pointer)) (.EXP_Ident (.ID_Local argv)) =
      some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 8, some [N.ofNat 1]))) ∧
    ¬ Equiv.Sim.InstrF3.NotArgv (some argv) (.EXP_Ident (.ID_Local argv)) ∧
    ¬ ArgBlockOk μ5 sL (N.ofNat 1) := by
  obtain ⟨sL, hrun, hN⟩ := Equiv.Sim.LocalsLive4Examples.argc_noFrag4
  obtain ⟨sL', hrun', hnot⟩ := NoFrag4CallExamples.argc_not_argBlockOk
  obtain ⟨pl, hr⟩ := hrun
  obtain ⟨pl', hr'⟩ := hrun'
  have he := hr.symm.trans hr'
  cases he
  refine ⟨sL, ⟨pl, hr⟩, hN μ5, ?_, fun h => h argv rfl rfl, hnot⟩
  show Maps.lookup argv lA = _
  rw [Equiv.Sim.LocalsLive4Examples.lA, Equiv.Sim.RMLaw.lookup_add_eq]

end Equiv.Whole.NoFrag4BoundaryExamples

/-- info: 'Equiv.Whole.NoFrag4BoundaryExamples.noFrag4_callEntry4_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Equiv.Whole.NoFrag4BoundaryExamples.noFrag4_callEntry4_a
/-- info: 'Equiv.Whole.NoFrag4BoundaryExamples.argc_noFrag4_mainPosArgc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Equiv.Whole.NoFrag4BoundaryExamples.argc_noFrag4_mainPosArgc
/-- info: 'Equiv.Whole.NoFrag4BoundaryExamples.argc_argv_not_argBlockOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Equiv.Whole.NoFrag4BoundaryExamples.argc_argv_not_argBlockOk
/-- info: 'Equiv.Whole.NoFrag4BoundaryExamples.not_argBlockOk_a5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Equiv.Whole.NoFrag4BoundaryExamples.not_argBlockOk_a5
