import Equiv.Ops.GlobalsLive4Entry
import Equiv.Ops.MemInvInitF4Examples2

/-!
# Rule-6 pair for `GlobalsLive4Entry`

* **Instance** `globalsLive4_A_o0`: `argc_f4.ll` (`@g = global i32 7`, `i32 @main(i32, ptr)`), on the
  actual zero-oracle `mainSetupL` run (`MemInvInitF4Examples2.mainSetup_A_o0`) from a `VPre` state
  (`vpre_A`): `NoPadF4 mA` is decided, and `globalsLive4_init_F4_argc` gives `MemInv`, `GlobalsRel`
  and `GlobalsLive4` at one map.
* **Mutation** `not_noPad_P`/`not_globalsLive4_P`: `pad_global.ll` (`@s = global {i8, i32}`, three
  padding bytes, D-0027). `NoPadF4` fails, and at any map whose padding is `padF4` (the map
  `post_init` builds) with `@s` at block 1 (where `initModule` puts it), `GlobalsLive4` fails: the
  premise `NoPadF4` is needed.
-/

namespace Equiv.Ops.GlobalsLive4EntryExamples

open Vellvm.Syntax.LLVMAst Vellvm.Semantics.DynamicValues Vellvm.Syntax.RawIdMaps
open Equiv.Bridge Equiv.Ops.MemInvInitF4 Equiv.Ops.GlobalsLive4Entry Equiv.Ops.MemInvInitF4Examples2
open Equiv.Ops.MemInvInitF4Examples (o0)
open Equiv.Sim.LocalsLive4 (GlobalsLive4)
open LLVM2Lean FVM LLVM2Lean.IR
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem noPad_A : NoPadF4 mA := noPadF4_of mA (by decide +kernel)

/-- **Instance** (module docstring). -/
theorem globalsLive4_A_o0 : ∃ s0 pl sL μ0, VPre qA s0 ∧
    (letI : Who := Who.main; (Equiv.Sim.L.mainSetupL mA 0 "todo" : M CallTarget)).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) ∧
    MemInv μ0 s0.1 sL.mem ∧ GlobalsRel μ0 qA s0.2.2 sL ∧ GlobalsLive4 μ0 mA s0.2.2 sL := by
  obtain ⟨s0, hV, hlow⟩ := vpre_A
  obtain ⟨pl, sL, hrun⟩ := mainSetup_A_o0
  obtain ⟨μ0, h⟩ := globalsLive4_init_F4_argc modF4_A noPad_A hba_A hV hlow 0 o0 pl sL hrun
  exact ⟨s0, pl, sL, μ0, hV, hrun, h⟩

/-- `pad_global.ll`'s LLVM2Lean module. -/
def mP : LLVM2Lean.IR.Module := ll_file% "fixtures/gl4/pad_global.ll"

/-- **Mutation**: `@s`'s type has padding. -/
theorem not_noPad_P : ¬ NoPadF4 mP := by
  intro h
  have : padF4 mP 1 1 = true := by decide +kernel
  rw [padF4_false h] at this; cases this

/-- **Mutation**: with `μ.pad = padF4 mP` and `@s` at block 1, no `genv` makes `GlobalsLive4` hold. -/
theorem not_globalsLive4_P (μ : MemMap) (hpad : μ.pad = padF4 mP)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) (s : St)
    (hs : s.addrs.globals[0]? = some ⟨1, 0, []⟩) : ¬ GlobalsLive4 μ mP genv s := by
  intro h
  obtain ⟨gl, hgl⟩ : ∃ gl, mP.globals[0]? = some gl :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨pv, pl, -, hpl, hr, ⟨addr, aid, b, base, k, hpv, hb, -, -, -, -, hp⟩⟩ := h 0 gl hgl
  rw [hs] at hpl; cases hpl
  have hb1 : b = 1 := by
    generalize hv : PPtr.val (⟨1, 0, []⟩ : Ptr) = pp at hr
    cases hr with
    | alloc a aid' b' base' hb' =>
      cases hpv
      rw [hb] at hb'; cases hb'
      injection hv with hv; injection hv with hv; exact hv.symm
    | nullBlock a => cases hpv
    | noprovNil => cases hv
    | noprovWild => cases hv
    | nullBlockWild a => cases hpv
  subst hb1
  have h1 := hp 1
  rw [hpad] at h1
  have : padF4 mP 1 1 = true := by decide +kernel
  rw [this] at h1; cases h1

end Equiv.Ops.GlobalsLive4EntryExamples

/-- info: 'Equiv.Ops.GlobalsLive4EntryExamples.globalsLive4_A_o0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Equiv.Ops.GlobalsLive4EntryExamples.globalsLive4_A_o0
/-- info: 'Equiv.Ops.GlobalsLive4EntryExamples.not_globalsLive4_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Equiv.Ops.GlobalsLive4EntryExamples.not_globalsLive4_P
/-- info: 'Equiv.Ops.GlobalsLive4Entry.memInv_init_F4_main0_pushed4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Equiv.Ops.GlobalsLive4Entry.memInv_init_F4_main0_pushed4
/-- info: 'Equiv.Ops.GlobalsLive4Entry.memInv_init_F4_argc_pushed4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Equiv.Ops.GlobalsLive4Entry.memInv_init_F4_argc_pushed4
