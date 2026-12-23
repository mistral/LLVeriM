import Equiv.Sim.InstrF3AllocaLoadExamples
import Equiv.Ops.MemF3Examples

/-!
# `alloca_sim3` on a concrete `alloca` at a concrete `MemF3` state

`KeepExamples`'s
`fresh_alloca`/`not_fresh_mapped` show that `AllocaFresh` separates states, on synthetic code and
maps. This file shows that the conjunct is *produced*: `InstrF3.alloca_sim3` is applied to the
concrete instruction `%p = alloca i32, align 4` (`AllocaLoadExamples.allocaP`) at a concrete state,
its alternatives 2 (UB) and 3 (excused) are refuted there, and `AllocaFresh` is read off its ok case.

The state is the function entry of the program start:
- Vellvm: `initial_state` after `MemPush` (`σE`).
- LLVM2Lean: `Mem.empty.pushFrame` (`sE`), with no roots or activations (`accessFree`).
- The map: `MemMap.empty` (no allocation), so `MemF3` is `memF3_empty` pushed (`MemF3.push`).
- Empty locals, empty scope, `SemCfg := {}` (no stack budget), the zero oracles.

LLVM2Lean's instruction is the elaborated `alloca i32, align 4`: `.alloca (.int 32) 32 (i32 1) 4`
(`InstRel.alloca`: `TyRel.int 32`, `CountRel.none`, `AlignRel` reading `align 4`).

- Alternative 2 fails: LLVM2Lean's block with this `alloca` then `br label %0` jumps
  (`lstep_not_ub`, kernel evaluation of the real `alloca` step at the zero oracles).
- Alternative 3 fails: the only excuse of an `alloca` is `MemBoundFails`, and at `σE` Vellvm has no
  live byte, `align 4 ≤ PlaceOk.B` and the next key is far below `2^62` (`not_memBound_entry`).

So `allocaP_sim3_ok` is alternative 1, and `allocaP_fresh_real` reads `AllocaFresh` off it.
The rule-6 pair for the conjunct itself is `KeepExamples.fresh_alloca`/`not_fresh_mapped` and
`AllocaLoadExamples.allocaP_fresh`/`allocaP_not_fresh_after`.
-/

namespace Equiv.Sim.InstrF3.AllocaSimExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open Equiv.Bridge (MemMap VState TyRel)
open Equiv.Sim.InstrF3.ExcusedExamples (xp al4)
open Equiv.Sim.InstrF3.AllocaLoadExamples (allocaP)
open LLVM2Lean.IR (Env Ctx Inst Func Module FnId Label St Who SemCfg CallTarget Term Ret M instsB
  Mem Block Opd Const)
open FVM (Orc blockStep)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

local instance : Who := Who.main

/-! ## The state and the instruction -/

/-- Vellvm's state at the function entry: `initial_state` after `MemPush`. -/
def σE : VState := Equiv.Bridge.VState.push initial_state

/-- LLVM2Lean's state at the function entry: the empty memory with one frame. -/
def sE : St := { mem := Mem.empty.pushFrame }

/-- The map: no allocation yet. -/
def μE : MemMap := Equiv.Ops.MemMap.empty

/-- LLVM2Lean's `%p = alloca i32, align 4`. -/
def iP : Inst := .alloca (.int 32) 32 (.const (.int 32 1)) 4 false

/-- A module with no entities. -/
def mE : Module := {}

/-- A function whose block 0 is `%p = alloca i32, align 4; br label %0`. -/
def fnE : Func :=
  { name := "f", ty := default,
    blocks := #[{ idom := none, inherit := 0, params := [], insts := [iP], term := .br ⟨0, []⟩ }] }

/-- `SemCfg`'s defaults: no stack budget (`GlueF1`). -/
def cfgE : SemCfg := {}

/-! ## The premises of `alloca_sim3` -/

theorem hI : Equiv.Corr.InstRel mE [] (.IId xp)
    (.INSTR_Alloca (.DTYPE_Base (.DTYPE_I 32)) [al4]) [] iP :=
  .alloca (TyRel.int 32) rfl .none (by unfold Equiv.Corr.AlignRel; exact (rfl : (_ : Int) = _))

theorem hF : ∀ defs ha, Equiv.Corr.instrOkD3 false defs ha
    (.IId xp, .INSTR_Alloca (.DTYPE_Base (.DTYPE_I 32)) [al4]) = true :=
  fun _ _ => rfl

theorem hw : LLVM2Lean.IR.Inst.wf mE #[] iP = .ok () := by decide +kernel

theorem hM : Equiv.Ops.MemF3 μE σE sE.mem :=
  (Equiv.Ops.MemF3Examples.memF3_empty _ fun _ _ => rfl).push

theorem hL : LocalsLive μE sE.mem none Maps.empty #[] := by
  refine ⟨?_, fun w hw => by simp at hw⟩
  intro x v hx
  exact absurd hx (by simp [Maps.lookup, Maps.empty, Vellvm.Syntax.RawIdMaps.RM.find,
    Vellvm.Syntax.RawIdMaps.RM.empty])

theorem hA : sE.accessFree = true := by decide +kernel

theorem hVf : ∃ fs fr, σE.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr :=
  ⟨_, _, rfl⟩

theorem hfr : sE.mem.frames ≠ [] := by decide +kernel

/-- **`alloca_sim3` at the entry state.** -/
theorem allocaP_sim3 :
    CodeSim3 cfgE mE 0 fnE 0 Orc.zero μE [] #[] none Maps.empty #[] σE sE [allocaP] [iP] :=
  alloca_sim3 cfgE 0 fnE 0 Orc.zero rfl (Equiv.Sim.Instr.EnvRel.nil _ _) hI hF (by simp) hw hM hL hA
    hVf hfr

/-! ## Alternatives 2 and 3 do not apply -/

/-- The test for alternative 2's LLVM2Lean run: UB with no event. -/
def isUb {α : Type} : FVM.T LLVM2Lean.IR.Event (Except LLVM2Lean.IR.Outcome α × St) → Bool
  | .ret [] (.error (.ub _), _) => true
  | _ => false

/-- A callee for the block (never called: the block has no call). -/
def callE : CallTarget → M Ret := fun _ => pure (.ret .unit)

/-- **LLVM2Lean's real `alloca` succeeds**: the block `alloca; br label %0` jumps, it is not UB. -/
theorem lstep_not_ub :
    isUb ((blockStep (instsB cfgE mE callE 0 fnE 0 (.br ⟨0, []⟩) #[] [iP])).run Orc.zero sE) =
      false := by
  decide +kernel

/-- **No excuse at the entry**: `MemBoundFails` fails for `allocaP` at `σE` (no live Vellvm byte,
`align 4`, the next key small), and `ExcusedRest` says nothing of an `alloca`. -/
theorem not_excused_entry : ¬ ExcusedI3 μE σE sE.mem Maps.empty allocaP := by
  rintro (⟨n, hn, hb⟩ | h)
  · have h1 : allocaCountV Maps.empty [al4] = some 1 := by decide +kernel
    rw [h1] at hn; cases hn
    rw [← Equiv.Bridge.MemExamples.nextKey_eq] at hb
    exact absurd hb (by decide +kernel)
  · exact h

/-- **`alloca_sim3`'s ok case at the entry state**: alternatives 2 and 3 are refuted. -/
theorem allocaP_sim3_ok : ∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
    CodeOk3 cfgE mE 0 fnE 0 Orc.zero μE [] #[] none Maps.empty #[] σE sE [allocaP] [iP]
      μ' l' ρ' σ' s' := by
  rcases allocaP_sim3 with h | ⟨msg, why, s', -, hL'⟩ | ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1,
      s1, hpre, -, -, -, hx, hhead⟩
  · exact h
  · have := hL' callE (.br ⟨0, []⟩) []
    have h2 := lstep_not_ub
    rw [List.append_nil] at this
    rw [this] at h2
    cases h2
  · cases pre1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hpre
      obtain ⟨rfl, -⟩ := hpre
      obtain ⟨rfl, rfl, -, rfl, rfl⟩ := hhead rfl
      exact absurd hx not_excused_entry
    | cons a pre1 =>
      simp only [List.cons_append, List.cons.injEq] at hpre
      obtain ⟨-, h⟩ := hpre
      exact absurd h.symm (by simp)

/-- **`AllocaFresh` produced by `alloca_sim3`** on the concrete `alloca` at the concrete entry
state: the ok case that `alloca_sim3` proves there carries it. -/
theorem allocaP_fresh_real : ∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
    CodeOk3 cfgE mE 0 fnE 0 Orc.zero μE [] #[] none Maps.empty #[] σE sE [allocaP] [iP]
      μ' l' ρ' σ' s' ∧ AllocaFresh μE [allocaP] l' := by
  obtain ⟨μ', l', ρ', σ', s', h⟩ := allocaP_sim3_ok
  exact ⟨μ', l', ρ', σ', s', h, h.2.2.2.2.2.1⟩

end Equiv.Sim.InstrF3.AllocaSimExamples
