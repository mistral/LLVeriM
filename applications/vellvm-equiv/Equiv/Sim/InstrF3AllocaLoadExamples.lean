import Equiv.Sim.InstrF3Code
import Equiv.Sim.InstrF3ExcusedExamples

/-!
# An excused load after a real `alloca`

`ExcusedI3`/`ExcusedRest` at the locals and memories
that `%p = alloca i32, align 4` really produces, for the next instruction
`%v = load i32, ptr %p, align 8`; the mutation `align 4` is not excused there; and the
generic step `CodeSim3.excused_after`, which turns the ok case of a nonempty prefix and an excuse at
its end into `CodeSim3`'s alternative 3 (`pre1 ≠ []`).

```llvm
define void @f() {
  %p = alloca i32, align 4
  %v = load i32, ptr %p, align 8   ; excused: D-0050 (Vellvm) and D-0009 (LLVM2Lean)
  ret void
}
```

The states are computed, not written down:
- Vellvm (`allocaV`): `MemPush`, then `handle_memoryM (Alloca i32 1 (some 4))` from
  `initial_state`, run as `memM_interp` does (`MemExamples.runMem`). The result is the pointer
  `(4, some [1])` (`allocaV_ptr`): allocation 1 at address 4.
- LLVM2Lean (`mA`): `Mem.empty.pushFrame.alloca 4 4 false 4` (oracle answer 4): block 1, size 4,
  alignment 4, address 4 (`mA_meta`).
- The map `μA` (allocation 1 ↦ block 1 at base 4, 4 bytes) relates them: `allocaA_memRel`
  (`MemRel`, kernel-checked by `memRel?`).

`AllocaFresh` at this real step (`allocaP_fresh`: allocation 1 is unmapped by the entry's empty
map) and its mutation (`allocaP_not_fresh_after`: against `μA` it is mapped).

At that state `load i32, ptr %p, align 8` is excused twice: Vellvm's `assert_alignment` rejects
address 4 for 8 (`VAlignFails`, D-0050), and LLVM2Lean's block is not 8-aligned at every layout
(`BlockExcused`'s D-0009 disjunct, `4 % 8 ≠ 0`). Both instances are given
(`load8_excused_valign`, `load8_excused_block`). The mutation `align 4` is excused by neither
(`load4_not_excused`), so the excuse comes from the alignment and not from the state.

Every proof is `decide +kernel` or `decide` (the kernel evaluates), with the 3 standard axioms.
-/

namespace Equiv.Sim.InstrF3.AllocaLoadExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory (handle_memoryM MemoryModelPrimitivesV)
open Vellvm.Semantics.Interfaces.Memory (memM initial_state)
open Vellvm.Semantics.LLVMEvents (MemPush Alloca)
open Equiv.Bridge (MemMap VState)
open Equiv.Bridge.MemExamples (runMem final ok)
open Equiv.Sim.InstrF3.ExcusedExamples (xp al4 al8 ldP)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-! ## The state `%p = alloca i32, align 4` reaches -/

/-- `%p = alloca i32, align 4`. -/
def allocaP : (instr_id × instr dtyp) × Equiv.Corr.VMd :=
  ((.IId xp, .INSTR_Alloca (.DTYPE_Base (.DTYPE_I 32)) [al4]), [])

/-- Vellvm's memory events of the function entry and of `allocaP` (`Denotation.lean:583`:
`Alloca dt 1 (explicit_alignment anns)`). -/
def allocaV : memM dvalue := do
  handle_memoryM MemPush
  handle_memoryM (Alloca (.DTYPE_Base (.DTYPE_I 32)) (N.ofNat 1)
    (Vellvm.Semantics.Attributes.explicit_alignment [al4]))

/-- Vellvm's state after `allocaP`. -/
def σA : VState := final allocaV

/-- The pointer test of `allocaV`'s result, in a form the kernel reduces. -/
def ptrIs (a0 : Z) (aid0 : N) : Option (VState × dvalue) → Bool
  | some (_, .DVALUE_Base (.DVALUE_Pointer (a, some [aid]))) =>
      let z : Z := a
      decide (z = a0) && decide (aid = aid0)
  | _ => false

theorem of_ptrIs {a0 : Z} {aid0 : N} (r : Option (VState × dvalue)) (h : ptrIs a0 aid0 r = true) :
    ∃ σ, r = some (σ, Equiv.Ops.vptr (a0, some [aid0])) := by
  unfold ptrIs at h
  split at h
  · rename_i σ a aid
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨σ, rfl⟩
  · cases h

/-- **Vellvm's `alloca` returns `(4, some [1])`**: allocation 1 at address 4. -/
theorem allocaV_ptr : ∃ σ, runMem allocaV initial_state = some (σ, Equiv.Ops.vptr ((4 : Z), some [1])) :=
  of_ptrIs _ (by decide +kernel)

/-- LLVM2Lean's memory after the entry and `allocaP` (`alloca 4 4`, oracle answer 4). -/
def mA : LLVM2Lean.IR.Mem := ok do
  return (← LLVM2Lean.IR.Mem.empty.pushFrame.alloca 4 4 false 4).2

/-- Its block 1: 4 bytes, alignment 4, at address 4, an alive stack block. -/
def kA : LLVM2Lean.IR.BlockMeta :=
  { size := 4, align := 4, addr := 4, kind := .stack, live := .alive }

theorem mA_meta : mA.meta? 1 = some kA := by decide +kernel

/-- The map: allocation 1 at block 1, base 4, 4 bytes. -/
def μA : MemMap := MemMap.ofList [(N.ofNat 1, 1, Z.ofInt 4)] [(N.ofNat 1, 4)] []

/-- **The two states are related** (`MemRel`, by the kernel-evaluated checker `memRel?`). -/
theorem allocaA_memRel : Equiv.Bridge.MemRel μA σA mA :=
  (Equiv.Bridge.memRel?_sound (gs := []) (by decide +kernel)).1

/-- The locals after `allocaP`: `%p` holds Vellvm's result. -/
def lA : local_env := Maps.add xp (Equiv.Ops.vptr ((4 : Z), some [1])) Maps.empty

theorem atom_pA : atomVal3 lA (some Equiv.Ops.ptrT) (.EXP_Ident (.ID_Local xp)) =
    some (Equiv.Ops.vptr ((4 : Z), some [1])) := by
  simp only [atomVal3, Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal, lA,
    Equiv.Sim.RMLaw.lookup_add_eq]

/-- `AllocaFresh` at the real step: before `allocaP` no allocation is mapped (the entry's empty map),
so `%p`'s allocation 1 is fresh. -/
theorem allocaP_fresh : AllocaFresh (MemMap.ofList [] [] []) [allocaP] lA := by
  intro _ _ _ _ _ _ _ _
  rfl

/-- Mutation: against the map after the step (`μA`, allocation 1 already mapped) it is not fresh. -/
theorem allocaP_not_fresh_after : ¬ AllocaFresh μA [allocaP] lA := by
  intro h
  have := h xp _ _ _ 4 1 (List.mem_singleton_self _) (by
    simp only [lA, Equiv.Sim.RMLaw.lookup_add_eq])
  exact absurd this (by decide)

/-! ## `load i32, ptr %p, align 8` is excused there; `align 4` is not -/

/-- Vellvm's check: address 4 is not 8-aligned (`VAlignFails`, D-0050). -/
theorem valign8 : VAlignFails (Equiv.Ops.vptr ((4 : Z), some [1])) [al8] :=
  ⟨_, _, rfl, rfl, by decide +kernel, fun h => by cases h⟩

/-- LLVM2Lean's check: block 1 (alignment 4) is not 8-aligned at every layout (D-0009). -/
theorem block8 : BlockExcused μA 1 kA ((4 : Z).toInt - (4 : Z).toInt) 4 8 false := by
  decide +kernel

/-- **Instance (N4)**: the `load … align 8` right after the real `alloca` is `ExcusedI3`, through
Vellvm's alignment check. -/
theorem load8_excused_valign : ExcusedI3 μA σA mA lA (ldP [al8]) :=
  .inr ⟨_, atom_pA, Or.inr (Or.inr valign8)⟩

/-- **Instance (N4)**: the same, through LLVM2Lean's block (`AccessExcused`, D-0009). -/
theorem load8_excused_block : ExcusedI3 μA σA mA lA (ldP [al8]) :=
  .inr ⟨_, atom_pA, Or.inr (Or.inl ⟨4, 1, 1, 4, kA, rfl, by decide, mA_meta, by decide +kernel⟩)⟩

/-- **Mutation (N4)**: at the same state, `load i32, ptr %p, align 4` is not excused: no
`MemBoundFails` (not an `alloca`), 4 bytes, block 1 alive, in range and 4-aligned, and Vellvm's
address 4 is 4-aligned. -/
theorem load4_not_excused : ¬ ExcusedI3 μA σA mA lA (ldP [al4]) := by
  rintro (hb | ⟨a, ha, h0 | ⟨addr, aid, b, base, k, rfl, hι, hk, hx⟩ | ⟨al, p, hal, rfl, hp, -⟩⟩)
  · exact hb
  · exact absurd h0 (by decide +kernel)
  · rw [atom_pA] at ha; cases ha
    have hι' : μA.ι.blockOf 1 = some (1, 4) := by decide
    rw [hι'] at hι; cases hι
    rw [mA_meta] at hk; cases hk
    exact absurd hx (by decide +kernel)
  · rw [atom_pA] at ha; cases ha
    have hal' : Vellvm.Utils.ListUtil.find_option ann_align [al4] = some _ := rfl
    rw [hal'] at hal; cases hal
    exact absurd hp (by decide +kernel)

/-! ## Alternative 3 with a nonempty prefix -/

section Block
open LLVM2Lean.IR (Env Ctx Inst Func Module FnId Label St Who SemCfg)
open FVM (Orc)
variable [Who]

/-- **`CodeSim3`'s alternative 3 from a nonempty prefix**: the ok case of
`pre1` (`CodeOk3`, e.g. from `prefix_sim3` or `alloca_sim3`'s alternative 1) and an excuse of `vi`
at the state it reaches give `CodeSim3` of `pre1 ++ vi :: post`, against any `isp1 ++ isp2` with
`isp1` as long as `pre1`. The head-excuse conjunct (W9) is vacuous since `pre1 ≠ []`. -/
theorem CodeSim3.excused_after {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {o : Orc} {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {pre1 post : code dtyp}
    {vi : (instr_id × instr dtyp) × Equiv.Corr.VMd} {isp1 isp2 : List Inst} {μ1 : MemMap}
    {l1 : local_env} {ρ1 : Env} {σ1 : VState} {s1 : St}
    (hne : pre1 ≠ []) (hlen : isp1.length = pre1.length)
    (hok : CodeOk3 cfg m f fn lb o μ sc Γ ex l ρ σ s pre1 isp1 μ1 l1 ρ1 σ1 s1)
    (hx : ExcusedI3 μ1 σ1 s1.mem l1 vi) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s (pre1 ++ vi :: post) (isp1 ++ isp2) :=
  .inr (.inr ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, rfl, rfl, hlen, hok, hx,
    fun h => absurd h hne⟩)

/-- **The example program's code step** (N4): if `allocaP`'s ok case reaches the concrete state
above (`μA`, `lA`, `σA`, `mA`), then the code `allocaP; load i32, ptr %p, align 8; …` is in
`CodeSim3`'s alternative 3, with `pre1 = [allocaP]`. -/
theorem allocaLoad8_sim3 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {o : Orc} {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {post : code dtyp} {i : Inst}
    {isp2 : List Inst} {ρ1 : Env} {s1 : St} (hm : s1.mem = mA)
    (hok : CodeOk3 cfg m f fn lb o μ sc Γ ex l ρ σ s [allocaP] [i] μA lA ρ1 σA s1) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s ([allocaP] ++ ldP [al8] :: post) ([i] ++ isp2) :=
  CodeSim3.excused_after (List.cons_ne_nil _ _) rfl hok (hm ▸ load8_excused_valign)

end Block

end Equiv.Sim.InstrF3.AllocaLoadExamples
