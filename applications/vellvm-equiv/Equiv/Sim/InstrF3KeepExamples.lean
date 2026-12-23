import Equiv.Sim.InstrF3

/-!
# `CodeKeep` and `AllocaFresh`: instances and mutations

Rule-6 pairs for two conjuncts of `CodeSim3`'s ok case (`CodeOk3`):
- `CodeKeep`. Instance: `%1 = alloca i32` keeps the earlier local
  `%0` and every block record. Mutation: a step that also changes `%0`, which `pre` does not
  define, fails `CodeKeep`.
- `AllocaFresh`. Instance: `%1 = alloca i32` holding a pointer into allocation 3, which
  `μ` does not map. Mutation: with allocation 3 already mapped by `μ`, `AllocaFresh` fails.
-/

namespace Equiv.Sim.InstrF3.KeepExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory
open Equiv.Bridge (MemMap PtrMap)

local instance : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main

/-- `%1 = alloca i32`. -/
def allocaCode : code dtyp := [((.IId (.Anon 1), .INSTR_Alloca (.DTYPE_Base (.DTYPE_I 32)) []), [])]

/-- The pointer `%1` holds: address 16 in allocation 3. -/
def p3 : dvalue := Equiv.Ops.vptr ((16 : Z), some [3])

/-- The locals before the step: `%0` a pointer with no allocation. -/
def l0 : local_env := Maps.add (Anon 0 : raw_id) (Equiv.Ops.vptr ((8 : Z), some [])) Maps.empty

/-- The locals after the step: `%1` added. -/
def l1 : local_env := Maps.add (Anon 1 : raw_id) p3 l0

/-- A step that also overwrites `%0`. -/
def l1bad : local_env := Maps.add (Anon 0 : raw_id) (Equiv.Ops.vptr ((9 : Z), some [])) l1

/-- A map with no allocation. -/
def μ0 : MemMap := ⟨PtrMap.empty, fun _ => 0, fun _ _ => false, fun _ => false⟩

/-- A map where allocation 3 is already mapped (to block 5 at base 16). -/
def μ3 : MemMap := ⟨⟨fun aid => if aid = 3 then some (5, 16) else none⟩, fun _ => 4,
  fun _ _ => false, fun _ => false⟩

/-- Instance: the `alloca` adds `%1` only and keeps the records (same memory). -/
theorem keep_alloca (m : LLVM2Lean.IR.Mem) : CodeKeep m m allocaCode l0 l1 :=
  CodeKeep.add (fun _ _ h => h) (fun fr h _ hb => ⟨fr, h, hb⟩) (fun _ fr h _ hb => ⟨fr, h, hb⟩)

/-- Mutation: changing `%0`, which `allocaCode` does not define, breaks `CodeKeep`. -/
theorem not_keep_overwrite (m : LLVM2Lean.IR.Mem) : ¬ CodeKeep m m allocaCode l0 l1bad := by
  intro h
  have := h.1 (Anon 0) (by decide)
  simp [l1bad, l1, l0, Equiv.Sim.RMLaw.lookup_add, Equiv.Ops.vptr] at this
  exact absurd (congrArg Prod.fst this) (by decide)

/-- Instance: allocation 3 is fresh for `μ0`. -/
theorem fresh_alloca : AllocaFresh μ0 allocaCode l1 :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- Mutation: allocation 3 is not fresh for `μ3`. -/
theorem not_fresh_mapped : ¬ AllocaFresh μ3 allocaCode l1 := by
  intro h
  have := h (Anon 1) _ _ _ 16 3 (List.mem_singleton_self _)
    (by simp [l1, p3, Equiv.Sim.RMLaw.lookup_add, Equiv.Ops.vptr])
  simp [μ3] at this

end Equiv.Sim.InstrF3.KeepExamples
