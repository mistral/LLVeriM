import Equiv.Ops.MemF3InitF4Const

/-!
# ModF4-free ports of two F4 entry helpers

`MemF3InitF4Live.globalsLive_of_blk` and `MemF3InitF4Const.constBlocksGlobal_of_init` take
`hM : ModF4 q m` but read only its `globals` field, the `GlobalRel` correspondence of the globals.
The two ports below take that field directly as
`hR : Forall2 (GlobalRel m) q.m_globals m.globals.toList`, which `CorrWith.globals` gives for every
`Corr q m` (`MemPtrsEntry6Init.hR_of_corr`). The proofs are the originals with `hM.globals`
replaced by `hR`. They serve the F6 entry without `ModF4` (`memF6_init_{main0,argc}_ext6`).

Each port is no stronger in its premises than its original: `globalsLive_of_blk6_of_modF4` and
`constBlocksGlobal_of_init6_of_modF4` recover the originals from `hM.globals`. Rule 6 is the
originals' (`MemF3InitF4LiveExamples`, `MemF3InitF4ConstExamples`), through those two lemmas.
-/

namespace Equiv.Whole.MemF6InitHelpers6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemEntryMain Equiv.Ops.MemF3InitF4 Equiv.Ops.MemF3InitF4Live
open Equiv.Ops.MemF3InitF4Const
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **`globalsLive_of_blk` without `ModF4`**: `hM.globals` is the premise `hR`. -/
theorem globalsLive_of_blk6 {μ : MemMap} {q : mcfg dtyp} {m : Module} {genv : rmap dvalue}
    {s : St} (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hRel : GlobalsRel μ q genv s) (hB : GlobalsBlk μ q m genv s.mem)
    (hK : GlobalsMeta m s.mem) (hpad : μ.pad = padF4 m) (hnp : NoInitPad m) :
    GlobalsLiveE μ m genv s := by
  intro i gl hgl
  have hgl' : m.globals.toList[i]? = some gl := by rw [Array.getElem?_toList]; exact hgl
  have hlen := Forall2_length hR
  have hi : i < q.m_globals.length := by
    rw [hlen]; exact (List.getElem?_eq_some_iff.1 hgl').1
  obtain ⟨hid, -⟩ := forall2_getElem? hR (List.getElem?_eq_getElem hi) hgl'
  obtain ⟨pv, pl, hf, hpl, hr⟩ := hRel i _ (List.getElem?_eq_getElem hi)
  obtain ⟨aid, base, k, gl', hf', hb, -, hgl'', hk, -⟩ := hB i _ (List.getElem?_eq_getElem hi)
  rw [hgl'] at hgl''; cases hgl''
  obtain ⟨k', hk', hkind, hlive, hhid⟩ := hK i gl hgl'
  rw [hf] at hf'; cases hf'
  refine ⟨_, pl, ?_, hpl, hr, base, aid, i + 1, base, k', rfl, hb, hk', hkind, hlive, hhid,
    fun o => by rw [hpad]; exact padF4_false hnp _ o⟩
  rw [← hid]; exact hf

/-- **`constBlocksGlobal_of_init` without `ModF4`**: `hM.globals` is the premise `hR`. -/
theorem constBlocksGlobal_of_init6 {q : mcfg dtyp} {m : Module} {μ : MemMap} {genv : rmap dvalue}
    {mem : Mem} (hR : Equiv.Corr.Forall2 (Equiv.Corr.GlobalRel m) q.m_globals m.globals.toList)
    (hinj : μ.ι.Injective) (hB : GlobalsBlk μ q m genv mem)
    (hconst : ∀ b k, mem.meta? b = some k → k.kind = .const → b ≠ 0 →
      ∃ j gl, b = j + 1 ∧ m.globals.toList[j]? = some gl ∧ gl.isConst = true) :
    ConstBlocksGlobalE q μ mem genv := by
  intro aid b r k hb hk hc
  obtain ⟨j, gl, rfl, hgl, hcon⟩ := hconst _ k hk hc (hinj.1 _ _ _ hb)
  have hlen := forall2_length hR
  have hj : j < q.m_globals.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.1 hgl).1
  have hR' := forall2_getElem? hR (List.getElem?_eq_getElem hj) hgl
  obtain ⟨aid', base, -, -, hf, hb', -⟩ := hB j _ (List.getElem?_eq_getElem hj)
  obtain rfl := hinj.2 _ _ _ _ _ hb hb'
  exact ⟨q.m_globals[j], _, base, List.getElem_mem hj, hR'.2.2.1 ▸ hcon, hf, rfl⟩

/-- The original is an instance of the port (`ModF4.globals`). -/
theorem globalsLive_of_blk6_of_modF4 {μ : MemMap} {q : mcfg dtyp} {m : Module}
    {genv : rmap dvalue} {s : St} (hM : ModF4 q m) (hRel : GlobalsRel μ q genv s)
    (hB : GlobalsBlk μ q m genv s.mem) (hK : GlobalsMeta m s.mem) (hpad : μ.pad = padF4 m)
    (hnp : NoInitPad m) : GlobalsLiveE μ m genv s :=
  globalsLive_of_blk6 hM.globals hRel hB hK hpad hnp

/-- The original is an instance of the port (`ModF4.globals`). -/
theorem constBlocksGlobal_of_init6_of_modF4 {q : mcfg dtyp} {m : Module} {μ : MemMap}
    {genv : rmap dvalue} {mem : Mem} (hM : ModF4 q m) (hinj : μ.ι.Injective)
    (hB : GlobalsBlk μ q m genv mem)
    (hconst : ∀ b k, mem.meta? b = some k → k.kind = .const → b ≠ 0 →
      ∃ j gl, b = j + 1 ∧ m.globals.toList[j]? = some gl ∧ gl.isConst = true) :
    ConstBlocksGlobalE q μ mem genv :=
  constBlocksGlobal_of_init6 hM.globals hinj hB hconst

end Equiv.Whole.MemF6InitHelpers6
