import Equiv.Whole.MemF6InitF6Ext6
import Equiv.Whole.MemF6InitF6Null
import Equiv.Whole.MemF6InitF6NullCore

/-!
# `NullBytesFrag` from one map to another

`MemF6InitF6Ext6.NullEntry6Main0` / `NullEntry6Argc` conclude `NullBytesFrag μ` at an *arbitrary*
map `μ` related to Vellvm's entry state (`MemInv`) that places global `j` at block `j + 1`
(`GlobalsBlk`) and maps nothing else but `argv` (the back map). The initialiser loop gives
`NullBytesFrag` at its own map `μc` (`nullBytesFrag_initModule6`). This file moves it to `μ`:

* `nullBytesFrag_transfer`: a `null` byte owned by `aid` with `μ.ι.blockOf aid = (b, base)`. If `aid`
  is one of `argv`'s ids (1/2), its bytes are `build_main_args`' (`ArgsBytes`), whose only pointer
  is the string's `(16, some [2])` (`MemInvInitMain.a4_ptr`), so no `null` byte is owned by it.
  Otherwise `b = j + 1` for a global `j`; `GlobalsBlk μ` and injectivity make `aid` global `j`'s id
  at `genv`'s base, and `GlobalsBlk μc` reads the same `genv` entry, so `μc.ι.blockOf aid = (b, base)`
  and `μc`'s fragment at `M` is `M'`'s (`M'` keeps `M`'s blocks: `hkeep`).
* `nullBytesFrag_initModule6`: the initialiser loop's `NullBytesFrag` at `initModule`'s end memory,
  at the loop's own map: `MemInvInitF6Back.memInv_globalsBlk_null6` (`MemF6InitF6NullCore`), after
  `initModule_run_inv6`, `vpre_split6` and `entry_a4`, as in `memInv_init_F6_main0_back`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`, once `MemF6InitF6NullCEval.constEval_noprov`
is proved.
-/

namespace Equiv.Whole.MemF6InitF6NullGlob

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Interfaces.Pointer
open Equiv.Bridge Equiv.Ops
open Equiv.Whole.MemF6InitF6Ptr (NullBytesFrag)
open Equiv.Whole.F6 (Entry6)
open Equiv.Fragment (InF6)
open Equiv.Corr (CorrP lower)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- **`NullBytesFrag` moves to any map with the same globals' blocks** (module docstring): from
`μc` at `M` to `μ` at `M'`, when both place each global at its `genv` pointer's block
(`GlobalsBlk`), `μ` maps only globals and `argv` (whose bytes are `build_main_args`', `ArgsBytes`),
and `M'` keeps `M`'s blocks' records and bytes. -/
theorem nullBytesFrag_transfer {q : mcfg dtyp} {m : Module} {genv : rmap dvalue} {s : VState}
    {μc μ : MemMap} {M M' : Mem}
    (hcn : NullBytesFrag μc s M) (hcb : MemInvInitF4.GlobalsBlk μc q m genv M)
    (hinj : μ.ι.Injective) (hb : MemInvInitF4.GlobalsBlk μ q m genv M')
    (hargs : MemInvInitMain.ArgsBytes s)
    (hback : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ¬ RelF6.ArgvAid aid →
      ∃ j, j < q.m_globals.length ∧ b = j + 1)
    (hkeep : ∀ b, b < M.blocks.size →
      M'.meta? b = M.meta? b ∧ ∀ o, M'.byteAt b o = M.byteAt b o) :
    NullBytesFrag μ s M' := by
  intro x i aid b base k hr hι hk hal
  by_cases hA : RelF6.ArgvAid aid
  · have h4 := (hargs x _ aid hA).1 hr
    have := congrArg Prod.snd (MemInvInitMain.a4_ptr h4)
    exact absurd (Option.some.inj this) (List.cons_ne_nil _ _).symm
  obtain ⟨j, hj, rfl⟩ := hback aid b base hι hA
  obtain ⟨aid', base', -, -, hf, hι', -⟩ := hb j _ (List.getElem?_eq_getElem hj)
  obtain rfl := hinj.2 aid aid' (j + 1) base base' hι hι'
  rw [hι] at hι'
  cases hι'
  obtain ⟨aidc, basec, kc, -, hfc, hιc, -, -, hkc, -⟩ := hcb j _ (List.getElem?_eq_getElem hj)
  rw [hf] at hfc
  cases hfc
  obtain ⟨hm, hby⟩ := hkeep (j + 1) (MemInvInitF4.lt_of_meta hkc)
  rw [hm] at hk
  obtain ⟨q', j', as, hfr⟩ := hcn x i aid (j + 1) base k hr hιc hk hal
  exact ⟨q', j', as, by rw [hby]; exact hfr⟩

/-- **The initialiser loop's `NullBytesFrag`** at `initModule`'s end memory, at the loop's own map
`μc` (with `MemInv` and `GlobalsBlk`) (module docstring). -/
theorem nullBytesFrag_initModule6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m) (e) (he : Entry6 p e) (o : Orc) (sI : St)
    (hrun : (letI : Who := Who.main; (initModule m : M Unit)).run o St.init = .ret [] (.ok (), sI)) :
    ∃ μc, MemInv μc e.2.2.2.1.1 sI.mem ∧
      MemInvInitF4.GlobalsBlk μc (lower p) m e.2.2.2.1.2.2 sI.mem ∧
      NullBytesFrag μc e.2.2.2.1.1 sI.mem := by
  have hM6 := EntryF6Ptr.modF6_of_F6 EntryF6PtrLow.globalOkD6 hp hc
  have hgi := EntryF6PtrInit.globInitPtr6_of_F6 hp hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  have hGO := MemInvInitF6Back.globOnly_of_corrWith hw
  obtain ⟨ps, mG, mC, hGc, hF, hps, hI⟩ :=
    Equiv.Ops.MemInvInitF6L.initModule_run_inv6
      (Equiv.Ops.MemInvInitF6L.initFixes_of_globals hM6.globals) hrun
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, -, -, -, -, hP4⟩ := he
  obtain ⟨hV, -, -, -⟩ := hP4
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := EntryF6PtrA.vpre_split6 hM6 hgi hba hV
  obtain ⟨μ0, h0, hun0, hpad0, -, -, g0, hg0⟩ := Equiv.Ops.MemInvInitF4.entry_a4 (Equiv.Ops.MemInvInitF4.padF4 m)
  exact MemInvInitF6Back.memInv_globalsBlk_null6 hM6 hGO h0 hun0 hpad0 hg0 hS.toVSplitG6 hps hGc hF hI

end Equiv.Whole.MemF6InitF6NullGlob
