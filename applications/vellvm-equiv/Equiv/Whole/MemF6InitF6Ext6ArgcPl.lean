import Equiv.Ops.MemInvInitF6L
import Equiv.Ops.MemF3InitF4Live

/-!
# `argv`'s pointer block at `@main(i32, ptr)`'s entry

`MemPtrsEntry6Init.Ext6Argc` has
conjuncts about `argv`'s pointer `pl` (the block `mainSetupL` allocates last and returns as
`@main`'s second argument) that depend only on `mainSetupL`'s `allocGlobal` tail, not on the map:

* `argvPl_meta6`: `pl`'s block has metadata, of kind `.global`, alive and visible, and
  `pl.tags = []`;
* `argvPl_pad6`: no padding under a map with `μ.pad = padF4 m` when `NoInitPad m`.

These are `MemF6InitF6.memF6_init_argc_ext`'s `hm`/`hpl` steps without `heval` (`ModF4`): the run is
inverted by `MemInvInitF6L.mainSetupL_run_inv6` (`IChain6`, at `hfix`), whose `hfix` is
`MemInvInitF6L.initFixes_of_globals` at `CorrWith.globals`.
-/

namespace Equiv.Whole.MemF6InitF6Ext6ArgcPl

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MemInvInitF6L

set_option autoImplicit false

/-- **`argv`'s pointer block after `mainSetupL`** (`Ext6Argc`'s `pl` conjuncts): the block of the
pointer `mainSetupL` passes as `@main`'s `argv` is mapped, a `.global`, alive and not hidden, and
the pointer has no tags. No `heval`: the run is inverted with `mainSetupL_run_inv6` at `hfix`. -/
theorem argvPl_meta6 {m : Module} {f : FnId} {o : Orc} {sL : St} {pl : Ptr}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes StG.mem (Const.eval c : M Val)))
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    (sL.mem.meta? pl.blk).isSome = true ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, sL.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] := by
  obtain ⟨-, -, -, -, -, -, -, -, c, c2, str, m1, mB, -, e2, e3⟩ := mainSetupL_run_inv6 hfix hrun
  obtain ⟨hpl, -, -, x, hx⟩ := allocGlobal_eq e2
  have hm : sL.mem.meta? pl.blk = some
      { size := 16, align := 8, addr := BitVec.ofNat 64 x, kind := .global, space := 0,
        region := .all, unnamed := false, label := false, copy := false, startsDead := false,
        live := .alive } := by
    rw [e3, LLVM2Lean.IR.Mem.meta?_writeBytes, hpl]; simpa using hx
  refine ⟨by rw [hm]; rfl, fun k hk => ?_, fun k hk => ?_, by rw [hpl]⟩
  · rw [hm] at hk; cases hk; rfl
  · rw [hm] at hk; cases hk; exact ⟨rfl, rfl⟩

/-- **No padding at any block** (`Ext6Argc`'s `∀ o, μ0.pad pl.blk o = false`, and the id-2 block's
`∀ o, μ0.pad b o = false`): a map with `μ.pad = padF4 m` pads nothing when `NoInitPad m`
(`MemF3InitF4Live.padF4_false`). -/
theorem argvPl_pad6 {m : Module} {μ : Equiv.Bridge.MemMap}
    (hnp : Equiv.Ops.MemF3InitF4Live.NoInitPad m) (hP : μ.pad = padF4 m) (b : BlockId) :
    ∀ o, μ.pad b o = false := fun o => by
  rw [hP]; exact Equiv.Ops.MemF3InitF4Live.padF4_false hnp _ o

end Equiv.Whole.MemF6InitF6Ext6ArgcPl
