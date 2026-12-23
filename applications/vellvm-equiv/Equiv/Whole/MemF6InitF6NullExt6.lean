import Equiv.Whole.MemF6InitF6Ext6
import Equiv.Whole.MemF6InitF6Null
import Equiv.Whole.MemF6InitF6NullGlob

/-!
# the `null` bytes' premises of (A)

`MemF6InitF6Ext6.memF6_init_main0_ext6` / `memF6_init_argc_ext6` take `NullEntry6Main0 p m` /
`NullEntry6Argc p m` (`NullBytesFrag` at the entry) as named premises. This file discharges them for
every `InF6` program with `CorrP`, from `MemF6InitF6Null`'s steps:

* `nullBytesFrag_allocs`: before the initialisers `NullBytesFrag` is vacuous (no `null` byte);
* `nullBytesFrag_chain`: the initialiser loop, an `NChain` from `initModule`'s `IChain6` zipped with
  Vellvm's `VStores`;
* `nullBytesFrag_main_varargs`: `i32 @main()`'s varargs `alloca`/`store` on the pushed frame.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.MemF6InitF6NullExt6

open Equiv.Whole.MemF6InitF6Ext6 (NullEntry6Main0 NullEntry6Argc)
open Equiv.Fragment (InF6)
open Equiv.Corr (CorrP)
open LLVM2Lean.IR (Module)

set_option autoImplicit false

/-- **`NullEntry6Main0` for every `InF6` program with `CorrP`**. -/
theorem nullEntry6Main0_of_F6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m) : NullEntry6Main0 p m := by
  intro e he o _ sL hrun σ1 σ2 va hal hst μ hinv hblk hback
  -- LLVM2Lean: the initialiser loop's `NullBytesFrag`, at its own map
  obtain ⟨μc, -, hcb, hcn⟩ :=
    MemF6InitF6NullGlob.nullBytesFrag_initModule6 p m hp hc e he o sL hrun
  -- Vellvm: the entry's bytes besides the globals' are `build_main_args`'
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, -, -, -, -, hP4⟩ := he
  obtain ⟨hV, -, -, -⟩ := hP4
  have hgi := EntryF6PtrInit.globInitPtr6_of_F6 hp hc
  have hM6 := EntryF6Ptr.modF6_of_F6 EntryF6PtrLow.globalOkD6 hp hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := EntryF6PtrA.vpre_split6 hM6 hgi hba hV
  have hN : MemF6InitF6Ptr.NullBytesFrag μ s0.1 sL.mem :=
    MemF6InitF6NullGlob.nullBytesFrag_transfer hcn hcb hinv.rel.inj hblk hS.args
      (fun aid b base hι _ => hback aid b base hι) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
  -- the varargs `alloca` and `store`
  exact MemF6InitF6Null.nullBytesFrag_main_varargs hinv hN rfl _ 1 none (by decide +kernel)
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst)

/-- **`NullEntry6Argc` for every `InF6` program with `CorrP`**. -/
theorem nullEntry6Argc_of_F6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p)
    (hc : CorrP p m) : NullEntry6Argc p m := by
  intro e he o _ f pl sL hrun μ hinv hblk hback
  -- LLVM2Lean: `initModule`, then `argvSetupL`'s two blocks past `initModule`'s
  obtain ⟨s1, h1, h2⟩ := MemF6InitF6.mainSetupL_split hrun
  obtain ⟨μc, -, hcb, hcn⟩ :=
    MemF6InitF6NullGlob.nullBytesFrag_initModule6 p m hp hc e he o s1 h1
  have hA := (letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main;
    Equiv.Ops.MemInvInitF4.argvSetupL_inv s1.mem s1.addrs).run (o := o) (s := s1) ⟨rfl, rfl⟩
  rw [h2] at hA
  obtain ⟨-, pl', c, c2, str, m1, mB, -, e1, e2, e3⟩ := hA
  -- Vellvm: `argv`'s bytes at the entry are `build_main_args`'
  rcases e with ⟨F, fv, a, s0, x0⟩
  obtain ⟨-, -, -, -, -, hP4⟩ := he
  obtain ⟨hV, -, -, -⟩ := hP4
  have hgi := EntryF6PtrInit.globInitPtr6_of_F6 hp hc
  have hM6 := EntryF6Ptr.modF6_of_F6 EntryF6PtrLow.globalOkD6 hp hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := EntryF6PtrA.vpre_split6 hM6 hgi hba hV
  refine MemF6InitF6NullGlob.nullBytesFrag_transfer hcn hcb hinv.rel.inj hblk hS.args
    (fun aid b base hι hn => ?_) (fun b hb => ?_)
  · rcases hback aid b base hι with ⟨j, hj, hb, -⟩ | ⟨hA, -⟩
    · exact ⟨j, hj, hb⟩
    · exact absurd hA hn
  · rw [e3]
    exact Equiv.Ops.MemInvInitF4.argv_old e1 e2 hb

end Equiv.Whole.MemF6InitF6NullExt6
