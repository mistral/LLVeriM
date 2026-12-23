import Equiv.Whole.GlueF4E1ok
import Equiv.Whole.VStep4Examples
import Equiv.Whole.EntryF4
import Equiv.Whole.HniFX
import Equiv.Whole.BaFX

/-!
# The interpreter's own entry satisfies the pin (b')

The prefix lock instantiates
`RelF4Lock.lock_main0_F4`/`lock_main_argc_F4` at a `Reach4` witness `(F, s0, a)`. Those locks need
`FunTable`/`LibTable` at `F`, the entry state `VPre`, and the interpreter's own `argv` pointer, which
`Reach4` does not fix. `RealPin` collects them. This file proves:

* **`realPin_entry`** (non-vacuity): on every F4 module, the interpreter's own table `F`, entry
  state `s0` and arguments `mainArgs (8, some [1])` reach `@main` (the `TauTo` of `Reach4`) and
  satisfy `RealPin`. Argc mains are covered: the interpreter calls every `@main` with the same
  `mainArgs (8, some [1])` (`interpreter_main_entry_F4_pre`; `entry_main_argc_F4` uses the same `pa`).
* **`genvInj_of_vpre`** (`hinj` of `VNormRunner.call_target_unique`): at every `VPre` state of an
  F4 module, distinct definitions are bound to distinct
  values. Source: `interpreter_main_entry_F4_pre`'s `AInv` (`MainEntryF4.Tab`: one fresh aid per
  name), moved to any `VPre` state by `GlueF4.vpre_det`.
* **`realPin_unique`**: `RealPin` fixes `s0` and `a` (the table `F` is constrained only through
  `FunTable`/`LibTable`, which is what the lock quantifies over).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.EntryPinReal

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab)
open Equiv.Whole.GlueF1 (FunTable)
open Equiv.Whole.GlueF4 (LibTable)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **The real entry pin** (b'): `GlueF4.PinF4`, the conjunct `Reach4` carries. The entry state is
the interpreter's (`VPre`), the table `F` has every
definition and every library function at its name's address (`FunTable`, `LibTable`), and
`@main`'s arguments are the interpreter's own `argv` pointer. -/
abbrev RealPin (q : mcfg dtyp) (F : FTab) (s0 : FusedS) (a : List (dtyp × dvalue)) : Prop :=
  Equiv.Whole.GlueF4.PinF4 q F s0 a

/-- The F4 facts about `lower p` that the interpreter's entry lemma takes, from `InF4`/`CorrP`. -/
theorem entry_hyps {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) :
    Equiv.Ops.MemInvInitF4.ModF4 (Equiv.Corr.lower p) m ∧
    (∀ g ∈ (Equiv.Corr.lower p).m_globals, g.g_alias = false) ∧
    (∀ g ∈ (Equiv.Corr.lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false) := by
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  refine ⟨hM, fun g hg => ?_, fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)⟩
  obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
  exact hr.2.2.2.1

/-- **Non-vacuity of the pin**: the interpreter's own `F`, `s0` and arguments reach `@main` and
satisfy `RealPin` (from `interpreter_main_entry_F4_pre`). -/
theorem realPin_entry {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hba : mcfg_block_addresses (Equiv.Corr.lower p) = [])
    (hni : ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    {df : definition dtyp (cfg dtyp)} (hmain : df ∈ (Equiv.Corr.lower p).m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∃ (F : FTab) (fv : dvalue) (s0 : FusedS),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
          (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      RealPin (Equiv.Corr.lower p) F s0 (mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
  obtain ⟨hM, hal, hv⟩ := entry_hyps hp hc
  have hrv : Equiv.Whole.runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull, htab, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (Equiv.Corr.lower p) df rfl hba
      hM.nodup hni hal hv (fun g => Equiv.Ops.GInitF4.iniOf g)
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  exact ⟨F, fv, s0, hrv ▸ h1, hfv, hV, ⟨hnull, htab⟩, hlib, rfl⟩

/-- **The interpreter's own run is in `Reach4`**:
every position that `VSteps4` reaches from the interpreter's own `@main` entry (its `F`, `s0` and
`mainArgs (8, some [1])`, from `realPin_entry`) is a `Reach4` position. So the `PinF4` conjunct of
`Reach4` drops no position of the real run. -/
theorem reach4_of_real {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hba : mcfg_block_addresses (Equiv.Corr.lower p) = [])
    (hni : ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    {df : definition dtyp (cfg dtyp)} (hmain : df ∈ (Equiv.Corr.lower p).m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
    ∃ (F : FTab) (fv : dvalue) (s0 : FusedS),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
          (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
      ∀ x0 x, Equiv.Whole.RunHypF3.VMainEntry (Equiv.Corr.lower p) F fv
          (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 →
        Equiv.Whole.GlueF4.VSteps4 (Equiv.Corr.lower p) F x0 x → Equiv.Whole.GlueF4.Reach4 p F x := by
  obtain ⟨F, fv, s0, ht, -, hP⟩ := realPin_entry hp hc hba hni hmain hn
  exact ⟨F, fv, s0, ht, fun x0 x he hs =>
    (Equiv.Whole.GlueF4.reach4_entry (entry_hyps hp hc).1 hba ht he hP.1 hP.2.1 hP.2.2.1
      hP.2.2.2).steps hs⟩

/-- **`RealPin` fixes the entry state and the arguments** (`GlueF4.vpre_det`). -/
theorem realPin_unique {q : mcfg dtyp} {F F' : FTab} {s0 s0' : FusedS} {a a' : List (dtyp × dvalue)}
    (h : RealPin q F s0 a) (h' : RealPin q F' s0' a') : s0 = s0' ∧ a = a' :=
  ⟨Equiv.Whole.GlueF4.vpre_det h.1 h'.1, h.2.2.2.trans h'.2.2.2.symm⟩

/-- A definition's name is in the entry allocation table (`declTab`: definitions are not
intrinsics). -/
theorem def_mem_tab {q : mcfg dtyp}
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    {d : definition dtyp (cfg dtyp)} (hd : d ∈ q.m_definitions) :
    (dc_name (df_prototype d), DTYPE_Base DTYPE_Pointer) ∈
      Equiv.Ops.MainEntryF4.declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++
        Equiv.Ops.MainEntryF4.globTab q.m_globals := by
  refine List.mem_append_left _ ?_
  unfold Equiv.Ops.MainEntryF4.declTab
  refine List.mem_map.2 ⟨df_prototype d, List.mem_filter.2 ⟨?_, ?_⟩, rfl⟩
  · exact List.mem_append_right _ (List.mem_map_of_mem hd)
  · simp [hni d hd]

/-- **`hinj` at every entry state** (`VNormRunner.call_target_unique`): on an F4 module, at a `VPre`
state, two definitions bound to the same value have the same name. Each name of the entry table is
bound to a pointer with its own aid (`MainEntryF4.Tab`, third clause). -/
theorem genvInj_of_vpre {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hba : mcfg_block_addresses (Equiv.Corr.lower p) = [])
    (hni : ∀ d ∈ (Equiv.Corr.lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    {df : definition dtyp (cfg dtyp)} (hmain : df ∈ (Equiv.Corr.lower p).m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    {s0 : FusedS} (hV0 : Equiv.Ops.MemInvInitF4.VPre (Equiv.Corr.lower p) s0) :
    ∀ d ∈ (Equiv.Corr.lower p).m_definitions, ∀ d' ∈ (Equiv.Corr.lower p).m_definitions, ∀ v,
      Maps.lookup (dc_name (df_prototype d)) s0.2.2 = some v →
      Maps.lookup (dc_name (df_prototype d')) s0.2.2 = some v →
      dc_name (df_prototype d) = dc_name (df_prototype d') := by
  obtain ⟨hM, hal, hv⟩ := entry_hyps hp hc
  obtain ⟨F, fv, s1, -, -, -, -, -, hV, -, -, -, -, -, -, hA, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (Equiv.Corr.lower p) df rfl hba
      hM.nodup hni hal hv (fun g => Equiv.Ops.GInitF4.iniOf g)
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain rfl := Equiv.Whole.GlueF4.vpre_det hV hV0
  intro d hd d' hd' v h1 h2
  have m1 := def_mem_tab hni hd
  have m2 := def_mem_tab hni hd'
  obtain ⟨a1, aid1, e1, -⟩ := hA.2.2.1 _ m1
  have e2 : Maps.lookup (dc_name (df_prototype d')) s1.2.2 = some (Equiv.Ops.vptr (a1, some [aid1])) :=
    h2.trans (h1.symm.trans e1)
  exact hA.2.2.2.2.1 _ m1 _ m2 a1 a1 aid1 e1 e2

/-! ## Rule 6 on `differences/D-0009.ll` -/

/-- **Instance**: a real position of `D-0009.ll`'s run (the `load` after the `alloca` and the
`store`, `VStep4Examples.reach4_d9`) is in `Reach4`, so its entry satisfies the pin
(`GlueF4.Reach4.pin`). -/
theorem pin_d9 : ∃ F x fv a s0 x0, Equiv.Whole.GlueF4.Reach4 Equiv.Whole.RunHypF3Reach.d9P F x ∧
    TauTo (Equiv.Whole.runV Equiv.Whole.RunHypF3Reach.d9P)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) ∧
    Equiv.Whole.RunHypF3.VMainEntry (Equiv.Corr.lower Equiv.Whole.RunHypF3Reach.d9P) F fv a s0 x0 ∧
    RealPin (Equiv.Corr.lower Equiv.Whole.RunHypF3Reach.d9P) F s0 a := by
  obtain ⟨F, -, -, x, -, -, -, -, -, -, hR⟩ := Equiv.Whole.VStep4Examples.reach4_d9
  obtain ⟨fv, a, s0, x0, ht, he, -, hP⟩ := hR.pin
  exact ⟨F, x, fv, a, s0, x0, hR, ht, he, hP⟩

/-- **Mutation (wrong `argv`)**: the pin fails for any `argv` pointer other than the interpreter's,
whatever the table and entry state. -/
theorem not_pinF4_argv {q : mcfg dtyp} {F : FTab} {s0 : FusedS}
    {pa : Vellvm.Semantics.Interfaces.Pointer.ptr} (hpa : pa ≠ (Z.ofInt 8, some [N.ofNat 1])) :
    ¬ RealPin q F s0 (mainArgs pa) := by
  intro h
  have := h.2.2.2
  simp only [mainArgs, List.cons.injEq, Prod.mk.injEq, and_true, true_and] at this
  injection this with h1; injection h1 with h2
  exact hpa h2

/-- **Mutation (table without `@main`)**: the empty table, which `Reach4`'s `TauTo` alone does
not exclude on a module whose run reaches no call, fails `FunTable` on any module with a
definition. -/
theorem not_pinF4_empty {q : mcfg dtyp} {s0 : FusedS} {a : List (dtyp × dvalue)}
    (hd : q.m_definitions ≠ []) : ¬ RealPin q Vellvm.Utils.IntMaps.empty s0 a := by
  intro h
  obtain ⟨d, hd'⟩ := List.exists_mem_of_ne_nil _ hd
  obtain ⟨fv, -, hl⟩ := h.2.1.2 d hd'
  revert hl
  unfold lookup_defn
  split <;> simp [Vellvm.Utils.IntMaps.lookup, Vellvm.Utils.IntMaps.empty, Vellvm.Utils.IntMaps.IM.find,
    Vellvm.Utils.IntMaps.IM.empty]

/-- **Mutation on `D-0009.ll`**: its real entry with a different `argv` pointer, or with the
empty table, is not pinned, so no `Reach4 d9P` position has such an entry. -/
theorem not_pinF4_d9 (F : FTab) (s0 : FusedS) :
    ¬ RealPin (Equiv.Corr.lower Equiv.Whole.RunHypF3Reach.d9P) F s0
        (mainArgs (Z.ofInt 16, some [N.ofNat 1])) ∧
      ¬ RealPin (Equiv.Corr.lower Equiv.Whole.RunHypF3Reach.d9P) Vellvm.Utils.IntMaps.empty s0
        (mainArgs (Z.ofInt 8, some [N.ofNat 1])) :=
  ⟨not_pinF4_argv (fun h => by injection h with h1; exact absurd h1 (by decide +kernel)),
    not_pinF4_empty (by decide +kernel)⟩

/-- **`reach4_of_real` from the setting alone**: the premises `hba`, `hni`, `hmain` and `hn` come
from `BaFX.mcfg_ba_F4`, `EntryF4.entry_of_F4_ba` and `hni_of_F4`. So the real run's positions are in
`Reach4` for every program with `InF4 p` and `CorrP p m`, the two conjuncts of `UBFreeF4.Setting` it
uses (`UBFreeF4` is not imported here). -/
theorem reach4_of_setting {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) :
    ∃ (F : FTab) (fv : dvalue) (s0 : FusedS),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
          (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK) ∧
      ∀ x0 x, Equiv.Whole.RunHypF3.VMainEntry (Equiv.Corr.lower p) F fv
          (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 →
        Equiv.Whole.GlueF4.VSteps4 (Equiv.Corr.lower p) F x0 x → Equiv.Whole.GlueF4.Reach4 p F x := by
  have hba := Equiv.Whole.BaFX.mcfg_ba_F4 p hp
  obtain ⟨df, -, -, -, hmain, -, hn, -⟩ :=
    Equiv.Whole.EntryF4.entry_of_F4_ba p m hp hc (Equiv.Corr.lower_F4 p hp) hba
  exact reach4_of_real hp hc hba (Equiv.Whole.HniFX.hni_of_F4 p hp) hmain hn

end Equiv.Whole.EntryPinReal
