import Equiv.Whole.GlueF4E1ok
import Equiv.Whole.EntryF4
import Equiv.Whole.BlockSane4Entry
import Equiv.Ops.InitModuleNoOomF4
import Equiv.Ops.NoPadOfInF4
import Equiv.Ops.MemF3InitF4LiveLow
import Equiv.Corr.FragmentF5
import Equiv.Ops.ModF5

/-!
# the entry of `equiv_F5`

**Status: proved.**

`equiv_F4`'s entry, restated for `InF5 p` / `InF5D q` / `CorrP p m`, with the same conclusions:

* `entry_of_F5_ba` / `entry_of_F5`: `EntryF4.entry_of_F4_ba` / `F4.entry_of_F4` (`@main`'s shape,
  the names, the LLVM2Lean index);
* `entry_main0_F5` / `entry_main_argc_F5`: `GlueF4fr.entry_main0_F4fr` / `entry_main_argc_F4fr`,
  token for token at `InF5`, i.e. `GlueF4E1ok.entry_main0_F4` / `entry_main_argc_F4` without
  `Corr q m` (Vellvm's entry run, LLVM2Lean's `initModule` / `mainSetupL` and the initial memory
  relation).

The lemmas of the F4 entry that take `hM : ModF4 q m` are reused unchanged (`entryPin4_F4`,
`genvPin_F4`, `initModule_ret_F4`, `mainSetupL_ret_F4`, `globalsLow_of_small`, `heval_of`,
`EntryLogF4.memF3_init_F4_*_log4`, `BlockSane4Entry.allSane_*`), at `hM := modF4_of_inF5 hp hc`.
`modF4_of_inF5` is `Equiv.Ops.MemInvInitF4.modF4_of_inF5`
(`Equiv/Ops/ModF5.lean`: `ModF4.ok` generalised in place to F5's float/double globals).

The F4 lemmas that read `InF4 p` or `InF4D q` get an F5 version here. Each reads only top-level
clauses of `fxfr? 5 false` / `f5frD? false`, which are F4's at F5's types:

| F4 | F5 (here) | the clause read |
|---|---|---|
| `EntryF4.parts_of_F4`, `main_idx_F4` | `parts_of_F5`, `main_idx_F5` | `@main` defined, `defX 5` |
| `EntryF4.nodup_of_F4D`, `f4frD?_inert` | `nodup_of_F5D`, `f5frD?_inert` | names distinct, `defOkD5`'s attributes |
| `Corr.globalsSmallD_of_inF4D` | `globalsSmallD_of_inF5D` | `globalsSmallD` |
| `InitModuleNoOomF4.noAlign_of_inF4` | `noAlign_of_inF5` | `globalOk 5`'s `globalAnnOk` |
| `NoPadOfInF4.noPadF4_of_inF4` | `noPadF4_of_inF5` | `globalOk 5`'s `padFree` (float/double have no padding) |
| `MemF3InitF4LiveLow.globalsLow_of_inF4D` | `globalsLow_of_inF5D` | `globalsSmallD` |
| `GlueF4.globalsNoTail_of_inF4D` | `globalsNoTail_of_inF5D` | `globalOkD5`'s `allocEqD` |
| `InitModuleNoOomF4.initModule_ret_inF4`, `mainSetupL_ret_inF4` | `initModule_ret_inF5`, `mainSetupL_ret_inF5` | the above |
| `BlockSane4Entry.blockSane4_entry_main0`/`_argc` | `blockSane4_entry_main0_F5`/`_argc_F5` | through `modF4_of_inF5` |

**No new definition**, so no new instance or mutation is needed: every notion here is F4's
(`ModF4`, `NoPadF4`, `GlobalsLow`, `GlobalsNoTail`, `BlockSane4`, `EntryPin4`, `GenvPin`, ...) or
F5's (`InF5`, `InF5D`), each with its instances and mutations where it was introduced.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Ops (MemInv PtrFragCanon MemF3)
open Equiv.Ops.LiveBound (SizeBound)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL FunTable entryMainV)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable VSteps4 VStep4)
open Equiv.Whole.GlueF3 (memAfter mainPos0 mainPosArgc PadG)
open Equiv.Whole.RunHypF3 (FTab VPos SegAt RunsTo)

namespace Equiv.Whole.EntryF5
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

open Equiv.Whole.GlueF4 (EntryPin4 GenvPin GlobalsLogInv ConstGlobals)
open Equiv.Corr (CorrP lower InF5D f5frD? declNamesD defNamesD globNamesD globalsSmallD VProg)
open Equiv.Fragment (InF5 defs defNames)
open Equiv.FragX (fxfr? defX)
open Equiv.Ops.GlobalsLive4Entry (NoPadF4)
open Equiv.Ops.MemInvInitF4 (modF4_of_inF5)

/-! ## `InF5`'s and `InF5D`'s top-level clauses -/

/-- The pieces of `fxfr? 5 false p` that the entry uses (`EntryF4.parts_of_F4` for F5). -/
theorem parts_of_F5 {p : Equiv.Fragment.Prog} (hp : InF5 p) :
    (defNames p).contains (Name (string% "main")) = true ∧
    ∀ d ∈ defs p, ∃ env, defX 5 p false env d = true := by
  unfold InF5 Equiv.FragX.f5? Equiv.FragX.f5fr? fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, -⟩, hdefs⟩, -⟩, -⟩ := hp
  exact ⟨hmain, fun d hd => ⟨_, hdefs d hd⟩⟩

/-- **`@main`'s index** on LLVM2Lean's side (`EntryF4.main_idx_F4` for F5). -/
theorem main_idx_F5 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF5 p) (h : Equiv.Corr.ProtoRel p m) :
    ∃ f fn, mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ fn.name = "main" := by
  obtain ⟨hmain, -⟩ := parts_of_F5 hp
  rw [Equiv.Corr.defNames_eq, List.contains_iff_mem, List.mem_map] at hmain
  obtain ⟨d, hd, he⟩ := hmain
  obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd
  have hk' : k < m.funcs.size := h.1 ▸ hk
  have hr := Equiv.Whole.EntryF2.protoRel_at h (List.getElem?_eq_some_iff.2 ⟨hk, hdk⟩)
    (Array.getElem?_eq_getElem hk')
  have hfn : m.funcs[k].name = "main" := by
    have := hr.1
    rw [he, Equiv.Corr.string_main] at this
    injection this with this
    exact (Equiv.Corr.ofString_inj this).symm
  have hany : m.funcs.any (·.name == "main") = true :=
    Array.any_eq_true'.2 ⟨_, Array.getElem_mem hk', by simp [hfn]⟩
  obtain ⟨f, hmi⟩ : ∃ f, mainIdx m = some f := by
    unfold mainIdx
    cases h' : m.funcs.findIdx? (·.name == "main") with
    | none =>
      rw [Array.any_eq_true'] at hany
      obtain ⟨g, hg, hgm⟩ := hany
      exact absurd hgm (by simpa using Array.findIdx?_eq_none_iff.1 h' g hg)
    | some f => exact ⟨f, rfl⟩
  obtain ⟨fn, hf, hfnm⟩ : ∃ fn, m.funcs[f]? = some fn ∧ fn.name = "main" := by
    have := Array.of_findIdx?_eq_some (p := fun g : Func => g.name == "main") hmi
    revert this
    cases h' : m.funcs[f]? with
    | none => simp
    | some fn => intro h''; exact ⟨fn, rfl, by simpa using h''⟩
  exact ⟨f, fn, hmi, hf, hfnm⟩

/-- F5's name condition, in `interpreter_main_entry_F4`'s order (`EntryF4.nodup_of_F4D`). -/
theorem nodup_of_F5D {q : VProg} (hd : InF5D q) :
    ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup := by
  have h : (declNamesD q ++ defNamesD q ++ globNamesD q).Nodup := by
    unfold InF5D f5frD? at hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.1.2
  simpa [declNamesD, defNamesD, globNamesD, List.map_append, List.map_map,
    Function.comp_def] using h

/-- In F5/F5fr every definition has inert function attributes only (`defOkD5`;
`EntryF4.f4frD?_inert`). -/
theorem f5frD?_inert {fr : Bool} {q : VProg} (h : f5frD? fr q = true) :
    ∀ d ∈ q.m_definitions, d.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true := by
  intro d hd
  have hdefs : q.m_definitions.all
      (Equiv.Corr.defOkD5 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q)) = true := by
    unfold f5frD? at h; simp only [Bool.and_eq_true] at h; simp [h]
  have hdef := List.all_eq_true.1 hdefs d hd
  unfold Equiv.Corr.defOkD5 at hdef; simp only [Bool.and_eq_true] at hdef; simp [hdef]

/-- `globalsSmallD` from `InF5D` (`Corr.globalsSmallD_of_inF4D`). -/
theorem globalsSmallD_of_inF5D {q : VProg} (h : InF5D q) : globalsSmallD q = true := by
  unfold InF5D f5frD? at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1

/-! ## The InF4-specific entry lemmas, for F5 -/

/-- **F5's globals have no `align` annotation** (`InitModuleNoOomF4.noAlign_of_inF4`). -/
theorem noAlign_of_inF5 {p : Equiv.Fragment.Prog} (hp : InF5 p) :
    ∀ g ∈ (lower p).m_globals,
      Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none := by
  have hp' := hp
  unfold InF5 Equiv.FragX.f5? Equiv.FragX.f5fr? fxfr? at hp'
  simp only [Bool.and_eq_true, List.all_eq_true] at hp'
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  intro g hg
  rw [Equiv.Whole.BaFX.lower_globals'] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have hok := htle _ (Equiv.Whole.BaFX.mem_globals hg0)
  simp only [Equiv.FragX.tleX, Equiv.Fragment.tleOk, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hok
  simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at hok
  obtain ⟨-, -, hann⟩ := hok
  exact Equiv.Ops.InitModuleNoOomF4.find_align_none _ hann _

/-! ## `NoPadOfInF4.layPF` at F5's memory types -/

section Env
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Bridge (TyRel TyRelList)
open Equiv.FragX (memTyOk memTyOkL layoutPF layoutFields)
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

mutual
/-- **A padding-free memory type has no padding** in its `TyRel` image (D-0027). -/
theorem layPF5 : (t : typ) → memTyOk 5 t = true → ∀ sz al, layoutPF t = some (sz, al) →
    ∀ T, TyRel (τ t) T → Equiv.Ops.NoPadOfInF4.LayPF T sz al
  | t, h, sz, al, hl, T, hT => by
    rcases Equiv.Corr.LowerF5.memTyOk5_cases h with ⟨w, rfl, hw⟩ | ⟨n, w, rfl, -, hw⟩ | ⟨n, u, he, -, hu⟩ |
      ⟨ts, he, -, hts⟩ | rfl | rfl
    · rw [Equiv.Corr.typ_to_dtyp_I] at hT
      cases hT
      simp only [layoutPF, hw, ite_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have hs : (Ty.int w.toNat).storeSize = w.toNat / 8 := by
        simp only [Ty.storeSize_int]; rcases Equiv.Ops.NoPadOfInF4.bw_cases hw with h | h | h | h <;> omega
      have ha : (Ty.int w.toNat).abiAlign = w.toNat / 8 := by
        simp only [Ty.abiAlign_int, intAlign]; rcases Equiv.Ops.NoPadOfInF4.bw_cases hw with h | h | h | h <;> simp [h]
      have hp : 0 < w.toNat / 8 := by rcases Equiv.Ops.NoPadOfInF4.bw_cases hw with h | h | h | h <;> omega
      exact ⟨hs, Equiv.Ops.NoPadOfInF4.alloc_of _ hs ha (Nat.dvd_refl _), ha, hp, fun _ _ => rfl⟩
    · rw [Equiv.Corr.typ_to_dtyp_VecI] at hT
      cases hT with | vec _ _ U hU => ?_
      cases hU
      simp only [layoutPF, hw, Bool.true_and] at hl
      split at hl
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨hpos, hand⟩ := hc
        have hpow : (n.toNat * (w.toNat / 8)).isPowerOfTwo :=
          (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).1 hand
        have hs : (Ty.vec n.toNat (.int w.toNat)).storeSize = n.toNat * (w.toNat / 8) := by
          simp only [Ty.storeSize_vec, Ty.bits_int]
          rcases Equiv.Ops.NoPadOfInF4.bw_cases hw with h | h | h | h <;> rw [h] <;> omega
        have ha : (Ty.vec n.toNat (.int w.toNat)).abiAlign = n.toNat * (w.toNat / 8) := by
          show (Ty.layout (.vec n.toNat (.int w.toNat))).align = _
          simp only [Ty.layout]
          have : (n.toNat * w.toNat + 7) / 8 = n.toNat * (w.toNat / 8) := by
            rcases Equiv.Ops.NoPadOfInF4.bw_cases hw with h | h | h | h <;> rw [h] <;> omega
          rw [this, Nat.nextPowerOfTwo_eq_self hpow]
        exact ⟨hs, Equiv.Ops.NoPadOfInF4.alloc_of _ hs ha (Nat.dvd_refl _), ha, hpos, fun _ _ => rfl⟩
      · cases hl
    · subst he
      rw [Equiv.Corr.typ_to_dtyp_Array] at hT
      cases hT with | arr _ _ U hU => ?_
      simp only [layoutPF, Option.map_eq_some_iff] at hl
      obtain ⟨⟨su, au⟩, hlu, he⟩ := hl
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hs, hal, ha, hp, hpad⟩ := layPF5 u hu su au hlu U hU
      have hs' : (Ty.arr n.toNat U).storeSize = n.toNat * su := by
        rw [Ty.storeSize_arr, hal]
      have ha' : (Ty.arr n.toNat U).abiAlign = au := by rw [Ty.abiAlign_arr, ha]
      refine ⟨hs', by rw [Ty.allocSize_arr, hal], ha', hp, fun i hi => ?_⟩
      have hsu : 0 < su := by
        rcases Nat.eq_zero_or_pos su with h0 | h0
        · rw [h0, Nat.mul_zero] at hi; omega
        · exact h0
      have hm : i % su < su := Nat.mod_lt _ hsu
      simp only [Ty.isPad, hs, hal, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]
      exact ⟨hm, hpad _ hm⟩
    · subst he
      rw [Equiv.Corr.typ_to_dtyp_Struct] at hT
      cases hT with | struct _ _ Ts hTs => ?_
      simp only [layoutPF] at hl
      split at hl
      · rename_i r1 r2 hr
        split at hl
        · rename_i hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          have hts' : memTyOkL 5 ts = true := by
            simp only [memTyOk, Bool.and_eq_true] at h; exact h.2
          obtain ⟨hlf, hmx, hpad⟩ := layPFL5 ts hts' 0 1 r1 r2 hr Ts hTs
          have hdv : r2 ∣ r1 := Nat.dvd_of_mod_eq_zero (by simpa using hd)
          have hs : (Ty.struct false Ts).storeSize = r1 := by
            rw [Ty.storeSize_struct, hlf]; exact alignTo_of_dvd hdv
          have ha : (Ty.struct false Ts).abiAlign = r2 := by
            show (Ty.layout (.struct false Ts)).align = _
            simp only [Ty.layout, hlf]
          exact ⟨hs, Equiv.Ops.NoPadOfInF4.alloc_of _ hs ha hdv, ha, by omega,
            fun i hi => by simp only [Ty.isPad]; exact hpad i (Nat.zero_le _) hi⟩
        · cases hl
      · cases hl
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP] at hT
      cases hT with | fp _ f hf => ?_
      simp only [Equiv.Bridge.fpTy?, Option.some.injEq] at hf; subst hf
      simp only [layoutPF, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨rfl, rfl, rfl, by decide, fun _ _ => rfl⟩
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP] at hT
      cases hT with | fp _ f hf => ?_
      simp only [Equiv.Bridge.fpTy?, Option.some.injEq] at hf; subst hf
      simp only [layoutPF, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨rfl, rfl, rfl, by decide, fun _ _ => rfl⟩
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)

/-- `layPF` over struct fields laid out from offset `off` with running alignment `mx`. -/
theorem layPFL5 : (ts : List typ) → memTyOkL 5 ts = true → ∀ off mx sz al,
    layoutFields ts off mx = some (sz, al) → ∀ Ts, TyRelList (ts.map τ) Ts →
    Ty.layoutFields false Ts off mx = (sz, al) ∧ mx ≤ al ∧
      ∀ i, off ≤ i → i < sz → Ty.isPadFields false Ts off i = false
  | [], _, off, mx, sz, al, hl, Ts, hTs => by
    cases hTs
    simp only [layoutFields, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    refine ⟨rfl, Nat.le_refl _, fun i h1 h2 => ?_⟩
    omega
  | t :: ts, h, off, mx, sz, al, hl, Ts, hTs => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    cases hTs with | cons hT hTs => ?_
    rename_i T Ts'
    rw [layoutFields] at hl
    split at hl
    · rename_i st at_ hlt
      split at hl
      · cases hl
      · rename_i hc
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
        obtain ⟨ha0, hmod⟩ := hc
        obtain ⟨hs, hal, ha, hp, hpad⟩ := layPF5 t h.1 st at_ hlt T hT
        obtain ⟨hlf, hmx, hpadL⟩ := layPFL5 ts h.2 _ _ sz al hl Ts' hTs
        have hfa : T.fieldAlign false = at_ := by simp [Ty.fieldAlign, ha]
        have hao : alignTo off at_ = off := alignTo_of_dvd (Nat.dvd_of_mod_eq_zero hmod)
        refine ⟨?_, Nat.le_trans (Nat.le_max_left _ _) hmx, fun i h1 h2 => ?_⟩
        · simp only [Ty.layoutFields, Bool.false_eq_true, ite_false]
          rw [show T.layout.align = at_ from ha, show T.layout.allocSize = st from hal, hao]; exact hlf
        · simp only [Ty.isPadFields, hfa, hao, hs, hal]
          by_cases hi1 : i < off
          · omega
          · simp only [hi1, ↓reduceIte]
            by_cases hi2 : i < off + st
            · simp only [hi2, ↓reduceIte]; exact hpad _ (by omega)
            · simp only [hi2, ↓reduceIte]; exact hpadL i (by omega) h2
    · cases hl
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

end Env

/-- **`NoPadF4` for F5** (`NoPadOfInF4.noPadF4_of_inF4`): `globalOk 5`'s `padFree`; F5's extra
leaves `float`/`double` have no padding. -/
theorem noPadF4_of_inF5 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF5 p) (hc : CorrP p m) :
    NoPadF4 m := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  have hp' := hp
  unfold InF5 Equiv.FragX.f5? Equiv.FragX.f5fr? fxfr? at hp'
  simp only [Bool.and_eq_true, List.all_eq_true] at hp'
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  intro gl hgl i hi
  obtain ⟨g, hg, hrel⟩ := Equiv.Ops.NoPadOfInF4.forall2_mem_right hw.globals hgl
  obtain ⟨-, hT, -⟩ := hrel
  rw [Equiv.Whole.BaFX.lower_globals'] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have hok := htle _ (Equiv.Whole.BaFX.mem_globals hg0)
  simp only [Equiv.FragX.tleX, Equiv.Fragment.tleOk, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hok
  simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at hok
  obtain ⟨-, ⟨⟨⟨-, hmt⟩, hpf⟩, -⟩, -⟩ := hok
  obtain ⟨⟨sz, al⟩, hl⟩ := Option.isSome_iff_exists.1 hpf
  obtain ⟨hs, -, -, -, hpad⟩ := layPF5 _ g0.g_typ hmt sz al hl gl.ty hT
  exact hpad i (hs ▸ hi)

/-- **`GlobalsLow` from `InF5D`** (`MemF3InitF4LiveLow.globalsLow_of_inF4D`). -/
theorem globalsLow_of_inF5D {q : mcfg dtyp} {m : Module} (hM : Equiv.Ops.MemInvInitF4.ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre q s0)
    (hD : InF5D q) : Equiv.Ops.MemInvInitF4.GlobalsLow q s0.2.2 := by
  by_cases hne : q.m_globals = []
  · intro g hg; rw [hne] at hg; cases hg
  · exact Equiv.Ops.MemInvInitF4.globalsLow_of_small hM hba hV
      (Equiv.Corr.globalsSmall_of_globalsSmallD (globalsSmallD_of_inF5D hD) hne)

/-- **`InF5D` gives `GlobalsNoTail`** (`GlueF4.globalsNoTail_of_inF4D`): `globalOkD5`'s `allocEqD`. -/
theorem globalsNoTail_of_inF5D {q : mcfg dtyp} (hD : InF5D q) :
    Equiv.Ops.MemInvInitF4.GlobalsNoTail q := by
  intro g hg
  have hgs : q.m_globals.all (Equiv.Corr.globalOkD5 (globNamesD q)) = true := by
    unfold InF5D f5frD? at hD; simp only [Bool.and_eq_true] at hD; exact hD.1.1.1.1.1.2
  have h := List.all_eq_true.1 hgs g hg
  simp only [Equiv.Corr.globalOkD5, Bool.and_eq_true] at h
  simpa [Equiv.Corr.allocEqD] using h.2

/-- `initModule` returns, from `InF5 p` and `CorrP p m` (`InitModuleNoOomF4.initModule_ret_inF4`). -/
theorem initModule_ret_inF5 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF5 p)
    (hc : CorrP p m) (hD : InF5D (lower p)) (o : Orc) :
    ∃ s1, (haveI : Who := Who.main; (initModule m : M Unit).run o { mem := Mem.empty }) =
      .ret [] (.ok (), s1) := by
  exact Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4 (modF4_of_inF5 hp hc) (noAlign_of_inF5 hp)
    (globalsSmallD_of_inF5D hD) o

/-- `mainSetupL` returns the call with `[1, argv]`, from `InF5 p` and `CorrP p m`
(`InitModuleNoOomF4.mainSetupL_ret_inF4`). -/
theorem mainSetupL_ret_inF5 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF5 p)
    (hc : CorrP p m) (hD : InF5D (lower p)) (f : FnId)
    (file : String) (hf : file.toUTF8.toList.length ≤ 27) (o : Orc) :
    ∃ pl s1, (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) := by
  exact Equiv.Ops.InitModuleNoOomF4.mainSetupL_ret_F4 (modF4_of_inF5 hp hc) (noAlign_of_inF5 hp)
    (globalsSmallD_of_inF5D hD) f file hf o

/-- `BlockSane4Entry.blockSane4_entry_main0` for `InF5 p`. -/
theorem blockSane4_entry_main0_F5 {p : Equiv.Fragment.Prog} {m : Module}
    (hp : InF5 p) (hc : CorrP p m) {o : Orc} {s1 : St}
    (hrun : (haveI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret [] (.ok (), s1))
    (μ0 : MemMap) : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem := by
  exact (Equiv.Whole.BlockSane4Entry.allSane_initModule
    (Equiv.Ops.MemInvInitF4.heval_of (modF4_of_inF5 hp hc))
    (Equiv.Whole.BlockSane4Entry.blockAlign_pos_corr hc.1) hrun).blockSane4 μ0

/-- `BlockSane4Entry.blockSane4_entry_argc` for `InF5 p`. -/
theorem blockSane4_entry_argc_F5 {p : Equiv.Fragment.Prog} {m : Module}
    (hp : InF5 p) (hc : CorrP p m) {f : FnId} {file : String}
    (hargv : file = "todo") {o : Orc} {pl : Ptr} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1))
    (μ0 : MemMap) : Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem := by
  subst hargv
  exact (Equiv.Whole.BlockSane4Entry.allSane_mainSetupL
    (Equiv.Ops.MemInvInitF4.heval_of (modF4_of_inF5 hp hc))
    (Equiv.Whole.BlockSane4Entry.blockAlign_pos_corr hc.1) hrun).blockSane4 μ0

/-! ## The entries -/

/-- **The entry of `equiv_F5`** (`EntryF4.entry_of_F4_ba` for F5): `@main`'s shape, F4's name
condition and LLVM2Lean's index of `@main`. -/
theorem entry_of_F5_ba (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF5 p) (hc : CorrP p m) (hd : InF5D (lower p))
    (hba : mcfg_block_addresses (lower p) = []) :
    ∃ (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func),
      (lower p).m_definitions[f]? = some df ∧ df ∈ (lower p).m_definitions ∧
      (((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype).map dc_name ++
        (lower p).m_globals.map (·.g_ident)).Nodup ∧
      dc_name (df_prototype df) = Name (string.ofString "main") ∧
      mcfg_block_addresses (lower p) = [] ∧
      cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true ∧
      (dc_param_attrs (df_prototype df)).1 = [] ∧
      (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true ∧
      (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true ∧
      mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ m.kernels = [] ∧
      (∃ b0, RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) ∧
      ((df_args df = [] ∧ fn.ty = ⟨[], .int 32, false⟩ ∧ entryOK m fn [] {} = true) ∨
       ((df_args df).length = 2 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
        fn.paramAttrs.all (· == {}) = true ∧
        m.funcs.toList.all (fun g => !g.attrs.norecurse) = true ∧
        (fn.attrs.meet {}).speculatable = false ∧
        (fn.attrs.meet {}).mem.argKinds = false)) := by
  obtain ⟨-, hdefs⟩ := parts_of_F5 hp
  have hnodup := nodup_of_F5D hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hk := hcw.kernels
  have hnoattr := Equiv.Whole.EntryF1.attrs_inert hcw (f5frD?_inert hd)
  obtain ⟨f, fn, hmi, hf, hfnm⟩ := main_idx_F5 hp hc.2
  obtain ⟨df, w, hdf, -, hfr, hwf⟩ := Equiv.Whole.Scope.of_corrWith hcw hf
  have hlenf : f < (defs p).length := by
    rw [hc.2.1]; exact (Array.getElem?_eq_some_iff.1 hf).1
  let d := (defs p)[f]
  have hdf' : (defs p)[f]? = some d := List.getElem?_eq_getElem hlenf
  have hdlow : df.df_prototype.dc_param_attrs = d.df_prototype.dc_param_attrs := by
    have h := hdf
    rw [Equiv.Corr.Lower.lower_defs, List.getElem?_map, hdf'] at h
    rw [← Option.some.inj h, Equiv.Whole.EntryF2.lowerDef_param_attrs]
  obtain ⟨env, hdx⟩ := hdefs d (List.getElem_mem hlenf)
  obtain ⟨hmp, hpa1s, hpa2s⟩ := Equiv.Whole.EntryF2.defX_proto hdx
  have hpr := Equiv.Whole.EntryF2.protoRel_at hc.2 hdf' hf
  have hism : Equiv.Fragment.isMain d.df_prototype.dc_name = true := by
    rw [hpr.1, hfnm]; exact Equiv.Corr.name_main_iff.2 rfl
  have hsigfn : Equiv.Corr.mainSigL fn.ty = true := Equiv.Corr.mainSig_of (hmp hism) hpr.2
  have hpa1 : df.df_prototype.dc_param_attrs.1 = [] := by
    rw [hdlow]; exact hpa1s
  have hpa2 : df.df_prototype.dc_param_attrs.2.all List.isEmpty = true := by
    rw [hdlow]; exact hpa2s
  have hnm' : df.df_prototype.dc_name = Name (string.ofString "main") := by
    rw [hfr.name, hfnm]
  have hlen := hfr.len
  have hlpa := hfr.paramAttrs_empty hpa2
  have hat : df.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true :=
    f5frD?_inert hd df (List.mem_of_getElem? hdf)
  obtain ⟨_, _, _, _, _, hfat⟩ := (Equiv.Corr.inertAttrsL_iff _).1 (hfr.attrs_inert hat)
  have hcc := hfr.cconv
  have hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
    simp only [List.all_eq_true, Array.mem_toList_iff]
    intro g hg; simp [Equiv.Corr.inertAttrsL.norecurse (hnoattr g hg)]
  refine ⟨df, f, fn, hdf, List.mem_of_getElem? hdf, hnodup, hnm', hba, ?_, hpa1, hpa2,
    ?_, hmi, hf, hk, Equiv.Whole.EntryF1.entry_b0 hfr hwf, ?_⟩
  · rw [hcc]; rfl
  · simp [hat]
  · unfold Equiv.Corr.mainSigL at hsigfn
    simp only [decide_eq_true_eq] at hsigfn
    rcases hsigfn with hty | hty
    · left
      rw [hty] at hlen
      refine ⟨List.eq_nil_of_length_eq_zero hlen, hty, ?_⟩
      simp only [entryOK, hnr, hfat, hty, FnAttrs.unchecked, FnAttrs.meet]
      simp
    · right
      rw [hty] at hlen
      refine ⟨hlen, hty, ?_, hnr, ?_, ?_⟩
      · simpa using hlpa
      · simp [hfat, FnAttrs.meet]
      · simp [hfat, FnAttrs.meet, MemEffects.meet]

/-- **The entry of `equiv_F5`** (`F4.entry_of_F4` for F5): `entry_of_F5_ba` with
`BaFX.mcfg_ba_F5`. -/
theorem entry_of_F5 (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF5 p) (hc : CorrP p m) (hd : InF5D (lower p)) :
    ∃ (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func),
      (lower p).m_definitions[f]? = some df ∧ df ∈ (lower p).m_definitions ∧
      (((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype).map dc_name ++
        (lower p).m_globals.map (·.g_ident)).Nodup ∧
      dc_name (df_prototype df) = Name (string.ofString "main") ∧
      mcfg_block_addresses (lower p) = [] ∧
      cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true ∧
      (dc_param_attrs (df_prototype df)).1 = [] ∧
      (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true ∧
      (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true ∧
      mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ m.kernels = [] ∧
      (∃ b0, RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) ∧
      ((df_args df = [] ∧ fn.ty = ⟨[], .int 32, false⟩ ∧ entryOK m fn [] {} = true) ∨
       ((df_args df).length = 2 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
        fn.paramAttrs.all (· == {}) = true ∧
        m.funcs.toList.all (fun g => !g.attrs.norecurse) = true ∧
        (fn.attrs.meet {}).speculatable = false ∧
        (fn.attrs.meet {}).mem.argKinds = false)) := by
  exact entry_of_F5_ba p m hp hc hd (Equiv.Whole.BaFX.mcfg_ba_F5 p hp)

/-- **G1 for F5, `i32 main()`**: `GlueF4E1ok.entry_main0_F4`'s conclusion for `InF5 p`/`InF5D q`,
without `Corr q m` (unused, as in `GlueF4fr.entry_main0_F4fr`). -/
theorem entry_main0_F5 (p : Equiv.Fragment.Prog) (m : Module) (q : mcfg dtyp)
    (df : definition dtyp (cfg dtyp))
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF5D q)
    (hp : Equiv.Fragment.InF5 p) (hc : Equiv.Corr.CorrP p m) (hmain : df ∈ q.m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (f : FnId) (fn : Func) (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[], .int 32, false⟩) (hk : m.kernels = []) (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
      Equiv.Ops.MemInvInitF4.VPre q s0 ∧ EntryPin4 q s0 ∧ GenvPin q s0 ∧ FunTable q F s0.2.2 ∧ LibTable q F s0.2.2 ∧
      pa = (Z.ofInt 8, some [N.ofNat 1]) ∧
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = [] ∧
      ∃ s1 : St, (haveI : Who := Who.main
          (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
        s1.atexit.handlers = [] ∧ s1.active = [] ∧ s1.acts = [] ∧ s1.accessFree = true ∧
        Equiv.Ops.MemInvInitMain.NoStack s1.mem ∧
        ∀ (σ1 σ2 : state) (va : ptr),
          Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
            (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) =
              Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) →
          Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
            (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd (mainArgs pa))))) σ1 =
              Ret (σ2, ()) →
          ∃ μ0, MemF3 μ0 σ2 s1.mem.pushFrame ∧ PadG μ0 s1.mem ∧ GlobalsInv μ0 q s0.2.2 s1 ∧
            Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 ∧ μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
            GlobalsLogInv μ0 q s0.2.2 s1.mem ∧ ConstGlobals μ0 q s0.2.2 s1.mem := by
  subst hq
  have hM := modF4_of_inF5 hp hc
  have hal : ∀ g ∈ (Equiv.Corr.lower p).m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ (Equiv.Corr.lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  have hrv : Equiv.Whole.runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, hchk, hfs, hls, hV, hnull, htab, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (Equiv.Corr.lower p) df rfl hba hnd hni
      hal hv (fun g => Equiv.Ops.GInitF4.iniOf g) (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  -- LLVM2Lean's `initModule` with globals returns: no out-of-memory under F4's globals clause
  have hinit : ∃ s1 : St, (haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s1)) :=
    Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4 hM (noAlign_of_inF5 hp)
      (globalsSmallD_of_inF5D hD) o
  -- `NoInitPad m` is `NoPadF4 m` (`Iff.rfl`), from `InF4 p`
  have hnp : Equiv.Ops.MemF3InitF4Live.NoInitPad m := noPadF4_of_inF5 hp hc
  obtain ⟨s1, hrun⟩ := hinit
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  have hlow := globalsLow_of_inF5D hM hba hV hD
  refine ⟨F, fv, (Z.ofInt 8, some [N.ofNat 1]), s0, hrv ▸ h1, hfv, hchk, hV, Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV,
    Equiv.Whole.GlueF4.genvPin_F4 hM hba hV, ⟨hnull, htab⟩, hlib, rfl, hfs, hls, s1, hrun, hQ.2.1, hQ.1, hQ.2.2,
    Equiv.Ops.MemInvInitF4.initModule_accessFree (Equiv.Ops.MemInvInitF4.heval_of hM) hrun, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, hNS, -⟩ :=
      Equiv.Ops.MemInvInitF4.memInv_init_F4_main0_pad hM hba hV hlow o s1 hrun
    exact hNS
  · intro σ1 σ2 va h1 h2
    obtain ⟨μ0, hM3, -, -, hPG, hGR, hGL, hpadF, hLogI, hCG⟩ :=
      Equiv.Whole.EntryLogF4.memF3_init_F4_main0_log4 hM hba hV hlow hnp
        (noAlign_of_inF5 hp) (globalsNoTail_of_inF5D hD) o s1 hrun mainVaT 1 none
        (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp h1) _
        (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp h2)
    exact ⟨μ0, hM3, hPG, hGR, hGL, hpadF, hLogI, hCG⟩

/-- **G1 for F5, `i32 main(i32, ptr)`**: `GlueF4E1ok.entry_main_argc_F4`'s conclusion for
`InF5 p`/`InF5D q`, without `Corr q m` (file `"todo"`, H13). -/
theorem entry_main_argc_F5 (p : Equiv.Fragment.Prog) (m : Module) (q : mcfg dtyp)
    (df : definition dtyp (cfg dtyp))
    (hq : Equiv.Corr.lower p = q) (hD : Equiv.Corr.InF5D q)
    (hp : Equiv.Fragment.InF5 p) (hc : Equiv.Corr.CorrP p m) (hmain : df ∈ q.m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (f : FnId) (fn : Func) (file : String) (hfile : FileOk file) (hargv : file = "todo")
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) (hk : m.kernels = []) (o : Orc) :
    ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (fv : dvalue) (pa : ptr) (s0 : FusedS),
      TauTo (Equiv.Whole.runV p)
        (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0) mainK) ∧
      lookup_defn fv F = some (denote_function df) ∧
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
      Equiv.Ops.MemInvInitF4.VPre q s0 ∧ EntryPin4 q s0 ∧ GenvPin q s0 ∧ FunTable q F s0.2.2 ∧ LibTable q F s0.2.2 ∧
      pa = (Z.ofInt 8, some [N.ofNat 1]) ∧
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = [] ∧
      (∃ a aid, pa = (a, some [aid])) ∧
      ∃ (pl : Ptr) (s1 : St),
        (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
          .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
        s1.atexit.handlers = [] ∧ s1.active = [] ∧ s1.acts = [] ∧ (s1.mem.meta? pl.blk).isSome = true ∧
        (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) ∧
        (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
        pl.tags = [] ∧ s1.accessFree = true ∧ Equiv.Ops.MemInvInitMain.NoStack s1.mem ∧
        ∃ μ0, MemF3 μ0 s0.1 s1.mem ∧ PadG μ0 s1.mem ∧ (∀ o, μ0.pad pl.blk o = false) ∧
          PtrRel μ0.ι pa (.val pl) ∧ GlobalsInv μ0 q s0.2.2 s1 ∧
          Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 ∧ μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
          GlobalsLogInv μ0 q s0.2.2 s1.mem ∧ ConstGlobals μ0 q s0.2.2 s1.mem := by
  subst hq
  have hM := modF4_of_inF5 hp hc
  have hal : ∀ g ∈ (Equiv.Corr.lower p).m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ (Equiv.Corr.lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  have hrv : Equiv.Whole.runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, hchk, hfs, hls, hV, hnull, htab, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (Equiv.Corr.lower p) df rfl hba hnd hni
      hal hv (fun g => Equiv.Ops.GInitF4.iniOf g) (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  -- LLVM2Lean's `mainSetupL` with globals returns the call with `[1, argv]`: no out-of-memory
  -- under F4's globals clause
  have hsetup : ∃ (pl : Ptr) (s1 : St), (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) :=
    Equiv.Ops.InitModuleNoOomF4.mainSetupL_ret_F4 hM (noAlign_of_inF5 hp)
      (globalsSmallD_of_inF5D hD) f file (by subst hargv; decide +kernel) o
  -- `NoInitPad m` is `NoPadF4 m` (`Iff.rfl`), from `InF4 p`
  have hnp : Equiv.Ops.MemF3InitF4Live.NoInitPad m := noPadF4_of_inF5 hp hc
  obtain ⟨pl, s1, hrun⟩ := hsetup
  have hQ := Equiv.Ops.MemInvInitF4.mainSetupL_quiet (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  have hlow := globalsLow_of_inF5D hM hba hV hD
  obtain ⟨μ0, hM3, hpr, hAF, hNS, hPG, hGR, hGL, hsome, hkind, hlive, htg, hpad, hpadF, hLogI, hCG⟩ :=
    Equiv.Whole.EntryLogF4.memF3_init_F4_argc_log4 hM hba hV hlow hnp
      (noAlign_of_inF5 hp) (globalsNoTail_of_inF5D hD) f file hargv o pl s1 hrun
  exact ⟨F, fv, (Z.ofInt 8, some [N.ofNat 1]), s0, hrv ▸ h1, hfv, hchk, hV, Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV,
    Equiv.Whole.GlueF4.genvPin_F4 hM hba hV, ⟨hnull, htab⟩, hlib, rfl, hfs, hls, ⟨_, _, rfl⟩, pl, s1, hrun, hQ.2.1, hQ.1, hQ.2.2,
    hsome, hkind, hlive, htg, hAF, hNS, μ0, hM3, hPG, hpad, hpr, hGR, hGL, hpadF, hLogI, hCG⟩

end Equiv.Whole.EntryF5
