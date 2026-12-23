import Equiv.Whole.GlueF6
import Equiv.Whole.EntryF4
import Equiv.Corr.FactsF6
import Equiv.Whole.EntryF5
import Equiv.Whole.EntryF6Defs

/-!
# The entry of `equiv_F6`

`GlueF6.EntryOfF6`, `EntryMain0F6` and `EntryArgcF6` are `EntryF5.entry_of_F5`,
`entry_main0_F5` and `entry_main_argc_F5` at F6.

This file starts with `@main`'s shape (`entry_shape_F6`, `EntryF5.entry_of_F5_ba` at F6). It
reads only top-level clauses of `fxfr? 6 false`, which are F5's at F6's types:

| F5 (`EntryF5`) | F6 (here) | the clause read |
|---|---|---|
| `parts_of_F5`, `main_idx_F5` | `parts_of_F6`, `main_idx_F6` | `@main` defined, `defX 6` |
| `nodup_of_F5D` | `nodup_of_F6` | `fxfr?`'s names distinct, through lowering |
| `f5frD?_inert` | `attrs_inert_F6` | `defX 6`'s `fnAttrOk`, through `Lower.expand_inert` |

**Definition `NoPtrGlob6 p`**: no global of `p` has a pointer leaf (`memTyOk 5` at every global
type). It is a temporary scope premise of the entry parts only
(`EntryOfF6`/`EntryMain0F6`/`EntryArgcF6`), never of `equiv_F6_stmt`. Under it, the F6
globals are F5's (`globalOk5_of_F6`, `globalOkD5_of_F6`), so `ModF4 (lower p) m` holds through
`ModF4.ok`'s F5 clause (`modF4_of_F6`, as `ModF5.modF4_of_inF5`) and the F4/F5 entry chain applies
unchanged. It is removed by `EntryF6Defs` (`GInit6`, `ModF6`, `GlobInitPtr6`).
`NoPtrGlob6` held on every `InF6` program of the corpus tap; only the
probes `entry_f4_ptrinit` and `global_ptr_init` have a pointer-leaf global. Examples with one
program where it holds and one where it fails are in `EntryF6Examples`.
-/

namespace Equiv.Whole.EntryF6

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Corr LLVM2Lean.IR
open Vellvm.Syntax.RawIdMaps
open Equiv.Fragment (defs defNames isMain mainProtoOk InF6 inertFnAttr)
open Equiv.FragX (fxfr? defX f6? f6fr? decls globals)

/-! ## `InF6`'s top-level clauses -/

/-- The pieces of `fxfr? 6 false p` that the entry uses (`EntryF5.parts_of_F5` at F6). -/
theorem parts_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) :
    (defNames p).contains (Name (string% "main")) = true ∧
    (defNames p ++ (decls p).map (·.dc_name) ++ (globals p).map (·.g_ident)).Nodup ∧
    ∀ d ∈ defs p, ∃ env, defX 6 p false env d = true := by
  unfold InF6 f6? f6fr? fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, hnd⟩, hdefs⟩, -⟩, -⟩ := hp
  exact ⟨hmain, hnd, fun d hd => ⟨_, hdefs d hd⟩⟩

/-- **`@main`'s index** on LLVM2Lean's side (`EntryF5.main_idx_F5` at F6). -/
theorem main_idx_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p) (h : ProtoRel p m) :
    ∃ f fn, mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ fn.name = "main" := by
  obtain ⟨hmain, -, -⟩ := parts_of_F6 hp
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

/-- F6's name condition, in `interpreter_main_entry_F4`'s order (`EntryF5.nodup_of_F5D` at F6):
`fxfr?`'s names (definitions, declarations, globals) are distinct, and lowering keeps them. -/
theorem nodup_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) :
    (((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype).map dc_name ++
      (lower p).m_globals.map (·.g_ident)).Nodup := by
  obtain ⟨-, hnd, -⟩ := parts_of_F6 hp
  have e1 := Equiv.Corr.Lower.defNamesD_lower p
  have e2 := Equiv.Corr.LowerF4.declNamesD_lower p
  have e3 := Equiv.Corr.LowerF4.globNamesD_lower p
  unfold defNamesD at e1
  unfold declNamesD at e2
  unfold globNamesD at e3
  rw [← e1, ← e2, ← e3] at hnd
  rw [List.map_append, List.map_map]
  have hp' : ((lower p).m_definitions.map (·.df_prototype.dc_name) ++
      (lower p).m_declarations.map (·.dc_name) ++ (lower p).m_globals.map (·.g_ident)).Perm
      ((lower p).m_declarations.map dc_name ++ (lower p).m_definitions.map (dc_name ∘ df_prototype) ++
        (lower p).m_globals.map (·.g_ident)) :=
    List.Perm.append_right _ (List.perm_append_comm)
  exact hp'.nodup_iff.1 hnd

/-- **An F6 program's lowered definitions have inert attributes only** (`defX 6`'s
`dc_attrs.all (fnAttrOk p)` through `Lower.expand_inert`; `EntryF5.f5frD?_inert` at F6). -/
theorem attrs_inert_F6 (p : Equiv.Fragment.Prog) (hp : InF6 p) :
    ∀ d ∈ (lower p).m_definitions, d.df_prototype.dc_attrs.all inertFnAttr = true := by
  intro d hd
  rw [Equiv.Corr.Lower.lower_defs] at hd
  obtain ⟨d0, hd0, rfl⟩ := List.mem_map.1 hd
  obtain ⟨-, ⟨-, -, hat⟩, -, -, -⟩ := Equiv.Corr.FactsF6.defX6_parts (Equiv.Corr.FactsF6.defX6_of_inF6 hp hd0)
  rcases d0 with ⟨dc, args, b0, bs⟩
  simp only [Equiv.Corr.Lower.lowerDef, resolve_definition, expand_declaration, cfg_of_definition, tfmap,
    Equiv.Corr.Lower.endo_pa, Equiv.Corr.Lower.endo_fa]
  simpa [List.all_eq_true] using Equiv.Corr.Lower.expand_inert p _ (Equiv.Corr.Lower.groups_inert p) _
    hat

/-! ## `@main`'s shape -/

/-- **`@main`'s shape, F6** (`EntryF5.entry_of_F5_ba` at F6): `EntryOfF6`'s second conjunct. -/
theorem entry_shape_F6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p) (hc : CorrP p m) :
    ∃ (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func),
      (lower p).m_definitions[f]? = some df ∧ df ∈ (lower p).m_definitions ∧
      (((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype).map dc_name ++
        (lower p).m_globals.map (·.g_ident)).Nodup ∧
      dc_name (df_prototype df) = Name (string.ofString "main") ∧
      cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true ∧
      (dc_param_attrs (df_prototype df)).1 = [] ∧
      (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true ∧
      (dc_attrs (df_prototype df)).all inertFnAttr = true ∧
      mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ m.kernels = [] ∧
      (∃ b0, RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) ∧
      ((df_args df = [] ∧ fn.ty = ⟨[], .int 32, false⟩ ∧ entryOK m fn [] {} = true) ∨
       ((df_args df).length = 2 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
        fn.paramAttrs.all (· == {}) = true ∧
        m.funcs.toList.all (fun g => !g.attrs.norecurse) = true ∧
        (fn.attrs.meet {}).speculatable = false ∧
        (fn.attrs.meet {}).mem.argKinds = false)) := by
  obtain ⟨-, -, hdefs⟩ := parts_of_F6 hp
  have hnodup := nodup_of_F6 hp
  obtain ⟨ws, hcw⟩ := hc.1
  have hk := hcw.kernels
  have hinert := attrs_inert_F6 p hp
  have hnoattr := Equiv.Whole.EntryF1.attrs_inert hcw hinert
  obtain ⟨f, fn, hmi, hf, hfnm⟩ := main_idx_F6 hp hc.2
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
  have hism : isMain d.df_prototype.dc_name = true := by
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
  have hat : df.df_prototype.dc_attrs.all inertFnAttr = true :=
    hinert df (List.mem_of_getElem? hdf)
  obtain ⟨_, _, _, _, _, hfat⟩ := (Equiv.Corr.inertAttrsL_iff _).1 (hfr.attrs_inert hat)
  have hcc := hfr.cconv
  have hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
    simp only [List.all_eq_true, Array.mem_toList_iff]
    intro g hg; simp [Equiv.Corr.inertAttrsL.norecurse (hnoattr g hg)]
  refine ⟨df, f, fn, hdf, List.mem_of_getElem? hdf, hnodup, hnm', ?_, hpa1, hpa2,
    hat, hmi, hf, hk, Equiv.Whole.EntryF1.entry_b0 hfr hwf, ?_⟩
  · rw [hcc]; rfl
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

/-! ## The scope premise `NoPtrGlob6` -/

/-- **No global of `p` has a pointer leaf**: every global's type is an F5 memory type
(`memTyOk 5`, i.e. `memTyOk 6` without `ptr`). The temporary scope premise of the entry parts,
removed by `EntryF6Defs.GlobInitPtr6`/`ModF6`. It is never a premise of `equiv_F6_stmt`. It held
on every `InF6` program of the corpus tap; it fails on the probes `entry_f4_ptrinit`
and `global_ptr_init`. -/
def NoPtrGlob6 (p : Equiv.Fragment.Prog) : Bool :=
  (globals p).all (fun g => Equiv.FragX.memTyOk 5 g.g_typ)

/-- Under `NoPtrGlob6`, an F6 global is an F5 global (`globalOk 6` → `globalOk 5`: the type by
`NoPtrGlob6`, the initialiser by `FactsF6.atomX_six`). -/
theorem globalOk5_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hn : NoPtrGlob6 p = true) :
    ∀ g ∈ globals p, Equiv.FragX.globalOk 5 ((globals p).map (·.g_ident)) g = true := by
  have hp' := hp
  unfold InF6 f6? f6fr? fxfr? at hp'
  simp only [Bool.and_eq_true, List.all_eq_true] at hp'
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  intro g hg
  have hok := htle _ (Equiv.Corr.LowerF4.mem_globals hg)
  simp only [Equiv.FragX.tleX, Equiv.Fragment.tleOk, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at hok
  have hm5 : Equiv.FragX.memTyOk 5 g.g_typ = true := List.all_eq_true.1 hn g hg
  rcases g with ⟨gid, gt, gc, ge, gext, galias, gann⟩
  simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at hok ⊢
  obtain ⟨⟨⟨⟨⟨hal, hext⟩, -⟩, hpf⟩, he⟩, hann⟩ := hok.2
  refine ⟨⟨⟨⟨⟨hal, hext⟩, hm5⟩, hpf⟩, ?_⟩, hann⟩
  cases ge with
  | none => simp at he
  | some e => exact Equiv.Corr.FactsF6.atomX_six _ e he

/-- Under `NoPtrGlob6`, the lowered globals are F5's (`globalOkD5`, `LowerF5.global_ok5`). -/
theorem globalOkD5_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hn : NoPtrGlob6 p = true) :
    ∀ g ∈ (lower p).m_globals, Equiv.Corr.globalOkD5 (Equiv.Corr.globNamesD (lower p)) g = true := by
  intro g hg
  rw [Equiv.Corr.LowerF4.globNamesD_lower]
  rw [Equiv.Corr.LowerF4.lower_globals'] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact Equiv.Corr.LowerF5.global_ok5 _ _ g0 (globalOk5_of_F6 hp hn g0 hg0)

/-- **`globalsSmallD` of an F6 program without pointer globals** (`fxfr?`'s `globalsSmallX`,
through `LowerF5.lowBoundD_lower5`). -/
theorem globalsSmallD_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hn : NoPtrGlob6 p = true) :
    Equiv.Corr.globalsSmallD (lower p) = true := by
  have hp' := hp
  unfold InF6 f6? f6fr? fxfr? at hp'
  simp only [Bool.and_eq_true] at hp'
  have hgs := hp'.2.1
  have hb := Equiv.Corr.LowerF5.lowBoundD_lower5 p (fun g hg => by
    have := globalOk5_of_F6 hp hn g hg
    simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at this
    exact ⟨this.1.1.1.2, this.1.1.2⟩)
  unfold Equiv.FragX.globalsSmallX at hgs
  unfold Equiv.Corr.globalsSmallD
  rw [hb, Equiv.Corr.LowerF4.lower_globals']
  simpa [List.isEmpty_iff] using hgs

/-- **`ModF4` of an F6 program without pointer globals** (`ModF5.modF4_of_inF5`'s route, through
`ModF4.ok`'s F5 clause). -/
theorem modF4_of_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p)
    (hn : NoPtrGlob6 p = true) (hc : CorrP p m) : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  refine ⟨hw.globals, ?_, nodup_of_F6 hp, hw.kernels⟩
  intro g hg
  have hok := globalOkD5_of_F6 hp hn g hg
  simp only [Equiv.Corr.globalOkD5, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨-, hmt⟩, hx⟩, -⟩, -⟩ := hok
  refine .inr ⟨fun e he => ?_, hmt⟩
  rw [he] at hx
  exact hx

/-! ## The InF4-specific entry lemmas, for F6 under `NoPtrGlob6` -/

open ITree Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr FVM

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **F6's globals have no `align` annotation** (`EntryF5.noAlign_of_inF5` at F6). -/
theorem noAlign_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) :
    ∀ g ∈ (lower p).m_globals,
      Vellvm.Utils.ListUtil.find_option ann_align g.g_annotations = none := by
  have hp' := hp
  unfold InF6 f6? f6fr? fxfr? at hp'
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

/-- **`NoPadF4` for F6 without pointer globals** (`EntryF5.noPadF4_of_inF5`, through
`globalOk5_of_F6`). -/
theorem noPadF4_of_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p)
    (hn : NoPtrGlob6 p = true) (hc : CorrP p m) : Equiv.Ops.GlobalsLive4Entry.NoPadF4 m := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  intro gl hgl i hi
  obtain ⟨g, hg, hrel⟩ := Equiv.Ops.NoPadOfInF4.forall2_mem_right hw.globals hgl
  obtain ⟨-, hT, -⟩ := hrel
  rw [Equiv.Whole.BaFX.lower_globals'] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have hok := globalOk5_of_F6 hp hn g0 hg0
  simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨-, hmt⟩, hpf⟩, -⟩, -⟩ := hok
  obtain ⟨⟨sz, al⟩, hl⟩ := Option.isSome_iff_exists.1 hpf
  obtain ⟨hs, -, -, -, hpad⟩ := Equiv.Whole.EntryF5.layPF5 _ g0.g_typ hmt sz al hl gl.ty hT
  exact hpad i (hs ▸ hi)

/-- **`GlobalsLow` for F6 without pointer globals** (`EntryF5.globalsLow_of_inF5D`). -/
theorem globalsLow_of_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p)
    (hn : NoPtrGlob6 p = true) (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m)
    (hba : mcfg_block_addresses (lower p) = []) {s0 : Vellvm.Semantics.InterpretationStack.FusedS}
    (hV : Equiv.Ops.MemInvInitF4.VPre (lower p) s0) :
    Equiv.Ops.MemInvInitF4.GlobalsLow (lower p) s0.2.2 := by
  by_cases hne : (lower p).m_globals = []
  · intro g hg; rw [hne] at hg; cases hg
  · exact Equiv.Ops.MemInvInitF4.globalsLow_of_small hM hba hV
      (Equiv.Corr.globalsSmall_of_globalsSmallD (globalsSmallD_of_F6 hp hn) hne)

/-- **`GlobalsNoTail` for F6 without pointer globals** (`EntryF5.globalsNoTail_of_inF5D`:
`globalOkD5`'s `allocEqD`). -/
theorem globalsNoTail_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hn : NoPtrGlob6 p = true) :
    Equiv.Ops.MemInvInitF4.GlobalsNoTail (lower p) := by
  intro g hg
  have h := globalOkD5_of_F6 hp hn g hg
  simp only [Equiv.Corr.globalOkD5, Bool.and_eq_true] at h
  simpa [Equiv.Corr.allocEqD] using h.2

/-! ## `EntryOfF6` -/

/-- **An `Entry6` witness from `@main`'s shape** (`interpreter_main_entry_F4_pre` at `ModF4`, then
`VMainEntry` by `VVarargs.va_ok` for `i32 main()` or `GlueF3.vMainEntry_argc` for
`i32 main(i32, ptr)`). -/
theorem entry6_of_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p)
    (hn6 : NoPtrGlob6 p = true) (hc : CorrP p m) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hmain : df ∈ (lower p).m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hcase : df_args df = [] ∨ (df_args df).length = 2) :
    ∃ e, F6.Entry6 p e := by
  have hM := modF4_of_F6 hp hn6 hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  have hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  have hrv : Equiv.Whole.runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull, htab, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (lower p) df rfl hba
      (nodup_of_F6 hp) (Equiv.Whole.HniFX.hni_of_F6 p hp) hal hv (fun g => Equiv.Ops.GInitF4.iniOf g)
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  let pa : ptr := (Z.ofInt 8, some [N.ofNat 1])
  have hpin : Equiv.Whole.GlueF4.EntryPinF4 (lower p) s0 :=
    .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩
  have hgenv := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hP4 : Equiv.Whole.GlueF4.PinF4 (lower p) F s0 (mainArgs pa) := ⟨hV, ⟨hnull, htab⟩, hlib, rfl⟩
  rcases hcase with hargs | hlen
  · obtain ⟨σ1, va, hal1, σ2, hst, -, -⟩ := va_ok
      (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
      s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
    have hcomb : combine_lists_varargs (df_args df) (mainArgs pa) =
        Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by rw [hargs]; rfl
    exact ⟨(F, fv, mainArgs pa, s0, Equiv.Whole.GlueF3.mainPos0 df b0 s0 σ2 va), hrv ▸ h1,
      ⟨df, b0, [], mainArgs pa, σ1, σ2, va, hmain, hn, hfv, hb0, hcomb, hal1, hst, rfl⟩,
      hpin, hgenv, ⟨pa, rfl⟩, hP4⟩
  · exact ⟨(F, fv, mainArgs pa, s0, Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pa), hrv ▸ h1,
      Equiv.Whole.GlueF3.vMainEntry_argc _ F fv s0 pa df b0 hmain hn hfv hb0 hlen,
      hpin, hgenv, ⟨pa, rfl⟩, hP4⟩

/-- **`EntryOfF6`** (`EntryF5.entry_of_F5` at F6, plus the `Entry6` witness), under `NoPtrGlob6`. -/
theorem entry_of_F6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p) (hc : CorrP p m)
    (hn6 : NoPtrGlob6 p = true) : Equiv.Whole.GlueF6.EntryOfF6 p m := by
  have hs := entry_shape_F6 p m hp hc
  refine ⟨?_, hs⟩
  obtain ⟨df, f, fn, -, hmain, -, hn, -, -, -, -, -, -, -, ⟨b0, hb0⟩, hcase⟩ := hs
  exact entry6_of_F6 hp hn6 hc df b0 hmain hn hb0
    (hcase.elim (fun h => .inl h.1) (fun h => .inr h.1))


/-! ## The entry memory invariant (`hMF`) -/

open Equiv.Whole.F6 (Entry6 BadPlaceInit AddrAdmissible)
open Equiv.Whole.GlueF6 (StartsInit6 EntryMain0F6 EntryArgcF6)

/-- **`MemF6` at `i32 @main()`'s entry**: at an `Entry6`
witness whose `s0` places every global admissibly (`¬ BadPlaceInit`, from `AddrAdmissible`), an
oracle starting with `initAns6 m s0`, LLVM2Lean's `initModule` run to `sL` and Vellvm's varargs
`alloca`/`store` to `σ2`, there is one map `μ0` with `MemF6` and the conjuncts
`EntryLogF4.memF3_init_F4_main0_log4` gives with `MemF3` (`PadG`, `GlobalsRel`, `GlobalsLiveE`, the
pad equation, `GlobalsLogInv`, `ConstGlobals`), and the two glue invariants `EntryMain0F6` carries at
the entry, `UnnamedOk6` (`GlueF6Unnamed.unnamedOk6_initModule`, from `GlobalsBlk` and the map's
globals-only blocks) and `MemPtrsLive6` at `e`'s position (`MemPtrsEntryF6.memPtrsLive6_entry0`).
The discharge condition is `∀ p m, InF6 p → CorrP p m → NoPtrGlob6 p = true →
MemF6InitMain0 p m`. -/
def MemF6InitMain0 (p : Equiv.Fragment.Prog) (m : Module)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := Equiv.Whole.RelF6.AddrAgreeNoArgv) : Prop :=
  ∀ e, Entry6 p e → ¬ BadPlaceInit (lower p) e.2.2.2.1 → ∀ o : Orc, StartsInit6 m e.2.2.2.1 o →
    ∀ sL : St, (letI : Who := Who.main; (initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL) →
    ∀ (σ1 σ2 : state) (va : ptr),
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Alloca mainVaT 1 none))
        (mkState (pushMS e.2.2.2.1.1.state_memory_stack) e.2.2.2.1.1.state_provenance) =
          Ret (σ1, DVALUE_Base (DVALUE_Pointer va)) →
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot) (handle_memoryM (Store mainVaT
        (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg mainVaT (List.map Prod.snd e.2.2.1)))) σ1 =
          Ret (σ2, ()) →
      ∃ μ0, Equiv.Whole.RelF6.MemF6 μ0 σ2 sL.mem.pushFrame false Ad ∧ Equiv.Whole.GlueF3.PadG μ0 sL.mem ∧
        Equiv.Ops.MemInvInitF4.GlobalsRel μ0 (lower p) e.2.2.2.1.2.2 sL ∧
        Equiv.Ops.MemF3InitF4Live.GlobalsLiveE μ0 m e.2.2.2.1.2.2 sL ∧
        μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
        Equiv.Whole.GlueF4.GlobalsLogInv μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
        Equiv.Whole.GlueF4.ConstGlobals μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
        GlueF6Step.UnnamedOk6 (lower p) μ0 e.2.2.2.1 sL.mem ∧
        MemPtrsF6Defs.MemPtrsLive6 μ0 e.2.2.2.2 sL.mem

/-- **`MemF6` at `i32 @main(i32, ptr)`'s entry**: as
`MemF6InitMain0`, after `mainSetupL` (file `"todo"`) for a `@main` of type `i32 (i32, ptr)` (so that
`initAns6`'s `argv` tail answers `argv`'s two `chooseInt`s, for `MemF6.place`'s `ArgvHigh`), with `EntryLogF4.memF3_init_F4_argc_log4`'s
map conjuncts (`argv` related, its block unpadded), `UnnamedOk6` (`GlueF6Unnamed.unnamedOk6_mainSetupL`)
and `MemPtrsLive6` at `e`'s position (`MemPtrsEntryF6.memPtrsLive6_entry_argc`, whose `hA` is
`MemF6InitF6.memF6_init_argc_str`'s last conjunct). -/
def MemF6InitArgc (p : Equiv.Fragment.Prog) (m : Module)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := Equiv.Whole.RelF6.AddrAgreeNoArgv) : Prop :=
  ∀ e, Entry6 p e → ¬ BadPlaceInit (lower p) e.2.2.2.1 → ∀ o : Orc, StartsInit6 m e.2.2.2.1 o →
    ∀ (f : FnId) (pl : Ptr) (sL : St), mainIdx m = some f →
    ∀ fn : Func, m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL) →
    ∃ μ0, Equiv.Whole.RelF6.MemF6 μ0 e.2.2.2.1.1 sL.mem false Ad ∧
      Equiv.Bridge.PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      Equiv.Whole.GlueF3.PadG μ0 sL.mem ∧
      Equiv.Ops.MemInvInitF4.GlobalsRel μ0 (lower p) e.2.2.2.1.2.2 sL ∧
      Equiv.Ops.MemF3InitF4Live.GlobalsLiveE μ0 m e.2.2.2.1.2.2 sL ∧
      (∀ o, μ0.pad pl.blk o = false) ∧ μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m ∧
      Equiv.Whole.GlueF4.GlobalsLogInv μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
      Equiv.Whole.GlueF4.ConstGlobals μ0 (lower p) e.2.2.2.1.2.2 sL.mem ∧
      GlueF6Step.UnnamedOk6 (lower p) μ0 e.2.2.2.1 sL.mem ∧
      MemPtrsF6Defs.MemPtrsLive6 μ0 e.2.2.2.2 sL.mem

/-! ## `EntryMain0F6` and `EntryArgcF6` -/

/-- The definitions' names are distinct (`ReachPinLock.defs_nodup`). -/
theorem defs_nodup_F6 {q : mcfg dtyp}
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup) :
    (q.m_definitions.map (fun d => dc_name (df_prototype d))).Nodup := by
  have h := hnd.sublist (List.sublist_append_left _ _)
  rw [List.map_append] at h
  have h2 := h.sublist (List.sublist_append_right _ _)
  simpa [List.map_map, Function.comp_def] using h2

/-- `@main`'s definition at `mainIdx` is named `main` (`entry_shape_F6`). -/
theorem main_name_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p) (hc : CorrP p m)
    {df : definition dtyp (cfg dtyp)} {f : FnId}
    (hdf : (lower p).m_definitions[f]? = some df) (hmi : mainIdx m = some f) :
    dc_name (df_prototype df) = Name (string.ofString "main") := by
  obtain ⟨df0, f0, fn0, hdf0, -, -, hn0, -, -, -, -, hmi0, -⟩ := entry_shape_F6 p m hp hc
  rw [hmi] at hmi0
  cases hmi0
  rw [hdf] at hdf0
  cases hdf0
  exact hn0

/-- **The entry state's frame shape**: on `VPre`, Vellvm's entry state has one frame and an empty
local stack (`interpreter_main_entry_F4_pre`, equated to `s0` by `GlueF4.vpre_det`). -/
theorem entry_frames_F6 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF6 p)
    (hn6 : NoPtrGlob6 p = true) (hc : CorrP p m) (df : definition dtyp (cfg dtyp))
    (hmain : df ∈ (lower p).m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (lower p) s0) :
    (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = [] := by
  have hM := modF4_of_F6 hp hn6 hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  have hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  obtain ⟨-, -, s0', -, -, -, hfs, hls, hV', -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (lower p) df rfl hba
      (nodup_of_F6 hp) (Equiv.Whole.HniFX.hni_of_F6 p hp) hal hv (fun g => Equiv.Ops.GInitF4.iniOf g)
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  rw [Equiv.Whole.GlueF4.vpre_det hV hV']
  exact ⟨hfs, hls⟩

/-- **`EntryMain0F6`** (`EntryF5.entry_main0_F5` at an `Entry6` witness and an oracle starting with
`initAns6`), under `NoPtrGlob6`, with `AddrAdmissible p` (for `¬ BadPlaceInit`) and the named
`MemF6` part `MemF6InitMain0`. -/
theorem entry_main0_F6 (p : Equiv.Fragment.Prog) (m : Module) (hp : InF6 p) (hc : CorrP p m)
    (hn6 : NoPtrGlob6 p = true) (hadm : AddrAdmissible p) (hMF : MemF6InitMain0 p m) :
    EntryMain0F6 p m := by
  letI : Who := Who.main
  intro df b0 f fn hdf hf hmi hb0 hargs hty e he o hstart
  rcases e with ⟨F, fv, a, s0, x0⟩
  have he0 := he
  obtain ⟨h1, hVE, -, -, -, hP4⟩ := he
  have hbad := hadm.1 F fv a s0 x0 h1 hVE hP4
  obtain ⟨hV, hFT, hLT, rfl⟩ := hP4
  have hM := modF4_of_F6 hp hn6 hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  have hmain : df ∈ (lower p).m_definitions := List.mem_of_getElem? hdf
  have hn := main_name_F6 hp hc hdf hmi
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hmain', hn', hfv, hb0', hcomb, hal, hst, hx0⟩ := hVE
  have hdd : df' = df := Equiv.Whole.RunHypF3.nodup_map_inj (defs_nodup_F6 (nodup_of_F6 hp))
    hmain' hmain (hn'.trans hn.symm)
  subst hdd
  rw [hb0] at hb0'
  cases hb0'
  have hcomb' : combine_lists_varargs (df_args df') (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [hcomb'] at hcomb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Vellvm.Semantics.EOU.EOU.raise_ret.inj hcomb)
  obtain ⟨hfs0, hls0⟩ := entry_frames_F6 hp hn6 hc df' hmain hn hV
  obtain ⟨σ1', va', hal', σ2', hst', f'', hf''⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hal.symm.trans hal')
  simp only [Prod.mk.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hst.symm.trans hst')
  simp only [Prod.mk.injEq, and_true] at e2
  subst e2
  obtain ⟨s1, hrun⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4 hM (noAlign_of_F6 hp)
    (globalsSmallD_of_F6 hp hn6) o
  have hlow := globalsLow_of_F6 hp hn6 hM hba hV
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  have hAF := Equiv.Ops.MemInvInitF4.initModule_accessFree (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  obtain ⟨-, -, -, -, -, -, hNS, -⟩ :=
    Equiv.Ops.MemInvInitF4.memInv_init_F4_main0_pad hM hba hV hlow o s1 hrun
  have hMLG := Equiv.Whole.EntryConjF4.memInLogG_entry_main0L hM hba hV hlow o s1 hrun mainVaT 1 none
    (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
    (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst) df' b0 va
  obtain ⟨μ0, hMF6, hPG, hGR, hGL, hpadF, hLogI, hCG, hUO, hMP⟩ :=
    hMF _ he0 hbad o hstart s1 hrun σ1 σ2 va hal hst
  exact ⟨σ1, σ2, va, f'', s1, μ0, hx0, hfv,
    Equiv.Whole.CallGlue.check_callee_of_lookup hfv hFT.1, rfl, hal, hst, hrun, hFT, hfs0, hls0,
    hQ.2.1, hQ.1, hQ.2.2, hf'', hMF6, hAF, hNS, (Equiv.Ops.noHeap_initModule_run m hrun).2, hPG, hLT,
    hGR, hGL, hLogI, hMLG, hCG, hUO,
    (Equiv.Whole.BlockSane4Entry.allSane_initModule (Equiv.Ops.MemInvInitF4.heval_of hM)
      (Equiv.Whole.BlockSane4Entry.blockAlign_pos_corr hc.1) hrun).blockSane4 μ0, hpadF,
    by simp only at hMP hx0; rw [hx0] at hMP; exact hMP⟩

/-- **`EntryArgcF6`** (`EntryF5.entry_main_argc_F5` at an `Entry6` witness and an oracle starting
with `initAns6`), under `NoPtrGlob6`, with `AddrAdmissible p` and the named `MemF6` part
`MemF6InitArgc`. -/
theorem entry_argc_F6 (p : Equiv.Fragment.Prog) (m : Module) (file : String) (hp : InF6 p)
    (hc : CorrP p m) (hn6 : NoPtrGlob6 p = true) (hadm : AddrAdmissible p)
    (hMF : MemF6InitArgc p m) : EntryArgcF6 p m file := by
  letI : Who := Who.main
  intro df b0 f fn hdf hf hmi hfile hb0 hlen hty e he o hstart
  subst hfile
  rcases e with ⟨F, fv, a, s0, x0⟩
  have he0 := he
  obtain ⟨h1, hVE, -, -, -, hP4⟩ := he
  have hbad := hadm.1 F fv a s0 x0 h1 hVE hP4
  obtain ⟨hV, hFT, hLT, rfl⟩ := hP4
  have hM := modF4_of_F6 hp hn6 hc
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  have hmain : df ∈ (lower p).m_definitions := List.mem_of_getElem? hdf
  have hn := main_name_F6 hp hc hdf hmi
  obtain ⟨df', b0', bs, vs, σ1, σ2, va, hmain', hn', hfv, hb0', hcomb, hal, hst, hx0⟩ := hVE
  have hdd : df' = df := Equiv.Whole.RunHypF3.nodup_map_inj (defs_nodup_F6 (nodup_of_F6 hp))
    hmain' hmain (hn'.trans hn.symm)
  subst hdd
  rw [hb0] at hb0'
  cases hb0'
  rw [combine_lists_varargs_eq _ _ (by simp [mainArgs, hlen])] at hcomb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Vellvm.Semantics.EOU.EOU.raise_ret.inj hcomb)
  have e1 := Equiv.Ops.MemInvInitF4.ret_inj' (hal.symm.trans (alloca_ok _))
  simp only [Prod.mk.injEq, dvalue.DVALUE_Base.injEq, dvalue_base.DVALUE_Pointer.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  have e2 := Equiv.Ops.MemInvInitF4.ret_inj' (hst.symm.trans (store_ok _ _))
  simp only [Prod.mk.injEq, and_true] at e2
  subst e2
  obtain ⟨hfs0, hls0⟩ := entry_frames_F6 hp hn6 hc df' hmain hn hV
  obtain ⟨pl, s1, hrun⟩ := Equiv.Ops.InitModuleNoOomF4.mainSetupL_ret_F4 hM (noAlign_of_F6 hp)
    (globalsSmallD_of_F6 hp hn6) f "todo" (by decide +kernel) o
  have hlow := globalsLow_of_F6 hp hn6 hM hba hV
  have hQ := Equiv.Ops.MemInvInitF4.mainSetupL_quiet (Equiv.Ops.MemInvInitF4.heval_of hM) hrun
  obtain ⟨-, -, -, hAF, hNS, -, -, -, hsome, hkind, hlive, htg, -⟩ :=
    Equiv.Whole.EntryLogF4.memF3_init_F4_argc_log4 hM hba hV hlow (noPadF4_of_F6 hp hn6 hc)
      (noAlign_of_F6 hp) (globalsNoTail_of_F6 hp hn6) f "todo" rfl o pl s1 hrun
  have hMLG := Equiv.Whole.EntryConjF4.memInLogG_entry_argcL hM hba hV hlow f "todo" rfl o pl s1 hrun
    df' b0 (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨μ0, hMF6, hpr, hPG, hGR, hGL, hpad, hpadF, hLogI, hCG, hUO, hMP⟩ :=
    hMF _ he0 hbad o hstart f pl s1 hmi fn hf hty hrun
  exact ⟨pl, s1, μ0, hx0, hfv, Equiv.Whole.CallGlue.check_callee_of_lookup hfv hFT.1, rfl, hrun, hFT,
    hfs0, hls0, hQ.2.1, hQ.1, hQ.2.2, hsome, hkind, hlive, htg, hMF6, hAF, hNS,
    Equiv.Ops.noHeap_mainSetupL_run m hrun, hPG, hpad, hpr, hLT, hGR, hGL, hLogI, hMLG, hCG, hUO,
    (Equiv.Whole.BlockSane4Entry.allSane_mainSetupL (Equiv.Ops.MemInvInitF4.heval_of hM)
      (Equiv.Whole.BlockSane4Entry.blockAlign_pos_corr hc.1) hrun).blockSane4 μ0, hpadF,
    by simp only at hMP hx0; rw [hx0] at hMP; exact hMP⟩

/-! ## The entry parts in `GlueF6.equiv_F6a_of_parts_scoped`'s shape (`S p := NoPtrGlob6 p = true`) -/

/-- `hOf` of `GlueF6.equiv_F6a_of_parts_scoped` at `S p := NoPtrGlob6 p = true` (`entry_of_F6`). -/
theorem entryOf_scoped : ∀ p m, NoPtrGlob6 p = true → InF6 p → CorrP p m → AddrAdmissible p →
    Equiv.Whole.GlueF6.EntryOfF6 p m :=
  fun p m hn hp hc _ => entry_of_F6 p m hp hc hn

/-- `hE0` of `GlueF6.equiv_F6a_of_parts_scoped` at `S p := NoPtrGlob6 p = true` (`entry_main0_F6`),
up to the named entry memory invariant `MemF6InitMain0`. -/
theorem entryMain0_scoped
    (hMF0 : ∀ p m, NoPtrGlob6 p = true → InF6 p → CorrP p m → MemF6InitMain0 p m) :
    ∀ p m, NoPtrGlob6 p = true → InF6 p → CorrP p m → AddrAdmissible p → EntryMain0F6 p m :=
  fun p m hn hp hc ha => entry_main0_F6 p m hp hc hn ha (hMF0 p m hn hp hc)

/-- `hEA` of `GlueF6.equiv_F6a_of_parts_scoped` at `S p := NoPtrGlob6 p = true` (`entry_argc_F6`),
up to the named entry memory invariant `MemF6InitArgc`. -/
theorem entryArgc_scoped
    (hMFA : ∀ p m, NoPtrGlob6 p = true → InF6 p → CorrP p m → MemF6InitArgc p m) :
    ∀ p m file, NoPtrGlob6 p = true → InF6 p → CorrP p m → AddrAdmissible p → FileOk file →
      EntryArgcF6 p m file :=
  fun p m file hn hp hc ha _ => entry_argc_F6 p m file hp hc hn ha (hMFA p m hn hp hc)

/-- **`equiv_F6a` under `NoPtrGlob6`, entry discharged**: `GlueF6.equiv_F6a_of_parts_scoped` at
`S p := NoPtrGlob6 p = true` with the entry parts proved (`entryOf_scoped`, `entryMain0_scoped`,
`entryArgc_scoped`), up to the entry memory invariant `MemF6InitMain0`/`MemF6InitArgc`
and the oracle and step parts.

**Scope:** `NoPtrGlob6 p` says no global of `p` has a pointer leaf (`GlobInitPtr6`). No `InF6`
program of the corpus tap has such a global; only the probes
`entry_f4_ptrinit` and `global_ptr_init` do. -/
theorem equiv_F6a_noPtrGlob_of_init
    (hMF0 : ∀ p m, NoPtrGlob6 p = true → InF6 p → CorrP p m → MemF6InitMain0 p m)
    (hMFA : ∀ p m, NoPtrGlob6 p = true → InF6 p → CorrP p m → MemF6InitArgc p m)
    (hLib : Equiv.Whole.GlueF6.LibOk6Stmt) (hTI : Equiv.Whole.GlueF6.TickInit6Stmt)
    (hTS : Equiv.Whole.GlueF6.TickSetup6Stmt)
    (hS : ∀ p ws m, Equiv.Whole.F6.InF6a p → CorrP p m →
      Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m →
      Equiv.Whole.F6.RunHypF6 p → Equiv.Whole.GlueF6.StepParts6 p ws m) :
    ∀ (ι : Equiv.Bridge.PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String),
      NoPtrGlob6 p = true → Equiv.Whole.F6.InF6a p → CorrP p m → FileOk file →
      Equiv.Whole.GlueF3.ArgcFileOk m file → Equiv.Whole.F6.RunHypF6 p →
      ∃ f args, startL m file = some (f, args) ∧
        ∃ oV, ObsV (runV p) oV ∧
          Agree (RetRel ι) oV (ObsL (runL m f args (Equiv.Whole.F6.oracleOf6 p m file))) :=
  Equiv.Whole.GlueF6.equiv_F6a_of_parts_scoped (fun p => NoPtrGlob6 p = true) entryOf_scoped
    (entryMain0_scoped hMF0) (entryArgc_scoped hMFA) hLib hTI hTS hS

end Equiv.Whole.EntryF6
