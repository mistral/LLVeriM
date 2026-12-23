import Equiv.Whole.EntryF3

/-!
# the entry of `equiv_F3fr`

`entry_of_F3fr_ba` is `EntryF3.entry_of_F3_ba` for F3fr (`InF3fr p`, F3 with `freeze`): the
proof is F3's with `f3fr? true` in place of `f3fr? false`. `fxfr?`'s module-level and prototype
clauses do not depend on `fr`, so only the unfolding changes. `hba` comes from F3fr's D-side
checker, `mcfg_ba_F3fr : InF3frD q → mcfg_block_addresses q = []` (`EntryF3.block_ba3` is
already stated for any `fr`).

**Status: proved (no `sorry`; propext, Classical.choice, Quot.sound).**
-/

namespace Equiv.Whole.EntryF3fr

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes
open Equiv.Corr LLVM2Lean.IR
open Vellvm.Syntax.RawIdMaps
open Equiv.Fragment (defs defNames isMain mainProtoOk tleOk InF3fr)
open Equiv.FragX (fxfr? defX tleX)

/-- F3fr's module-level entities are F1's (`tleX 3 = tleOk`). -/
theorem tleOk_of_F3fr {p : Equiv.Fragment.Prog} (hp : InF3fr p) : p.all tleOk = true := by
  unfold InF3fr Equiv.FragX.f3fr? fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  rw [List.all_eq_true]
  intro e he
  have := hp.1.1.1.1.1 e he
  unfold tleX at this
  simpa using this

/-- The pieces of `fxfr? 3 true p` that the entry uses. -/
theorem parts_of_F3fr {p : Equiv.Fragment.Prog} (hp : InF3fr p) :
    (defNames p).contains (Name (string% "main")) = true ∧ (defNames p).Nodup ∧
    ∀ d ∈ defs p, ∃ env, defX 3 p true env d = true := by
  have htle := tleOk_of_F3fr hp
  unfold InF3fr Equiv.FragX.f3fr? fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, hnd⟩, hdefs⟩, -⟩, -⟩ := hp
  refine ⟨hmain, ?_, fun d hd => ⟨_, hdefs d hd⟩⟩
  rw [Equiv.FragX.tleOk_decls htle, Equiv.FragX.tleOk_globals htle] at hnd
  simp only [List.map_nil, List.append_nil, decide_eq_true_eq] at hnd
  exact hnd

/-- **`@main`'s index** on LLVM2Lean's side, as `EntryF3.main_idx_F3`. -/
theorem main_idx_F3fr {p : Equiv.Fragment.Prog} {m : Module} (hp : InF3fr p) (h : ProtoRel p m) :
    ∃ f fn, mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ fn.name = "main" := by
  obtain ⟨hmain, -, -⟩ := parts_of_F3fr hp
  rw [defNames_eq, List.contains_iff_mem, List.mem_map] at hmain
  obtain ⟨d, hd, he⟩ := hmain
  obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd
  have hk' : k < m.funcs.size := h.1 ▸ hk
  have hr := EntryF2.protoRel_at h (List.getElem?_eq_some_iff.2 ⟨hk, hdk⟩) (Array.getElem?_eq_getElem hk')
  have hfn : m.funcs[k].name = "main" := by
    have := hr.1
    rw [he, string_main] at this
    injection this with this
    exact (ofString_inj this).symm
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

/-- **The entry of `equiv_F3fr`**: `EntryF3.entry_of_F3_ba`'s conclusion for a program of F3fr,
with `hba` as a premise. -/
theorem entry_of_F3fr_ba (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF3fr p) (hc : CorrP p m) (hba : mcfg_block_addresses (lower p) = []) :
    ∃ (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func),
      (lower p).m_globals = [] ∧ (lower p).m_declarations = [] ∧
      (lower p).m_definitions[f]? = some df ∧ df ∈ (lower p).m_definitions ∧
      (defNamesD (lower p)).Nodup ∧
      dc_name (df_prototype df) = Name (string.ofString "main") ∧
      mcfg_block_addresses (lower p) = [] ∧
      cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true ∧
      (dc_param_attrs (df_prototype df)).1 = [] ∧
      (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true ∧
      (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true ∧
      mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ m.globals = #[] ∧ m.kernels = [] ∧
      m.decls.size = 0 ∧
      (∃ b0, RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) ∧
      ((df_args df = [] ∧ fn.ty = ⟨[], .int 32, false⟩ ∧ entryOK m fn [] {} = true) ∨
       ((df_args df).length = 2 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
        fn.paramAttrs.all (· == {}) = true ∧
        m.funcs.toList.all (fun g => !g.attrs.norecurse) = true ∧
        (fn.attrs.meet {}).speculatable = false ∧
        (fn.attrs.meet {}).mem.argKinds = false)) := by
  have htle := tleOk_of_F3fr hp
  have hg := Lower.lower_globals p htle
  have hdc := Lower.lower_decls p htle
  obtain ⟨-, hnd0, hdefs⟩ := parts_of_F3fr hp
  have hnodup : (defNamesD (lower p)).Nodup := by rw [Lower.defNamesD_lower]; exact hnd0
  obtain ⟨ws, hcw⟩ := hc.1
  have hk := hcw.kernels
  have hnd : m.decls.size = 0 := by
    have h := hcw.decls
    rw [hdc] at h
    cases h' : m.decls.toList with
    | nil => simpa using h'
    | cons => rw [h'] at h; cases h
  have hgl : m.globals.size = 0 := by
    have h := hcw.globals
    rw [hg] at h
    cases hg' : m.globals.toList with
    | nil => simpa using hg'
    | cons => rw [hg'] at h; cases h
  have hnoattr := EntryF1.attrs_inert hcw (Equiv.Corr.f3frD?_inert (Equiv.Corr.lower_F3fr p hp))
  obtain ⟨f, fn, hmi, hf, hfnm⟩ := main_idx_F3fr hp hc.2
  obtain ⟨df, w, hdf, -, hfr, hwf⟩ := Equiv.Whole.Scope.of_corrWith hcw hf
  have hlenf : f < (defs p).length := by
    rw [hc.2.1]; exact (Array.getElem?_eq_some_iff.1 hf).1
  let d := (defs p)[f]
  have hdf' : (defs p)[f]? = some d := List.getElem?_eq_getElem hlenf
  have hdlow : df.df_prototype.dc_param_attrs = d.df_prototype.dc_param_attrs := by
    have h := hdf
    rw [Lower.lower_defs, List.getElem?_map, hdf'] at h
    rw [← Option.some.inj h, EntryF2.lowerDef_param_attrs]
  obtain ⟨env, hdx⟩ := hdefs d (List.getElem_mem hlenf)
  obtain ⟨hmp, hpa1s, hpa2s⟩ := EntryF2.defX_proto hdx
  have hpr := EntryF2.protoRel_at hc.2 hdf' hf
  have hism : isMain d.df_prototype.dc_name = true := by
    rw [hpr.1, hfnm]; exact name_main_iff.2 rfl
  have hsigfn : mainSigL fn.ty = true := mainSig_of (hmp hism) hpr.2
  have hpa1 : df.df_prototype.dc_param_attrs.1 = [] := by
    rw [hdlow]; exact hpa1s
  have hpa2 : df.df_prototype.dc_param_attrs.2.all List.isEmpty = true := by
    rw [hdlow]; exact hpa2s
  have hnm' : df.df_prototype.dc_name = Name (string.ofString "main") := by
    rw [hfr.name, hfnm]
  have hlen := hfr.len
  have hlpa := hfr.paramAttrs_empty hpa2
  have hat : df.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true :=
    Equiv.Corr.f3frD?_inert (Equiv.Corr.lower_F3fr p hp) df (List.mem_of_getElem? hdf)
  obtain ⟨_, _, _, _, _, hfat⟩ := (Equiv.Corr.inertAttrsL_iff _).1 (hfr.attrs_inert hat)
  have hcc := hfr.cconv
  have hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
    simp only [List.all_eq_true, Array.mem_toList_iff]
    intro g hg; simp [Equiv.Corr.inertAttrsL.norecurse (hnoattr g hg)]
  refine ⟨df, f, fn, hg, hdc, hdf, List.mem_of_getElem? hdf, hnodup, hnm', hba, ?_, hpa1, hpa2,
    ?_, hmi, hf, Array.eq_empty_of_size_eq_zero hgl, hk, hnd, EntryF1.entry_b0 hfr hwf, ?_⟩
  · rw [hcc]; rfl
  · simp [hat]
  · unfold mainSigL at hsigfn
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

/-- No block address in F3fr (`EntryF3.mcfg_ba_F3` at `fr = true`). -/
theorem mcfg_ba_F3fr {q : VProg} (h : InF3frD q) : mcfg_block_addresses q = [] := by
  unfold InF3frD f3frD? at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, hdefs⟩, -⟩ := h
  unfold mcfg_block_addresses
  rw [hg]
  simp only [List.flatMap_nil, List.nil_append, List.flatMap_eq_nil_iff]
  intro d hdm b hb
  have := hdefs d hdm
  simp only [defOkD3, Bool.and_eq_true, List.all_eq_true] at this
  exact EntryF3.block_ba3 (this.2 b hb)

end Equiv.Whole.EntryF3fr
