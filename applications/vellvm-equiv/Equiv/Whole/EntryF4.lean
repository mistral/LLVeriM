import Equiv.Whole.EntryF3
import Equiv.Whole.BaFX
import Equiv.Corr.FragmentF4

/-!
# the entry of `equiv_F4`

`entry_of_F4_ba` proves `Whole/F4.lean`'s `entry_of_F4`. It is `EntryF3.entry_of_F3_ba` for F4,
with three changes:
* F4 has globals and declarations, so the conjuncts `m_globals = []`, `m_declarations = []`,
  `m.globals = #[]` and `m.decls.size = 0` are gone;
* the name condition is F4's: declarations, definitions and globals pairwise distinct, in the
  order of `interpreter_main_entry_F4`'s `hnd` (from `InF4D`'s Nodup clause);
* `hba` comes from `BaFX.mcfg_ba_F4` on the source program.

`@main`'s facts are F3's: `defX`'s prototype clauses at any level (`EntryF2.defX_proto`), and on
LLVM2Lean's side the index and the two shapes of `@main` through `ProtoRel` and `CorrWith`.

The Vellvm-side entry run itself (`interpreter_main_entry_F4`) is used by the glue
(`GlueF4.e1ok_main0_F4`), which also takes its initialiser premise `GInit`.

**Status: proved (no `sorry`; propext, Classical.choice, Quot.sound).**
-/

namespace Equiv.Whole.EntryF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes
open Equiv.Corr LLVM2Lean.IR
open Vellvm.Syntax.RawIdMaps
open Equiv.Fragment (defs defNames isMain mainProtoOk InF4)
open Equiv.FragX (fxfr? defX tleX)

/-- The pieces of `fxfr? 4 false p` that the entry uses. -/
theorem parts_of_F4 {p : Equiv.Fragment.Prog} (hp : InF4 p) :
    (defNames p).contains (Name (string% "main")) = true ∧
    ∀ d ∈ defs p, ∃ env, defX 4 p false env d = true := by
  unfold InF4 Equiv.FragX.f4? Equiv.FragX.f4fr? fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, -⟩, hdefs⟩, -⟩, -⟩ := hp
  exact ⟨hmain, fun d hd => ⟨_, hdefs d hd⟩⟩

/-- **`@main`'s index** on LLVM2Lean's side (`EntryF3.main_idx_F3` for F4). -/
theorem main_idx_F4 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF4 p) (h : ProtoRel p m) :
    ∃ f fn, mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ fn.name = "main" := by
  obtain ⟨hmain, -⟩ := parts_of_F4 hp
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

/-- F4's name condition, in `interpreter_main_entry_F4`'s order, from `InF4D`. -/
theorem nodup_of_F4D {q : VProg} (hd : InF4D q) :
    ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup := by
  have h := hd.nodup
  simpa [declNamesD, defNamesD, globNamesD, List.map_append, List.map_map,
    Function.comp_def] using h

/-- In F4/F4fr every definition has inert function attributes only (`defOkD4`), as
`Equiv.Corr.f3frD?_inert`. -/
theorem f4frD?_inert {fr : Bool} {q : VProg} (h : f4frD? fr q = true) :
    ∀ d ∈ q.m_definitions, d.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true := by
  intro d hd
  -- By `simp` on the named clause, not by positions in the `&&` chain: a new conjunct of
  -- `f4frD?` or `defOkD4` leaves this proof unchanged.
  have hdefs : q.m_definitions.all
      (defOkD4 fr (defNamesD q ++ declNamesD q) (declNamesD q) (globNamesD q)) = true := by
    unfold f4frD? at h; simp only [Bool.and_eq_true] at h; simp [h]
  have hdef := List.all_eq_true.1 hdefs d hd
  unfold defOkD4 at hdef; simp only [Bool.and_eq_true] at hdef; simp [hdef]

/-- **The entry of `equiv_F4`**: `EntryF3.entry_of_F3_ba`'s conclusion for a program of F4,
without the empty globals and declarations, with F4's name condition. -/
theorem entry_of_F4_ba (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF4 p) (hc : CorrP p m) (hd : InF4D (lower p))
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
  obtain ⟨-, hdefs⟩ := parts_of_F4 hp
  have hnodup := nodup_of_F4D hd
  obtain ⟨ws, hcw⟩ := hc.1
  have hk := hcw.kernels
  have hnoattr := EntryF1.attrs_inert hcw (f4frD?_inert hd)
  obtain ⟨f, fn, hmi, hf, hfnm⟩ := main_idx_F4 hp hc.2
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
    f4frD?_inert hd df (List.mem_of_getElem? hdf)
  obtain ⟨_, _, _, _, _, hfat⟩ := (Equiv.Corr.inertAttrsL_iff _).1 (hfr.attrs_inert hat)
  have hcc := hfr.cconv
  have hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
    simp only [List.all_eq_true, Array.mem_toList_iff]
    intro g hg; simp [Equiv.Corr.inertAttrsL.norecurse (hnoattr g hg)]
  refine ⟨df, f, fn, hdf, List.mem_of_getElem? hdf, hnodup, hnm', hba, ?_, hpa1, hpa2,
    ?_, hmi, hf, hk, EntryF1.entry_b0 hfr hwf, ?_⟩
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

end Equiv.Whole.EntryF4
