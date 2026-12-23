import Equiv.Whole.EntryF1
import Equiv.Whole.HniFX
import Equiv.Corr.FragmentF2

/-!
# The entry of `equiv_F2`

`entry_of_F2_ba` is `EntryF1.entry_of_F1` for F2 (`InF2 p`, aggregates and vectors), and proves
`Whole/F2.lean`'s `entry_of_F2`. It derives the syntactic premises of the F1 glue
(`GlueF1.e1_main0_F1`, `GlueF1.e1_main_argc_F1`), which are generic in the block relation `R` and so
serve F2 unchanged (`equiv_F2`), from `InF2 p` and `CorrP p m`:

* the module-level facts (no globals, no declarations) from `fxfr?`'s `tleX 2 = tleOk`
  (`lower_globals`/`lower_decls`); `m.decls.size = 0` from `CorrWith.decls`;
* distinct names from `fxfr?`'s `names.Nodup` (`defNamesD_lower`);
* `@main`: its index from `ProtoRel` (`main_idx_F2`), its prototype from `defX`'s
  `mainProtoOk` (`mainSig_of`), its parameter attributes from `defX` through `lowerDef`
  (`lowerDef_param_attrs`), its function attributes and calling convention from `FuncRel`, its
  entry block from `RelInit.entry_block` (`EntryF1.entry_b0`).

`mcfg_block_addresses (lower p) = []` (`hba`) reads every block, so it comes from F2's D-side
checker: `mcfg_ba_F2 : InF2D q → mcfg_block_addresses q = []` (the F2 analogue of
`EntryF1.mcfg_ba_F1`). `hni` is `HniFX.hni_of_F2` (D-0046).

The lemmas are stated for `f2fr? fr p` (`entry_of_F2x_ba`, `mcfg_ba_F2x`), so that F2fr
(`equiv_F2fr`, `Whole/RelF2fr.lean`) uses them at `fr = true`; `entry_of_F2_ba` and `mcfg_ba_F2` are
the `fr = false` instances, and `mcfg_ba_F2fr` the `fr = true` one.

**Status: proved (no `sorry`; propext, Classical.choice, Quot.sound).**
-/

namespace Equiv.Whole.EntryF2

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes
open Equiv.Corr LLVM2Lean.IR
open Vellvm.Syntax.RawIdMaps
open Equiv.Fragment (defs defNames isMain mainProtoOk tleOk InF2)
open Equiv.FragX (fxfr? defX tleX)

/-- `lower` keeps a definition's parameter attributes. -/
theorem lowerDef_param_attrs (env D G C) (d : definition typ (block typ × List (block typ))) :
    (Lower.lowerDef env D G C d).df_prototype.dc_param_attrs = d.df_prototype.dc_param_attrs := by
  rcases d with ⟨dc, args, b0, bs⟩
  simp [Lower.lowerDef, Vellvm.Syntax.ModuleRefs.resolve_definition,
    Vellvm.Syntax.ModuleRefs.expand_declaration, cfg_of_definition,
    Vellvm.Syntax.Traversal.tfmap, Lower.endo_pa]

/-- F2's module-level entities are F1's (`tleX 2 = tleOk`). -/
theorem tleOk_of_F2x {fr : Bool} {p : Equiv.Fragment.Prog} (hp : Equiv.FragX.f2fr? fr p = true) :
    p.all tleOk = true := by
  unfold Equiv.FragX.f2fr? fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  rw [List.all_eq_true]
  intro e he
  have := hp.1.1.1.1.1 e he
  unfold tleX at this
  simpa using this

theorem tleOk_of_F2 {p : Equiv.Fragment.Prog} (hp : InF2 p) : p.all tleOk = true := tleOk_of_F2x hp

/-- The pieces of `fxfr? 2 fr p` that the entry uses. -/
theorem parts_of_F2x {fr : Bool} {p : Equiv.Fragment.Prog} (hp : Equiv.FragX.f2fr? fr p = true) :
    (defNames p).contains (Name (string% "main")) = true ∧ (defNames p).Nodup ∧
    ∀ d ∈ defs p, ∃ env, defX 2 p fr env d = true := by
  have htle := tleOk_of_F2x hp
  unfold Equiv.FragX.f2fr? fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, hnd⟩, hdefs⟩, -⟩, -⟩ := hp
  refine ⟨hmain, ?_, fun d hd => ⟨_, hdefs d hd⟩⟩
  rw [Equiv.FragX.tleOk_decls htle, Equiv.FragX.tleOk_globals htle] at hnd
  simp only [List.map_nil, List.append_nil, decide_eq_true_eq] at hnd
  exact hnd

/-- `defX`'s prototype clauses: `@main`'s type is `mainProtoOk`, and no parameter attributes. -/
theorem defX_proto {k p fr env} {d : definition typ (block typ × List (block typ))}
    (h : defX k p fr env d = true) :
    (isMain d.df_prototype.dc_name = true → mainProtoOk d.df_prototype.dc_type = true) ∧
    d.df_prototype.dc_param_attrs.1 = [] ∧ d.df_prototype.dc_param_attrs.2.all List.isEmpty = true := by
  unfold defX at h
  simp only at h
  split at h
  · cases h
  · next rt hrt =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    refine ⟨fun hm => ?_, h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩
    simp only [hm, ↓reduceIte] at hrt
    cases hc : mainProtoOk d.df_prototype.dc_type
    · simp [hc] at hrt
    · rfl

theorem parts_of_F2 {p : Equiv.Fragment.Prog} (hp : InF2 p) :
    (defNames p).contains (Name (string% "main")) = true ∧ (defNames p).Nodup ∧
    ∀ d ∈ defs p, ∃ env, defX 2 p false env d = true := parts_of_F2x hp

/-- The definition of `p` and the function of `m` at one index are `ProtoRel1`-related. -/
theorem protoRel_at {p : Equiv.Fragment.Prog} {m : Module} (h : ProtoRel p m) {k : Nat}
    {d fn} (hd : (defs p)[k]? = some d) (hf : m.funcs[k]? = some fn) :
    ProtoRel1 (typeDefs p) d fn := by
  refine h.2 (d, fn) ?_
  rw [List.mem_iff_getElem?]
  exact ⟨k, by simp [List.getElem?_zip_eq_some, hd, hf]⟩

/-- **`@main`'s index** on LLVM2Lean's side, from `fxfr?`'s `main ∈ defNames` and `ProtoRel`. -/
theorem main_idx_F2x {fr : Bool} {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.FragX.f2fr? fr p = true) (h : ProtoRel p m) :
    ∃ f fn, mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ fn.name = "main" := by
  obtain ⟨hmain, -, -⟩ := parts_of_F2x hp
  rw [defNames_eq, List.contains_iff_mem, List.mem_map] at hmain
  obtain ⟨d, hd, he⟩ := hmain
  obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd
  have hk' : k < m.funcs.size := h.1 ▸ hk
  have hr := protoRel_at h (List.getElem?_eq_some_iff.2 ⟨hk, hdk⟩) (Array.getElem?_eq_getElem hk')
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

/-- **The entry of `equiv_F2` and `equiv_F2fr`**: `EntryF1.entry_of_F1`'s conclusion for a
program of F2, with or without `freeze` (`f2fr? fr p`), with `hba` (no block address, from F2's
D-side block checker) as a premise. -/
theorem entry_of_F2x_ba {fr : Bool} (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.FragX.f2fr? fr p = true) (hc : CorrP p m) (hba : mcfg_block_addresses (lower p) = []) :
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
  have htle := tleOk_of_F2x hp
  have hg := Lower.lower_globals p htle
  have hdc := Lower.lower_decls p htle
  obtain ⟨-, hnd0, hdefs⟩ := parts_of_F2x hp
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
  have hnoattr := EntryF1.attrs_inert hcw (f2frD?_inert (LowerF2.lower_f2fr fr p hp))
  obtain ⟨f, fn, hmi, hf, hfnm⟩ := main_idx_F2x hp hc.2
  obtain ⟨df, w, hdf, -, hfr, hwf⟩ := Equiv.Whole.Scope.of_corrWith hcw hf
  -- the source definition at index `f`
  have hlenf : f < (defs p).length := by
    rw [hc.2.1]; exact (Array.getElem?_eq_some_iff.1 hf).1
  let d := (defs p)[f]
  have hdf' : (defs p)[f]? = some d := List.getElem?_eq_getElem hlenf
  have hdlow : df.df_prototype.dc_param_attrs = d.df_prototype.dc_param_attrs := by
    have h := hdf
    rw [Lower.lower_defs, List.getElem?_map, hdf'] at h
    rw [← Option.some.inj h, lowerDef_param_attrs]
  obtain ⟨env, hdx⟩ := hdefs d (List.getElem_mem hlenf)
  obtain ⟨hmp, hpa1s, hpa2s⟩ := defX_proto hdx
  have hpr := protoRel_at hc.2 hdf' hf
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
    f2frD?_inert (LowerF2.lower_f2fr fr p hp) df (List.mem_of_getElem? hdf)
  obtain ⟨_, _, _, _, _, hfat⟩ := (inertAttrsL_iff _).1 (hfr.attrs_inert hat)
  have hcc := hfr.cconv
  have hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
    simp only [List.all_eq_true, Array.mem_toList_iff]
    intro g hg; simp [Equiv.Corr.inertAttrsL.norecurse (hnoattr g hg)]
  refine ⟨df, f, fn, hg, hdc, hdf, List.mem_of_getElem? hdf, hnodup, hnm', hba, ?_, hpa1, hpa2,
    ?_, hmi, hf, Array.eq_empty_of_size_eq_zero hgl, hk, hnd, EntryF1.entry_b0 hfr hwf, ?_⟩
  · rw [hcc]; rfl
  · exact hat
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

/-- **The entry of `equiv_F2`**: `entry_of_F2x_ba` at `fr = false`. -/
theorem entry_of_F2_ba (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF2 p) (hc : CorrP p m) (hba : mcfg_block_addresses (lower p) = []) :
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
        (fn.attrs.meet {}).mem.argKinds = false)) :=
  entry_of_F2x_ba p m hp hc hba

/-! ## No block address in F2 (`hba` from `InF2D`) -/

section BA
open Vellvm.Syntax.CFG

mutual
theorem exp_ba_atom2 : (e : exp dtyp) → atomD2 e = true → exp_block_addresses e = []
  | EXP_Struct fs, h | EXP_Array fs, h | EXP_Vector fs, h | EXP_Cstring fs, h => by
      rw [exp_block_addresses]; exact exp_ba_atom2L fs (by simpa [atomD2] using h)
  | EXP_Zero_initializer, _ => by simp [exp_block_addresses]
  | EXP_Ident _, h | EXP_Integer _, h | EXP_Float _, h | EXP_Bool _, h | EXP_Null, h
  | EXP_Undef, h | EXP_Poison, h | EXP_Asm .., h | EXP_Metadata _, h => by simp [exp_block_addresses]
  | EXP_Packed_struct _, h | EXP_BlockAddress .., h | EXP_Splat _, h | OP_IBinop .., h | OP_ICmp .., h
  | OP_FBinop .., h | OP_FCmp .., h | OP_Conversion .., h | OP_GetElementPtr .., h
  | OP_ExtractElement .., h | OP_InsertElement .., h | OP_ShuffleVector .., h | OP_ExtractValue .., h
  | OP_InsertValue .., h | OP_Select .., h | OP_Freeze _, h | OP_Fneg .., h => by
      simp [atomD2, atomD] at h
theorem exp_ba_atom2L : (fs : List (dtyp × exp dtyp)) → atomD2L fs = true →
    fs.flatMap (fun x => exp_block_addresses x.2) = []
  | [], _ => rfl
  | (t, e) :: r, h => by
      simp only [atomD2L, Bool.and_eq_true] at h
      simp [exp_ba_atom2 e h.1.2, exp_ba_atom2L r h.2]
end

theorem exp_ba_tatom2 {x : dtyp × exp dtyp} (h : tatomD2 x = true) : exp_block_addresses x.2 = [] := by
  rcases x with ⟨t, e⟩; simp only [tatomD2, Bool.and_eq_true] at h; exact exp_ba_atom2 e h.2

theorem exp_ba_op2 {fr} {e : exp dtyp} (h : opOkD2 fr e = true) : exp_block_addresses e = [] := by
  have hA := @atomD2_of_atomD
  have hT := @tatomD2_of_intAtomD
  have hB := @exp_ba_atom2
  have hC := @exp_ba_tatom2
  cases e
  case OP_IBinop _ _ a b | OP_ICmp _ _ _ a b =>
    simp only [opOkD2, opOkD, Bool.or_eq_true, Bool.and_eq_true] at h
    rw [exp_block_addresses]
    rcases h with h | h
    · rw [hB _ (hA h.1.2), hB _ (hA h.2)]; rfl
    · rw [hB _ h.1.2, hB _ h.2]; rfl
  case OP_Conversion c t a t' =>
    rw [exp_block_addresses]
    rcases c with _ | c | c
    · simp [opOkD2, opOkD] at h
    · cases c <;> simp only [opOkD2, opOkD, Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true,
        or_false] at h <;> first
        | exact hB _ (hA h.1.2) | exact hB _ h.2 | (rcases h with h | h; exact hB _ (hA h.1.2); exact hB _ h.2)
    · simp [opOkD2, opOkD] at h
  case OP_Select fm c x y =>
    rcases c with ⟨tc, c⟩; rcases x with ⟨tx, x⟩; rcases y with ⟨ty, y⟩
    simp only [opOkD2, opOkD, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [exp_block_addresses, List.append_eq_nil_iff]
    rcases h with h | h
    · exact ⟨hB _ (hA h.1.1.2), hC (hT h.1.2), hC (hT h.2)⟩
    · exact ⟨hB _ h.1.1.2, hC h.1.2, hC h.2⟩
  case OP_Freeze x =>
    simp only [opOkD2, opOkD, Bool.or_eq_true, Bool.and_eq_true] at h
    rw [exp_block_addresses]
    rcases h with h | h
    · exact hC (hT h.2)
    · exact hC h.2
  case OP_ExtractValue v _ =>
    simp only [opOkD2, opOkD, Bool.or_eq_true, Bool.false_eq_true, false_or] at h
    rw [exp_block_addresses]; exact hC h
  case OP_InsertValue v x _ =>
    simp only [opOkD2, opOkD, Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true] at h
    rw [exp_block_addresses, hC h.1, hC h.2]; rfl
  case OP_ExtractElement v i =>
    simp only [opOkD2, opOkD, Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true] at h
    rw [exp_block_addresses, hC h.1.1.2, hB _ h.2]; rfl
  case OP_InsertElement v x i =>
    simp only [opOkD2, opOkD, Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true] at h
    rw [exp_block_addresses, hC h.1.1.1.2, hC h.1.1.2, hB _ h.2]; rfl
  case OP_ShuffleVector v w mk =>
    simp only [opOkD2, opOkD, Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true] at h
    rw [exp_block_addresses, hC h.1.1.1.2, hC h.1.1.2, hB _ h.2]; rfl
  all_goals simp [opOkD2, opOkD] at h

theorem block_ba2 {fr} {b : block dtyp} {defs : List function_id}
    (h : blockOkD2 fr defs b = true) : block_block_addresses b = [] := by
  rcases b with ⟨_, _, _, ⟨⟨id, t⟩, md⟩, _⟩
  simp only [blockOkD2, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hph, hcode⟩, hterm⟩ := h
  unfold block_block_addresses
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨x, ⟨fm, t, args⟩⟩, md⟩ hm
    have := (hph _ hm)
    simp only [phiOkD2, Bool.and_eq_true, List.all_eq_true] at this
    intro a ha; exact exp_ba_atom2 _ (this.1.2 a ha)
  · rintro ⟨⟨id, i⟩, md⟩ hm
    have := (hcode _ hm).1
    cases i with
    | INSTR_Call fn args anns obs =>
      rcases fn with ⟨ft, fe⟩
      cases fe <;> try (simp [instrOkD2, callOkD2] at this; done)
      rename_i x
      cases x <;> try (simp [instrOkD2, callOkD2] at this; done)
      simp only [instrOkD2, callOkD2, Bool.and_eq_true, List.all_eq_true] at this
      simp only [instr_block_addresses, texps_block_addresses, List.flatMap_cons,
        exp_block_addresses, List.nil_append, List.flatMap_map, List.flatMap_eq_nil_iff]
      rintro ⟨⟨t', a⟩, at'⟩ ha
      have := this.1.1.2 _ ha
      simp only [tatomD2, Bool.and_eq_true] at this
      exact exp_ba_atom2 _ this.1.2
    | INSTR_Op op =>
      cases id <;> simp_all [instrOkD2, instr_block_addresses]
      exact exp_ba_op2 this
    | _ => cases id <;> simp_all [instrOkD2, instr_block_addresses]
  · cases t <;> simp_all [termOkD2, termOkD, term_block_addresses, texps_block_addresses, intAtomD,
      Equiv.Whole.Entry.exp_ba_atom, tatomD2, exp_ba_atom2]

theorem mcfg_ba_F2x {fr : Bool} {q : VProg} (h : f2frD? fr q = true) :
    mcfg_block_addresses q = [] := by
  unfold f2frD? at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, hdefs⟩, -⟩ := h
  unfold mcfg_block_addresses
  rw [hg]
  simp only [List.flatMap_nil, List.nil_append, List.flatMap_eq_nil_iff]
  intro d hdm b hb
  have := hdefs d hdm
  simp only [defOkD2, Bool.and_eq_true, List.all_eq_true] at this
  exact block_ba2 (this.2 b hb)

theorem mcfg_ba_F2 {q : VProg} (h : InF2D q) : mcfg_block_addresses q = [] := mcfg_ba_F2x h

theorem mcfg_ba_F2fr {q : VProg} (h : InF2frD q) : mcfg_block_addresses q = [] := mcfg_ba_F2x h

end BA

end Equiv.Whole.EntryF2
