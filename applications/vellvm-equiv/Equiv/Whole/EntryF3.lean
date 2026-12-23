import Equiv.Whole.EntryF2
import Equiv.Corr.FragmentF3

/-!
# The entry of `equiv_F3`

`entry_of_F3_ba` is `EntryF2.entry_of_F2_ba` for F3 (`InF3 p`: stack memory), and proves
`Whole/F3.lean`'s `entry_of_F3`. The proof is F2's with `fxfr? 3` in place of `fxfr? 2`: F3's
module-level entities are still F1's (`tleX 3 = tleOk`, no globals and no declarations before F4),
and `@main`'s prototype clauses come from `defX` at any level (`EntryF2.defX_proto`).

`hba` comes from F3's D-side checker: `mcfg_ba_F3 : InF3D q → mcfg_block_addresses q = []`.
F3 adds `null`, `getelementptr`, `alloca`, `load` and `store`, none of which carries a block
address.

**Status: proved (no `sorry`; propext, Classical.choice, Quot.sound).**
-/

namespace Equiv.Whole.EntryF3

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes
open Equiv.Corr LLVM2Lean.IR
open Vellvm.Syntax.RawIdMaps
open Equiv.Fragment (defs defNames isMain mainProtoOk tleOk InF3)
open Equiv.FragX (fxfr? defX tleX)

/-- F3's module-level entities are F1's (`tleX 3 = tleOk`). -/
theorem tleOk_of_F3 {p : Equiv.Fragment.Prog} (hp : InF3 p) : p.all tleOk = true := by
  unfold InF3 Equiv.FragX.f3? Equiv.FragX.f3fr? fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  rw [List.all_eq_true]
  intro e he
  have := hp.1.1.1.1.1 e he
  unfold tleX at this
  simpa using this

/-- The pieces of `fxfr? 3 false p` that the entry uses. -/
theorem parts_of_F3 {p : Equiv.Fragment.Prog} (hp : InF3 p) :
    (defNames p).contains (Name (string% "main")) = true ∧ (defNames p).Nodup ∧
    ∀ d ∈ defs p, ∃ env, defX 3 p false env d = true := by
  have htle := tleOk_of_F3 hp
  unfold InF3 Equiv.FragX.f3? Equiv.FragX.f3fr? fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, hmain⟩, hnd⟩, hdefs⟩, -⟩, -⟩ := hp
  refine ⟨hmain, ?_, fun d hd => ⟨_, hdefs d hd⟩⟩
  rw [Equiv.FragX.tleOk_decls htle, Equiv.FragX.tleOk_globals htle] at hnd
  simp only [List.map_nil, List.append_nil, decide_eq_true_eq] at hnd
  exact hnd

/-- **`@main`'s index** on LLVM2Lean's side, from `fxfr?`'s `main ∈ defNames` and `ProtoRel`. -/
theorem main_idx_F3 {p : Equiv.Fragment.Prog} {m : Module} (hp : InF3 p) (h : ProtoRel p m) :
    ∃ f fn, mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ fn.name = "main" := by
  obtain ⟨hmain, -, -⟩ := parts_of_F3 hp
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

/-- **The entry of `equiv_F3`**: `EntryF1.entry_of_F1`'s conclusion for a program of F3, with
`hba` (no block address, from F3's D-side block checker) as a premise. -/
theorem entry_of_F3_ba (p : Equiv.Fragment.Prog) (m : Module)
    (hp : InF3 p) (hc : CorrP p m) (hba : mcfg_block_addresses (lower p) = []) :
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
  have htle := tleOk_of_F3 hp
  have hg := Lower.lower_globals p htle
  have hdc := Lower.lower_decls p htle
  obtain ⟨-, hnd0, hdefs⟩ := parts_of_F3 hp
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
  have hnoattr := EntryF1.attrs_inert hcw (Equiv.Corr.f3frD?_inert (Equiv.Corr.lower_F3 p hp))
  obtain ⟨f, fn, hmi, hf, hfnm⟩ := main_idx_F3 hp hc.2
  obtain ⟨df, w, hdf, -, hfr, hwf⟩ := Equiv.Whole.Scope.of_corrWith hcw hf
  -- the source definition at index `f`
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
    Equiv.Corr.f3frD?_inert (Equiv.Corr.lower_F3 p hp) df (List.mem_of_getElem? hdf)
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

/-! ## No block address in F3 (`hba` from `InF3D`) -/

section BA
open Vellvm.Syntax.CFG

mutual
theorem exp_ba_atom3 : (e : exp dtyp) → atomD3 e = true → exp_block_addresses e = []
  | EXP_Struct fs, h | EXP_Array fs, h | EXP_Vector fs, h | EXP_Cstring fs, h => by
      rw [exp_block_addresses]; exact exp_ba_atom3L fs (by simpa [atomD3] using h)
  | EXP_Zero_initializer, _ => by simp [exp_block_addresses]
  | EXP_Ident _, h | EXP_Integer _, h | EXP_Float _, h | EXP_Bool _, h | EXP_Null, h
  | EXP_Undef, h | EXP_Poison, h | EXP_Asm .., h | EXP_Metadata _, h => by simp [exp_block_addresses]
  | EXP_Packed_struct _, h | EXP_BlockAddress .., h | EXP_Splat _, h | OP_IBinop .., h | OP_ICmp .., h
  | OP_FBinop .., h | OP_FCmp .., h | OP_Conversion .., h | OP_GetElementPtr .., h
  | OP_ExtractElement .., h | OP_InsertElement .., h | OP_ShuffleVector .., h | OP_ExtractValue .., h
  | OP_InsertValue .., h | OP_Select .., h | OP_Freeze _, h | OP_Fneg .., h => by
      simp [atomD3, atomD] at h
theorem exp_ba_atom3L : (fs : List (dtyp × exp dtyp)) → atomD3L fs = true →
    fs.flatMap (fun x => exp_block_addresses x.2) = []
  | [], _ => rfl
  | (t, e) :: r, h => by
      simp only [atomD3L, Bool.and_eq_true] at h
      simp [exp_ba_atom3 e h.1.2, exp_ba_atom3L r h.2]
end

theorem exp_ba_tatom3 {x : dtyp × exp dtyp} (h : tatomD3 x = true) : exp_block_addresses x.2 = [] := by
  rcases x with ⟨t, e⟩; simp only [tatomD3, Bool.and_eq_true] at h; exact exp_ba_atom3 e h.2

theorem atomD3_of_atomD' {e : exp dtyp} (h : atomD e = true) : atomD3 e = true :=
  atomD3_of_atomD2 e (atomD2_of_atomD h)

theorem exp_ba_op3 {fr} {e : exp dtyp} (h : opOkD3 fr e = true) : exp_block_addresses e = [] := by
  have hA := @atomD3_of_atomD'
  have hT : ∀ {x : dtyp × exp dtyp}, intAtomD x = true → tatomD3 x = true :=
    fun h => tatomD3_of_tatomD2 (tatomD2_of_intAtomD h)
  have hB := @exp_ba_atom3
  have hC := @exp_ba_tatom3
  cases e
  case OP_IBinop _ _ a b | OP_ICmp _ _ _ a b =>
    simp only [opOkD3, opOkD, Bool.or_eq_true, Bool.and_eq_true] at h
    rw [exp_block_addresses]
    rcases h with h | h
    · rw [hB _ (hA h.1.2), hB _ (hA h.2)]; rfl
    · rw [hB _ h.1.2, hB _ h.2]; rfl
  case OP_Conversion c t a t' =>
    rw [exp_block_addresses]
    rcases c with _ | c | c
    · simp [opOkD3, opOkD] at h
    · cases c <;> simp only [opOkD3, opOkD, Bool.or_eq_true, Bool.and_eq_true, Bool.false_eq_true,
        or_false] at h <;> first
        | exact hB _ (hA h.1.2) | exact hB _ h.2 | (rcases h with h | h; exact hB _ (hA h.1.2); exact hB _ h.2)
    · simp [opOkD3, opOkD] at h
  case OP_Select fm c x y =>
    rcases c with ⟨tc, c⟩; rcases x with ⟨tx, x⟩; rcases y with ⟨ty, y⟩
    simp only [opOkD3, opOkD, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [exp_block_addresses, List.append_eq_nil_iff]
    rcases h with h | h
    · exact ⟨hB _ (hA h.1.1.2), hC (hT h.1.2), hC (hT h.2)⟩
    · exact ⟨hB _ h.1.1.2, hC h.1.2, hC h.2⟩
  case OP_Freeze x =>
    simp only [opOkD3, opOkD, Bool.or_eq_true, Bool.and_eq_true] at h
    rw [exp_block_addresses]
    rcases h with h | h
    · exact hC (hT h.2)
    · exact hC (by simp [tatomD3, Equiv.Corr.tyD3_of_tyD2 _ h.1.2, h.2])
  case OP_ExtractValue v _ =>
    simp only [opOkD3, opOkD, Bool.or_eq_true, Bool.false_eq_true, false_or] at h
    rw [exp_block_addresses]; exact hC h
  case OP_InsertValue v x _ =>
    simp only [opOkD3, opOkD, Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true] at h
    rw [exp_block_addresses, hC h.1, hC h.2]; rfl
  case OP_ExtractElement v i =>
    simp only [opOkD3, opOkD, Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true] at h
    rw [exp_block_addresses, hC h.1.1.2, hB _ h.2]; rfl
  case OP_InsertElement v x i =>
    simp only [opOkD3, opOkD, Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true] at h
    rw [exp_block_addresses, hC h.1.1.1.2, hC h.1.1.2, hB _ h.2]; rfl
  case OP_ShuffleVector v w mk =>
    simp only [opOkD3, opOkD, Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true] at h
    rw [exp_block_addresses, hC h.1.1.1.2, hC h.1.1.2, hB _ h.2]; rfl
  case OP_GetElementPtr fl t p idxs =>
    rcases p with ⟨pt, p⟩
    simp only [opOkD3, opOkD, Bool.or_eq_true, Bool.false_eq_true, false_or, Bool.and_eq_true,
      List.all_eq_true] at h
    simp only [exp_block_addresses, List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
    refine ⟨hB _ h.1.1.1.2, ?_⟩
    rintro ⟨ti, i⟩ hi
    exact hB _ (h.1.2 _ hi).2
  all_goals simp [opOkD3, opOkD] at h

theorem block_ba3 {fr ha} {b : block dtyp} {defs : List function_id}
    (h : blockOkD3 fr defs ha b = true) : block_block_addresses b = [] := by
  rcases b with ⟨_, _, _, ⟨⟨id, t⟩, md⟩, _⟩
  simp only [blockOkD3, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hph, hcode⟩, hterm⟩ := h
  unfold block_block_addresses
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨x, ⟨fm, t, args⟩⟩, md⟩ hm
    have h1 := (Bool.and_eq_true _ _ ▸ hph _ hm).1
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    intro a ha; exact exp_ba_atom3 _ (h1.2 a ha)
  · rintro ⟨⟨id, i⟩, md⟩ hm
    have := (hcode _ hm).1
    cases i with
    | INSTR_Call fn args anns obs =>
      rcases fn with ⟨ft, fe⟩
      cases fe <;> try (simp [instrOkD3, callOkD3] at this; done)
      rename_i x
      cases x <;> try (simp [instrOkD3, callOkD3] at this; done)
      simp only [instrOkD3, callOkD3, Bool.and_eq_true, List.all_eq_true] at this
      simp only [instr_block_addresses, texps_block_addresses, List.flatMap_cons,
        exp_block_addresses, List.nil_append, List.flatMap_map, List.flatMap_eq_nil_iff]
      rintro ⟨⟨t', a⟩, at'⟩ ha
      have := this.1.1.2 _ ha
      simp only [tatomD3, Bool.and_eq_true] at this
      exact exp_ba_atom3 _ this.1.2
    | INSTR_Op op =>
      cases id <;> simp_all [instrOkD3, instr_block_addresses]
      exact exp_ba_op3 this
    | INSTR_Load t p anns =>
      rcases p with ⟨pt, p⟩
      cases id <;> simp_all [instrOkD3, instr_block_addresses, texps_block_addresses]
      exact exp_ba_atom3 _ this.1.2
    | INSTR_Store v p anns =>
      rcases v with ⟨tv, v⟩; rcases p with ⟨pt, p⟩
      cases id <;> simp_all [instrOkD3, instr_block_addresses, texps_block_addresses]
      exact ⟨exp_ba_atom3 _ this.1.1.1.2, exp_ba_atom3 _ this.1.2⟩
    | _ => cases id <;> simp_all [instrOkD3, instr_block_addresses]
  · cases t <;> simp_all [termOkD3, termOkD, term_block_addresses, texps_block_addresses, intAtomD,
      Equiv.Whole.Entry.exp_ba_atom, tatomD3, exp_ba_atom3]

theorem mcfg_ba_F3 {q : VProg} (h : InF3D q) : mcfg_block_addresses q = [] := by
  unfold InF3D f3frD? at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, hdefs⟩, -⟩ := h
  unfold mcfg_block_addresses
  rw [hg]
  simp only [List.flatMap_nil, List.nil_append, List.flatMap_eq_nil_iff]
  intro d hdm b hb
  have := hdefs d hdm
  simp only [defOkD3, Bool.and_eq_true, List.all_eq_true] at this
  exact block_ba3 (this.2 b hb)

end BA

end Equiv.Whole.EntryF3
