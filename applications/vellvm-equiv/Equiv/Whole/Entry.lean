import Equiv.Whole.Defs

/-!
# G3: the entry of `equiv_F0`

`entry_of_F0` turns the hypotheses of `equiv_F0` (`InF0 p`, `CorrP p m`) and lemma (c)'s
conclusion `InF0D (lower p)` (`lower_F0`; a premise here, discharged in the
assembly) into the syntactic hypotheses of `Glue.e1_main0` (`i32 main()`) or `Glue.e1_main_argc`
(`i32 main(i32, ptr)`), with the witnesses `df` (Vellvm's `@main`), `f` and `fn` (LLVM2Lean's).
The Vellvm side is stated on `lower p`.

* Vellvm: `InF0D` gives no globals or declarations, the one definition `@main`, inert attributes,
  no parameter attributes, the C calling convention, and (`mcfg_ba_F0`) no block address.
* LLVM2Lean: `Corr` gives the one function and its `FuncRel` (arity, no attributes); `ProtoRel`,
  through `sigF0L_of_protoRel`, gives `main`'s type, which decides the arity case. `entryOK` and
  the `argc` side conditions follow from `inertAttrsL fn.attrs` (`FuncRel.attrs_inert`).

`e1_main0`/`e1_main_argc` take `hq : lower p = q`: `runV p` runs `link_all [p] []` as
Vellvm in Lean does (`VellvmDriver/Main.lean:56`), so the program `interpreter` denotes is `lower p`,
and every Vellvm hypothesis is read off `lower p`.
-/

namespace Equiv.Whole.Entry

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes
open Equiv.Corr LLVM2Lean.IR

theorem exp_ba_atom {e : exp dtyp} (h : atomD e = true) : exp_block_addresses e = [] := by
  cases e <;> simp_all [atomD, exp_block_addresses]

theorem exp_ba_op {e : exp dtyp} (h : opOkD false e = true) : exp_block_addresses e = [] := by
  cases e <;> simp only [opOkD, Bool.and_eq_true] at h
  case OP_IBinop => simp [exp_block_addresses, exp_ba_atom h.1.2, exp_ba_atom h.2]
  case OP_ICmp => simp [exp_block_addresses, exp_ba_atom h.1.2, exp_ba_atom h.2]
  case OP_Conversion c t a t' =>
    rw [exp_block_addresses]
    rcases c with _ | c | c
    · simp at h
    · cases c <;> simp_all [exp_ba_atom]
    · simp at h
  case OP_Select fm c x y =>
    rcases c with ⟨_, c⟩; rcases x with ⟨_, x⟩; rcases y with ⟨_, y⟩
    simp only [intAtomD, Bool.and_eq_true] at h
    simp only [exp_block_addresses, List.append_eq_nil_iff]
    exact ⟨exp_ba_atom h.1.1.2, exp_ba_atom h.1.2.2, exp_ba_atom h.2.2⟩
  all_goals simp_all

theorem block_ba {b : block dtyp} (h : blockOkD false none b = true) : block_block_addresses b = [] := by
  rcases b with ⟨_, _, _, ⟨⟨id, t⟩, md⟩, _⟩
  simp only [blockOkD, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hph, hcode⟩, hterm⟩ := h
  unfold block_block_addresses
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨x, ⟨fm, t, args⟩⟩, md⟩ hm
    have := (hph _ hm)
    simp only [phiOkD, Bool.and_eq_true, List.all_eq_true] at this
    intro a ha; exact exp_ba_atom (this.1.2 a ha)
  · rintro ⟨⟨id, i⟩, md⟩ hm
    have := (hcode _ hm).1
    cases i <;> cases id <;> simp_all [instrOkD, instr_block_addresses, exp_ba_op]
  · cases t <;> simp_all [termOkD, term_block_addresses, texps_block_addresses, intAtomD, exp_ba_atom]

theorem mcfg_ba_F0 {q : VProg} (h : InF0D q) : mcfg_block_addresses q = [] := by
  unfold InF0D f0frD? at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hg, -⟩, -⟩, hdefs⟩, -⟩ := h
  unfold mcfg_block_addresses
  rw [hg]
  simp only [List.flatMap_nil, List.nil_append, List.flatMap_eq_nil_iff]
  intro d hdm b hb
  have := hdefs d hdm
  simp only [defOkD, Bool.and_eq_true, List.all_eq_true] at this
  exact block_ba (this.2 b hb)

/-- The syntactic hypotheses of `Glue.e1_main0`/`e1_main_argc` common to both arities. -/
theorem entry_of_F0 (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF0 p) (hc : CorrP p m) (hd : InF0D (lower p)) :
    ∃ (df : definition dtyp (cfg dtyp)) (f : FnId) (fn : Func),
      (lower p).m_globals = [] ∧ (lower p).m_declarations = [] ∧ (lower p).m_definitions = [df] ∧
      dc_name (df_prototype df) = Name (string.ofString "main") ∧
      mcfg_block_addresses (lower p) = [] ∧
      cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true ∧
      (dc_param_attrs (df_prototype df)).1 = [] ∧
      (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true ∧
      (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true ∧
      mainIdx m = some f ∧ m.funcs[f]? = some fn ∧ m.globals = #[] ∧ m.kernels = [] ∧
      ((df_args df = [] ∧ fn.ty = ⟨[], .int 32, false⟩ ∧ entryOK m fn [] {} = true) ∨
       ((df_args df).length = 2 ∧ fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ ∧
        fn.paramAttrs.all (· == {}) = true ∧
        m.funcs.toList.all (fun g => !g.attrs.norecurse) = true ∧
        (fn.attrs.meet {}).speculatable = false ∧
        (fn.attrs.meet {}).mem.argKinds = false)) := by
  have hsig := sigF0L_of_protoRel hp hc.2
  obtain ⟨ws, hcw⟩ := hc.1
  have hk := hcw.kernels
  have hf3 := hcw.funcs
  have hba := mcfg_ba_F0 hd
  unfold InF0D f0frD? at hd
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, beq_iff_eq] at hd
  obtain ⟨⟨⟨⟨hg, hdc⟩, hnm⟩, hdefs⟩, -⟩ := hd
  have hgl : m.globals.size = 0 := by
    have h := hcw.globals
    rw [hg] at h
    cases hg' : m.globals.toList with
    | nil => simpa using hg'
    | cons => rw [hg'] at h; cases h
  -- the one definition
  obtain ⟨df, hdf⟩ : ∃ df, (lower p).m_definitions = [df] := by
    have := congrArg List.length hnm
    simp only [defNamesD, List.length_map, List.length_singleton] at this
    exact List.length_eq_one_iff.1 this
  have hnm' : df.df_prototype.dc_name = Name (string.ofString "main") := by
    have := hnm; simp only [defNamesD, hdf, List.map_cons, List.map_nil, List.cons.injEq, and_true] at this
    rw [this]; exact congrArg Name string_main
  rw [hdf] at hf3
  -- the one function
  obtain ⟨fn, w, hfl, hfr⟩ : ∃ fn w, m.funcs.toList = [fn] ∧ FuncRel m w df fn := by
    generalize m.funcs.toList = l at hf3
    cases hf3 with
    | cons h h' => cases h'; exact ⟨_, _, rfl, h⟩
  have hdok := hdefs df (by simp [hdf])
  simp only [defOkD, Bool.and_eq_true, List.isEmpty_iff] at hdok
  have hpa1 : df.df_prototype.dc_param_attrs.1 = [] := hdok.1.1.1.1
  have hpa2 : df.df_prototype.dc_param_attrs.2.all List.isEmpty = true := hdok.1.1.1.2
  have hname := hfr.name
  have hlen := hfr.len
  have hlpa := hfr.paramAttrs_empty hpa2
  have hat : df.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true := hdok.1.1.2
  obtain ⟨_, _, _, _, _, hfat⟩ := (inertAttrsL_iff _).1 (hfr.attrs_inert hat)
  have hcc := hfr.cconv
  have hfuncs : m.funcs = #[fn] := by
    have := Array.toArray_toList (xs := m.funcs); rw [hfl] at this; exact this.symm
  have hfnm : fn.name = "main" := by
    rw [hname] at hnm'; injection hnm' with h; exact Equiv.Corr.ofString_inj h
  have hsigfn : mainSigL fn.ty = true := by
    unfold sigF0L sigL? at hsig
    simp only [hfuncs, Bool.and_eq_true, Array.all_eq_true'] at hsig
    have := hsig.2 fn (by simp)
    simpa [hfnm] using this
  refine ⟨df, 0, fn, hg, hdc, hdf, hnm', hba, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hk, ?_⟩
  · rw [hcc]; rfl
  · exact hpa1
  · exact hpa2
  · exact hat
  · simp [mainIdx, hfuncs, hfnm]
  · simp [hfuncs]
  · exact Array.eq_empty_of_size_eq_zero hgl
  · unfold mainSigL at hsigfn
    simp only [decide_eq_true_eq] at hsigfn
    rcases hsigfn with hty | hty
    · left
      rw [hty] at hlen
      refine ⟨List.eq_nil_of_length_eq_zero hlen, hty, ?_⟩
      simp [entryOK, hfuncs, hfat, hty, FnAttrs.unchecked, FnAttrs.meet]
    · right
      rw [hty] at hlen
      refine ⟨hlen, hty, ?_, ?_, ?_, ?_⟩
      · simpa using hlpa
      · simp [hfuncs, hfat]
      · simp [hfat, FnAttrs.meet]
      · simp [hfat, FnAttrs.meet, MemEffects.meet]

end Equiv.Whole.Entry
