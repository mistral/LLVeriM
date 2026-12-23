import Equiv.Whole.Entry
import Equiv.Whole.Scope
import Equiv.Whole.RelInit
import Equiv.Whole.Rel

/-!
# The entry of `equiv_F1`

`entry_of_F1` is the F1 analogue of `Entry.entry_of_F0`. From `InF1 p`, `CorrP p m` and lemma (c)'s
`InF1D (lower p)` (`lower_F1`, a premise here, discharged in the assembly), it derives the
syntactic hypotheses of the F1 glue (`GlueF1.e1_main0_F1` and its `argc` sibling), with the
witnesses `df` (Vellvm's `@main`), `f` and `fn` (LLVM2Lean's).

* `@main`: as in F0, except that `df` is *one of* the definitions (`df ∈ m_definitions`, at the
  index `f` of LLVM2Lean's `@main`), not the only one. The arity case (`i32 ()` or `i32 (i32, ptr)`)
  comes from `sigF1L_of_protoRel`. `@main`'s entry block `b0` is in its `ocfg_map` (`entry_b0`,
  `e1_main0_F1`'s `hb0`).
* Every definition (`funcs_of_F1`): the `k`-th function of `m` and the `k`-th definition of
  `lower p` are related by `FuncRel` (with its witness), the function is checked (`Func.wf`), and
  the definition's blocks are in F1 (`blockOkD false (some (defNamesD (lower p)))`: direct calls
  of the definitions). The names of the definitions are distinct (`defNamesD` is `Nodup`), so
  `FuncRel.name` makes the index of a callee's name the same on both sides.

`GlueF1.FunTable q F genv` is a fact about Vellvm's function table `F` and its entry environment,
which `interpreter` builds at run time; it is not a consequence of `InF1`/`CorrP`, and it is not
derived here: in `e1_main0_F1` it is a premise of `hlock` (∀ F s0, `FunTable q F s0.2.2` → …), so
the lock assumes it. Every other premise of `e1_main0_F1` comes from `entry_of_F1`.

**Status: proved (no `sorry` in this file).**
-/

namespace Equiv.Whole.EntryF1

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.CFG Vellvm.Syntax.DynamicTypes
open Equiv.Corr LLVM2Lean.IR
open Vellvm.Syntax.RawIdMaps
open Equiv.Whole.Entry (exp_ba_atom exp_ba_op)

/-- `Entry.block_ba` with direct calls allowed: a call of a global name with atom arguments has no
block address. -/
theorem block_ba_calls {b : block dtyp} {defs : List function_id}
    (h : blockOkD false (some defs) b = true) : block_block_addresses b = [] := by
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
    cases i with
    | INSTR_Call fn args anns obs =>
      rcases fn with ⟨ft, fe⟩
      cases fe <;> try (simp [instrOkD, callOkD] at this; done)
      rename_i x
      cases x <;> try (simp [instrOkD, callOkD] at this; done)
      simp only [instrOkD, callOkD, Bool.and_eq_true, List.all_eq_true] at this
      simp only [instr_block_addresses, texps_block_addresses, List.flatMap_cons,
        exp_block_addresses, List.nil_append, List.flatMap_map, List.flatMap_eq_nil_iff]
      rintro ⟨⟨t', a⟩, at'⟩ ha
      have := this.1.1.2 _ ha
      simp only [intAtomD, Bool.and_eq_true] at this
      exact exp_ba_atom this.1.2
    | _ => cases id <;> simp_all [instrOkD, instr_block_addresses, exp_ba_op]
  · cases t <;> simp_all [termOkD, term_block_addresses, texps_block_addresses, intAtomD, exp_ba_atom]

/-- No block address in a program of F1. -/
theorem mcfg_ba_F1 {q : VProg} (h : InF1D q) : mcfg_block_addresses q = [] := by
  unfold InF1D f1frD? at h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hg, -⟩, -⟩, -⟩, hdefs⟩, -⟩ := h
  unfold mcfg_block_addresses
  rw [hg]
  simp only [List.flatMap_nil, List.nil_append, List.flatMap_eq_nil_iff]
  intro d hdm b hb
  have := hdefs d hdm
  simp only [defOkD, Bool.and_eq_true, List.all_eq_true] at this
  exact block_ba_calls (this.2 b hb)

/-- **Every definition** of a `CorrP` pair in F1: the `k`-th function of `m` and the `k`-th
definition of `lower p` are related by `FuncRel` (witness `ws[k]`), the function is checked, and the
definition is in F1 (`defOkD` with direct calls of `defNamesD (lower p)`). -/
theorem funcs_of_F1 (p : Equiv.Fragment.Prog) (m : Module) (ws : List FnWit)
    (hcw : CorrWith ws (lower p) m) (hd : InF1D (lower p))
    {k : Nat} {fn : Func} (hf : m.funcs[k]? = some fn) :
    ∃ d w, (lower p).m_definitions[k]? = some d ∧ ws[k]? = some w ∧ FuncRel m w d fn ∧
      Func.wf m fn = .ok () ∧ defOkD false (some (defNamesD (lower p))) d = true ∧
      d.df_instrs.blks.all (blockOkD false (some (defNamesD (lower p)))) = true := by
  obtain ⟨d, w, hdk, hwk, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hcw hf
  refine ⟨d, w, hdk, hwk, hR, hW, ?_, ?_⟩
  all_goals
    unfold InF1D f1frD? at hd
    simp only [Bool.and_eq_true, List.all_eq_true] at hd
    have hok := hd.1.2 d (List.mem_of_getElem? hdk)
  · exact hok
  · simp only [defOkD, Bool.and_eq_true] at hok
    exact hok.2

theorem forall3_len {α β γ : Type} {R : α → β → γ → Prop} :
    ∀ {as : List α} {bs : List β} {cs : List γ}, Forall3 R as bs cs → as.length = bs.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ h => by simp [forall3_len h]

/-- **A callee's index**: a name of a definition of `lower p` (the callee of an F1 call,
`callOkD`) is the name of the `k`-th definition and of LLVM2Lean's `k`-th function, at the same
`k`; with `Nodup` names, `k` is unique on both sides. -/
theorem callee_idx (p : Equiv.Fragment.Prog) (m : Module) (ws : List FnWit)
    (hcw : CorrWith ws (lower p) m) {g : function_id} (hg : g ∈ defNamesD (lower p)) :
    ∃ (k : Nat) (d : VDef) (fn : Func), (lower p).m_definitions[k]? = some d ∧
      m.funcs[k]? = some fn ∧
      d.df_prototype.dc_name = g ∧ g = Name (string.ofString fn.name) := by
  unfold defNamesD at hg
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
  obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd
  have hlen := forall3_len hcw.funcs
  have hk' : k < m.funcs.size := by rw [hlen] at hk; simpa using hk
  have hdk' : (lower p).m_definitions[k]? = some d := by rw [List.getElem?_eq_getElem hk, hdk]
  obtain ⟨d', w, hd', -, hR, -⟩ :=
    Equiv.Whole.Scope.of_corrWith hcw (Array.getElem?_eq_getElem hk')
  rw [hdk'] at hd'
  cases hd'
  exact ⟨k, d, _, hdk', Array.getElem?_eq_getElem hk', rfl, hR.name⟩

/-- Every function of a `CorrP` pair whose definitions have inert function attributes only
(`inertFnAttr`, as in every fragment) has inert LLVM2Lean attributes (`FuncRel.attrs_inert`). -/
theorem attrs_inert {ws : List FnWit} {q : VProg} {m : Module} (hcw : CorrWith ws q m)
    (hdi : ∀ d ∈ q.m_definitions, d.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true) :
    ∀ g ∈ m.funcs, Equiv.Corr.inertAttrsL g.attrs = true := by
  intro g hg
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hg
  obtain ⟨d, w, hd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hcw (Array.getElem?_eq_getElem hk)
  exact hR.attrs_inert (hdi d (List.mem_of_getElem? hd))

/-- **Entry block of a definition**: `init` names a block of the definition's `ocfg_map`
(`GlueF1.e1_main0_F1`'s `hb0`), from `FuncRel` and `Func.wf` (`RelInit.entry_block`). -/
theorem entry_b0 {m : Module} {w : FnWit} {d : VDef} {fn : Func}
    (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) :
    ∃ b0, RM.find (init (df_instrs d)) (ocfg_map (blks (df_instrs d))) = some b0 := by
  obtain ⟨-, vb, -, hvb, hid, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
  refine ⟨vb, Equiv.Whole.Rel.find_ocfg_map ?_⟩
  simp only [Equiv.Whole.Scope.vblockOf, Option.bind_eq_some_iff] at hvb
  obtain ⟨bid, -, hf⟩ := hvb
  have e : vb.blk_id = bid := by simpa [findBlock] using List.find?_some hf
  rw [← hid, e]; exact hf

/-- **The entry of `equiv_F1`**: the syntactic hypotheses of the F1 glue, as `Entry.entry_of_F0`
gives them for F0, with `@main`'s definition `df` one of several (`df ∈ m_definitions`, at
LLVM2Lean's index `f`), `m` without declarations (`call_sim`'s `hnd`), and the definitions'
names distinct. -/
theorem entry_of_F1 (p : Equiv.Fragment.Prog) (m : Module)
    (hp : Equiv.Fragment.InF1 p) (hc : CorrP p m) (hd : InF1D (lower p)) :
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
  have hsig := sigF1L_of_protoRel hp hc.2
  obtain ⟨ws, hcw⟩ := hc.1
  have hk := hcw.kernels
  have hba := mcfg_ba_F1 hd
  have hbody := bodyF1L_of_corr ⟨ws, hcw⟩ hd
  have hnd : m.decls.size = 0 := by
    unfold bodyF1L bodyL? at hbody
    simp only [Bool.and_eq_true, beq_iff_eq] at hbody
    exact hbody.1.1.1.1.1.2
  have hnoattr := attrs_inert hcw (f1frD?_inert hd)
  have hd' := hd
  unfold InF1D f1frD? at hd'
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hd'
  obtain ⟨⟨⟨⟨⟨hg, hdc⟩, -⟩, hnodup⟩, -⟩, -⟩ := hd'
  have hnodup : (defNamesD (lower p)).Nodup := by simpa using hnodup
  have hgl : m.globals.size = 0 := by
    have h := hcw.globals
    rw [hg] at h
    cases hg' : m.globals.toList with
    | nil => simpa using hg'
    | cons => rw [hg'] at h; cases h
  -- `@main` on LLVM2Lean's side
  unfold sigF1L sigL? at hsig
  simp only [Bool.and_eq_true] at hsig
  obtain ⟨hany, hall⟩ := hsig
  obtain ⟨f, hmi⟩ : ∃ f, mainIdx m = some f := by
    unfold mainIdx
    cases h : m.funcs.findIdx? (·.name == "main") with
    | none =>
      rw [Array.any_eq_true'] at hany
      obtain ⟨g, hg, hgm⟩ := hany
      exact absurd hgm (by simpa using Array.findIdx?_eq_none_iff.1 h g hg)
    | some f => exact ⟨f, rfl⟩
  obtain ⟨fn, hf, hfnm⟩ : ∃ fn, m.funcs[f]? = some fn ∧ fn.name = "main" := by
    have := Array.of_findIdx?_eq_some (p := fun g : Func => g.name == "main") hmi
    revert this
    cases h : m.funcs[f]? with
    | none => simp
    | some fn => intro h'; exact ⟨fn, rfl, by simpa using h'⟩
  obtain ⟨df, w, hdf, -, hfr, hwf, hdok, -⟩ := funcs_of_F1 p m ws hcw hd hf
  have hnm' : df.df_prototype.dc_name = Name (string.ofString "main") := by
    rw [hfr.name, hfnm]
  simp only [defOkD, Bool.and_eq_true, List.isEmpty_iff] at hdok
  have hpa1 : df.df_prototype.dc_param_attrs.1 = [] := hdok.1.1.1.1
  have hpa2 : df.df_prototype.dc_param_attrs.2.all List.isEmpty = true := hdok.1.1.1.2
  have hlen := hfr.len
  have hlpa := hfr.paramAttrs_empty hpa2
  have hat : df.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true := hdok.1.1.2
  obtain ⟨_, _, _, _, _, hfat⟩ := (inertAttrsL_iff _).1 (hfr.attrs_inert hat)
  have hcc := hfr.cconv
  have hsigfn : mainSigL fn.ty = true := by
    rw [Array.all_eq_true'] at hall
    have := hall fn (Array.mem_of_getElem? hf)
    simpa [hfnm] using this
  have hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true := by
    simp only [List.all_eq_true, Array.mem_toList_iff]
    intro g hg; simp [Equiv.Corr.inertAttrsL.norecurse (hnoattr g hg)]
  refine ⟨df, f, fn, hg, hdc, hdf, List.mem_of_getElem? hdf, hnodup, hnm', hba, ?_, hpa1, hpa2,
    ?_, hmi, hf, Array.eq_empty_of_size_eq_zero hgl, hk, hnd, entry_b0 hfr hwf, ?_⟩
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

end Equiv.Whole.EntryF1

namespace Equiv.Whole

open Vellvm.Syntax.LLVMAst

/-- The names of the lowered definitions avoid Vellvm's intrinsics, from the deciders' last clause
(D-0046). The one
proof of `hni` for F1 and F1fr (`hni_of_F1`, `F1fr.equiv_F1fr'`). -/
theorem hni_of_f1frD {fr : Bool} {q : Equiv.Corr.VProg} (h : Equiv.Corr.f1frD? fr q = true) :
    ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false := by
  unfold Equiv.Corr.f1frD? at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  intro d hd
  exact h.2 _ (List.mem_map_of_mem (f := fun d => d.df_prototype.dc_name) hd)

end Equiv.Whole
