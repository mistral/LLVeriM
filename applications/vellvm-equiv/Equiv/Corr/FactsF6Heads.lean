import Equiv.Corr.FactsF6
import Equiv.Whole.GlueF4

namespace Equiv.Corr.FactsF6

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Utils.ListUtil (find_option)
open Equiv.Fragment Equiv.FragX
open Equiv.Corr.Lower (MD GR CA)

section Heads
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

mutual
theorem toTy_isSome6 : (t : typ) → memTyOk 6 t = true → (Equiv.Bridge.toTy? (τ t)).isSome = true
  | t, h => by
    rcases memTyOk6_cases h with ⟨w, rfl, hw⟩ | ⟨n, w, rfl, hn, hw⟩ | ⟨n, u, he, hn, hu⟩ |
      ⟨ts, he, hne, hts⟩ | ⟨u, rfl⟩ | rfl | rfl
    · rw [Equiv.Corr.typ_to_dtyp_I]; rfl
    · rw [Equiv.Corr.typ_to_dtyp_VecI]; rfl
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Array]
      have := toTy_isSome6 u hu
      simpa [Equiv.Bridge.toTy?] using this
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Struct]
      have := toTyL_isSome6 ts hts
      simpa [Equiv.Bridge.toTy?] using this
    · rw [Equiv.Corr.typ_to_dtyp_Pointer]; rfl
    · rw [LowerF3.typ_to_dtyp_FP env]; rfl
    · rw [LowerF3.typ_to_dtyp_FP env]; rfl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem toTyL_isSome6 : (ts : List typ) → memTyOkL 6 ts = true →
    (Equiv.Bridge.toTyList? (ts.map τ)).isSome = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (toTy_isSome6 t h.1)
    obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 (toTyL_isSome6 ts h.2)
    simp [List.map_cons, Equiv.Bridge.toTyList?, hx, hxs]
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; try omega)
end


theorem resolve_call_fst (G : GR) (C : CA) (fn : texp typ) (args : List (texp typ × List param_attr))
    (anns : List (annotation typ)) (obs : List (operand_bundle typ)) :
    ∃ args' anns', resolve_instr G C (INSTR_Call fn args anns obs) = INSTR_Call fn args' anns' obs ∧
      args'.map Prod.fst = args.map Prod.fst := by
  simp only [resolve_instr, merge_callee_attrs]
  split
  · split
    · exact ⟨_, _, rfl, LowerF4.merge_arg_fst _ _⟩
    · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩

end Heads

theorem ascii_eqb_true {a b : ascii} (h : ascii.eqb a b = true) : a = b := by
  cases a; cases b
  simp only [ascii.eqb, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  subst h0 h1 h2 h3 h4 h5 h6 h7; rfl

theorem string_eqb_true : ∀ {a b : string}, string.eqb a b = true → a = b
  | .EmptyString, .EmptyString, _ => rfl
  | .String c s, .String c' s', h => by
    simp only [string.eqb, Bool.and_eq_true] at h
    rw [ascii_eqb_true h.1, string_eqb_true h.2]
  | .EmptyString, .String _ _, h => by simp [string.eqb] at h
  | .String _ _, .EmptyString, h => by simp [string.eqb] at h

theorem eq_malloc_of_isMallocExp {g : global_id}
    (h : Equiv.Whole.GlueF4.isMallocExp (EXP_Ident (ID_Global g) : exp dtyp) = true) :
    g = nm "malloc" := by
  cases g with
  | Name s =>
    simp only [Equiv.Whole.GlueF4.isMallocExp, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at h
    split at h
    · rename_i n hn
      split at hn
      · cases hn; rw [string_eqb_true h]; rfl
      · cases hn
    · cases h
  | Anon _ => simp [Equiv.Whole.GlueF4.isMallocExp, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at h
  | Raw _ => simp [Equiv.Whole.GlueF4.isMallocExp, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at h

/-- `libDecls`' `malloc` takes one `i64`. -/
def mallocParams64 : typ → Bool
  | TYPE_Function _ [TYPE_I sz] false => sz == 64
  | _ => false

theorem libDecls_malloc64 :
    (libDecls.find? (fun l => l.1 == nm "malloc")).all (fun x => mallocParams64 x.2) = true := by
  decide +kernel

theorem mallocParams64_match {ft dt : typ}
    (h : (match ft, dt with
      | TYPE_Function r ps va, TYPE_Function r' ps' va' => va == va' && tyEq r r' && tyEqL ps ps'
      | _, _ => false) = true) (hf : mallocParams64 ft = true) :
    ∃ r, dt = TYPE_Function r [TYPE_I 64] false := by
  unfold mallocParams64 at hf; split at hf <;> simp at hf
  subst hf
  cases dt with
  | TYPE_Function r ps va =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hv, -⟩, hp⟩ := h
    cases va <;> simp at hv
    rcases ps with _ | ⟨a, _ | ⟨b, ps⟩⟩ <;> simp [tyEqL] at hp
    cases a <;> simp [tyEq] at hp
    subst hp; exact ⟨r, rfl⟩
  | _ => simp at h

/-- A declared `malloc` of F4+ has `libDecls`' parameter list `(i64)`. -/
theorem mallocParams_of_declOk {p : Prog} {d : declaration typ} (h : declOk p d = true)
    (hm : d.dc_name = nm "malloc") : ∃ r, d.dc_type = TYPE_Function r [TYPE_I 64] false := by
  simp only [declOk, Bool.and_eq_true] at h
  have h := h.1.1.1.1.1
  have hl := libDecls_malloc64
  rw [hm] at h
  revert h hl
  cases libDecls.find? (fun l => l.1 == nm "malloc") with
  | none => simp
  | some l => intro h hl; rcases l with ⟨_, ft⟩; exact mallocParams64_match h (by simpa using hl)

/-- Every instruction of a block of a definition of `lower p` is the lowering of an `instrX 6`
instruction of `p`. -/
theorem instrX6_of_mem {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {id : instr_id} {i : instr dtyp} {md}
    (hi : ((id, i), md) ∈ b.blk_code) :
    ∃ ha id0 i0, instrX 6 false (envOf p) ha (id0, i0) = true ∧
      i = tfmap (T := instr) (typ_to_dtyp ((resolve_module_refs p).flatMap type_defs_of))
        (resolve_instr (attribute_groups p) (callee_attrs p) i0) := by
  obtain ⟨d0, hd0, rfl⟩ := lower_def_mem hd
  obtain ⟨rt, -, hbs, -⟩ := defX6_parts (defX6_of_inF6 hp hd0)
  rw [LowerF4.lowerDef_blks, List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  rw [LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  have h := hbs b0 hb0
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at h
  have hx := (h.1.2 _ hm).1
  simp only [Prod.mk.injEq] at he
  exact ⟨_, id0, i0, hx, he.1.2.symm⟩

/-- **`alloca` and `malloc` heads of F6** for `HeadsEval6`: in a block of a definition of
`lower p`, for `p` in F6,
* an `alloca` has a type with an LLVM2Lean counterpart (`memTyOk 6` after lowering) and no element
  count (`allocaAlignOk` admits only `align`);
* a call of Vellvm's `malloc` intrinsic (`GlueF4.isMallocExp`) has one argument, an `i64` literal
  (`libDecls`' prototype through `declOk`, and `libArgsOk`). The callee is the declared `malloc`,
  since a definition is never named after an intrinsic (`fxfr?`'s last clause). -/
theorem allocaMalloc_ok {p : Prog} (hp : InF6 p) {d} (hd : d ∈ (lower p).m_definitions) {b}
    (hb : b ∈ blks (df_instrs d)) {id i md} (hi : ((id, i), md) ∈ b.blk_code) :
    (∀ t anns, i = INSTR_Alloca t anns →
      (Equiv.Bridge.toTy? t).isSome ∧ find_option ann_num_elements anns = none) ∧
    (∀ rt f t e a args anns obs, i = INSTR_Call (rt, f) (((t, e), a) :: args) anns obs →
      Equiv.Whole.GlueF4.isMallocExp f = true →
      args = [] ∧ t = DTYPE_Base (DTYPE_I 64) ∧ ∃ x, e = EXP_Integer x) := by
  obtain ⟨ha, id0, i0, hx, rfl⟩ := instrX6_of_mem hp hd hb hi
  generalize (resolve_module_refs p).flatMap type_defs_of = env at *
  refine ⟨?_, ?_⟩
  · intro t anns he
    cases i0 <;> simp [resolve_instr, tfmap] at he
    rename_i t0 anns0
    obtain ⟨rfl, rfl⟩ := he
    simp only [instrX, Bool.or_eq_true, Bool.and_eq_true] at hx
    rcases hx with (h | h) | ⟨-, h⟩
    · cases id0 <;> simp [instrOk] at h
    · cases id0 <;> simp at h
    · cases id0 with
      | IVoid _ => simp [instrF3] at h
      | IId _ =>
        simp only [instrF3, Bool.and_eq_true, List.all_eq_true] at h
        refine ⟨toTy_isSome6 env t0 h.1, Equiv.Corr.count_none_of_allocaAnnD ?_⟩
        simp only [List.all_map, List.all_eq_true]
        intro a ha'
        exact LowerF3.allocaAnn_ft env a (h.2 a ha')
  · intro rt f t e a args anns obs he hmal
    have hp' := hp
    unfold InF6 f6? f6fr? fxfr? at hp'
    simp only [Bool.and_eq_true, List.all_eq_true] at hp'
    obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, hni⟩, -⟩ := hp'
    cases i0 with
    | INSTR_Call fn0 args0 anns0 obs0 =>
      obtain ⟨args', anns', hr, hfst⟩ := resolve_call_fst (attribute_groups p) (callee_attrs p) fn0 args0 anns0 obs0
      rw [hr] at he
      have hc : callX 6 (envOf p) ha id0 (INSTR_Call fn0 args0 anns0 obs0) = true := by
        simp only [instrX, Bool.or_eq_true, Bool.and_eq_true] at hx
        rcases hx with (h | h) | ⟨-, h⟩
        · cases id0 <;> simp [instrOk] at h
        · cases id0 <;> exact h
        · cases id0 <;> simp [instrF3] at h
      rcases fn0 with ⟨t0, e0⟩
      cases e0 <;> try (simp [callX] at hc; done)
      rename_i idt; cases idt <;> try (simp [callX] at hc; done)
      rename_i g
      simp only [callX, Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨hf, hlib⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
      simp only [tfmap] at he
      injection he with he1 hargs
      obtain ⟨-, rfl⟩ := Prod.mk.inj he1
      have hg : g = nm "malloc" := by
        apply eq_malloc_of_isMallocExp
        rw [ft_exp] at hmal; exact hmal
      subst hg
      -- the callee `malloc` is a declaration, never a definition
      have hfd : (defSigs p).find? (fun d => d.1 == nm "malloc") = none := by
        cases h1 : (defSigs p).find? (fun d => d.1 == nm "malloc") with
        | none => rfl
        | some y =>
          exfalso
          have hm := List.mem_of_find?_eq_some h1
          have he := List.find?_some h1
          simp only [beq_iff_eq] at he
          simp only [defSigs, List.mem_map] at hm
          obtain ⟨d0, hd0, rfl⟩ := hm
          have hn : d0.df_prototype.dc_name ∈ defNames p := by
            rw [Lower.defNames_eq]; exact List.mem_map_of_mem hd0
          have := hni _ hn
          simp only at he; rw [he, LowerF4.malloc_intr] at this; cases this
      simp only [envOf, List.find?_append, hfd, Option.none_or] at hf hlib
      revert hf
      cases hx : ((decls p).map (fun d => (d.dc_name, d.dc_type))).find? (fun d => d.1 == nm "malloc") with
      | none => simp
      | some y =>
        intro hf
        have hm := List.mem_of_find?_eq_some hx
        have he := List.find?_some hx
        simp only [beq_iff_eq] at he
        simp only [List.mem_map] at hm
        obtain ⟨d0, hd0, rfl⟩ := hm
        simp only at he hf
        have hdc : declOk p d0 = true := by
          have := htle _ (LowerF4.mem_decls hd0)
          simpa [tleX, tleOk] using this
        obtain ⟨r, hr⟩ := mallocParams_of_declOk hdc he
        rw [hr] at hf
        simp only [sigX, Bool.and_eq_true] at hf
        have hlc : ((decls p).map (·.dc_name)).contains (nm "malloc") = true := by
          simp only [List.contains_iff_mem, List.mem_map]; exact ⟨d0, hd0, he⟩
        simp only [libArgsOk, hlc, Bool.not_true, Bool.false_eq_true, ite_false, beq_self_eq_true,
          ite_true] at hlib
        rcases args0 with _ | ⟨⟨⟨t1, e1⟩, a1⟩, _ | ⟨b1, rest⟩⟩
        · simp [tyEqL] at hf
        · simp only [List.map_cons, List.map_nil] at hlib hfst
          split at hlib
          · rename_i x hx1
            simp only [List.cons.injEq, and_true] at hx1
            subst hx1
            have ht1 : t1 = TYPE_I 64 := by
              have := hf.2; simp only [List.map_cons, List.map_nil, tyEqL, Bool.and_true] at this
              cases t1 <;> simp [tyEq] at this; subst this; rfl
            subst ht1
            rcases args' with _ | ⟨⟨⟨t2, e2⟩, a2⟩, _ | ⟨b2, rest2⟩⟩ <;> simp at hfst
            obtain ⟨rfl, rfl⟩ := hfst
            simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq] at hargs
            obtain ⟨⟨⟨rfl, rfl⟩, -⟩, rfl⟩ := hargs
            exact ⟨rfl, Equiv.Corr.typ_to_dtyp_I _ _, x, by rw [ft_exp]⟩
          · simp at hlib
        · simp only [List.map_cons] at hlib; simp at hlib
    | _ => simp [resolve_instr, tfmap] at he

end Equiv.Corr.FactsF6
