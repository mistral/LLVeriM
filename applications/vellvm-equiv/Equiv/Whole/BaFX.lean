import Equiv.FragmentXMono
import Equiv.Corr.Lower

/-!
# No block address in F2 … F6

`interpreter_main_entry_F4` (`Ops/MainEntryF4Main.lean`) takes `hba : mcfg_block_addresses q = []`
as a premise, like the F0/F1 entries (`Whole.Entry.mcfg_ba_F0`, `Whole.F1fr.mcfg_ba_F1fr`). This
file discharges it for every program of F`k` (`2 ≤ k ≤ 6`, with or without `freeze`):
`mcfg_ba_FX : fxfr? k fr p = true → mcfg_block_addresses (lower p) = []`, and `mcfg_ba_F2` …
`mcfg_ba_F6fr` for the `Prop` fragments.

**Proof.** No fragment admits `blockaddress`: `atomX`, `opF2` … `opF6`, `callX`, `instrF3`, `termX`,
`phiX` and `globalOk` only build their expressions from atoms of `atomX`, which has no
`EXP_BlockAddress` case (`ba_atomX`), and `termX` has no `indirectbr` (so `annotate_indirectbr` is
the identity, `annotate_eq`). The checks are on the source `Prog`; the lowering keeps the
block addresses (`ba_ft` for `typ_to_dtyp`, `ba_resolve_block` for `resolve_module_refs`, whose
callee attributes leave the argument expressions alone: `merge_callee_fst`). So, unlike the F0/F1
lemmas, this one needs no D-side checker (`fxfrD?` does not exist), and no `CalleesBare`.

**Status: proved** (no `sorry`; axioms propext, Classical.choice, Quot.sound).
-/

namespace Equiv.Whole.BaFX

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Syntax.Traversal
  Vellvm.Syntax.TypToDtyp
open Vellvm.Syntax.ModuleRefs Equiv.Fragment Equiv.FragX Equiv.Corr Equiv.Corr.Lower

theorem fm_congr {α β : Type} {g h : α → List β} : ∀ (l : List α), (∀ x ∈ l, g x = h x) →
    l.flatMap g = l.flatMap h
  | [], _ => rfl
  | a :: l, H => by
    simp only [List.flatMap_cons, H a (List.mem_cons_self ..),
      fm_congr l (fun x hx => H x (List.mem_cons_of_mem _ hx))]

theorem ba_ft {U V : Type} (f : U → V) (e : exp U) :
    exp_block_addresses (ft_exp f e) = exp_block_addresses e := by
  induction e using exp_block_addresses.induct with
  | _ =>
    rw [ft_exp, exp_block_addresses, exp_block_addresses]
    try simp only [tfmap, List.flatMap_map, ft_exp.ftexp]
    try (first
      | (simp_all [endo]; done)
      | skip)
    all_goals first
      | (apply fm_congr; rintro ⟨a, b⟩ hx; rename_i ih; first | exact ih a b hx | exact ih (a, b) hx)
      | (rename_i h2 h1; rw [h2, fm_congr _ h1])
      | skip

theorem globals_resolve (p : Prog) :
    (resolve_module_refs p).flatMap globals_of = globals p := by
  unfold resolve_module_refs
  generalize metadata_defs p = D; generalize attribute_groups p = G; generalize callee_attrs p = C
  induction p with
  | nil => rfl
  | cons t q ih => cases t <;> simp_all [globals_of, globals]

theorem lower_globals' (p : Prog) :
    (lower p).m_globals = (globals p).map (tfmap (T := global) (typ_to_dtyp ((resolve_module_refs p).flatMap type_defs_of))) := by
  rw [Lower.lower_eq]
  conv => lhs; simp only [convert_types, convert_typ, tfmap, mcfg_of_tle, mcfg_of_modul,
    modul_of_toplevel_entities]
  rw [globals_resolve]
  rfl

theorem ba_atom {e : exp typ} (h : atom e = true) : exp_block_addresses e = [] := by
  cases e <;> simp_all [atom, exp_block_addresses]

theorem ba_atomX {k : Nat} {gl : List global_id} (e : exp typ) (h : atomX k gl e = true) :
    exp_block_addresses e = [] := by
  refine atomX.induct (motive_1 := fun e => atomX k gl e = true → exp_block_addresses e = [])
    (motive_2 := fun fs => atomXL k gl fs = true → fs.flatMap (fun x => exp_block_addresses x.2) = [])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e h
  all_goals intros
  all_goals (try simp_all [atomX, atomXL, exp_block_addresses])
  all_goals first
    | assumption
    | exact ba_atom ‹_›

theorem ba_tatom {k : Nat} {gl : List global_id} (x : typ × exp typ) (h : tatom k gl x = true) :
    exp_block_addresses x.2 = [] := by
  rcases x with ⟨t, e⟩; simp only [tatom, Bool.and_eq_true] at h; exact ba_atomX e h.2

theorem ba_opOk {fr} {e : exp typ} (h : opOk fr e = true) : exp_block_addresses e = [] := by
  cases e <;> try simp_all [opOk, exp_block_addresses, ba_atom, intAtom]
  · rename_i c _ _ _
    rcases c with _ | c | c
    · simp at h
    · cases c <;> simp_all [ba_atom]
    · simp at h
  · rename_i c x y; rcases c with ⟨_, c⟩; rcases x with ⟨_, x⟩; rcases y with ⟨_, y⟩
    simp_all [exp_block_addresses, ba_atom]
  · rename_i x; rcases x with ⟨_, x⟩; simp_all [exp_block_addresses, ba_atom]


theorem ba_tatom' {k : Nat} {gl : List global_id} {t : typ} {e : exp typ} (h : tatom k gl (t, e) = true) :
    exp_block_addresses e = [] := ba_tatom (t, e) h

theorem ba_idxs {k gl} {idxs : List (typ × exp typ)}
    (h : idxs.all (fun (ti, i) => intTy ti && atomX k gl i) = true) :
    idxs.flatMap (fun x => exp_block_addresses x.2) = [] := by
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  simp only [List.flatMap_eq_nil_iff]
  rintro ⟨t, e⟩ hx; exact ba_atomX e (h _ hx).2



theorem ba_opF2 {k fr gl} {e : exp typ} (h : opF2 k fr gl e = true) : exp_block_addresses e = [] := by
  match e, h with
  | OP_IBinop _ t a b, h | OP_ICmp _ _ t a b, h =>
    simp only [opF2, Bool.and_eq_true] at h
    rw [exp_block_addresses, ba_atomX a h.1.2, ba_atomX b h.2]; rfl
  | OP_Conversion c t a t', h =>
    rw [exp_block_addresses]
    rcases c with c | c | _ | _ <;> (try cases c) <;> simp [opF2] at h <;> exact ba_atomX a h.2
  | OP_Select fm (_, c) (_, x) (_, y), h =>
    simp only [opF2, Bool.and_eq_true] at h
    rw [exp_block_addresses, ba_atomX c h.1.1.2, ba_tatom' h.1.2, ba_tatom' h.2]; rfl
  | OP_ExtractValue (_, v) _, h =>
    simp only [opF2] at h; rw [exp_block_addresses, ba_tatom' h]
  | OP_InsertValue (_, v) (_, x) _, h =>
    simp only [opF2, Bool.and_eq_true] at h; rw [exp_block_addresses, ba_tatom' h.1, ba_tatom' h.2]; rfl
  | OP_ExtractElement (_, v) (_, i), h =>
    simp only [opF2, Bool.and_eq_true] at h; rw [exp_block_addresses, ba_tatom' h.1.1.2, ba_atomX i h.2]; rfl
  | OP_InsertElement (_, v) (_, x) (_, i), h =>
    simp only [opF2, Bool.and_eq_true] at h
    rw [exp_block_addresses, ba_tatom' h.1.1.1.2, ba_tatom' h.1.1.2, ba_atomX i h.2]; rfl
  | OP_ShuffleVector (_, v) (_, w) (_, m), h =>
    simp only [opF2, Bool.and_eq_true] at h
    rw [exp_block_addresses, ba_tatom' h.1.1.1.2, ba_tatom' h.1.1.2, ba_atomX m h.2]; rfl
  | OP_Freeze (_, x), h =>
    simp only [opF2, Bool.and_eq_true] at h; rw [exp_block_addresses, ba_tatom' h.1.2]

theorem ba_opF3 {k gl} {e : exp typ} (h : opF3 k gl e = true) : exp_block_addresses e = [] := by
  match e, h with
  | OP_GetElementPtr _ t (pt, p) idxs, h =>
    simp only [opF3, Bool.and_eq_true] at h
    rw [exp_block_addresses, ba_atomX p h.1.1.1.2, ba_idxs h.1.2]; rfl

theorem ba_opF5 {k gl} {e : exp typ} (h : opF5 k gl e = true) : exp_block_addresses e = [] := by
  match e, h with
  | OP_FBinop _ _ _ a b, h | OP_FCmp _ _ _ a b, h =>
    simp only [opF5, Bool.and_eq_true] at h
    rw [exp_block_addresses, ba_atomX a h.1.2, ba_atomX b h.2]; rfl
  | OP_Fneg _ (_, a), h =>
    simp only [opF5, Bool.and_eq_true] at h; rw [exp_block_addresses, ba_atomX a h.2]
  | OP_Conversion c t a t', h =>
    rw [exp_block_addresses]
    have : atomX k gl a = true := by
      rcases c with c | c | _ | _ <;> (try cases c) <;> (try cases t) <;> simp_all [opF5]
    exact ba_atomX a this

theorem ba_opF6 {k gl} {e : exp typ} (h : opF6 k gl e = true) : exp_block_addresses e = [] := by
  match e, h with
  | OP_ICmp _ _ t a b, h =>
    simp only [opF6, Bool.and_eq_true] at h
    rw [exp_block_addresses, ba_atomX a h.1.2, ba_atomX b h.2]; rfl
  | OP_Conversion c t a t', h =>
    rw [exp_block_addresses]
    rcases c with c | c | _ | _ <;> (try cases c) <;> simp [opF6] at h <;> exact ba_atomX a h.2

theorem ba_opX {k fr gl} {e : exp typ} (h : opX k fr gl e = true) : exp_block_addresses e = [] := by
  unfold opX at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((h | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, h⟩
  · exact ba_opOk h
  · exact ba_opF2 h
  · exact ba_opF3 h
  · exact ba_opF5 h
  · exact ba_opF6 h

theorem merge_arg_fst {T : Type} : ∀ (args : List (texp T × List param_attr)) (attrss : List (List param_attr)),
    (merge_arg_attrs args attrss).map Prod.fst = args.map Prod.fst
  | [], _ => by simp [merge_arg_attrs]
  | (_, _) :: _, [] => by simp [merge_arg_attrs]
  | (a, _) :: args, _ :: attrss => by simp [merge_arg_attrs, merge_arg_fst args attrss]

theorem merge_callee_fst {T : Type} (C : CA) (fn : texp T) args anns :
    (merge_callee_attrs C fn args anns).1.map Prod.fst = args.map Prod.fst := by
  unfold merge_callee_attrs
  split
  · split
    · exact merge_arg_fst _ _
    · rfl
  · rfl

theorem ba_resolve_instr (G : GR) (C : CA) (i : instr typ) :
    instr_block_addresses (resolve_instr G C i) = instr_block_addresses i := by
  cases i <;> simp only [resolve_instr]
  rename_i fn args anns obs
  simp only [instr_block_addresses, texps_block_addresses, merge_callee_fst]

theorem ba_tfmap_instr (f : typ → dtyp) (i : instr typ) :
    instr_block_addresses (tfmap (T := instr) f i) = instr_block_addresses i := by
  cases i <;> simp [tfmap, instr_block_addresses, texps_block_addresses, ba_ft, List.flatMap_map]

theorem ba_tfmap_term (f : typ → dtyp) (t : terminator typ) :
    term_block_addresses (tfmap (T := terminator) f t) = term_block_addresses t := by
  cases t <;> simp [tfmap, term_block_addresses, texps_block_addresses, ba_ft, List.flatMap_map, endo]
  rename_i fn; cases fn <;> rfl

theorem ba_tfmap_block (f : typ → dtyp) (b : block typ) :
    block_block_addresses (tfmap (T := block) f b) = block_block_addresses b := by
  rcases b with ⟨id, phis, code, ⟨⟨tid, t⟩, md⟩, cm⟩
  have hc : (tfmap (T := block) f (mk_block id phis code ((tid, t), md) cm)).blk_code =
      code.map (fun ((id, i), l) => ((endo id, tfmap (T := instr) f i), tfmap (T := fun T => List (metadata T)) f l)) := rfl
  have ht : (tfmap (T := block) f (mk_block id phis code ((tid, t), md) cm)).blk_term =
      ((endo tid, tfmap (T := terminator) f t), tfmap (T := fun T => List (metadata T)) f md) := rfl
  have hp : (tfmap (T := block) f (mk_block id phis code ((tid, t), md) cm)).blk_phis =
      phis.map (fun ((id, phi), md) =>
        ((endo id, tfmap (T := Vellvm.Syntax.LLVMAst.phi) f phi), tfmap (T := fun T => List (metadata T)) f md)) := rfl
  unfold block_block_addresses
  rw [hc, ht, hp]
  simp only [List.flatMap_map, ba_tfmap_instr, ba_tfmap_term]
  congr 1
  apply fm_congr
  rintro ⟨⟨_, ⟨_, _, args⟩⟩, _⟩ -
  simp [tfmap, List.flatMap_map, ba_ft]

theorem ba_resolve_term (G : GR) (C : CA) (t : terminator typ) :
    term_block_addresses (resolve_terminator G C t) = term_block_addresses t := by
  cases t <;> simp only [resolve_terminator]
  simp only [term_block_addresses, texps_block_addresses, merge_callee_fst]

theorem ba_resolve_block (D : MD) (G : GR) (C : CA) (b : block typ) :
    block_block_addresses (resolve_block D G C b) = block_block_addresses b := by
  rcases b with ⟨id, phis, code, ⟨⟨tid, t⟩, md⟩, cm⟩
  simp only [resolve_block, block_block_addresses, List.flatMap_map, ba_resolve_instr, ba_resolve_term]

theorem annotate_eq (f : function_id) (b : block typ)
    (h : ∀ v brs fn, b.blk_term.1.2 ≠ TERM_IndirectBr v brs fn) : annotate_indirectbr f b = b := by
  rcases b with ⟨id, phis, code, ⟨⟨tid, t⟩, md⟩, cm⟩
  unfold annotate_indirectbr
  cases t <;> try rfl
  exact absurd rfl (h _ _ _)

theorem ba_callX {k env ha id} {i : instr typ} (h : callX k env ha id i = true) :
    instr_block_addresses i = [] := by
  match i, h with
  | INSTR_Call (t, EXP_Ident (ID_Global f)) args anns obs, h =>
    simp only [callX, Bool.and_eq_true, List.all_eq_true] at h
    simp only [instr_block_addresses, texps_block_addresses, List.flatMap_cons,
      exp_block_addresses, List.nil_append, List.flatMap_map, List.flatMap_eq_nil_iff]
    rintro ⟨⟨t', a⟩, at'⟩ ha
    have := h.1.1.1.1.2 _ ha
    simp only at this
    exact ba_tatom' this.1

theorem ba_instrF3 {k gl} {i : instr_id × instr typ} (h : instrF3 k gl i = true) :
    instr_block_addresses i.2 = [] := by
  match i, h with
  | (IId _, INSTR_Alloca t anns), _ => rfl
  | (IId _, INSTR_Load t (pt, p) anns), h =>
    simp only [instrF3, Bool.and_eq_true] at h
    simp [instr_block_addresses, texps_block_addresses, ba_atomX p h.1.2]
  | (IVoid _, INSTR_Store (t, v) (pt, p) anns), h =>
    simp only [instrF3, Bool.and_eq_true] at h
    simp [instr_block_addresses, texps_block_addresses, ba_atomX p h.1.2, ba_atomX v h.1.1.1.2]

theorem ba_instrX {k fr env ha} {i : instr_id × instr typ} (h : instrX k fr env ha i = true) :
    instr_block_addresses i.2 = [] := by
  rcases i with ⟨id, i⟩
  unfold instrX at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨-, h⟩
  · cases i <;> cases id <;> simp [instrOk] at h <;> simp only [instr_block_addresses]
    exact ba_opOk h
  · cases i <;> cases id <;> simp only at h <;> try simp at h
    · exact ba_opX h
    all_goals exact ba_callX h
  · exact ba_instrF3 h

theorem ba_termX {k gl rt} {t : terminator typ} (h : termX k gl rt t = true) :
    term_block_addresses t = [] := by
  unfold termX at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · cases t <;> simp [termOk] at h <;> simp [term_block_addresses, texps_block_addresses]
    · rename_i v; rcases v with ⟨_, v⟩; simp only [intAtom, Bool.and_eq_true] at h; exact ba_atom h.2.2
    · rename_i v _ _; rcases v with ⟨_, v⟩; exact ba_atom h.2
    · rename_i v _ _; rcases v with ⟨_, v⟩; simp only [intAtom, Bool.and_eq_true] at h; exact ba_atom h.2
  · cases t <;> simp at h
    rename_i v; rcases v with ⟨_, v⟩
    simp [term_block_addresses, texps_block_addresses, ba_tatom' h.2]

theorem ba_phiX {k gl} {ph : phi typ} (h : phiX k gl ph = true) :
    (match ph with | Phi _ _ args => args.flatMap (fun x => exp_block_addresses x.2)) = [] := by
  rcases ph with ⟨fm, t, args⟩
  unfold phiX at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  simp only [List.flatMap_eq_nil_iff]
  rintro ⟨_, e⟩ hx
  rcases h with h | ⟨-, h⟩
  · simp only [phiOk, Bool.and_eq_true, List.all_eq_true] at h; exact ba_atom (h.2 _ hx)
  · simp only [List.all_eq_true] at h; exact ba_atomX e (h.2 _ hx)

theorem ba_blockX {k fr env ha rt} {b : block typ} (h : blockX k fr env ha rt b = true) :
    block_block_addresses b = [] := by
  rcases b with ⟨id, phis, code, ⟨⟨tid, t⟩, md⟩, cm⟩
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hph, hcode⟩, hterm⟩ := h
  unfold block_block_addresses
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  refine ⟨?_, ?_, ba_termX hterm.1⟩
  · rintro ⟨⟨x, ph⟩, md⟩ hm
    have := ba_phiX (hph _ hm).1
    simpa [List.flatMap_eq_nil_iff] using this
  · rintro ⟨⟨id, i⟩, md⟩ hm
    exact ba_instrX (hcode _ hm).1

theorem termX_not_ibr {k gl rt} {t : terminator typ} (h : termX k gl rt t = true) :
    ∀ v brs fn, t ≠ TERM_IndirectBr v brs fn := by
  rintro v brs fn rfl; simp [termX, termOk] at h

theorem blockX_not_ibr {k fr env ha rt} {b : block typ} (h : blockX k fr env ha rt b = true) :
    ∀ v brs fn, b.blk_term.1.2 ≠ TERM_IndirectBr v brs fn := by
  rcases b with ⟨id, phis, code, ⟨⟨tid, t⟩, md⟩, cm⟩
  simp only [blockX, Bool.and_eq_true] at h
  exact termX_not_ibr h.2.1

theorem resolve_term_ibr (G : GR) (C : CA) (t : terminator typ) (h : ∀ v brs fn, t ≠ TERM_IndirectBr v brs fn) :
    ∀ v brs fn, resolve_terminator G C t ≠ TERM_IndirectBr v brs fn := by
  intro v brs fn; cases t <;> simp [resolve_terminator]
  rename_i v' brs' fn'; intro e1 e2 e3; subst e1 e2 e3; exact h _ _ _ rfl

theorem lowerDef_blks (env : List (ident × typ)) (D : MD) (G : GR) (C : CA)
    (d : definition typ (block typ × List (block typ))) :
    (lowerDef env D G C d).df_instrs.blks =
      ((blocksOf d).map (fun b => annotate_indirectbr (resolve_definition D G C d).df_prototype.dc_name
        (resolve_block D G C b))).map (tfmap (T := block) (typ_to_dtyp env)) := by
  show (cfg_of_definition (resolve_definition D G C d)).blks.map (tfmap (T := block) (typ_to_dtyp env)) = _
  congr 1
  rcases d with ⟨pr, args, ⟨b0, bs⟩⟩; simp [cfg_of_definition, resolve_definition, blocksOf]

theorem ba_lowerDef (env : List (ident × typ)) (D : MD) (G : GR) (C : CA)
    (d : definition typ (block typ × List (block typ)))
    (h : ∀ b ∈ blocksOf d, block_block_addresses b = [] ∧ ∀ v brs fn, b.blk_term.1.2 ≠ TERM_IndirectBr v brs fn) :
    (lowerDef env D G C d).df_instrs.blks.flatMap block_block_addresses = [] := by
  rw [lowerDef_blks, List.flatMap_eq_nil_iff]
  intro b hb
  simp only [List.map_map, List.mem_map, Function.comp] at hb
  obtain ⟨b, hb, rfl⟩ := hb
  obtain ⟨h1, h2⟩ := h b hb
  rw [ba_tfmap_block, annotate_eq, ba_resolve_block, h1]
  rcases b with ⟨id, phis, code, ⟨⟨tid, t⟩, md⟩, cm⟩
  exact resolve_term_ibr G C t h2

theorem defX_blocks {k p fr env} {d : definition typ (block typ × List (block typ))}
    (h : defX k p fr env d = true) :
    ∀ b ∈ blocksOf d, block_block_addresses b = [] ∧ ∀ v brs fn, b.blk_term.1.2 ≠ TERM_IndirectBr v brs fn := by
  unfold defX at h
  simp only at h
  generalize (if isMain d.df_prototype.dc_name = true then _ else _) = rt? at h
  rcases rt? with _ | rt
  · simp at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    intro b hb
    have hb' := h.1.1.2 b hb
    exact ⟨ba_blockX hb', blockX_not_ibr hb'⟩

theorem mem_globals {p : Prog} {g : global typ} (h : g ∈ globals p) : TLE_Global g ∈ p := by
  unfold globals at h
  rw [List.mem_filterMap] at h
  obtain ⟨t, ht, e⟩ := h
  cases t <;> simp at e
  subst e; exact ht

theorem mem_defs {p : Prog} {d} (h : d ∈ defs p) : TLE_Definition d ∈ p := by
  unfold defs at h
  rw [List.mem_filterMap] at h
  obtain ⟨t, ht, e⟩ := h
  cases t <;> simp at e
  subst e; exact ht

/-- No block address in the lowering of a program of F`k` (`2 ≤ k ≤ 6`, with or without
`freeze`). -/
theorem mcfg_ba_FX {k : Nat} {fr : Bool} {p : Prog} (h : fxfr? k fr p = true) :
    mcfg_block_addresses (lower p) = [] := by
  unfold fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, hdefs⟩, -⟩, -⟩ := h
  unfold mcfg_block_addresses
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
  refine ⟨?_, ?_⟩
  · rw [lower_globals']
    intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨g, hg, rfl⟩ := hg
    have := htle _ (mem_globals hg)
    simp only [tleX, tleOk, Bool.false_or, Bool.and_eq_true] at this
    simp only [globalOk, Bool.and_eq_true] at this
    have hx := this.2.1.2
    revert hx
    rcases g with ⟨_, _, _, ge, _, _, _⟩
    cases ge with
    | none => intro hx; rfl
    | some e => intro hx; simp only [tfmap, ba_ft]; exact ba_atomX e (by simpa using hx)
  · rw [lower_defs]
    intro d hd
    simp only [List.mem_map] at hd
    obtain ⟨d, hd, rfl⟩ := hd
    exact List.flatMap_eq_nil_iff.mp (ba_lowerDef _ _ _ _ d (defX_blocks (hdefs d hd)))

theorem mcfg_ba_F2 (p : Prog) (hp : InF2 p) : mcfg_block_addresses (lower p) = [] := mcfg_ba_FX hp
theorem mcfg_ba_F3 (p : Prog) (hp : InF3 p) : mcfg_block_addresses (lower p) = [] := mcfg_ba_FX hp
theorem mcfg_ba_F4 (p : Prog) (hp : InF4 p) : mcfg_block_addresses (lower p) = [] := mcfg_ba_FX hp
theorem mcfg_ba_F5 (p : Prog) (hp : InF5 p) : mcfg_block_addresses (lower p) = [] := mcfg_ba_FX hp
theorem mcfg_ba_F6 (p : Prog) (hp : InF6 p) : mcfg_block_addresses (lower p) = [] := mcfg_ba_FX hp
theorem mcfg_ba_F2fr (p : Prog) (hp : InF2fr p) : mcfg_block_addresses (lower p) = [] := mcfg_ba_FX hp
theorem mcfg_ba_F3fr (p : Prog) (hp : InF3fr p) : mcfg_block_addresses (lower p) = [] := mcfg_ba_FX hp
theorem mcfg_ba_F4fr (p : Prog) (hp : InF4fr p) : mcfg_block_addresses (lower p) = [] := mcfg_ba_FX hp
theorem mcfg_ba_F5fr (p : Prog) (hp : InF5fr p) : mcfg_block_addresses (lower p) = [] := mcfg_ba_FX hp
theorem mcfg_ba_F6fr (p : Prog) (hp : InF6fr p) : mcfg_block_addresses (lower p) = [] := mcfg_ba_FX hp

end Equiv.Whole.BaFX
