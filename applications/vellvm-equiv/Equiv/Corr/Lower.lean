import Equiv.Corr.Fragment
import Equiv.Bridge.Num

/-!
# Lemma (c): the fragments survive Vellvm's lowering

`Equiv.Fragment` decides F0/F1 (and the `fr` variants) on the program `p` that Vellvm's parser
produces. `Equiv.Corr.Fragment` decides them again, as `InF0D`/`InF1D`/`InF0frD`/`InF1frD`, on the
program `lower p` that `TopLevel.interpreter` runs. Lemma (c) says that the second follows from the
first. With (b) and (b') of `Equiv.Corr.Fragment` it gives `InF0 p → CorrP p m → InF0L m`
(`inF0L_of_corrP`), so the flagship statements need only `InF0 p` (`InF1 p`).

**Statements.** `LowerF0`, `LowerF1`, `LowerF0fr` and `LowerF1fr` below, for every parsed program
`p`. Their proofs are the theorems `lower_F0`, `lower_F1`, `lower_F0fr` and `lower_F1fr`.

**What `lower` does to a program of the fragment**, step by step (`lower`,
`Vellvm/Semantics/TopLevel.lean:155-166,323-331`):
* `link_all [p] []` is `link (resolve_module_refs p) (resolve_module_refs [])`, that is
  `resolve_module_refs p` (`link`'s filter keeps every entity of the empty program).
* `link PREDEFINED_FUNCTIONS` is the identity: `PREDEFINED_FUNCTIONS = []` (`TopLevel.lean:133`),
  so `defines_decl []` is `false` on every entity (`decl_defined_in`, `userdecl_defined_in`).
* `resolve_module_refs` (`Vellvm/Syntax/ModuleRefs.lean:168-177`):
  - replaces each attribute group `#n` of a definition by the attributes of the group `#n`,
    looked up in `attribute_groups p`, the last group `#n` of `p` (`expand_fn_attrs`). `inertGroup`
    asks that a group `#n` exists and that every group `#n` is inert, so the result is inert;
  - appends to a direct call's arguments and annotations the parameter and return attributes of
    its callee's last definition (`merge_callee_attrs`, `callee_attrs`). F0/F1 asks every
    definition's parameter and return attributes to be empty (`defOk`), so nothing is appended.
    This is the one place where lowering is not syntactically the identity on a program of the
    fragment: `merge_arg_attrs` gives `(a, attrs ++ [])` and the annotations become `anns ++ []`,
    equal to the originals only propositionally (`List.append_nil`, used in `merge_arg_bare` and
    `resolve_call`), not by `rfl`;
  - resolves `!N` references in metadata pairs (`resolve_metadata`). `mdOk` allows only
    `METADATA_File_info`, which it keeps.
* `mcfg_of_tle` (`Vellvm/Syntax/CFG.lean:115-156,251`) splits the entities into globals,
  declarations and definitions, **keeping their order** (`List.flatMap`). `tleOk` rules out globals
  and declarations, so `m_globals` and `m_declarations` are `[]`. Each definition's body becomes a
  `cfg` whose blocks are the entry block followed by the others (`cfg_of_definition`), after
  `annotate_indirectbr`, which changes only `indirectbr` (not in the fragment).
* `convert_types` (`Vellvm/Syntax/TypToDtyp.lean:225`) maps every type through
  `typ_to_dtyp (m_type_defs …)`. It sends `TYPE_I n` to `DTYPE_Base (DTYPE_I n)` (so `intTy` to
  `intTyD`, `i1Ty` to `i1TyD`), `TYPE_Void` to `DTYPE_Base DTYPE_Void`, and the prototype
  `TYPE_Function …` to `DTYPE_Pointer`. That last erasure is why `InF0D` has no prototype clause.
  The identifiers, operators and attributes pass unchanged (`Endo_id`, `Vellvm/Syntax/Traversal.lean`).

**Proof** (namespace `Equiv.Corr.Lower`). `lower_defs` rewrites `(lower p).m_definitions` as
`(defs p).map lowerDef`, and `lower_globals`/`lower_decls` make the rest empty. Then, clause by
clause through `typ_to_dtyp` and `tfmap`:
* `opOk_ft`, `phi_ok`, `term_ok`, `md_ok` (`resolve_metadata` fixes `METADATA_File_info`), and
  `instr_ok`, where a call is unchanged by `resolve_instr` (`resolve_call`) because every callee's
  attributes are empty (`callees_bare`, by induction on the fold of `callee_attrs` and
  `Std.TreeMap.getElem?_insert`; `RM.cmp` is a lawful order, `rm_cmp_eq`);
* `groups_inert`: a group `#n` that exists and is inert in every copy is found by `lookup` and
  is inert (the fold of `attribute_groups`);
* `block_ok` and `def_ok`; `defNamesD_lower`: the names are kept, in order.

**Corpus check.** A scan made during development evaluated the statements' conclusions on every
dump in `data/vellvm-ocaml` whose program is in the fragment, and found no program in a fragment
whose lowering is not.

**Attribute groups.** `Equiv.Corr.LowerExamples` checks the expansion of a group on a kernel
example, and shows with a mutation (a later `#0 = { mustprogress }`) that `inertGroup`'s "every
group `#n`" clause is needed for lemma (c).
-/

namespace Equiv.Corr

open Equiv.Fragment (InF0 InF1 InF0fr InF1fr)

/-- **Lemma (c), F0**: lowering keeps a program of F0 in F0. -/
def LowerF0 : Prop := ∀ p : Equiv.Fragment.Prog, InF0 p → InF0D (lower p)

/-- **Lemma (c), F1**: lowering keeps a program of F1 in F1. -/
def LowerF1 : Prop := ∀ p : Equiv.Fragment.Prog, InF1 p → InF1D (lower p)

/-- **Lemma (c), F0 with `freeze`** (the E2 fragment at `Orc.zero`). -/
def LowerF0fr : Prop := ∀ p : Equiv.Fragment.Prog, InF0fr p → InF0frD (lower p)

/-- **Lemma (c), F1 with `freeze`** (the E2 fragment at `Orc.zero`). -/
def LowerF1fr : Prop := ∀ p : Equiv.Fragment.Prog, InF1fr p → InF1frD (lower p)

/-! ## Proofs -/

namespace Lower

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Equiv.Fragment

theorem link_nil (x : ll_toplevel_entities) : link [] x = x := by
  simp only [link, defines_decl, List.nil_append]
  rw [List.filter_eq_self]
  intro t _
  unfold flip decl_defined_in
  simp only [Function.comp]; split <;> simp [userdecl_defined_in]

theorem lower_eq (p : Prog) :
    lower p = convert_types (mcfg_of_tle (resolve_module_refs p)) := by
  have h1 : PREDEFINED_FUNCTIONS = [] := rfl
  have h2 : resolve_module_refs (T := typ) [] = [] := rfl
  simp only [lower, link_all, List.foldl, h1, link_nil, h2]
  simp [link]

abbrev MD := Vellvm.Utils.IntMaps.IntMap (metadata typ)
abbrev GR := Vellvm.Utils.IntMaps.IntMap (List fn_attr)
abbrev CA := Vellvm.Syntax.RawIdMaps.rmap (List param_attr × List (List param_attr))

theorem defs_resolve (p : Prog) :
    (resolve_module_refs p).flatMap definitions_of =
      (defs p).map (resolve_definition (metadata_defs p) (attribute_groups p) (callee_attrs p)) := by
  unfold resolve_module_refs
  generalize metadata_defs p = D; generalize attribute_groups p = G; generalize callee_attrs p = C
  induction p with
  | nil => rfl
  | cons t q ih =>
    cases t <;> simp_all [definitions_of, defs]

theorem rmr_flatMap_nil {β} (f : toplevel_entity typ (block typ × List (block typ)) → List β)
    (p : Prog) (h : p.all tleOk = true)
    (hf : ∀ t, tleOk t = true → (∀ d, t ≠ TLE_Definition d) → f t = [])
    (hd : ∀ d, f (TLE_Definition d) = []) : (resolve_module_refs p).flatMap f = [] := by
  unfold resolve_module_refs
  generalize metadata_defs p = D; generalize attribute_groups p = G; generalize callee_attrs p = C
  induction p with
  | nil => rfl
  | cons t q ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, List.flatMap_cons, ih h.2, List.append_nil]
    cases t <;> simp_all [tleOk]

/-- What `lower` makes of one definition (`D`, `G`, `C`: the module's metadata, attribute groups
and callee attributes; `env`: its named types). -/
def lowerDef (env : List (ident × typ)) (D : MD) (G : GR) (C : CA)
    (d : definition typ (block typ × List (block typ))) : VDef :=
  let d' := resolve_definition D G C d
  tfmap (T := fun T => definition T (cfg T)) (typ_to_dtyp env)
    ({ df_prototype := d'.df_prototype, df_args := d'.df_args, df_instrs := cfg_of_definition d' } :
      definition typ (cfg typ))

theorem lower_defs (p : Prog) :
    (lower p).m_definitions = (defs p).map (lowerDef ((resolve_module_refs p).flatMap type_defs_of)
      (metadata_defs p) (attribute_groups p) (callee_attrs p)) := by
  rw [lower_eq]
  conv => lhs; simp only [convert_types, convert_typ, tfmap, mcfg_of_tle, mcfg_of_modul,
    modul_of_toplevel_entities]
  rw [defs_resolve, List.map_map, List.map_map]
  rfl

theorem lower_globals (p : Prog) (h : p.all tleOk = true) : (lower p).m_globals = [] := by
  rw [lower_eq]
  simp only [convert_types, convert_typ, tfmap, mcfg_of_tle, mcfg_of_modul,
    modul_of_toplevel_entities, List.map_eq_nil_iff]
  apply rmr_flatMap_nil _ p h
  · intro t ht _; cases t <;> simp_all [tleOk, globals_of]
  · intro d; rfl

theorem lower_decls (p : Prog) (h : p.all tleOk = true) : (lower p).m_declarations = [] := by
  rw [lower_eq]
  simp only [convert_types, convert_typ, tfmap, mcfg_of_tle, mcfg_of_modul,
    modul_of_toplevel_entities, List.map_eq_nil_iff]
  apply rmr_flatMap_nil _ p h
  · intro t ht _; cases t <;> simp_all [tleOk, declarations_of]
  · intro d; rfl

theorem lowerDef_name (env D G C d) : (lowerDef env D G C d).df_prototype.dc_name = d.df_prototype.dc_name := by
  rfl


/-- The codes of a string. -/
def codes : string → List Nat
  | .EmptyString => []
  | .String c s => (ascii.N_of_ascii c).toNat :: codes s

theorem string_compare (s1 s2 : string) :
    Vellvm.Utils.IntMaps.ordering_of_comparison (string.compare s1 s2) = compare (codes s1) (codes s2) := by
  induction s1 generalizing s2 with
  | EmptyString => cases s2 <;> rfl
  | String c s ih =>
    cases s2 with
    | EmptyString => rfl
    | String c' s' =>
      simp only [string.compare, codes, List.compare_eq_compareLex, List.compareLex_cons_cons]
      rw [show ascii.compare c c' = N.compare _ _ from rfl, Equiv.Bridge.Num.N_compare_toNat]
      cases h : compare (ascii.N_of_ascii c).toNat (ascii.N_of_ascii c').toNat <;>
        simp [Equiv.Bridge.Num.cmpOfOrdering, Vellvm.Utils.IntMaps.ordering_of_comparison]
      exact ih s'

/-- The key of a `raw_id`, ordered as `RawIDOrd.cmp`. -/
def rkey : raw_id → Nat × Int × List Nat
  | Anon n => (0, n.toInt, [])
  | Name s => (1, 0, codes s)
  | Raw n => (2, n.toInt, [])

attribute [local instance] lexOrd in
theorem lex_compare {α β} [Ord α] [Ord β] (a c : α) (b d : β) :
    compare (a, b) (c, d) = (compare a c).then (compare b d) := rfl

attribute [local instance] lexOrd in
theorem rm_cmp_eq : Vellvm.Syntax.RawIdMaps.RM.cmp = compareOn rkey := by
  funext x y
  unfold Vellvm.Syntax.RawIdMaps.RM.cmp compareOn
  cases x <;> cases y <;>
    simp only [rkey, Vellvm.Syntax.AstLib.RawIDOrd.cmp, String_as_OT.cmp, lex_compare] <;>
    simp only [Std.ReflCmp.compare_self, List.compare_eq_compareLex, Ordering.eq_then] <;>
    try rfl
  all_goals first
    | (rw [string_compare]; rfl)
    | (rw [Equiv.Bridge.Num.Z_compare_toInt]; cases compare (Z.toInt _) _ <;> rfl)

attribute [local instance] lexOrd in
local instance : Std.TransCmp Vellvm.Syntax.RawIdMaps.RM.cmp := rm_cmp_eq ▸ inferInstance

def CalleesBare (C : CA) : Prop :=
  ∀ f v, Vellvm.Syntax.RawIdMaps.rid_lookup f C = some v → v.1 = [] ∧ v.2.all List.isEmpty

def BareP (pa : List param_attr × List (List param_attr)) : Prop := pa.1 = [] ∧ pa.2.all List.isEmpty

theorem rm_lookup_add {V} (f k : raw_id) (v : V) (C : Vellvm.Syntax.RawIdMaps.rmap V) :
    Vellvm.Syntax.RawIdMaps.rid_lookup f (Vellvm.Syntax.RawIdMaps.RM.add k v C) =
      if Vellvm.Syntax.RawIdMaps.RM.cmp k f = .eq then some v
      else Vellvm.Syntax.RawIdMaps.rid_lookup f C :=
  Std.TreeMap.getElem?_insert (cmp := Vellvm.Syntax.RawIdMaps.RM.cmp)

theorem callees_bare (p : Prog) (h : ∀ t ∈ p, (∀ d, t ≠ TLE_Declaration d) ∧
      ∀ d, t = TLE_Definition d → BareP d.df_prototype.dc_param_attrs) :
    CalleesBare (callee_attrs p) := by
  unfold callee_attrs
  have h0 : CalleesBare Vellvm.Syntax.RawIdMaps.RM.empty := by
    intro f v hv
    simp [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find,
      Vellvm.Syntax.RawIdMaps.RM.empty] at hv
  revert h0
  generalize (Vellvm.Syntax.RawIdMaps.RM.empty : CA) = C
  induction p generalizing C with
  | nil => exact id
  | cons t l ih =>
    intro hC
    simp only [List.foldl_cons]
    apply ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    cases t <;> try exact hC
    · exact absurd rfl (h1 _)
    · rename_i d
      intro f v hv
      rw [rm_lookup_add] at hv
      split at hv
      · cases hv; exact h2 d rfl
      · exact hC f v hv

open Vellvm.Utils.IntMaps in
theorem im_cmp_eq (k n : Z) : IM.cmp k n = .eq ↔ k = n := by
  rw [IM.cmp_eq_compareOn]
  simp only [compareOn, Int.compare_eq_eq]
  exact ⟨Z.toInt_inj, fun h => h ▸ rfl⟩

open Vellvm.Utils.IntMaps in
theorem groups_foldl (n : Z) (l : Prog) (M : GR)
    (hM : ∀ v, lookup n M = some v → v.all inertFnAttr = true)
    (h : ∀ t ∈ l, ∀ m attrs, t = TLE_Attribute_group m attrs → m = n → attrs.all inertFnAttr = true) :
    (∀ v, lookup n (l.foldl (fun m tle =>
                match tle with
                | TLE_Attribute_group n attrs => add n attrs m
                | _ => m) M) = some v → v.all inertFnAttr = true) ∧
    ((lookup n M).isSome ∨ l.any (fun | TLE_Attribute_group m _ => m == n | _ => false) →
      (lookup n (l.foldl (fun m tle =>
                match tle with
                | TLE_Attribute_group n attrs => add n attrs m
                | _ => m) M)).isSome) := by
  induction l generalizing M with
  | nil => simpa using hM
  | cons t l ih =>
    simp only [List.foldl_cons, List.any_cons, Bool.or_eq_true]
    have hl := fun t ht => h t (List.mem_cons_of_mem _ ht)
    cases t with
    | TLE_Attribute_group m attrs =>
      have hla : ∀ x, lookup x (add m attrs M) = if m = x then some attrs else lookup x M := by
        intro x
        have := Std.TreeMap.getElem?_insert (t := M) (k := m) (a := x) (v := attrs)
        simp only [im_cmp_eq] at this
        exact this
      have hM' : ∀ v, lookup n (add m attrs M) = some v → v.all inertFnAttr = true := by
        intro v hv; rw [hla] at hv; split at hv
        · cases hv; exact h _ List.mem_cons_self m attrs rfl ‹_›
        · exact hM v hv
      refine ⟨(ih _ hM' hl).1, fun hs => (ih _ hM' hl).2 ?_⟩
      rw [hla]
      by_cases hmn : m = n
      · simp [hmn]
      · simp only [hmn, ite_false]
        rcases hs with hs | ⟨hs | hs⟩
        · exact Or.inl hs
        · simp at hs; exact absurd hs hmn
        · exact Or.inr hs
    | _ =>
      refine ⟨(ih _ hM hl).1, fun hs => (ih _ hM hl).2 ?_⟩
      simpa using hs

def GroupsInert (p : Prog) (G : GR) : Prop :=
  ∀ a, fnAttrOk p a = true → (expand_fn_attrs G [a]).all inertFnAttr = true

open Vellvm.Utils.IntMaps in
theorem ag_eq (p : Prog) : attribute_groups p = p.foldl (fun m tle =>
                match tle with
                | TLE_Attribute_group n attrs => add n attrs m
                | _ => m) empty := by
  unfold attribute_groups; congr 1; funext m t; cases t <;> rfl

open Vellvm.Utils.IntMaps in
theorem groups_inert (p : Prog) : GroupsInert p (attribute_groups p) := by
  intro a ha
  cases a with
  | FNATTR_Attr_grp n =>
    simp only [fnAttrOk, inertGroup, Bool.and_eq_true, List.all_eq_true] at ha
    obtain ⟨hex, hall⟩ := ha
    have hfold := groups_foldl n p empty
      (by intro v hv; simp [lookup, empty, IM.find, IM.empty] at hv)
      (by
        rintro t ht m attrs rfl rfl
        have := hall _ ht; simpa using this)
    have hs := hfold.2 (Or.inr hex)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    have hvi := hfold.1 v hv
    have hv' : lookup n (attribute_groups p) = some v := by
      rw [ag_eq]; exact hv
    simp only [expand_fn_attrs, List.flatMap_cons, List.flatMap_nil, List.append_nil, hv']
    exact hvi
  | _ => simpa [expand_fn_attrs, fnAttrOk] using ha

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

theorem typ_I (sz) : τ (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
theorem typ_Void : τ TYPE_Void = DTYPE_Base DTYPE_Void := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

theorem intTy_ft (t : typ) (h : intTy t = true) : intTyD (τ t) = true := by
  cases t <;> simp [intTy] at h; simp [typ_I, intTyD]
theorem i1Ty_ft (t : typ) (h : i1Ty t = true) : i1TyD (τ t) = true := by
  cases t <;> simp [i1Ty] at h; subst h; simp [typ_I]; rfl

theorem atom_ft (e : exp typ) (h : atom e = true) : atomD (ft_exp (τ) e) = true := by
  cases e <;> simp [atom] at h <;> simp [ft_exp, atomD]
  rename_i id; cases id <;> simp_all [endo]

theorem intAtom_ft (x : typ × exp typ) (h : intAtom x = true) :
    intAtomD (τ x.1, ft_exp (τ) x.2) = true := by
  rcases x with ⟨t, e⟩
  simp [intAtom, intAtomD] at h ⊢
  exact ⟨intTy_ft env t h.1, atom_ft env e h.2⟩

theorem opOk_ft (fr) (e : exp typ) (h : opOk fr e = true) : opOkD fr (ft_exp (τ) e) = true := by
  cases e <;> simp [opOk] at h <;> simp [ft_exp, opOkD]
  · exact ⟨⟨intTy_ft env _ h.1.1, atom_ft env _ h.1.2⟩, atom_ft env _ h.2⟩
  · exact ⟨⟨intTy_ft env _ h.1.1, atom_ft env _ h.1.2⟩, atom_ft env _ h.2⟩
  · rename_i conv _ _ _
    cases conv with
    | CONV_Pure c =>
      cases c <;> simp at h ⊢ <;>
        exact ⟨⟨intTy_ft env _ h.1.1, atom_ft env _ h.1.2⟩, intTy_ft env _ h.2⟩
    | _ => simp at h
  · rename_i c _ _
    rcases c with ⟨tc, c⟩
    simp [ft_exp.ftexp] at h ⊢
    exact ⟨⟨⟨⟨h.1.1.1.1, i1Ty_ft env _ h.1.1.1.2⟩, atom_ft env _ h.1.1.2⟩, intAtom_ft env _ h.1.2⟩,
      intAtom_ft env _ h.2⟩
  · simp only [ft_exp.ftexp] at *; exact ⟨h.1, intAtom_ft env _ h.2⟩

theorem merge_arg_bare (args : List (texp typ × List param_attr)) (as : List (List param_attr))
    (h : as.all List.isEmpty = true) : merge_arg_attrs args as = args := by
  induction args generalizing as with
  | nil => cases as <;> rfl
  | cons a args ih =>
    cases as with
    | nil => rfl
    | cons x as =>
      simp at h
      rcases a with ⟨a, at'⟩
      simp [merge_arg_attrs, h.1, ih as (by simpa using h.2)]

theorem resolve_call (G : GR) (C : CA) (hC : CalleesBare C) (fn args anns obs)
    (hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true) :
    resolve_instr G C (INSTR_Call (T := typ) fn args anns obs) = INSTR_Call fn args anns obs := by
  have hexp : expand_annotations G anns = anns := by
    unfold expand_annotations
    induction anns with
    | nil => rfl
    | cons a anns ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hanns
      rw [List.flatMap_cons, ih hanns.2]
      cases a <;> simp_all
  simp only [resolve_instr, merge_callee_attrs]
  split
  · split
    · rename_i f _ ra _ hl
      obtain ⟨h1, h2⟩ := hC _ _ hl
      simp at h1; subst h1
      simp [merge_arg_bare _ _ h2, hexp]
    · simp [hexp]
  · simp [hexp]

theorem md_ok (D : MD) (md : List (metadata typ)) (h : mdOk md = true) :
    mdPosOnly (List.map (ft_metadata (τ)) (resolve_metadata_list D md)) = true := by
  simp only [mdOk, List.all_eq_true] at h
  simp only [mdPosOnly, resolve_metadata_list, List.map_map, List.all_map, List.all_eq_true]
  intro m hm
  have := h m hm
  cases m <;> simp_all [resolve_metadata, ft_metadata]

theorem phi_ok (ph : phi typ) (h : phiOk ph = true) :
    phiOkD (tfmap (T := phi) (τ) ph) = true := by
  rcases ph with ⟨fm, t, args⟩
  simp only [phiOk, Bool.and_eq_true, List.all_eq_true] at h
  simp only [tfmap, phiOkD, Bool.and_eq_true, List.all_eq_true, List.mem_map]
  refine ⟨⟨h.1.1, intTy_ft env _ h.1.2⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact atom_ft env _ (h.2 x hx)

theorem anns_tail (anns : List (annotation typ))
    (h : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true) :
    (tfmap (T := fun T => List (annotation T)) (τ) anns).all
      (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
  induction anns with
  | nil => rfl
  | cons a anns ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := ih h.2
    simp only [tfmap, List.map_cons, List.all_cons] at this ⊢
    rw [this]; cases a <;> simp_all
    rename_i t; cases t <;> simp_all

/-- The callees of F1 (`defSigs p`) and of their lowering (`defNamesD (lower p)`). -/
def CallsRel : Option (List (function_id × typ)) → Option (List function_id) → Prop
  | none, none => True
  | some defs, some ns => ∀ f, (defs.find? (fun d => d.1 == f)).isSome → ns.contains f = true
  | _, _ => False

theorem endo_iid (i : instr_id) : (endo i : instr_id) = i := by
  cases i <;> rfl

theorem instr_ok (G : GR) (C : CA) (hC : CalleesBare C) (fr calls callsD)
    (hc : CallsRel calls callsD) (x : instr_id × instr typ) (h : instrOk fr calls x = true) :
    instrOkD fr callsD (endo x.1, tfmap (T := instr) (τ) (resolve_instr G C x.2)) = true := by
  rcases x with ⟨id, i⟩
  simp only [endo_iid]
  cases i with
  | INSTR_Comment s => simp [resolve_instr, tfmap, instrOkD]
  | INSTR_Op op =>
    cases id <;> simp [instrOk] at h
    simp [resolve_instr, tfmap, instrOkD, opOk_ft env fr op h]
  | INSTR_Call fn args anns obs =>
    cases calls <;> cases callsD <;> simp only [CallsRel] at hc
    · simp [instrOk] at h
    rename_i defs ns
    rcases fn with ⟨t, e⟩
    cases e <;> try (simp [instrOk, callOk] at h; done)
    rename_i idt; cases idt <;> try (simp [instrOk, callOk] at h; done)
    rename_i f
    simp only [instrOk, callOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hf, hobs⟩, hargs⟩, hanns⟩, hty⟩ := h
    rw [resolve_call G C hC _ _ _ _ hanns]
    have hfs : (defs.find? (fun d => d.1 == f)).isSome := by
      revert hf; cases defs.find? (fun d => d.1 == f) <;> simp
    have hg : ft_exp (τ) (EXP_Ident (ID_Global f)) = EXP_Ident (ID_Global f) := by
      rw [ft_exp]; rfl
    simp only [tfmap, instrOkD, hg, callOkD, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact hc f hfs
    · simpa using hobs
    · simp only [List.all_map, List.all_eq_true] at hargs ⊢
      rintro ⟨a, at'⟩ hm
      have := hargs _ hm; simp only [Bool.and_eq_true] at this
      simp only [Function.comp, Bool.and_eq_true]
      exact ⟨intAtom_ft env a this.1, this.2⟩
    · exact anns_tail env anns hanns
    · cases t <;> cases id <;> simp at hty <;> simp [typ_I, typ_Void]
  | _ => cases id <;> simp [instrOk] at h

theorem term_ok (G : GR) (C : CA) (rt : Option Unit) (cs : Bool) (hrt : rt = none → cs = true)
    (t : terminator typ) (h : termOk rt t = true) :
    termOkD cs (tfmap (T := terminator) (τ) (resolve_terminator G C t)) = true := by
  cases t <;> simp [termOk] at h <;> simp only [resolve_terminator, tfmap, termOkD]
  · exact intAtom_ft env _ h.2
  · simp [hrt h]
  · rename_i v _ _; rcases v with ⟨tc, c⟩
    simp only [Bool.and_eq_true]; exact ⟨i1Ty_ft env _ h.1, atom_ft env _ h.2⟩
  · exact intAtom_ft env _ h

theorem block_ok (D : MD) (G : GR) (C : CA) (hC : CalleesBare C) (fr calls callsD)
    (hc : CallsRel calls callsD) (rt : Option Unit) (hrt : rt = none → callsD.isSome = true)
    (fn : function_id) (b : block typ) (h : blockOk fr calls rt b = true) :
    blockOkD fr callsD
      (tfmap (T := block) (τ) (annotate_indirectbr fn (resolve_block D G C b))) = true := by
  rcases b with ⟨bid, phis, code, ⟨⟨tid, t⟩, tmd⟩, cm⟩
  simp only [blockOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hp, hcode⟩, ht, htmd⟩ := h
  have hann : annotate_indirectbr fn (resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩)
      = resolve_block D G C ⟨bid, phis, code, ((tid, t), tmd), cm⟩ := by
    cases t <;> simp [termOk] at ht <;> rfl
  rw [hann]
  simp only [resolve_block, tfmap, blockOkD, Bool.and_eq_true, List.all_eq_true, List.map_map,
    List.mem_map]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨⟨⟨pid, ph⟩, md⟩, hm, rfl⟩
    have := hp _ hm
    simp only [Function.comp]
    exact ⟨phi_ok env ph this.1, md_ok env D md this.2⟩
  · rintro _ ⟨⟨⟨iid, i⟩, md⟩, hm, rfl⟩
    have := hcode _ hm
    simp only [Function.comp]
    exact ⟨instr_ok env G C hC fr calls callsD hc (iid, i) this.1, md_ok env D md this.2⟩
  · exact term_ok env G C rt _ hrt t ht
  · exact md_ok env D tmd htmd

theorem ann_ok (a : annotation typ) (h : defAnnOk a = true) :
    defAnnOkD (tfmap (T := annotation) (τ) a) = true := by
  cases a <;> simp [defAnnOk] at h <;> simp [tfmap, defAnnOkD, h]

theorem expand_inert (p : Prog) (G : GR) (hG : GroupsInert p G) (attrs : List fn_attr)
    (h : attrs.all (fnAttrOk p) = true) : (expand_fn_attrs G attrs).all inertFnAttr = true := by
  induction attrs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 := hG a h.1
    simp only [expand_fn_attrs, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1 ih ⊢
    simp [List.all_append, h1, ih h.2]

theorem endo_pa (x : List param_attr × List (List param_attr)) : endo x = x := by
  rcases x with ⟨a, b⟩; simp [endo]
theorem endo_fa (x : List fn_attr) : endo x = x := by simp [endo]

theorem def_ok (D : MD) (G : GR) (C : CA) (hC : CalleesBare C) (p : Prog) (hG : GroupsInert p G)
    (fr calls callsD) (hc : CallsRel calls callsD) (hcs : calls.isSome = callsD.isSome)
    (d : definition typ (block typ × List (block typ))) (h : defOk p fr calls d = true) :
    defOkD fr callsD (lowerDef env D G C d) = true := by
  simp only [defOk] at h
  split at h
  · simp at h
  rename_i rt hrt
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hpa1, hpa2⟩, hat⟩, han⟩, hb0⟩, hbs⟩ := h
  have hrt' : rt = none → callsD.isSome = true := by
    rintro rfl; rw [← hcs]
    revert hrt
    split
    · split <;> simp
    · intro h
      cases calls with
      | some _ => rfl
      | none =>
        exfalso; revert h; unfold protoRet
        split <;> try simp
        split <;> try simp
        try (split <;> simp)
  rcases d with ⟨dc, args, b0, bs⟩
  simp only [lowerDef, resolve_definition, expand_declaration, cfg_of_definition, tfmap, defOkD,
    Bool.and_eq_true, List.all_eq_true, List.map_map, List.mem_map, List.mem_cons, endo_pa, endo_fa]
  refine ⟨⟨⟨⟨hpa1, hpa2⟩, ?_⟩, ?_⟩, ?_⟩
  · simpa [List.all_eq_true] using expand_inert p G hG _ (List.all_eq_true.2 hat)
  · rintro _ ⟨a, ha, rfl⟩; exact ann_ok env a (han a ha)
  · rintro _ ⟨b, hb, rfl⟩
    rcases hb with rfl | hb
    · exact block_ok env D G C hC fr calls callsD hc rt hrt' _ _ hb0
    · obtain ⟨b', hb', rfl⟩ := hb
      exact block_ok env D G C hC fr calls callsD hc rt hrt' _ _ (hbs b' hb')
end Env

/-! ## Assembly -/

theorem defs_mem (p : Prog) (d) : d ∈ defs p ↔ TLE_Definition d ∈ p := by
  induction p with
  | nil => simp [defs]
  | cons t q ih => cases t <;> simp_all [defs]

theorem defNames_eq (p : Prog) : defNames p = (defs p).map (·.df_prototype.dc_name) := by
  induction p with
  | nil => rfl
  | cons t q ih => cases t <;> simp_all [defNames, defs]

theorem defNamesD_lower (p : Prog) : defNamesD (lower p) = defNames p := by
  rw [defNamesD, lower_defs, List.map_map, defNames_eq]; rfl

theorem callees_of (p : Prog) (hp : p.all tleOk = true)
    (hd : ∀ d ∈ defs p, BareP d.df_prototype.dc_param_attrs) : CalleesBare (callee_attrs p) := by
  apply callees_bare
  intro t ht
  have := List.all_eq_true.1 hp t ht
  refine ⟨?_, ?_⟩
  · rintro d rfl; simp [tleOk] at this
  · rintro d rfl; exact hd d ((defs_mem p d).2 ht)

theorem bare_of_defOk (p : Prog) (fr calls d) (h : defOk p fr calls d = true) :
    BareP d.df_prototype.dc_param_attrs := by
  simp only [defOk] at h
  split at h
  · simp at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩, -⟩ := h
    exact ⟨List.isEmpty_iff.1 h1, h2⟩

theorem lower_fr (fr : Bool) (p : Prog) (calls : Option (List (function_id × typ)))
    (callsD : Option (List function_id)) (hc : CallsRel calls callsD)
    (hcs : calls.isSome = callsD.isSome) (hp : p.all tleOk = true)
    (hd : (defs p).all (defOk p fr calls) = true) :
    (lower p).m_definitions.all (defOkD fr callsD) = true := by
  rw [List.all_eq_true] at hd
  have hC := callees_of p hp (fun d hd' => bare_of_defOk p fr calls d (hd d hd'))
  rw [lower_defs, List.all_map, List.all_eq_true]
  intro d hd'
  exact def_ok _ _ _ _ hC p (groups_inert p) fr calls callsD hc hcs d (hd d hd')

theorem lower_f0fr (fr : Bool) (p : Prog) (h : f0fr? fr p = true) : f0frD? fr (lower p) = true := by
  simp only [f0fr?, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hp, hlen⟩, hmain⟩, hd⟩, hni⟩ := h
  simp only [f0frD?, Bool.and_eq_true, lower_globals p hp, lower_decls p hp, defNamesD_lower]
  refine ⟨⟨⟨⟨rfl, rfl⟩, ?_⟩, lower_fr fr p none none trivial rfl hp hd⟩, hni⟩
  match hn : defNames p, hlen, hmain with
  | [f], _, hm => simp [isMain] at hm; simp [hm]

theorem calls_rel (p : Prog) : CallsRel (some (defSigs p)) (some (defNamesD (lower p))) := by
  intro f hf
  rw [defNamesD_lower, defNames_eq]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
  have hm := List.mem_of_find?_eq_some hx
  have he := List.find?_some hx
  simp only [defSigs, List.mem_map] at hm
  obtain ⟨d, hd, rfl⟩ := hm
  simp only [beq_iff_eq] at he
  simp only [List.contains_iff_mem, List.mem_map]
  exact ⟨d, hd, he⟩

theorem lower_f1fr (fr : Bool) (p : Prog) (h : f1fr? fr p = true) : f1frD? fr (lower p) = true := by
  simp only [f1fr?, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hp, hmain⟩, hnd⟩, hd⟩, hni⟩ := h
  simp only [f1frD?, Bool.and_eq_true, lower_globals p hp, lower_decls p hp]
  refine ⟨⟨⟨⟨⟨rfl, rfl⟩, ?_⟩, ?_⟩, lower_fr fr p _ _ (calls_rel p) rfl hp hd⟩, ?_⟩
  · rw [defNamesD_lower]; exact hmain
  · rw [defNamesD_lower]; exact hnd
  · rw [defNamesD_lower]; exact hni

end Lower

open Lower in
/-- **Lemma (c), F0**, proved. -/
theorem lower_F0 : LowerF0 := fun p h => lower_f0fr false p h

open Lower in
/-- **Lemma (c), F1**, proved. -/
theorem lower_F1 : LowerF1 := fun p h => lower_f1fr false p h

open Lower in
/-- **Lemma (c), F0 with `freeze`**, proved. -/
theorem lower_F0fr : LowerF0fr := fun p h => lower_f0fr true p h

open Lower in
/-- **Lemma (c), F1 with `freeze`**, proved. -/
theorem lower_F1fr : LowerF1fr := fun p h => lower_f1fr true p h

end Equiv.Corr
