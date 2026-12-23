import Equiv.Whole.RelF6
import Equiv.Corr.FactsF6
import Equiv.Corr.FragmentF4
import Equiv.Whole.CallGlue

/-!
# No definition of LLVM2Lean's module is `nofree`

`funcs_not_nofree_of_noNofreeDef`: under `CorrWith ws (lower p) m` and F6's fragment clause
`FragX.noNofreeDef p` (no definition of `p` carries `nofree`, directly or through an attribute
group, D-0023), every function of `m` has `attrs.nofree = false`. This is the antecedent of
`RelF6.NofreeDefs m s`, the second conjunct of `RelF6.ActsF6`, which the free case of
`OtherIntrStepF6` needs.

Route:
* a function of `m` at index `g` is `FuncRel`-related to the definition of `lower p` at `g`
  (`CorrWith`'s `Forall3`, `CallGlue.Forall3.get`), so `DefAttrRel d.dc_attrs fn.attrs`
  (`FuncRel.attrs`);
* that definition is the lowering of some `d0 ∈ defs p` (`FactsF6.lower_def_mem`), whose attributes
  are `expand_fn_attrs (attribute_groups p) d0.dc_attrs`, free of `nofree` by
  `LowerF4.expand_noNofree` and `LowerF4.groups_noNofree` (`lower_defs_notNofree`);
* `DefAttrRel` makes `fn.attrs` `defFix` of the elaborator's fold at the `checked` site, which
  sets `nofree` only on the raw attribute `.enum "nofree"` (`apply_nofree`, `fold_nofree`), and
  `fnRaw? false` gives `.enum "nofree"` only for `FNATTR_Nofree` (`fnRaw_ne_nofree`)
  (`defAttrRel_not_nofree`).

Unlike `HeapDeclF4.apply_nofree` (site `env`, inert raw attributes only), `apply_nofree` here holds
at every site and for every raw attribute other than `.enum "nofree"`, so no inertness premise is
needed.
-/

namespace Equiv.Whole.NofreeDefsF6

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Corr (CorrWith FuncRel FnWit)
open Equiv.FragX (notNofree noNofreeAttr noNofreeDef)
open Equiv.Fragment (Prog)

set_option autoImplicit false

/-- A guarded `pure` that succeeds returns its value. -/
theorem bind_ok {α : Type} {g : Except String Unit} {x : α} {c : α}
    (h : (g >>= fun _ => pure x) = Except.ok c) : c = x := by
  cases g <;> simp_all [bind, Except.bind, pure, Except.pure]

/-- One raw attribute other than `.enum "nofree"` keeps `nofree` off, at every site. -/
theorem apply_nofree {site : LLVM2Lean.Frontend.Elab.AttrSite} {b c : LLVM2Lean.IR.FnAttrs}
    (hb : b.nofree = false) {r : LLVM2Lean.Frontend.Raw.Attr} (hn : r ≠ .enum "nofree")
    (h : LLVM2Lean.Frontend.Elab.applyFnAttr site b r = .ok c) : c.nofree = false := by
  unfold LLVM2Lean.Frontend.Elab.applyFnAttr at h
  split at h
  · rename_i n
    split at h <;>
      first
      | exact absurd rfl hn
      | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; exact hb)
      | (have h' := bind_ok h; subst h'; split <;> exact hb)
      | (split at h <;> simp_all [pure, Except.pure, LLVM2Lean.Frontend.Elab.rejectAttr, throw,
          throwThe, MonadExceptOf.throw])
  all_goals first
    | (have h' := bind_ok h; subst h'; first | exact hb | (split <;> exact hb))
    | (simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; first | exact hb | (split <;> exact hb))
    | (simp [LLVM2Lean.Frontend.Elab.rejectAttr, throw, throwThe, MonadExceptOf.throw] at h)

/-- The elaborator's fold over raw attributes other than `.enum "nofree"` keeps `nofree` off. -/
theorem fold_nofree {site : LLVM2Lean.Frontend.Elab.AttrSite} :
    ∀ (rs : List LLVM2Lean.Frontend.Raw.Attr) {b c : LLVM2Lean.IR.FnAttrs},
    b.nofree = false → (∀ r ∈ rs, r ≠ .enum "nofree") →
    rs.foldlM (LLVM2Lean.Frontend.Elab.applyFnAttr site) b = .ok c → c.nofree = false
  | [], b, c, hb, _, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; exact h ▸ hb
  | r :: rs, b, c, hb, hr, h => by
    rw [List.foldlM_cons] at h
    cases h1 : LLVM2Lean.Frontend.Elab.applyFnAttr site b r with
    | error e => rw [h1] at h; cases h
    | ok b' =>
      rw [h1] at h
      exact fold_nofree rs (apply_nofree hb (hr r List.mem_cons_self) h1)
        (fun r' h' => hr r' (List.mem_cons_of_mem _ h')) h

/-- `fnRaw? false` gives `.enum "nofree"` only for `FNATTR_Nofree`. -/
theorem fnRaw_ne_nofree (f : fn_attr) (hn : notNofree f = true) {r : LLVM2Lean.Frontend.Raw.Attr}
    (h : Equiv.Corr.fnRaw? false f = some r) : r ≠ .enum "nofree" := by
  rintro rfl
  cases f <;> simp [notNofree] at hn <;>
    simp [Equiv.Corr.fnRaw?, Equiv.Corr.fnEnumName, Equiv.Corr.memRaw?] at h <;>
    first
    | (split at h <;> simp at h)
    | (obtain ⟨h1, h2⟩ := h; rw [h2] at h1; simp [Equiv.Corr.unknownFnNames] at h1)

/-- Every result of a successful `mapM` comes from an element of the list. -/
theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {rs : List β}, l.mapM f = some rs → ∀ r ∈ rs, ∃ a ∈ l, f a = some r
  | [], rs, h, r, hr => by simp at h; subst h; cases hr
  | a :: l, rs, h, r, hr => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases h1 : f a with
    | none => simp [h1] at h
    | some b =>
      cases h2 : l.mapM f with
      | none => simp [h1, h2] at h
      | some rs' =>
        simp [h1, h2, pure] at h; subst h
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨a, List.mem_cons_self, h1⟩
        · obtain ⟨a', ha', h'⟩ := mapM_mem h2 r hr
          exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

/-- A definition's record related to a list without `nofree` is not `nofree`. -/
theorem defAttrRel_not_nofree {l : List fn_attr} {a : LLVM2Lean.IR.FnAttrs}
    (h : Equiv.Corr.DefAttrRel l a) (hn : l.all notNofree = true) : a.nofree = false := by
  unfold Equiv.Corr.DefAttrRel Equiv.Corr.defAttrs? at h
  cases hm : l.mapM (Equiv.Corr.fnRaw? false) with
  | none => rw [hm] at h; cases h
  | some rs =>
    rw [hm] at h
    simp only [Bool.and_eq_true] at h
    cases he : LLVM2Lean.Frontend.Elab.elabFnAttrs .checked rs with
    | error e => rw [he] at h; simp at h
    | ok b =>
      rw [he] at h
      have ha : a = Equiv.Corr.defFix rs a.noInfer b := of_decide_eq_true h.2
      rw [ha]
      show b.nofree = false
      refine fold_nofree rs (b := {}) rfl ?_ he
      intro r hr
      obtain ⟨f, hf, hfr⟩ := mapM_mem hm r hr
      exact fnRaw_ne_nofree f (List.all_eq_true.1 hn f hf) hfr

/-- The attributes of a lowered definition of `p` are `nofree`-free when `noNofreeDef p` holds. -/
theorem lower_defs_notNofree {p : Prog} (hn : noNofreeDef p = true) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions) : d.df_prototype.dc_attrs.all notNofree = true := by
  obtain ⟨d0, hd0, rfl⟩ := Equiv.Corr.FactsF6.lower_def_mem hd
  have h0 := List.all_eq_true.1 hn d0 hd0
  have := Equiv.Corr.LowerF4.expand_noNofree p _ (Equiv.Corr.LowerF4.groups_noNofree p) _ h0
  simpa [Equiv.Corr.Lower.lowerDef, Vellvm.Syntax.Traversal.tfmap,
    Vellvm.Syntax.ModuleRefs.resolve_definition, Vellvm.Syntax.ModuleRefs.expand_declaration,
    Equiv.Corr.Lower.endo_fa] using this

/-- **No definition of `m` is `nofree`** when `p` has no `nofree` definition (`noNofreeDef`, F6's
fragment clause): the antecedent of `RelF6.NofreeDefs`. -/
theorem funcs_not_nofree_of_noNofreeDef {ws : List FnWit} {p : Prog} {m : LLVM2Lean.IR.Module}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) (hn : noNofreeDef p = true) :
    ∀ (g : LLVM2Lean.IR.FnId) (fn : LLVM2Lean.IR.Func), m.funcs[g]? = some fn → fn.attrs.nofree = false := by
  intro g fn hg
  have hg' : m.funcs.toList[g]? = some fn := by simpa using hg
  obtain ⟨d, w, hd, -, hF⟩ := Equiv.Whole.CallGlue.Forall3.get hC.funcs hg'
  exact defAttrRel_not_nofree hF.attrs (lower_defs_notNofree hn (List.mem_of_getElem? hd))

end Equiv.Whole.NofreeDefsF6
