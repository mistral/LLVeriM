import Equiv.Sim.FreeSim4
import Equiv.Corr.FragmentF4
import Equiv.Corr.ExamplesHeap

/-!
# The `malloc`/`free` declarations are plain

`heapDecl_walk4_of` is `WalkLibF4.heapDecl_walk4`'s conclusion: every declaration passes
`heapDeclOk`; `malloc`'s and `free`'s have `EnvPlain` function attributes and no parameter
attribute; and `free`'s is not `nofree`.

**From `CorrWith` and `InF4D`:**
* `heapDeclOk`: `DeclRel`'s last conjunct;
* `EnvPlain`: `DeclRel`'s `FnAttrRel` at an all-inert Vellvm list (`declOkD`), by
  `FreeSim4.declRel_env_plain`;
* no parameter attribute: `declOkD` admits only `immarg`, which `PAttrRel` relates to nothing
  (`pAttr?` has no `immarg` arm: the elaborator drops it), so `DeclRel`'s `ParamsAttrRel` forces
  every Vellvm list to be empty and every record to be `{}` (`paramAttrs_empty`).

**`free` is not `nofree`:** `declOkD`'s last clause (
`FragX.declOk` and `declOkD` exclude a `free` declaration that carries `nofree`, directly or through
a group; `LowerF4.decl_ok4` carries it through `groups_noNofree`). `inertFnAttr` alone admits
`nofree`, and a `nofree` `free` is LLVM2Lean UB on a block older than the call (D-0023), which
Vellvm ignores. Cost: no `free` declaration of the repository's `.ll` files (338) carries `nofree`,
directly or through a group, and the program generator emits no `nofree`.

Rule 6: `lib_double_free.ll` (`ExamplesHeap.dfreeV`) is in F4 (`inF4D_dfree`); its variant with a
`nofree` `free` declaration (`dfreeNofreeV`) is not (`not_inF4D_dfreeNofree`), and is out only
by this clause (`declOkD_dfreeNofree_rest`).
-/

namespace Equiv.Sim.HeapDeclF4

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Equiv.Corr (CorrWith FnWit InF4D InF4L DeclRel keptDecls Forall2 declOkD)
open Equiv.FragX (notNofree)

set_option autoImplicit false

theorem forall2_mem_right {α β} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Forall2 R as bs) {b : β} (hb : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hr⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- `InF4D`'s declaration clause. -/
theorem declOkD_of_inF4D {q : mcfg dtyp} {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) : ∀ d ∈ q.m_declarations, declOkD d = true := by
  unfold Equiv.Corr.f4frD? at hD
  simp only [Bool.and_eq_true] at hD
  exact List.all_eq_true.1 hD.1.1.1.1.2

/-- A declaration of `m` is related to a declaration of `q` that passes `declOkD`. -/
theorem declRel_of_mem {ws : List FnWit} {q : mcfg dtyp} {m : LLVM2Lean.IR.Module}
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) {d : LLVM2Lean.IR.DeclId} {dc : LLVM2Lean.IR.Decl}
    (h : m.decls[d]? = some dc) :
    ∃ vd ∈ q.m_declarations, DeclRel vd dc ∧ declOkD vd = true := by
  have hm : dc ∈ m.decls.toList := by
    rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? h
  obtain ⟨vd, hvd, hr⟩ := forall2_mem_right hC.2.2.2.2.2.1 hm
  have hvd' : vd ∈ q.m_declarations := (List.mem_filter.1 hvd).1
  exact ⟨vd, hvd', hr, declOkD_of_inF4D hD vd hvd'⟩

/-- An `immarg`-only list relates to a record only when it is empty (`pAttr?` drops `immarg`). -/
theorem pAttrRel_immarg {t : LLVM2Lean.IR.Ty} {l : List param_attr} {a : LLVM2Lean.IR.ParamAttrs}
    (h : Equiv.Corr.PAttrRel t l a) (hl : l.all Equiv.Corr.immargD = true) : a = {} := by
  cases l with
  | nil => exact Equiv.Corr.PAttrRel.nil_eq h
  | cons x l =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    cases x <;> simp [Equiv.Corr.immargD] at hl
    simp [Equiv.Corr.PAttrRel, Equiv.Corr.pAttrs?, Equiv.Corr.pAttr?] at h

/-- **No parameter attribute** on a declaration related to a `declOkD` one. -/
theorem paramAttrs_empty {vd : declaration dtyp} {dc : LLVM2Lean.IR.Decl} (hr : DeclRel vd dc)
    (hok : declOkD vd = true) : ∀ a ∈ dc.paramAttrs, a = {} := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨hall, -, hlen⟩ := hr.2.2.1
  have hit : i < dc.ty.params.length := Nat.lt_of_lt_of_le hi hlen
  have hP := hall i (dc.ty.params[i]) (List.getElem?_eq_getElem hit)
  have hg : dc.paramAttrs.getD i {} = dc.paramAttrs[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hg] at hP
  apply pAttrRel_immarg hP
  simp only [declOkD, Bool.and_eq_true] at hok
  have h2 := List.all_eq_true.1 hok.1.1.1.2
  rw [List.getD_eq_getElem?_getD]
  cases hg : vd.dc_param_attrs.2[i]? with
  | none => rfl
  | some l => exact h2 l (List.mem_of_getElem? hg)

/-- A raw attribute other than `nofree`. -/
def rawNotNofree : LLVM2Lean.Frontend.Raw.Attr → Prop
  | .enum n => n ≠ "nofree"
  | _ => True

/-- One inert raw attribute other than `nofree` keeps `nofree` off. -/
theorem apply_nofree {b c : LLVM2Lean.IR.FnAttrs} (hb : b.nofree = false)
    {r : LLVM2Lean.Frontend.Raw.Attr} (hr : Equiv.Corr.inertRaw r = true)
    (hn : rawNotNofree r)
    (h : LLVM2Lean.Frontend.Elab.applyFnAttr .env b r = .ok c) : c.nofree = false := by
  cases r with
  | enum s =>
    simp only [Equiv.Corr.inertRaw, List.contains_iff_mem, List.mem_cons, List.mem_nil_iff,
      or_false] at hr
    simp only [rawNotNofree] at hn
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hn
      | (simp [LLVM2Lean.Frontend.Elab.applyFnAttr, LLVM2Lean.Frontend.Elab.fnAttrsDropped, pure,
          Except.pure] at h; subst h; simpa using hb)
  | uwtable o =>
    simp [LLVM2Lean.Frontend.Elab.applyFnAttr, pure, Except.pure] at h; subst h; exact hb
  | str k v =>
    unfold LLVM2Lean.Frontend.Elab.applyFnAttr at h
    split at h <;> simp_all [pure, Except.pure] <;> (try split at h) <;> (try simp_all) <;>
      (try subst h) <;> simp_all
  | _ => simp [Equiv.Corr.inertRaw] at hr

theorem fold_nofree : ∀ (rs : List LLVM2Lean.Frontend.Raw.Attr) {b c : LLVM2Lean.IR.FnAttrs},
    b.nofree = false → (∀ r ∈ rs, Equiv.Corr.inertRaw r = true ∧ rawNotNofree r) →
    rs.foldlM (LLVM2Lean.Frontend.Elab.applyFnAttr .env) b = .ok c → c.nofree = false
  | [], b, c, hb, _, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; exact h ▸ hb
  | r :: rs, b, c, hb, hr, h => by
    rw [List.foldlM_cons] at h
    cases h1 : LLVM2Lean.Frontend.Elab.applyFnAttr .env b r with
    | error e => rw [h1] at h; cases h
    | ok b' =>
      rw [h1] at h
      exact fold_nofree rs (apply_nofree hb (hr r List.mem_cons_self).1 (hr r List.mem_cons_self).2 h1)
        (fun r' h' => hr r' (List.mem_cons_of_mem _ h')) h

theorem fnRaw_not_nofree (f : fn_attr) (hf : Equiv.Fragment.inertFnAttr f = true)
    (hn : notNofree f = true) {r : LLVM2Lean.Frontend.Raw.Attr}
    (h : Equiv.Corr.fnRaw? false f = some r) : rawNotNofree r := by
  cases f <;> simp [Equiv.Fragment.inertFnAttr, notNofree] at hf hn <;>
    simp [Equiv.Corr.fnRaw?, Equiv.Corr.fnEnumName] at h <;>
    first
    | (subst h; simp [rawNotNofree])
    | (obtain ⟨-, rfl⟩ := h; trivial)

theorem mapM_not_nofree : ∀ (l : List fn_attr) {rs : List LLVM2Lean.Frontend.Raw.Attr},
    l.all Equiv.Fragment.inertFnAttr = true → l.all notNofree = true →
    l.mapM (Equiv.Corr.fnRaw? false) = some rs →
    ∀ r ∈ rs, Equiv.Corr.inertRaw r = true ∧ rawNotNofree r
  | [], rs, _, _, h => by simp at h; subst h; simp
  | f :: l, rs, hl, hn, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hl hn
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases h1 : Equiv.Corr.fnRaw? false f with
    | none => simp [h1] at h
    | some r =>
      cases h2 : l.mapM (Equiv.Corr.fnRaw? false) with
      | none => simp [h1, h2] at h
      | some rs' =>
        simp [h1, h2, pure] at h; subst h
        have hi := Equiv.Corr.mapM_inert [f] (rs := [r]) (by simpa using hl.1) (by simp [h1, pure])
        simp only [List.all_cons, List.all_nil, Bool.and_true] at hi
        intro r' hr'
        rcases List.mem_cons.1 hr' with rfl | hr'
        · exact ⟨hi, fnRaw_not_nofree f hl.1 hn.1 h1⟩
        · exact mapM_not_nofree l hl.2 hn.2 h2 r' hr'

/-- `DeclRel` at an inert Vellvm list without `nofree`: the declaration is not `nofree`. -/
theorem declRel_not_nofree {vd : declaration dtyp} {dc : LLVM2Lean.IR.Decl} (h : DeclRel vd dc)
    (hl : vd.dc_attrs.all Equiv.Fragment.inertFnAttr = true) (hn : vd.dc_attrs.all notNofree = true) :
    dc.attrs.nofree = false := by
  have hF := h.2.2.2.1
  unfold Equiv.Corr.FnAttrRel Equiv.Corr.fnAttrs? at hF
  rw [Equiv.Sim.FreeSim4.mapM_decl_of_inert _ hl] at hF
  cases hm : vd.dc_attrs.mapM (Equiv.Corr.fnRaw? false) with
  | none => rw [hm] at hF; cases hF
  | some rs =>
    rw [hm] at hF
    simp only [Bool.and_eq_true] at hF
    cases he : LLVM2Lean.Frontend.Elab.elabFnAttrs .env rs with
    | error e => rw [he] at hF; simp at hF
    | ok b =>
      rw [he] at hF
      have ha : dc.attrs = Equiv.Corr.declFix rs b := of_decide_eq_true hF.2
      rw [ha]
      show b.nofree = false
      exact fold_nofree rs (b := {}) rfl (mapM_not_nofree _ hl hn hm) he

theorem name_of_builtin {dc : LLVM2Lean.IR.Decl} {f : LLVM2Lean.IR.Libc.Fn}
    (h : dc.builtin? = some f) : LLVM2Lean.IR.Libc.Fn.ofName? dc.name = some f := by
  unfold LLVM2Lean.IR.Decl.builtin? at h
  exact (Option.filter_eq_some_iff.1 h).1

theorem name_free {dc : LLVM2Lean.IR.Decl} (h : dc.builtin? = some .free) : dc.name = "free" := by
  have h1 := name_of_builtin h
  unfold LLVM2Lean.IR.Libc.Fn.ofName? at h1
  split at h1 <;> first | assumption | (simp at h1) | (split at h1 <;> simp at h1)

/-- `name_free` at `malloc`. -/
theorem name_malloc {dc : LLVM2Lean.IR.Decl} (h : dc.builtin? = some .malloc) :
    dc.name = "malloc" := by
  have h1 := name_of_builtin h
  unfold LLVM2Lean.IR.Libc.Fn.ofName? at h1
  split at h1 <;> first | assumption | (simp at h1) | (split at h1 <;> simp at h1)

/-- **`WalkLibF4.heapDecl_walk4`'s conclusion**, from `CorrWith` and `InF4D`. -/
theorem heapDecl_walk4_of (q : mcfg dtyp) (ws : List FnWit) (m : LLVM2Lean.IR.Module)
    (hC : CorrWith ws q m) {fr : Bool} (hD : Equiv.Corr.f4frD? fr q = true) :
    (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      Equiv.Corr.heapDeclOk dc = true) ∧
    (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) ∧
    (∀ (d : LLVM2Lean.IR.DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc →
      dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧
        ∀ a ∈ dc.paramAttrs, a = {}) := by
  have inert : ∀ vd, declOkD vd = true → vd.dc_attrs.all Equiv.Fragment.inertFnAttr = true := by
    intro vd h; simp only [declOkD, Bool.and_eq_true] at h; exact h.1.1.2
  refine ⟨?_, ?_, ?_⟩
  · intro d dc h
    obtain ⟨vd, -, hr, -⟩ := declRel_of_mem hC hD h
    exact hr.2.2.2.2.2.2
  · intro d dc h _
    obtain ⟨vd, -, hr, hok⟩ := declRel_of_mem hC hD h
    exact ⟨Equiv.Sim.FreeSim4.declRel_env_plain hr (inert vd hok), paramAttrs_empty hr hok⟩
  · intro d dc h hb
    obtain ⟨vd, hvd, hr, hok⟩ := declRel_of_mem hC hD h
    refine ⟨Equiv.Sim.FreeSim4.declRel_env_plain hr (inert vd hok), ?_, paramAttrs_empty hr hok⟩
    apply declRel_not_nofree hr (inert vd hok)
    simp only [declOkD, Bool.and_eq_true] at hok
    have hn : vd.dc_name = Equiv.FragX.nm "free" := by rw [hr.1, name_free hb]; rfl
    simpa [hn] using hok.2

/-! ## Rule 6 -/

theorem inF4D_dfree : InF4D Equiv.Corr.ExamplesHeap.dfreeV := by decide +kernel

/-- `lib_double_free.ll` with `free` declared `nofree`. -/
def dfreeNofreeV : mcfg dtyp :=
  let q := Equiv.Corr.ExamplesHeap.dfreeV
  { q with m_declarations := q.m_declarations.map fun d =>
      if d.dc_name == Name (string.ofString "free") then { d with dc_attrs := FNATTR_Nofree :: d.dc_attrs }
      else d }

theorem not_inF4D_dfreeNofree : ¬ InF4D dfreeNofreeV := by decide +kernel

/-- `dfreeNofreeV` is out of F4 by the `nofree` clause only: every declaration passes `declOkD`
without it. -/
theorem declOkD_dfreeNofree_rest : dfreeNofreeV.m_declarations.all (fun d =>
    (Equiv.FragX.libDecls.map (·.1)).contains d.dc_name
    && d.dc_param_attrs.1.isEmpty
    && d.dc_param_attrs.2.all (fun as => as.all Equiv.Corr.immargD)
    && d.dc_attrs.all Equiv.Fragment.inertFnAttr && d.dc_annotations.all Equiv.Corr.defAnnOkD) = true := by
  decide +kernel

end Equiv.Sim.HeapDeclF4
