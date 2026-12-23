import Equiv.Corr.Sound
import Equiv.Fragment
/-!
# Inert attributes on definitions

`FuncRel` relates a definition's function attributes by `DefAttrRel` (`Corr/FnAttrs.lean`).
`DefAttrRel.inert` (and `FuncRel.attrs_inert`): when every Vellvm attribute is inert
(`Equiv.Fragment.inertFnAttr`, the fragments' condition), the related LLVM2Lean record sets at most
`nounwind`, `nofree`, `nosync`, `noInfer` and `optnone` (`inertAttrsL`), so `noreturn`, `norecurse`,
`speculatable` and `mem` keep their defaults (`inertAttrsL.noreturn`, …), which is what the F0-F2
entry and return proofs read. The proof runs LLVM2Lean's own fold (`Elab.applyFnAttr .checked`) on
each raw attribute an inert Vellvm attribute can be (`inertRaw_of`).
-/

namespace Equiv.Corr
open LLVM2Lean.Frontend

/-- **LLVM2Lean's inert function attributes**: a record with only `nounwind`, `nofree`, `nosync`,
`noInfer` and `optnone` set. At v0.3.1 the front end records `optnone` (`FnAttrs.optnone`,
`IR/Syntax/Ast.lean:595-599`, set at `Frontend/Elab/Func.lean:1891`); only `Module.allOptnone`
(`IR/Syntax/Ast.lean:1013`) reads it, which the semantics uses for `inttoptr` exposure
(`IR/Sem/Resolve.lean:210-214`), outside F0-F5. -/
def inertAttrsL (a : LLVM2Lean.IR.FnAttrs) : Bool :=
  decide (a = { nounwind := a.nounwind, nofree := a.nofree, nosync := a.nosync,
                noInfer := a.noInfer, optnone := a.optnone })

def inertRaw : Raw.Attr → Bool
  | .enum n => ["noinline", "optnone", "nounwind", "ssp", "sspstrong", "sspreq", "nofree",
      "nosync"].contains n
  | .uwtable _ => true
  | .str _ _ => true
  | _ => false

theorem inertRaw_of (f : Vellvm.Syntax.LLVMAst.fn_attr) (hf : Equiv.Fragment.inertFnAttr f = true) {r}
    (h : fnRaw? false f = some r) : inertRaw r = true := by
  cases f <;> simp [Equiv.Fragment.inertFnAttr] at hf <;>
    simp [fnRaw?, fnEnumName] at h <;> (try split at h) <;> simp_all [inertRaw] <;>
    (try (obtain ⟨-, rfl⟩ := h; rfl)) <;> (try (subst h; rfl))

theorem inertAttrsL_iff (a : LLVM2Lean.IR.FnAttrs) :
    inertAttrsL a = true ↔ ∃ x y z n o : Bool,
      a = { nounwind := x, nofree := y, nosync := z, noInfer := n, optnone := o } := by
  unfold inertAttrsL
  constructor
  · intro h; exact ⟨_, _, _, _, _, of_decide_eq_true h⟩
  · rintro ⟨x, y, z, n, o, rfl⟩; simp

/-- The shape of an inert record. -/
def InertShape (a : LLVM2Lean.IR.FnAttrs) : Prop :=
  ∃ x y z n o : Bool, a = { nounwind := x, nofree := y, nosync := z, noInfer := n, optnone := o }

theorem apply_inert {b c : LLVM2Lean.IR.FnAttrs} (hb : InertShape b) {r : Raw.Attr}
    (hr : inertRaw r = true) (h : Elab.applyFnAttr .checked b r = .ok c) : InertShape c := by
  obtain ⟨x, y, z, n, o, rfl⟩ := hb
  cases r with
  | enum s =>
    simp only [inertRaw, List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Elab.applyFnAttr, Elab.fnAttrsDropped, pure, Except.pure] at h <;> subst h <;>
      exact ⟨_, _, _, _, _, rfl⟩
  | uwtable o =>
    simp [Elab.applyFnAttr, pure, Except.pure] at h; subst h; exact ⟨_, _, _, _, _, rfl⟩
  | str k v =>
    unfold Elab.applyFnAttr at h
    split at h <;> simp_all [pure, Except.pure] <;> subst h <;> exact ⟨_, _, _, _, _, rfl⟩
  | _ => simp [inertRaw] at hr

theorem fold_inert : ∀ (rs : List Raw.Attr) {b c : LLVM2Lean.IR.FnAttrs}, InertShape b →
    rs.all inertRaw = true → rs.foldlM (Elab.applyFnAttr .checked) b = .ok c → InertShape c
  | [], b, c, hb, _, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; exact h ▸ hb
  | r :: rs, b, c, hb, hr, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hr
    rw [List.foldlM_cons] at h
    cases h1 : Elab.applyFnAttr .checked b r with
    | error e => rw [h1] at h; cases h
    | ok b' =>
      rw [h1] at h
      exact fold_inert rs (apply_inert hb hr.1 h1) hr.2 h

theorem mapM_inert : ∀ (l : List Vellvm.Syntax.LLVMAst.fn_attr) {rs : List Raw.Attr},
    l.all Equiv.Fragment.inertFnAttr = true → l.mapM (fnRaw? false) = some rs → rs.all inertRaw = true
  | [], rs, _, h => by simp at h; subst h; rfl
  | f :: l, rs, hl, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases h1 : fnRaw? false f with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h
      cases h2 : l.mapM (fnRaw? false) with
      | none => rw [h2] at h; cases h
      | some rs' =>
        rw [h2] at h
        simp only [pure, Option.some.injEq] at h; subst h
        simp only [List.all_cons, Bool.and_eq_true]
        exact ⟨inertRaw_of f hl.1 h1, mapM_inert l hl.2 h2⟩

/-- **Inert attributes on a definition**: the record related to a list of inert
attributes (`inertFnAttr`, the fragments' condition) sets only `nounwind`, `nofree`, `nosync` and
`noInfer`, so `noreturn`, `norecurse`, `speculatable` and `mem` keep their defaults. -/
theorem DefAttrRel.inert {l : List Vellvm.Syntax.LLVMAst.fn_attr} {a : LLVM2Lean.IR.FnAttrs}
    (h : DefAttrRel l a) (hl : l.all Equiv.Fragment.inertFnAttr = true) : inertAttrsL a = true := by
  unfold DefAttrRel defAttrs? at h
  cases hm : l.mapM (fnRaw? false) with
  | none => rw [hm] at h; cases h
  | some rs =>
    rw [hm] at h
    simp only [Bool.and_eq_true] at h
    cases he : Elab.elabFnAttrs .checked rs with
    | error e => rw [he] at h; simp at h
    | ok b =>
      rw [he] at h
      have ha : a = defFix rs a.noInfer b := of_decide_eq_true h.2
      have hb := fold_inert rs (b := {}) ⟨false, false, false, false, false, rfl⟩ (mapM_inert l hl hm) he
      obtain ⟨x, y, z, n, o, rfl⟩ := hb
      rw [ha, inertAttrsL_iff]
      exact ⟨_, _, _, _, _, rfl⟩

theorem FuncRel.attrs_inert {m w d fn} (h : FuncRel m w d fn)
    (hl : d.df_prototype.dc_attrs.all Equiv.Fragment.inertFnAttr = true) : inertAttrsL fn.attrs = true :=
  h.attrs.inert hl

theorem inertAttrsL.noreturn {a : LLVM2Lean.IR.FnAttrs} (h : inertAttrsL a = true) : a.noreturn = false := by
  obtain ⟨x, y, z, n, o, rfl⟩ := (inertAttrsL_iff a).1 h; rfl

theorem inertAttrsL.norecurse {a : LLVM2Lean.IR.FnAttrs} (h : inertAttrsL a = true) : a.norecurse = false := by
  obtain ⟨x, y, z, n, o, rfl⟩ := (inertAttrsL_iff a).1 h; rfl

theorem inertAttrsL.speculatable {a : LLVM2Lean.IR.FnAttrs} (h : inertAttrsL a = true) :
    a.speculatable = false := by
  obtain ⟨x, y, z, n, o, rfl⟩ := (inertAttrsL_iff a).1 h; rfl

theorem inertAttrsL.mem {a : LLVM2Lean.IR.FnAttrs} (h : inertAttrsL a = true) : a.mem = {} := by
  obtain ⟨x, y, z, n, o, rfl⟩ := (inertAttrsL_iff a).1 h; rfl

/-- The speculatable bit of an inert record met with the empty site attributes (the entry's
`entryOK` premise). -/
theorem inertAttrsL.meet_speculatable {a : LLVM2Lean.IR.FnAttrs} (h : inertAttrsL a = true) :
    (a.meet {}).speculatable = false := by
  obtain ⟨x, y, z, n, o, rfl⟩ := (inertAttrsL_iff a).1 h; rfl

end Equiv.Corr
