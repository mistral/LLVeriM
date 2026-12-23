import Equiv.Corr.Defs
import Equiv.Ops.Agg
import Vellvm.Semantics.Attributes

/-!
# Corr obligations as theorems

* `idxRel_of_lit`: the index premise of `ExpInstRel.extractValue`/`.insertValue`
  (`idxs.map litInt = is.map Int.ofNat`) is `Equiv.Ops.IdxRel` on `denote_int_syntax`.
* `shapeOk_of_check`: in a module that passes LLVM2Lean's checker (`m.check`, required by `CorrWith`),
  every instruction of every block passes `Inst.shapeOk`.
* `cast_lanes_of_check`, `select_cond_of_check`: from that, a vector conversion of `Corr`
  (`convTr`: `trunc`/`zext`/`sext`) keeps the lane count, and a `select` condition is `i1` or has
  the arms' lane count.
-/

namespace Equiv.Corr

theorem idxRel_of_lit {idxs : List Vellvm.Syntax.LLVMAst.int_syntax} {is : List Nat}
    (h : idxs.map litInt = is.map Int.ofNat) :
    Equiv.Ops.IdxRel (idxs.map Vellvm.Semantics.Attributes.denote_int_syntax) is := by
  unfold Equiv.Ops.IdxRel
  rw [List.map_map]
  exact h

theorem shapeOk_of_wfList {m : LLVM2Lean.IR.Module} :
    ∀ {Γ : LLVM2Lean.IR.Ctx} {k : Nat} {is : List LLVM2Lean.IR.Inst},
      LLVM2Lean.IR.Inst.wfList m Γ k is = .ok () → ∀ i ∈ is, i.shapeOk m = .ok ()
  | _, _, [], _, _, hi => by simp at hi
  | Γ, k, j :: js, h, i, hi => by
    simp only [LLVM2Lean.IR.Inst.wfList, FVM.FrontendKit.Check.bind_eq_ok,
      FVM.FrontendKit.Check.at_eq_ok] at h
    rcases List.mem_cons.1 hi with rfl | hi
    · have := h.1
      simp only [LLVM2Lean.IR.Inst.wf, FVM.FrontendKit.Check.bind_eq_ok] at this
      exact this.2
    · exact shapeOk_of_wfList h.2 i hi

theorem mem_zipIdx_of_mem {α : Type} {l : List α} {x : α} (h : x ∈ l) : ∃ k, (x, k) ∈ l.zipIdx := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨k, by simp [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hk]⟩

theorem shapeOk_of_check {m : LLVM2Lean.IR.Module} (hm : m.check = true)
    {fn : LLVM2Lean.IR.Func} (hf : fn ∈ m.funcs.toList) {b : LLVM2Lean.IR.Block}
    (hb : b ∈ fn.blocks.toList) {i : LLVM2Lean.IR.Inst} (hi : i ∈ b.insts) :
    i.shapeOk m = .ok () := by
  rw [LLVM2Lean.IR.Module.check_iff] at hm
  simp only [LLVM2Lean.IR.Module.wf, FVM.FrontendKit.Check.bind_eq_ok,
    FVM.FrontendKit.Check.allOk_eq_ok, FVM.FrontendKit.Check.at_eq_ok] at hm
  obtain ⟨kf, hkf⟩ := mem_zipIdx_of_mem hf
  have hfw := hm.2.2.1 (fn, kf) hkf
  simp only [LLVM2Lean.IR.Func.wf, FVM.FrontendKit.Check.bind_eq_ok,
    FVM.FrontendKit.Check.allOk_eq_ok, FVM.FrontendKit.Check.at_eq_ok] at hfw
  obtain ⟨kb, hkb⟩ := mem_zipIdx_of_mem hb
  have hbw := hfw.2.2.2.2 (b, kb) hkb
  simp only [LLVM2Lean.IR.Block.wf, FVM.FrontendKit.Check.bind_eq_ok] at hbw
  exact shapeOk_of_wfList hbw.2.2.2.1 i hi

/-- A vector conversion other than `bitcast` (`Corr`'s `convTr` gives `trunc`, `zext`, `sext`) keeps the
lane count, in a checked module (`CastOp.ok`, `IR/Syntax/Wf.lean:173-176`). -/
theorem cast_lanes_of_shapeOk {m : LLVM2Lean.IR.Module} {op : LLVM2Lean.IR.CastOp}
    {fl : LLVM2Lean.IR.CastFlags} {n k : Nat} {a b : LLVM2Lean.IR.Ty} {x : LLVM2Lean.IR.Opd}
    (hop : op ≠ .bitcast) (h : (LLVM2Lean.IR.Inst.cast op fl (.vec n a) (.vec k b) x).shapeOk m = .ok ()) :
    n = k := by
  cases op <;> simp_all [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.CastOp.ok]

/-- A `select` condition is `i1` or the arms' `boolLike` type (same lane count), in a checked
module (`Wf.lean:513`). -/
theorem select_cond_of_shapeOk {m : LLVM2Lean.IR.Module} {ct t : LLVM2Lean.IR.Ty}
    {c a b : LLVM2Lean.IR.Opd} (h : (LLVM2Lean.IR.Inst.select ct t c a b).shapeOk m = .ok ()) :
    ct = .int 1 ∨ ct = t.boolLike := by
  simp_all [LLVM2Lean.IR.Inst.shapeOk]

/-- `gepTr` is a bijection between Vellvm's and LLVM2Lean's `getelementptr` flags (for P3b's
`Ops/Mem.lean` gep lemma, which states the flags as `mk_gep_flags fl.inbounds fl.nusw fl.nuw`). -/
theorem gepTr_mk (fl : LLVM2Lean.IR.GepFlags) :
    gepTr (Vellvm.Syntax.LLVMAst.mk_gep_flags fl.inbounds fl.nusw fl.nuw) = fl := by
  cases fl; rfl

theorem mk_gepTr (fl : Vellvm.Syntax.LLVMAst.gep_flags) :
    Vellvm.Syntax.LLVMAst.mk_gep_flags (gepTr fl).inbounds (gepTr fl).nusw (gepTr fl).nuw = fl := by
  cases fl; rfl

end Equiv.Corr
