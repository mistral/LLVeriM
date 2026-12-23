import LLVM2Lean.IR.Spec.Float.Basic

/-!
# Contractions: the steps of `fadd` … `frem` that carry them

(docs: floating point, "Contractions"; program logic, "Floating point specifications")

An `fadd`, `fsub` or `fmul` with `contract` carries the contractions the front end found
(`Inst.fbin`'s `contr`, `Contraction`); its step is `fbinCVal` (`Sem/Float.lean`). Here:

* `Spec.exec_fbinC`: `Inst.exec` of such an instruction is `fbinCVal` on its operands (without a
  contraction it is `fbinVal`, `fbinCVal_nil`, and `Spec.exec_fbin` of `Spec/Inst.lean` applies);
* `contrCands_none`: without value flags, on defined operands, a contraction's candidates are
  `llvm.fma`'s (`fmaCands`);
* `fbinCVal_cons_eq`: the step on integer operands, once the contractions' candidates `F` are
  read: `either` a contraction's (`pickAlt`) or the instruction's own, without a choice under
  `FpReads.several` when every contraction has the instruction's candidates;
* `fbinCVal_retsIn`: the step returns one of its own results or of a contraction's
  (`contractRes`), when the contractions read `F` without an effect (`RetsIn`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR

open LLVM2Lean FVM
variable {w : Who}

/-- `Inst.exec` of `fadd` … `frem` with contractions is `fbinCVal` on the operands (without one,
`Spec.exec_fbin` gives `fbinVal`; the two do not overlap). -/
@[spec] theorem Spec.exec_fbinC {tgt : Target} {Q : Val → SemM.Assn St Event}
    {E : SemM.EPost Outcome St Event}
    {ρ : Env} {fp : FpCfg} (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Opd)
    (c : Contraction) (cs : List Contraction) :
    Triple (Inst.exec ρ (.fbin op fl f a b (c :: cs)) [] fp (tgt := tgt))
      (wp (do fbinCVal fp op fl f (c :: cs) ρ (← a.eval ρ) (← b.eval ρ)) Q E) Q E :=
  triple_of_eq rfl Q E

/-- Without value flags, a contraction of defined single operands has `llvm.fma`'s candidates. -/
theorem contrCands_none (nd : NanDefault) (f : FTy) (x y z : BitVec f.width) :
    contrCands nd FFlags.none f [x] [y] [z] = fmaCands nd f x y z := by
  have : contrCands nd FFlags.none f [x] [y] [z] = ((FP.fma nd f x y z).cands ++ []).eraseDups :=
    rfl
  rw [this, List.append_nil, eraseDups_of_nodup (by unfold FP.fma; exact FP.nodup_ofCore ..)]
  rfl

/-- The instruction's own candidates on integer operands: none (poison) if one is poison. -/
def ownCands (nd : NanDefault) (op : FBinOp) (fl : FFlags) (f : FTy) :
    PVal f.width → PVal f.width → List (BitVec f.width)
  | .val x, .val y => fbinCands nd op fl f x y
  | _, _ => []

section Steps
variable (fp : FpCfg) {f : FTy} (hf : f.arith = true)
include hf

/-- **The step of a contracted instruction** on integer operands, once its contractions' reads
are bound (`fused`). -/
theorem fbinCVal_cons_eq (op : FBinOp) (fl : FFlags) (c : Contraction) (cs : List Contraction)
    (ρ : Env) (x y : PVal f.width) :
    fbinCVal fp op fl f (c :: cs) ρ (.int f.width x) (.int f.width y) =
      ((c :: cs).mapM (·.cands fp.nan f ρ (ownCands fp.nan op fl f x y)) >>= fun fused =>
        if (fp.reads == .several && fused.all (· == ownCands fp.nan op fl f x y)) = true then
          (do return Val.int f.width (← pick fp (ownCands fp.nan op fl f x y)) : M Val)
        else FVM.either .int
          (do return Val.int f.width (← pick fp (← pickAlt fused)))
          (do return Val.int f.width (← pick fp (ownCands fp.nan op fl f x y)))) := by
  cases x <;> cases y <;>
    simp only [fbinCVal, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Val.asInt_int,
      pure_bind, ownCands] <;> rfl

end Steps

/-- The results of a contracted instruction whose own candidates are `own` and whose contractions
have the candidates `fused`: poison or a candidate of each. -/
def contractRes {w : Nat} (own : List (BitVec w)) (fused : List (List (BitVec w))) :
    List (PVal w) :=
  (own :: fused).flatMap fun cs => if cs = [] then [.poison] else cs.map .val

theorem RetsIn.pickAlt {w : Nat} (alts : List (List (BitVec w))) :
    RetsIn (IR.pickAlt alts) (if alts = [] then [[]] else alts) := by
  intro o s
  by_cases h : 2 ≤ alts.length
  · refine ⟨decAlt alts (o.int s.ticks.int), ?_, s.ticks.bump .int,
      by simp only [IR.pickAlt, h, ↓reduceIte]; rfl⟩
    have hne : alts ≠ [] := by intro h'; simp [h'] at h
    have hl : 0 < alts.length := by omega
    simp only [hne, ↓reduceIte, decAlt]
    simp [List.getElem?_eq_getElem (Nat.mod_lt _ hl), List.getElem_mem]
  · refine ⟨decAlt alts 0, ?_, s.ticks, by simp only [IR.pickAlt, h, ↓reduceIte]; rfl⟩
    cases alts with
    | nil => simp [decAlt]
    | cons a as => simp [decAlt]

/-- **A contracted instruction returns one of its own results or of a contraction's**
(`contractRes`), when reading its contractions returns `fused` with no event and no error (one
list per contraction, so not the empty list). -/
theorem fbinCVal_retsIn (fp : FpCfg) {f : FTy} (hf : f.arith = true) (op : FBinOp) (fl : FFlags)
    (c : Contraction) (cs : List Contraction) (ρ : Env) (x y : PVal f.width)
    (fused : List (List (BitVec f.width))) (hne : fused ≠ [])
    (hF : RetsIn ((c :: cs).mapM (·.cands fp.nan f ρ (ownCands fp.nan op fl f x y))) [fused]) :
    RetsIn (fbinCVal fp op fl f (c :: cs) ρ (.int f.width x) (.int f.width y))
      ((contractRes (ownCands fp.nan op fl f x y) fused).map (Val.int f.width)) := by
  rw [fbinCVal_cons_eq fp hf]
  intro o s
  obtain ⟨F, hFm, t, hrun⟩ := hF o s
  simp only [List.mem_singleton] at hFm
  subst hFm
  have hown : RetsIn (do return Val.int f.width (← pick fp (ownCands fp.nan op fl f x y)) : M Val)
      ((contractRes (ownCands fp.nan op fl f x y) F).map (Val.int f.width)) :=
    ((RetsIn.pick fp _).map (Val.int f.width)).mono fun r hr => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      refine List.mem_map_of_mem ?_
      simp only [contractRes, List.flatMap_cons]
      exact List.mem_append_left _ hp
  have hfused : RetsIn (do return Val.int f.width (← pick fp (← IR.pickAlt F)) : M Val)
      ((contractRes (ownCands fp.nan op fl f x y) F).map (Val.int f.width)) := by
    intro o' s'
    obtain ⟨l, hl, t', h1⟩ := RetsIn.pickAlt F o' s'
    obtain ⟨p, hp, t'', h2⟩ := RetsIn.pick fp l o' (s'.setTicks t')
    refine ⟨Val.int f.width p, List.mem_map_of_mem ?_, t'', ?_⟩
    · simp only [contractRes, List.flatMap_cons, List.mem_append, List.mem_flatMap]
      simp only [hne, ↓reduceIte] at hl
      exact .inr ⟨l, hl, hp⟩
    · rw [SemM.run_bind, h1, T.ret_bind, T.prepend_nil]
      dsimp only
      rw [SemM.run_bind, h2, T.ret_bind, T.prepend_nil]
      rfl
  rw [SemM.run_bind, hrun, T.ret_bind, T.prepend_nil]
  dsimp only
  by_cases hc : (fp.reads == .several && F.all (· == ownCands fp.nan op fl f x y)) = true
  · simp only [hc, ↓reduceIte]
    obtain ⟨r, hr, t', h⟩ := hown o (s.setTicks t)
    exact ⟨r, hr, t', by rw [h]; rfl⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, hr, t', h⟩ := (RetsIn.either hfused hown) o (s.setTicks t)
    refine ⟨r, ?_, t', by rw [h]; rfl⟩
    simpa using hr

end LLVM2Lean.IR
