import Equiv.Whole.UBFreeOracleIndepARootOffFn

/-!
# `JumpArm0`

The jump arm of `UBFreeOracleIndepARootOffFn`'s `FnStepCase0` dispatcher is
`UBFreeOracleIndepARootOffFnJump.jumpArm0`; `CallArm0` is
`UBFreeOracleIndepARootOffFnCall`.

**`JumpArm0`** (`br`/`condBr`/`switch`): `takeJump` enters the target with the inherited prefix
of the source environment, then the values of the target's φ-nodes (`Env.jump`). The target's
scope is the source scope's prefix, then the φ-nodes (`Scope.jump_scope`); the source scope has
the environment's size at the terminator (`Scope.scope_length`, `PlacedReachStmt`). An inherited
slot keeps its name and value. A φ-node that defines a root has only root locals as incoming
values (`RelF4.rootPhi_args`, `mallocRootsD`'s φ clause), so its value is a root slot's
(`rets_phiArgs0`).
-/

namespace Equiv.Whole.UBFreeOracleIndepARootOffFnJump

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM
open Equiv.Whole.UBFreeOracleIndepAFnStep Equiv.Whole.UBFreeOracleIndepARootOff
open Equiv.Whole.UBFreeOracleIndepARootOffFn

set_option autoImplicit false

section
variable [Who]

/-- **The values a jump passes to φ-nodes**: when every root slot of the source scope holds a
root value and every φ-node defining a root has only root locals as incoming values, the value
passed to a φ-node that defines a root is a root value. -/
theorem rets_phiArgs0 {m : Module} {sc : Equiv.Corr.Scope} {src : Equiv.Corr.BlockId}
    {R : List Equiv.Corr.LocalId} {X : Env}
    (hX : ∀ (lvl : Nat) (y : Equiv.Corr.LocalId), sc[lvl]? = some (some y) → y ∈ R → ∀ v, X[lvl]? = some v → RootVal0 v) :
    ∀ {phis : Equiv.Corr.VPhis} {os : List Opd}, Equiv.Corr.PhiArgsRel m sc src phis os →
      (∀ x fm dt ins md, ((x, Vellvm.Syntax.LLVMAst.phi.Phi fm dt ins), md) ∈ phis → x ∈ R →
        ∀ a ∈ ins, ∃ y, a.2 = .EXP_Ident (.ID_Local y) ∧ y ∈ R) →
      Rets (fun vs : List Val => ∀ (j : Nat) (v : Val), vs[j]? = some v →
          ∃ x, (Equiv.Corr.phiIds phis)[j]? = some x ∧ (x ∈ R → RootVal0 v))
        (Opd.evalList X os : M (List Val))
  | _, _, .nil, _ => by
    simp only [Opd.evalList, List.mapM_nil]
    exact Rets.pure fun j v h => by simp at h
  | _, _, @Equiv.Corr.PhiArgsRel.cons _ _ _ x fm dt ins md e o rest os hae hO _ hrest, hphi => by
    simp only [Opd.evalList, List.mapM_cons]
    have ih := rets_phiArgs0 hX hrest fun x' fm' dt' ins' md' hm hx' =>
      hphi x' fm' dt' ins' md' (List.mem_cons_of_mem _ hm) hx'
    refine Rets.bind_of (Q := fun v => x ∈ R → RootVal0 v) ?_ fun v hv =>
      Rets.bind_of ih fun vs hvs => Rets.pure ?_
    · by_cases hx : x ∈ R
      · obtain ⟨a, ha, hae2⟩ := List.mem_map.1 (Equiv.Corr.assoc_mem hae)
        obtain ⟨y, hy, hyR⟩ := hphi x fm dt ins md (List.mem_cons_self ..) hx a ha
        rw [hae2] at hy; subst hy
        cases hO with
        | loc hsl =>
          simp only [Opd.eval]
          split
          · rename_i v hv; exact Rets.pure fun _ => hX _ y hsl hyR v hv
          · exact Rets.throw _
        | const hc => cases hc
      · exact fun _ _ _ _ _ _ h => absurd h hx
    · intro j w hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        exact ⟨x, by simp [Equiv.Corr.phiIds], hv⟩
      | succ j =>
        obtain ⟨x', h1, h2⟩ := hvs j w (by simpa using hj)
        exact ⟨x', by simpa [Equiv.Corr.phiIds] using h1, h2⟩

/-- **A jump keeps `FrRootOff0`**: the frame `takeJump` enters satisfies it, given the source's,
an edge the checker accepted and the jump's relation to Vellvm's (`JumpRel`). -/
theorem rets_takeJump0 {P : Equiv.Corr.VProg} {ws : List Equiv.Corr.FnWit} {m : Module}
    {fn : Func} {fr : FnFrame} {d : Equiv.Corr.VDef} {w : Equiv.Corr.FnWit} {sc : Equiv.Corr.Scope}
    (hfr : FrRootOff0 P ws fr) (hd : P.m_definitions[fr.fn]? = some d) (hw : ws[fr.fn]? = some w)
    (hR : Equiv.Corr.FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    (hsc : w.scopes[fr.blk]? = some sc) (hlen : sc.length = fr.env.size) {Γ : Ctx} {j : Jump}
    (he : Edge.wf m fn fr.blk ⟨Γ, [], false, j⟩ = .ok ()) {src tgt : Equiv.Corr.BlockId}
    (hJ : Equiv.Corr.JumpRel m d.df_instrs.blks w sc src tgt j) :
    Rets (fun cf => ∃ fr', cf = .fn fr' ∧ FrRootOff0 P ws fr')
      (takeJump fn fr fr.env [] [] j : M CallFrame) := by
  obtain ⟨tt, htt, -, -, -, -, p, hp, hdom⟩ := LLVM2Lean.IR.Edge.wf_ok he
  obtain ⟨-, hlab, b0, hfind, hpa⟩ := hJ
  obtain ⟨vbt, hvbt, hsc2⟩ := Scope.jump_scope hR hW hsc htt hp hdom
  have hvb0 : vbt = b0 := by
    simp only [Scope.vblockOf, hlab, Option.bind_some, hfind, Option.some.injEq] at hvbt
    exact hvbt.symm
  subst hvb0
  have hmem : vbt ∈ d.df_instrs.blks := List.mem_of_find?_eq_some hfind
  unfold takeJump
  refine Rets.bind_of (Q := fun tb => tb = tt) ?_ fun tb htb => ?_
  · intro o s l a s1 h
    have := (block?_run h).1
    rw [htt] at this; exact (Option.some.inj this).symm
  subst htb
  have hX : ∀ (lvl : Nat) (y : Equiv.Corr.LocalId), sc[lvl]? = some (some y) → y ∈ Equiv.Corr.mallocRootsD d →
      ∀ v, (fr.env ++ ([] : List Val).toArray)[lvl]? = some v → RootVal0 v := by
    intro lvl y hy hyR v hv
    exact hfr d hd lvl y ⟨w, sc, hw, hsc, hy⟩ hyR v (by simpa using hv)
  refine Rets.bind_of (rets_phiArgs0 hX hpa fun x fm dt ins md hm hx =>
    Equiv.Whole.RelF4.rootPhi_args hR hmem hm hx) fun vs hvs => Rets.pure ⟨_, rfl, ?_⟩
  intro d' hd' n i hn hi v hv
  rw [hd] at hd'; cases hd'
  obtain ⟨w', sc', hw', hsc', hi'⟩ := hn
  rw [hw] at hw'; cases hw'
  rw [hsc2] at hsc'; cases hsc'
  dsimp only at hv
  rw [Env.getElem?_jump] at hv
  have htl : (sc.take tb.inherit).length = min tb.inherit fr.env.size := by
    simp [List.length_take, hlen]
  rw [List.append_assoc] at hi'
  split at hv
  · rename_i hlt
    rw [List.getElem?_append_left (by rw [htl]; exact hlt), List.getElem?_take] at hi'
    rw [if_pos (show n < tb.inherit by omega)] at hi'
    exact hfr d hd n i ⟨w, sc, hw, hsc, hi'⟩ hi v hv
  · rename_i hlt
    rw [List.getElem?_append_right (by rw [htl]; omega), htl] at hi'
    rw [List.nil_append] at hv
    obtain ⟨x, hx, hr⟩ := hvs _ v hv
    have hxl : n - min tb.inherit fr.env.size < ((Equiv.Corr.phiIds vbt.blk_phis).map some).length := by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hx).1
    rw [List.getElem?_append_left hxl, List.getElem?_map, hx] at hi'
    simp only [Option.map_some, Option.some.injEq] at hi'
    subst hi'
    exact hr hi

omit [Who] in
/-- The jumps of a `switch` are its default's and its cases'. -/
theorem casesRel_mem {m : Module} {bs : List Equiv.Corr.VBlock} {w : Equiv.Corr.FnWit}
    {sc : Equiv.Corr.Scope} {src : Equiv.Corr.BlockId} {sz} :
    ∀ {brs cs}, Equiv.Corr.CasesRel m bs w sc src sz brs cs →
      ∀ c ∈ cs, ∃ tgt, Equiv.Corr.JumpRel m bs w sc src tgt c.2
  | _, _, .nil => fun _ h => by cases h
  | _, _, .cons hJ hr => fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, hJ⟩
    · exact casesRel_mem hr c hc

end

/-- **The jump arm** (`br`, `condBr`, `switch`): the frame `takeJump` enters keeps `FrRootOff0`
(`rets_takeJump0`); the suspended frames are unchanged. -/
theorem jumpArm0 : JumpArm0 := by
  intro p ws m f args o hC0 fr st s hx hI fn b hfe hb hs l y s' hrun x' hk
  letI : Who := Who.main
  obtain ⟨hc, hterm⟩ := hs
  obtain ⟨file, hset, hst0, hlib, hws⟩ := id hC0
  have hC : InSetting m f args o := ⟨p, file, hset, hst0, hlib⟩
  have hfr : FrRootOff0 (Equiv.Corr.lower p) ws fr := hI.1 (.fn fr) (List.mem_cons_self ..)
  obtain ⟨d, w, hd, hw, hR, hW⟩ := Scope.of_corrWith hws hfe
  obtain ⟨vb, -, sc0, -, -, -, -, hsc, hTR⟩ := Scope.blockRel_at hR hb
  have hlen : (sc0 ++ Equiv.Corr.codeSlots vb.blk_code).length = fr.env.size := by
    rw [Scope.scope_length hR hW hsc, Scope.endCtx_size hb]
    obtain ⟨fn', hfe', b', hb', hpc, hty⟩ := placedReach m f args o hC fr st s hx
    rw [hfe] at hfe'; cases hfe'
    rw [hb] at hb'; cases hb'
    rw [hty.size]
    have hge : b.insts.length ≤ fr.pc := List.getElem?_eq_none_iff.1 hc
    simp [Block.ctx, List.take_of_length_le hge]
    omega
  have hfacts := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have htw := hfacts.term
  simp only [LLVM2Lean.IR.Term.wf, FVM.FrontendKit.Check.bind_eq_ok,
    LLVM2Lean.IR.Opd.checkAll_eq_ok, FVM.FrontendKit.Check.allOk_eq_ok] at htw
  obtain ⟨-, -, hedges⟩ := htw
  -- one jump
  have hJ : ∀ (j : Jump), (∃ tgt, Equiv.Corr.JumpRel m d.df_instrs.blks w
      (sc0 ++ Equiv.Corr.codeSlots vb.blk_code) vb.blk_id tgt j) →
      ⟨fn.endCtx fr.blk, [], false, j⟩ ∈ b.term.edges (fn.endCtx fr.blk) →
      Rets (fun y : StepRes => ∃ fr', y = .inl (.fn fr') ∧
          FrRootOff0 (Equiv.Corr.lower p) ws fr')
        (do let x ← (takeJump fn fr fr.env [] [] j : M CallFrame); pure (Sum.inl x)) := by
    intro j ⟨tgt, hJR⟩ hmem
    exact Rets.bind_of (rets_takeJump0 hfr hd hw hR hW hsc hlen (hedges _ hmem) hJR)
      fun cf ⟨fr', hcf, h⟩ => Rets.pure ⟨fr', by rw [hcf], h⟩
  unfold fnStep at hrun
  obtain ⟨_, fn', s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe', rfl⟩ := func?_run h1
  rw [hfe] at hfe'; cases hfe'
  obtain ⟨_, b', s2, l2, h2, hr2⟩ := run_bind_ok_inv hr1
  obtain ⟨hb', rfl⟩ := block?_run h2
  rw [hb] at hb'; cases hb'
  simp only [hc] at hr2
  have hQ : ∃ fr', y = .inl (.fn fr') ∧ FrRootOff0 (Equiv.Corr.lower p) ws fr' := by
    generalize vb.blk_term.1.2 = vt at hTR
    rcases hterm with ⟨j, hj⟩ | ⟨c, t, e, hj⟩ | ⟨wd, c0, dflt, cs, hj⟩
    · simp only [hj] at hr2
      rw [hj] at hTR
      cases hTR with
      | br hJR => exact hJ j ⟨_, hJR⟩ (by rw [hj]; simp [Term.edges]) _ _ _ _ _ hr2
    · simp only [hj] at hr2
      rw [hj] at hTR
      cases hTR with
      | condBr _ hJ1 hJ2 =>
        refine (show Rets (fun y : StepRes => ∃ fr', y = .inl (.fn fr') ∧
            FrRootOff0 (Equiv.Corr.lower p) ws fr') _ from
          Rets.bind fun _ => Rets.bind fun cv => ?_) _ _ _ _ _ hr2
        split
        · exact hJ t ⟨_, hJ1⟩ (by rw [hj]; simp [Term.edges])
        · exact hJ e ⟨_, hJ2⟩ (by rw [hj]; simp [Term.edges])
    · simp only [hj] at hr2
      rw [hj] at hTR
      cases hTR with
      | @switch _ _ _ _ jd _ cs' _ hJd hCs =>
        refine (show Rets (fun y : StepRes => ∃ fr', y = .inl (.fn fr') ∧
            FrRootOff0 (Equiv.Corr.lower p) ws fr') _ from
          Rets.bind fun _ => Rets.bind fun cv => ?_) _ _ _ _ _ hr2
        refine hJ _ ?_ ?_
        · cases hf : List.find? (fun x => x.fst == cv) cs' with
          | none => exact ⟨_, hJd⟩
          | some c => exact casesRel_mem hCs c (List.mem_of_find?_eq_some hf)
        · rw [hj]
          cases hf : List.find? (fun x => x.fst == cv) cs' with
          | none => simp [Term.edges]
          | some c =>
            simp only [Term.edges, Option.map_some, Option.getD_some]
            exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, List.mem_of_find?_eq_some hf, rfl⟩)
  obtain ⟨fr', rfl, hfr'⟩ := hQ
  simp only [FVM.execK_inl, Sum.inl.injEq] at hk; subst hk
  refine ⟨?_, trivial, trivial⟩
  intro c hcm
  rcases List.mem_cons.1 hcm with rfl | hcm
  · exact hfr'
  · exact hI.1 c (List.mem_cons_of_mem _ hcm)

end Equiv.Whole.UBFreeOracleIndepARootOffFnJump
