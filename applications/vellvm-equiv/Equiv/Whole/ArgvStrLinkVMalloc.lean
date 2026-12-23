import Equiv.Whole.ArgvStrLinkV
import Equiv.Whole.ArgvStrShape
import Equiv.Whole.OtherIntrStepF6
import Equiv.Whole.LibCallL4
import Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot

/-!
# The `malloc` call site of an unstarted environment frame

Pieces of `MallocCallSiteStmt` (stated in `ArgvStrLinkV.lean`, not redefined here),
the premise `hMal` of `strLinkV_of_chain`. The theorem `mallocCallSite : MallocCallSiteStmt` is
`mallocCallSite_of_keep mallocBeginKeep`, stated at the end of `ArgvStrLinkVMallocSite.lean`, which
imports this file.

* `MallocBeginKeep` / `mallocBeginKeep`: `beginCall` at an
  F6 call of the `malloc` declaration returns its target in the same state, is not `tail`/`musttail`
  (so `fnStep` runs no `hideFrame`), and the target's first argument is the call's first operand's
  `i64` value. The call is decoded through `CorrP`'s `InstRel.call`, as in
  `HeapF6Sites.mallocCall_sim6`.
* `mallocCallSite_of_keep : MallocBeginKeep → MallocCallSiteStmt` (`ArgvStrLinkVMallocSite.lean`):
  a `ReachL` induction with a call-site invariant
  over `.call tgt` and unstarted, non-exiting `malloc` environment frames (`init` at a declaration
  keeps the state; an `envStep` of an unstarted frame never yields one; a resumed environment
  frame has `exit ≠ none`).

Rule 6: `ArgvStrLinkVMallocExamples` (`malloc_p2i.ll`).
-/

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (oracleOf6 RunHypF6)

/-- **`beginCall` at an F6 `malloc` call keeps the state**: in a related F6 module, at a call
instruction `.call c` of a defined function whose
callee is the declaration `malloc`, a `beginCall` that returns a target `tgt` from `s0` returns
it in `s0` itself. The call is not `tail`/`musttail`, so `fnStep` runs no `hideFrame` after it.
The target's first argument is an `i64` value `k`, and it is the value of the call's first operand
at `s0` (in any registers `ρ`: the operand is F6's literal size). `mallocCallSite_of_keep`
consumes it. -/
def MallocBeginKeep : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module), Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m →
    ∀ (g : FnId) (fn : Func) (lb pc : Nat) (b : Block) (c : Call) (d : DeclId) (dc : Decl)
      (ρ : Env) (o : Orc) (s0 s' : St) (l : List Event) (tgt : CallTarget),
      m.funcs[g]? = some fn → fn.blocks[lb]? = some b → b.insts[pc]? = some (.call c) →
      c.callee = .external d → m.decls[d]? = some dc → dc.name = "malloc" →
      (letI : Who := Who.main; (beginCall {} m fn ρ c : M (CallTarget ⊕ Val))).run o s0 =
        .ret l (.ok (.inl tgt), s') →
      s' = s0 ∧ (c.tail == .tail || c.tail == .musttail) = false ∧
        ∃ (a : Arg) (k : BitVec 64), c.args.head? = some a ∧
          tgt.args.head? = some (.int 64 (.val k)) ∧ OpdVal o s0 ρ a.val (.int 64 (.val k))

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes in
/-- **`MallocBeginKeep`**: the call is decoded as in
`HeapF6Sites.mallocCall_sim6` (`codeRel_at`, `InstRel.call`, `mallocCallOk` from `callOkD5`), and
`LibCallL4.beginCall_decl` runs it to `.inl ⟨.decl d, [int k], …⟩` at the same state. -/
theorem mallocBeginKeep : MallocBeginKeep := by
  intro p m hp hc g fn lb pc b c d dc ρ o s0 s' l tgt hg hb hi hcal hd hname hr
  letI : Who := Who.main
  obtain ⟨⟨ws, hCW⟩, -⟩ := hc
  obtain ⟨vd, w, hvd, -, hR, -⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨bid, vb, -, hf, hB⟩ := hR.blocks lb b hb
  obtain ⟨sc0, -, -, -, hCode, -, -⟩ := hB
  obtain ⟨id, ins, md, sc', hcode, hI, -⟩ :=
    Equiv.Whole.UBFreeOracleIndepARootOffFnCallSlot.codeRel_at hCode hi
  have hpc : pc < b.insts.length := (List.getElem?_eq_some_iff.1 hi).1
  have hins : b.insts = b.insts.take pc ++ Inst.call c :: b.insts.drop (pc + 1) := by
    conv => lhs; rw [← List.take_append_drop pc b.insts]
    rw [List.drop_eq_getElem_cons hpc]
    congr 2
    exact Option.some.inj ((List.getElem?_eq_getElem hpc).symm.trans hi)
  have hw := Equiv.Whole.WalkSideF3.wf_walk3 hCW hg hb hins
  have hvbm : vb ∈ vd.df_instrs.blks := List.mem_of_find?_eq_some hf
  have hdm : vd ∈ (Equiv.Corr.lower p).m_definitions := List.mem_of_getElem? hvd
  have hci : ((id, ins), md) ∈ vb.blk_code := List.mem_of_getElem? hcode
  have hdo := Equiv.Whole.OtherIntrF6.declOkD_of_inF6 hp
  obtain ⟨hdc, hdeclM⟩ := Equiv.Whole.OtherIntrF6.heapDecl_of_declOk hCW hdo
  have hint := Equiv.Sim.MallocSim4.lookup_malloc
  -- Vellvm's instruction calls `@malloc`
  obtain ⟨dt, f, args, anns, obs, rfl, hC⟩ : ∃ dt f args anns obs,
      ins = .INSTR_Call (dt, f) args anns obs ∧
        Equiv.Corr.CallRel m sc' md dt f args anns obs c := by
    cases hI with
    | call hC => exact ⟨_, _, _, _, _, rfl, hC⟩
    | op h => cases h
  have hC0 := hC
  obtain ⟨fs, hfe, -, hcalR, -⟩ := hC0
  subst hfe
  have hfs : fs = string.ofString "malloc" := by
    rw [hcal] at hcalR
    cases hcalR with
    | external hd' hnm =>
      rw [hd] at hd'; cases hd'; rw [← hnm, hname]
  subst hfs
  have hlibI : Equiv.Whole.GlueF4.libIntr? ((id, INSTR_Call (dt, EXP_Ident (ID_Global
      (Name (string.ofString "malloc")))) args anns obs), md) = some (string.ofString "malloc") := by
    simp [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint]
  have hciI := hlibI
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hciI
  have hF := Equiv.Whole.CallStepF6.callOkD5_of_inF6 hp hdm hvbm hci ⟨_, _, _, _, rfl⟩
  have hmem : Name (string.ofString "malloc") ∈
      Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++ Equiv.Corr.declNamesD (Equiv.Corr.lower p) :=
    List.contains_iff_mem.1 (Equiv.Whole.InF5Facts.callOkD5_parts hF).name
  have hdecl := Equiv.Whole.OtherIntrF6.intr_declared6 hp hmem (by rw [hint]; simp)
  have hsh := Equiv.Whole.InF5Facts.heapShapeOk_of_callOkD5 hF (fun s hs => by
    rw [hciI] at hs; cases hs; exact hdecl)
  have hms : Equiv.Sim.HeapCallDecF4.mallocShapeD
      (id, INSTR_Call (dt, EXP_Ident (ID_Global (Name (string.ofString "malloc")))) args anns obs)
        = true := by
    unfold Equiv.Sim.HeapCallDecF4.heapShapeOk at hsh
    rw [hciI] at hsh
    simp at hsh; exact hsh.1
  have hcall := Equiv.Whole.InF5Facts.mallocCallOk_of_callOkD5 hF hdecl hciI hms
  obtain ⟨x, dt', fname, t, n, anns', pa, rfl, hins', hn0, han, hpaI⟩ :=
    Equiv.Sim.MallocSim4.mallocCallOk_parts hcall
  simp only [instr.INSTR_Call.injEq, Prod.mk.injEq] at hins'
  obtain ⟨⟨rfl, -⟩, rfl, rfl, rfl⟩ := hins'
  -- LLVM2Lean's call
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, cc⟩ := c
  obtain ⟨hops, hshp⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨fs, hfe, hcn, -, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  cases hfe
  simp only at hcal hcn hty hA hfaR hrs hmd htail hcc hr ⊢
  subst hcal
  have hb' : dc.builtin? = some .malloc := by
    have := hdc d dc hd
    unfold Equiv.Corr.heapDeclOk at this
    rw [hname, show Equiv.Corr.pinnedFn? "malloc" = some .malloc by decide] at this
    exact of_decide_eq_true this
  have hdty : dc.ty = ⟨[.int 64], .ptr, false⟩ := Equiv.Sim.FreeSim4.builtin?_ty hb'
  have hfty : dc.ty = fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hd, FVM.FrontendKit.req] at hshp
    cases hne : (dc.ty == fty)
    · simp [hne, Bind.bind, Except.bind] at hshp
    · exact beq_iff_eq.1 hne
  subst hfty
  obtain ⟨hin, hpa0⟩ := hdeclM d dc hd hb'
  have hrt : dc.attrs.returnsTwice = false := hin.returnsTwice
  have hfa := Equiv.Corr.memIntrAnnOk_fun han
  have hra := Equiv.Corr.memIntrAnnOk_ret han
  have hra0 : ann_ret_attributes anns = [] := List.isEmpty_iff.1 hra
  have htk : tk = .none ∨ tk = .notail := htail ▸ Equiv.Corr.memIntrAnnOk_tailTr han
  rw [hfa] at hfaR
  have hcattrs : cattrs = {} := Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  rw [hra0] at hrs
  simp only [Equiv.Corr.calleeAttrs, hd] at hrs hA
  obtain ⟨hcr, hra'⟩ := hrs.nil_eq
  subst hcattrs hcr hmd
  cases hA with
  | @cons _ _ _ _ a _ as hps _ hta hO hA' =>
  cases hA'
  obtain ⟨hpsa, -⟩ := hps.immarg_eq hpaI
  generalize hav : a.val = av at hO
  cases hO with
  | const hcst =>
  cases hcst with
  | @int sz _ =>
  have hpar : dc.ty.params = [a.ty] := by
    simp only [Equiv.Corr.CallTyRel, hdty] at hty
    simpa [hdty] using hty.2
  have h64 : sz.toNat = 64 := by
    rw [hdty] at hpar
    have h1 := Equiv.Sim.MallocSim4.tyRel_int_inv hta
    simp only [List.cons.injEq, and_true] at hpar
    rw [← hpar] at h1
    exact (LLVM2Lean.IR.Ty.int.inj h1).symm
  have hev1 : (a.val.eval ρ : M Val).run o s0 =
      .ret [] (.ok (.int 64 (.val (Equiv.Corr.litBV 64 n))), s0) := by
    simp only [hav, Equiv.Sim.MallocSim4.const_int_64 n _ h64, LLVM2Lean.IR.Opd.eval_const,
      LLVM2Lean.IR.Const.eval_int]
    rfl
  have hpa' : dc.paramAttrs.all (· == {}) = true :=
    List.all_eq_true.2 fun a ha => by simp [hpa0 a ha]
  have hbc := Equiv.Whole.LibCallL4.beginCall_decl (cfg := {}) (o := o) (caller := fn) (ρ := ρ)
    (args := [a]) (tk := tk) (cc := cc) (vs := [.int 64 (.val (Equiv.Corr.litBV 64 n))]) (s := s0) hd rfl
    (by rw [hdty]) (by simp [hpsa]) hpa' hra' hrt (by simp) (fun q hq => by
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hq
      subst hq
      exact ⟨hev1, Equiv.Whole.LibCallL4.plainVAt_of (Equiv.Whole.LibCallL4.plainV_int _) o s0⟩)
  rw [hbc] at hr
  simp only [FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, Sum.inl.injEq] at hr
  obtain ⟨-, rfl, rfl⟩ := hr
  refine ⟨rfl, by rcases htk with rfl | rfl <;> rfl, a, Equiv.Corr.litBV 64 n, rfl, rfl, ?_⟩
  exact ⟨[], s0, hev1⟩

end Equiv.Whole.ArgvStrEq
