import Equiv.Whole.F6TapAuditWitness
import Equiv.Whole.GlueF6FullErrAt
import Equiv.Sim.MemIntrSim4
import Equiv.Sim.InstrF6Mem
import Equiv.Ops.InitModuleNoOomF4
import Equiv.Whole.PtrOpI2PSimF6
import Equiv.Whole.GlueF6FullExamples
open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Ops.MemInvInitF4 (heval_of)
open Equiv.Sim.InstrF4Mem (EvalsTo)

/-!
# LLVM2Lean's run of `inbw.ll` at every oracle (`LErrAll`)

`inbw.ll`'s one block: `%q = inttoptr i64 4096 to ptr`, `%g = getelementptr inbounds i8, ptr %q, i64 8`,
`ptrtoint`, `icmp eq 4104`, `zext`, `ret`. At any oracle:
* the `inttoptr` has an empty slice (`slice0`: no `ptrtoint` contributes), so its result is
  `.noprov 4096 none false st` (`exec_i2p`);
* the `gep inbounds` by 8 off a pointer without provenance and with no resolved contributor is
  `unsupported` ("the object it is based on is not tracked", `Sem/Gep.lean`'s `noprov` arm;
  `gep_unsupported`). It reads no oracle, so the run ends in that error at every oracle (`lErrAll`).

`not_E3_inbw`: with Vellvm's `ret i32 1` (`obs_inbw`), `GlueF6FullErrAt.not_E3_of_err_at` refutes
E3 for every `ι`. `noInboundsWild_witness` is the rule-6 witness for clause 7, in the shape of
`GlueF6FullAggFrag.noPtrMix_witness`.

`sir_wide.ll` has no such witness here: LLVM2Lean returns (`ret 0`, 9/9 oracles), not an error, so
`not_E3_of_err_at` does not apply. Refuting E3 there would need
LLVM2Lean's run computed to its `ret 0` at every oracle (the `ptrtoint` of the null-block pointer
at offset `2^64 - 1`, `lshr`, `trunc`) against Vellvm's `4294967295`. That is a full LLVM2Lean
run-to-return proof, which is not done here, so the disagreement on `sir_wide` stays executable evidence.
-/

namespace Equiv.Whole.F6TapAuditWitness

theorem insts_inbw : inbwM.funcs[0].blocks[0].insts =
    [.cast .inttoptr {} (.int 64) (.ptr 0) (.const (.int 64 4096#64)),
     .gep { inbounds := true, nusw := false, nuw := false } (.int 8) (.loc 0)
       [(64, .const (.int 64 8#64))] 0,
     .cast .ptrtoint {} (.ptr 0) (.int 64) (.loc 1),
     .icmp .eq false (.int 64) (.loc 2) (.const (.int 64 4104#64)),
     .cast .zext {} (.int 1) (.int 32) (.loc 3)] := by rfl

theorem slice0 : ((Inst.cast .inttoptr {} (.int 64) (.ptr 0) (.const (.int 64 4096#64))).i2pSlice
    inbwM.funcs[0] 0).ctr = [] := by decide +kernel

theorem exec_i2p [Who] (o : Orc) (s : St) (sl : I2PSlice) (hsl : sl.ctr = []) :
    ∃ st, (Inst.exec #[] (.cast .inttoptr {} (.int 64) (.ptr 0) (.const (.int 64 4096#64))) [] {} sl :
      M Val).run o s = .ret [] (.ok (.ptr (.noprov 4096#64 none false st)), s) := by
  simp only [Inst.exec, Opd.eval, Const.eval, pure_bind]
  rw [run_bind_ret (Equiv.Whole.PtrOpI2PSimF6.castVal_inttoptr_run {} 64 _ o _)]
  simp only [provRes, hsl]
  exact ⟨_, rfl⟩

/-- The `gep inbounds i8 …, i64 8` off `(4096, no provenance, no resolved contributor)` is
`unsupported` (`Sem/Gep.lean`, "the object it is based on is not tracked"). -/
theorem gep_unsupported [Who] (o : FVM.Orc) (s : LLVM2Lean.IR.StG LLVM2Lean.IR.Mem)
    (st : Option LLVM2Lean.IR.I2PStamp) :
    ∃ why, Equiv.Ops.runMG o (LLVM2Lean.IR.gep { inbounds := true, nusw := false, nuw := false } (.int 8)
      (.noprov 4096#64 none false st) [⟨64, .val 8#64⟩] 0) s = .error (.unsupported why) := by
  simp [LLVM2Lean.IR.gep, LLVM2Lean.IR.idx64, LLVM2Lean.IR.gepTerms, LLVM2Lean.IR.gepWalk]
  exact ⟨_, rfl⟩

section
variable [Who] (call : CallTarget → M Ret) (o : Orc)
local notation "IB" => instsB {} inbwM call 0 inbwM.funcs[0] 0 (Term.ret (some (Opd.loc 4)))

theorem step_cast (ρ : Env) (op : CastOp) (fl : CastFlags) (a b : Ty) (x : Opd) (rest : List Inst)
    (s s' : St) (v : Val)
    (h : (Inst.exec ρ (.cast op fl a b x) [] {}
      ((Inst.cast op fl a b x).i2pSlice inbwM.funcs[0] 0) : M Val).run o s = .ret [] (.ok v, s')) :
    (blockStep (IB ρ (.cast op fl a b x :: rest))).run o s = (blockStep (IB (ρ.push v) rest)).run o s' := by
  simp only [instsB, stepI, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
  exact run_bind_ret h

end

theorem body [Who] (call : CallTarget → M Ret) (o : Orc) (s : St) :
    ∃ l e s', (blockStep (instsB {} inbwM call 0 inbwM.funcs[0] 0 (.ret (some (.loc 4))) #[]
      inbwM.funcs[0].blocks[0].insts)).run o s = .ret l (.error e, s') := by
  rw [insts_inbw]
  obtain ⟨st, hi⟩ := exec_i2p o s _ slice0
  rw [step_cast call o _ _ _ _ _ _ _ _ _ _ hi]
  rw [Equiv.Sim.InstrF4Mem.blockStep_gep4 {} inbwM call 0 inbwM.funcs[0] 0 _ _ _ _ _ _ _
    (.noprov 4096#64 none false st) [⟨64, .val 8#64⟩] o _ (EvalsTo.of_pure (by simp [Opd.eval])) (by simp [Opd.eval, Const.eval, Val.asInt])]
  obtain ⟨why, hg⟩ := gep_unsupported o s st
  rw [hg]
  exact ⟨_, _, _, rfl⟩

set_option maxHeartbeats 4000000 in
theorem call (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule inbwM : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    ∃ l e s₂, (haveI : Who := Who.main; (Module.call {} inbwM ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_of modF4_inbw) hrun
  rw [run_call_fn (fn := inbwM.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  generalize enterSt {} 0 (inbwM.funcs[0].attrs.meet {}) s₁ = s
  obtain ⟨l, e, s', h⟩ := body (Module.call {} inbwM) o s
  have hfin : (runBM (fnBody {} inbwM (Module.call {} inbwM) 0 inbwM.funcs[0]) (0, #[])).run o s =
      .ret l (.error e, s') := by
    refine runBM_error (b := inbwM.funcs[0].blocks[0]) rfl ?_
    rw [← h]; rfl
  exact ⟨_, _, _, hfin⟩

/-- **LLVM2Lean's run of `inbw.ll` ends in an error at every oracle.** -/
def LErrAllInbw : Prop := ∀ o, ∃ l e s, runL inbwM 0 (pure []) o = .ret l (.error e, s)

/-- **`LErrAllInbw`**: the `gep inbounds` off the provenance-free `4096` is `unsupported`. -/
theorem lErrAll_inbw : LErrAllInbw := by
  intro o
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4 modF4_inbw
    (by rw [lower_inbw]; decide +kernel) (by rw [lower_inbw]; decide +kernel) o
  obtain ⟨l, e, s₂, hc⟩ := call o s₁ hi
  exact ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc)⟩

/-- **E3 fails on `inbw.ll`**: Vellvm returns `i32 1` (`obs_inbw`), LLVM2Lean errs at every oracle
(`lErrAll_inbw`). -/
theorem not_E3_inbw (ι : Equiv.Bridge.PtrMap) : ¬ E3 ι inbwP inbwM "inbw.ll" :=
  GlueF6FullErrAt.not_E3_of_err_at start_inbw obs_inbw ⟨_, rfl⟩ lErrAll_inbw

section Witness
open Equiv.Corr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Full Equiv.Whole.GlueF6FullExamples

theorem fileOk_inbw : FileOk "inbw.ll" := by unfold FileOk; decide +kernel

theorem argcFileOk_inbw : GlueF3.ArgcFileOk inbwM "inbw.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := inbwM.funcs[0]) _ (by decide +kernel) (by rfl)
    (by rfl)

/-- **Witness for `RunHypF6`, clause 7 `NoInboundsWild`** (`inbw.ll`, tap audit), unconditional:
every other premise of `equiv_F6F_stmt` holds, `RunHypF6` fails (clause 7, `BadInboundsWild`), and
so does the conclusion (Vellvm's `ret 1` against LLVM2Lean's `unsupported` at every oracle). Of
`RunHypF6`'s other clauses, none is established here. -/
theorem noInboundsWild_witness (ι : Equiv.Bridge.PtrMap) :
    Equiv.Fragment.InF6 inbwP ∧ CorrP inbwP inbwM ∧
      FileOk "inbw.ll" ∧ GlueF3.ArgcFileOk inbwM "inbw.ll" ∧
      ¬ NoInboundsWild inbwP ∧ ¬ RunHypF6 inbwP ∧
      ¬ ConclF6F ι inbwP inbwM "inbw.ll" :=
  ⟨inF6_inbw, corrP_inbw, fileOk_inbw, argcFileOk_inbw, not_noInboundsWild_inbw, not_runHypF6_inbw,
    not_concl_of_not_E3 (not_E3_inbw ι)⟩

end Witness

end Equiv.Whole.F6TapAuditWitness
