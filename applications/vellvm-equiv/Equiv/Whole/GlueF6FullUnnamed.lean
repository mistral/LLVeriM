import Equiv.Whole.GlueF6FullErrAt
import Equiv.Whole.F6Mutations
import Equiv.Whole.F6CorpusRun
import Equiv.Ops.PtrIntAgree
import Equiv.Ops.InitModuleNoOomF4
import Equiv.Ops.MemInvInitF4Quiet
import Equiv.Ops.MemInvInitF4Free
import Equiv.Sim.InstrF4Mem
import Equiv.Whole.RelF3

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Ops.MemInvInitF4 (initModule_run_inv heval_of)
open Equiv.Sim.InstrF4Mem (run_eval_global EvalsTo)

/-!
# `unnamed_ptrtoint.ll`, the NoUnnamedAddrObs witness

`unnamed_ptrtoint.ll` (a mutation of clause 4 of `RunHypF6`,
`NoUnnamedAddrObs`): `@g = private unnamed_addr constant i32 7`; `@main` does
`%a = ptrtoint ptr @g to i64`, `icmp ne %a, 0`, `zext`, `ret`.

* **Vellvm** (`F6Corpus.obs_unnamed_ptrtoint`): returns `i32 1`; `@g`'s address is an ordinary
  nonzero integer.
* **LLVM2Lean** (`lErrAll`): `initModule` returns (`InitModuleNoOomF4.initModule_ret_F4`), `@g` is
  block 1 and that block is `unnamed` (`isConst && unnamedAddr`, `blk1`), so `@main`'s first
  instruction, the `ptrtoint`, is `unsupported` ("ptrtoint/ptrtoaddr of an unnamed_addr constant
  or function", `PtrIntAgree.castVal_ptrtoint_val_run`), at every oracle.
* `not_E3` (all oracles) is `GlueF6FullErrAt.not_E3_of_err_at` on these two facts.
* `noUnnamedAddrObs_witness`: InF6 ∧ CorrP ∧ FileOk ∧ ArgcFileOk ∧ ¬NoUnnamedAddrObs ∧ ¬RunHypF6 ∧
  ¬ConclF6F, unconditional. Of `RunHypF6`'s other clauses, none is established here, so the
  witness shows that `RunHypF6` is load-bearing through a failing clause 4, not that clause 4
  alone is.

The excluded behaviour is recorded in DIFFERENCES.md under D-0020 ("related, no claim"): the
address of an `unnamed_addr` object is insignificant to LangRef,
LLVM2Lean refuses to give it, and Vellvm's value is the same class as a `ptrtoint` of it.
-/

namespace Equiv.Whole.GlueF6FullUnnamed
open Equiv.Whole.F6Corpus (unnamed_ptrtointM unnamed_ptrtointP)

theorem insts : unnamed_ptrtointM.funcs[0].blocks[0].insts =
    [.cast .ptrtoint {} (.ptr 0) (.int 64) (.const (.global 0 0)),
     .icmp .ne false (.int 64) (.loc 0) (.const (.int 64 0#64)),
     .cast .zext {} (.int 1) (.int 32) (.loc 1)] := by rfl

/-- After `initModule`, `@g` is block 1 at offset 0, and block 1 is `unnamed`. -/
theorem blk1 (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule unnamed_ptrtointM : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    sL.addrs.globals[0]? = some ⟨1, 0, []⟩ ∧ sL.mem.unnamedAt 1 = true := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ := initModule_run_inv (heval_of Equiv.Whole.F6Mutations.modF4_unnamed) hrun
  have hlen : 0 < unnamed_ptrtointM.globals.toList.length := by decide +kernel
  obtain ⟨-, hsz, -, hi⟩ := hG.blocks
  obtain ⟨hp, x, e, hm⟩ := hi 0 hlen
  refine ⟨?_, ?_⟩
  · rw [← Array.getElem?_toList, hps, List.getElem?_eq_getElem hp, e]; rfl
  · have h1 : sL.mem.meta? 1 = mG.meta? 1 := by
      letI : Who := Who.main
      rw [hI.meta?]; exact (hF.meta?_old).2 1 (by rw [hsz]; simp [St.init, Mem.empty]; decide +kernel)
    simp only [Mem.unnamedAt]
    rw [h1]
    have hm' : mG.meta? 1 = _ := hm
    rw [hm']
    exact (by decide +kernel : ∀ h : 0 < unnamed_ptrtointM.globals.toList.length,
      ((unnamed_ptrtointM.globals.toList[0]'h).isConst && (unnamed_ptrtointM.globals.toList[0]'h).unnamedAddr) = true) hlen

/-- `@main`'s first instruction, `ptrtoint ptr @g`, refuses: `@g`'s block is `unnamed`. -/
theorem first_err [Who] (call : CallTarget → M Ret) (ρ : Env) (rest : List Inst) (o : Orc) (s : St)
    (hgs : s.addrs.globals[0]? = some ⟨1, 0, []⟩) (hu : s.mem.unnamedAt 1 = true) :
    ∃ l e s', (blockStep (instsB {} unnamed_ptrtointM call 0 unnamed_ptrtointM.funcs[0] 0
        (.ret (some (.loc 2))) ρ (.cast .ptrtoint {} (.ptr 0) (.int 64) (.const (.global 0 0)) :: rest))).run o s =
      .ret l (.error e, s') := by
  have hp : EvalsTo ρ (.const (.global 0 0)) o s (.ptr (.val ⟨1, 0, []⟩)) := run_eval_global ρ 0 _ o s hgs
  have hc := Equiv.Ops.PtrIntAgree.castVal_ptrtoint_val_run {} 64 ⟨1, 0, []⟩ o s
  simp only [hu, ↓reduceIte] at hc
  refine ⟨[], .unsupported "ptrtoint/ptrtoaddr of an unnamed_addr constant or function", s, ?_⟩
  simp only [instsB, stepI, IR.execK, FVM.blockStep_lift_bind, Inst.exec]
  refine FVM.SemM.run_bind_error ?_
  rw [hp]
  exact FVM.SemM.run_bind_error hc

set_option maxHeartbeats 4000000 in
theorem call (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule unnamed_ptrtointM : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    ∃ l e s₂, (haveI : Who := Who.main; (Module.call {} unnamed_ptrtointM ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_of Equiv.Whole.F6Mutations.modF4_unnamed) hrun
  obtain ⟨hgl, hu⟩ := blk1 o s₁ hrun
  rw [run_call_fn (fn := unnamed_ptrtointM.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  generalize hs : enterSt {} 0 (unnamed_ptrtointM.funcs[0].attrs.meet {}) s₁ = s
  have hgs : s.addrs.globals[0]? = some ⟨1, 0, []⟩ := by rw [← hs]; exact hgl
  have hus : s.mem.unnamedAt 1 = true := by rw [← hs]; exact hu
  obtain ⟨l, e, s', h⟩ := first_err (Module.call {} unnamed_ptrtointM) #[] _ o s hgs hus
  refine ⟨l, e, s', runBM_error (b := unnamed_ptrtointM.funcs[0].blocks[0]) rfl ?_⟩
  rw [← h]; rfl

/-- **LLVM2Lean's run of `unnamed_ptrtoint.ll` ends in an error at every oracle**: `initModule`
returns, and `@main`'s first instruction, `ptrtoint ptr @g`, is `unsupported` (`@g`'s block is
`unnamed`). -/
theorem lErrAll (o : Orc) : ∃ l e s, runL unnamed_ptrtointM 0 (pure []) o = .ret l (.error e, s) := by
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4
    Equiv.Whole.F6Mutations.modF4_unnamed
    (by rw [Equiv.Whole.F6Corpus.lower_unnamed_ptrtoint]; decide +kernel)
    (by rw [Equiv.Whole.F6Corpus.lower_unnamed_ptrtoint]; decide +kernel) o
  obtain ⟨l, e, s₂, hc⟩ := call o s₁ hi
  exact ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc)⟩

/-- **E3 fails on `unnamed_ptrtoint.ll`, at every oracle**: Vellvm returns `i32 1`
(`F6Corpus.obs_unnamed_ptrtoint`), LLVM2Lean ends in an error at every oracle (`lErrAll`). -/
theorem not_E3 (ι : Equiv.Bridge.PtrMap) :
    ¬ E3 ι unnamed_ptrtointP unnamed_ptrtointM "unnamed_ptrtoint.ll" :=
  GlueF6FullErrAt.not_E3_of_err_at Equiv.Whole.F6Corpus.start_unnamed_ptrtoint
    Equiv.Whole.F6Corpus.obs_unnamed_ptrtoint ⟨_, rfl⟩ lErrAll

/-! ## The rule-6 witness for `RunHypF6`'s clause `NoUnnamedAddrObs` -/

section Witness
open Equiv.Corr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Full Equiv.Whole.GlueF6FullExamples

theorem fileOk_un : FileOk "unnamed_ptrtoint.ll" := by unfold FileOk; decide +kernel

theorem argcFileOk_un : GlueF3.ArgcFileOk unnamed_ptrtointM "unnamed_ptrtoint.ll" :=
  GlueF3.argcFileOk_of_main0 (f := 0) (fn := unnamed_ptrtointM.funcs[0]) _ (by decide +kernel) (by rfl)
    (by rfl)

/-- `RunHypF6` fails on `unnamed_ptrtoint.ll` through its clause 4, `NoUnnamedAddrObs`. -/
theorem not_runHypF6_un : ¬ RunHypF6 unnamed_ptrtointP :=
  fun h => F6Mutations.not_noUnnamedAddrObs_unnamed h.2.2.2.2.1

/-- **Witness for `RunHypF6`, clause `NoUnnamedAddrObs`** (`unnamed_ptrtoint.ll`), unconditional:
every other premise of `equiv_F6F_stmt` holds, `RunHypF6` fails (clause 4), and so does the
conclusion (Vellvm's `ret 1` against LLVM2Lean's `unsupported` `ptrtoint` at every oracle,
`lErrAll`). Of `RunHypF6`'s other clauses, none is established here. -/
theorem noUnnamedAddrObs_witness (ι : Equiv.Bridge.PtrMap) :
    Equiv.Fragment.InF6 unnamed_ptrtointP ∧ CorrP unnamed_ptrtointP unnamed_ptrtointM ∧
      FileOk "unnamed_ptrtoint.ll" ∧ GlueF3.ArgcFileOk unnamed_ptrtointM "unnamed_ptrtoint.ll" ∧
      ¬ NoUnnamedAddrObs unnamed_ptrtointP ∧ ¬ RunHypF6 unnamed_ptrtointP ∧
      ¬ ConclF6F ι unnamed_ptrtointP unnamed_ptrtointM "unnamed_ptrtoint.ll" :=
  ⟨Equiv.Whole.F6Corpus.inF6_unnamed_ptrtoint, Equiv.Whole.F6Corpus.corrP_unnamed_ptrtoint,
    fileOk_un, argcFileOk_un, F6Mutations.not_noUnnamedAddrObs_unnamed, not_runHypF6_un,
    not_concl_of_not_E3 (not_E3 ι)⟩

end Witness

end Equiv.Whole.GlueF6FullUnnamed
