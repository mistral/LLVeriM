import Equiv.Whole.ArgvStrChainPinDecl
import Equiv.Whole.LibCallL4
import Equiv.Whole.ArgvStrChainBlock
import Equiv.Whole.OtherIntrWildF6
import Equiv.Whole.ProvMonoRunF6
import Equiv.Whole.GlueF6Argv
import Equiv.Whole.MemF6InitF6Ext6
import Equiv.Whole.MemPtrsCodeF6W
import Equiv.Sim.FreeSim4
import Equiv.Sim.HeapDeclF4

/-!
# The `free` arm of `RetF6OfCallDecl`

`declResumeArm_free_of (hPin : FreeRunPin) : DeclResumeArm (· = .free)` (`ArgvStrChainPinDecl` §1).
Once the pin lands, `declResumeArm_free := declResumeArm_free_of freeRunPin` (not declared here), and
`declResumeArm_or` folds it with the malloc arm into `RetF6OfCallDecl`.

The split is the `malloc` arm's (`ArgvStrChainPinDeclMalloc`, `MallocRunPin`):
* `FreeRunPin` (L only): at the arm's premises,
  the premise run of `Module.call {} m c` at `s0` is event-free and returns `.ret .unit` (`free` is
  `void`; `builtinResult` returns the built-in's value after `exitParams`), and the caller's call
  instruction steps its block to the continuation at `.unit` and `s'` (`LibCallL4.blockStep_declCall`
  at the decoded plain call; `.unit` passes `callResult`'s checks, `InstrF2.plainV_unit`).
* `declResumeArm_free_of (hPin : FreeRunPin)` (proved here): the caller's `MidF6R` is walked across
  the head (`OtherIntrWildF6.libStep6_heapW`, whose `free` arm is `freeHeadArm6WRq`, then
  `walk_lib_ok6_at`), and the block equation of `CodeOk6L` is tied to the pin's (registers
  `fc.env.push .unit` by `RelF4.env_read_of_instsB_nil`, state `s'` at a `br`). `PlainVS s' .unit`
  is `CallF3.plainVS_of_plainV plainV_unit`.

`name_free'` is `HeapDeclF4.name_free`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (FnWit VDef)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (VPos LogExt)
open Equiv.Whole.RelF6 (AddrAgreeNoArgv)
open Equiv.Whole.F6 (VSteps6 Rq6 oracleOf6)

/-! ## 1. The L-side pin of the premise run -/

/-- **A `free` declaration call's run, pinned** (L only): at `DeclResumeArm`'s premises for a
built-in `free`, the premise run of `Module.call {} m c` at `s0` has no event and returns
`.ret .unit`, and the caller's call instruction `c'` steps its block to the continuation at `.unit`
and the returned state `s'` (`LibCallL4.blockStep_declCall`'s conclusion at `l = []`: a plain call of
the declaration, no attribute, not `tail`). The same shape as `MallocRunPin` at `w := .unit`. -/
def FreeRunPin : Prop :=
  ∀ p ws m F genv f fn l1 s1, ChainSetting p ws m F genv f fn l1 s1 →
    ∀ (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c : CallTarget) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 s' : St) (l : List Event) (r : Ret),
      ChainCtx p ws m μ s1.mem.blocks.size → c.code = .decl d → m.decls[d]? = some dc →
      dc.builtin? = some .free → cl.f = fc.fn → isp.length = fc.pc →
      headInst m fc = some (.call c') → c'.callee = .external d →
      (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run (oracleOf6 p m "todo") s0) =
        .ret [] (.ok (.inl c), s0) →
      MidF6R p ws m F genv (oracleOf6 p m "todo") Rq6 AddrAgreeNoArgv fc.blk isp fc.env s0 μ x cv cl →
      (haveI : Who := Who.main; Module.call {} m c).run (oracleOf6 p m "todo") s0 =
        .ret l (.ok r, s') →
      l = [] ∧ r = .ret .unit ∧
        ∀ (k : Val → BMl Ret),
        (haveI : Who := Who.main;
          blockStep (stepI {} m (Module.call {} m) cl.f cl.fn fc.blk fc.env k (.call c'))).run
            (oracleOf6 p m "todo") s0 =
        (haveI : Who := Who.main; blockStep (k .unit)).run (oracleOf6 p m "todo") s'

/-! ## 2. The arm from the pin -/

theorem name_free' {dc : Decl} (h : dc.builtin? = some .free) : dc.name = "free" :=
  Equiv.Sim.HeapDeclF4.name_free h

/-- **The `free` arm, from the L-side pin** (`FreeRunPin`): the caller's head is related
(`InstRel.call`, `CalleeRel.external` at `dc`, whose name is `free`) to Vellvm's call of the `free`
intrinsic, so `OtherIntrWildF6.libStep6_heapW` (its `free` arm `freeHeadArm6WRq`) gives `CodeSim6L`
there. Its ok branch's block equation (`CodeOk6L`, at `Module.call {} m`, `declCallOk_self`) is
tied to the pin's: both sides step the head to the same continuation, so the registers are
`fc.env.push .unit` and the state is `s'`. `walk_lib_ok6_at` then gives `MidBlockF6At` at
`isp ++ [.call c']`. The UB branch's block equation contradicts the pin's ok run. The result `.unit`
is `PlainVS` at every state (`plainV_unit`). -/
theorem declResumeArm_free_of (hPin : FreeRunPin) : DeclResumeArm fun b => b = .free := by
  intro p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx hc hdc hB hfn hlen
    hhead hcal hbc hMid hrun
  obtain ⟨b0, hb0, rfl⟩ := hB
  obtain ⟨-, rfl, hstep⟩ := hPin p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l
    _ hCtx hc hdc hb0 hfn hlen hhead hcal hbc hMid hrun
  letI : Who := Who.main
  obtain ⟨hCW, hp, hrh, -, -, -⟩ := hCtx
  have hcP : Equiv.Corr.CorrP p m := hSet.1.2.1
  obtain ⟨hS, dd, ww, hH, hG, hGLog, hLib, hMB, hos0, hR⟩ := hMid
  obtain ⟨b, vb, sc0, pre, rest, isr, stV, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinv, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG, hUO, hT⟩ := hMB
  obtain ⟨-, hcx, -, hst⟩ := hpos x rfl
  have hf : m.funcs[fc.fn]? = some cl.fn := hfn ▸ hH.1
  have hiL' : b.insts[fc.pc]? = some (.call c') := by
    simpa [headInst, hf, hb] using hhead
  rw [hins, ← hlen] at hiL'
  cases hCR with
  | nil => simp at hiL'
  | cons hI hmd hCR' =>
  rename_i id ins md c0 iL' isr'
  have e : iL' = .call c' := by simpa using hiL'
  subst e
  have hcode : x.top.code = ((id, ins), md) :: c0 := hcx
  have hname : dc.name = "free" := name_free' hb0
  have hnm : Equiv.Whole.RelF4.isUCall ((id, ins), md) = false ∧
      GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free") := by
    cases hI with
    | op h => cases h
    | call hCl =>
      obtain ⟨s0', hf0, -, hCe, -⟩ := hCl
      rw [hcal] at hCe
      cases hCe with
      | external hd' hnm =>
        rw [hdc] at hd'
        cases hd'
        rw [hname] at hnm
        subst hnm
        subst hf0
        refine ⟨?_, ?_⟩
        · simp [Equiv.Whole.RelF4.isUCall, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
            Equiv.Sim.FreeSim4.lookup_free]
        · simp [GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp,
            Equiv.Sim.FreeSim4.lookup_free]
  obtain ⟨hnc, hli⟩ := hnm
  have hmn : Equiv.Whole.WalkStepF6.memIntrName6 (string.ofString "free") = false := by
    simp [Equiv.Whole.WalkStepF6.memIntrName6, Equiv.Sim.FreeSim4.lookup_free]
  have hLS : Equiv.Whole.WalkLibF6.LibStep6 p ws m F genv (oracleOf6 p m "todo")
      (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ Equiv.Whole.WalkStepF6.memIntrName6 n = false) true :=
    Equiv.Whole.OtherIntrWildF6.libStep6_heapW p ws m F genv (oracleOf6 p m "todo") hcP hCW
    hp hrh (Equiv.Whole.ProvGe2F6.provGe2_reach6 p F)
    (Equiv.Whole.GlueF6Argv.argvSealedOpd_of_F6 hCW hp
      (Equiv.Whole.MemF6InitF6Ext6.entrySealedP_of_inF6 hp hcP) hrh.2.2.2.1)
  -- the pin's block equation at the head, continued by the rest of the block
  have hK : ∀ (t : Term) (rest : List Inst),
      (blockStep (instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t fc.env ([.call c'] ++ rest))).run
          (oracleOf6 p m "todo") s0 =
        (blockStep (instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t (fc.env.push .unit) rest)).run
          (oracleOf6 p m "todo") s' := by
    intro t rest
    exact hstep (fun v => instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t (fc.env.push v) rest)
  rcases hLS hH hS hG hGLog hLib hR (Equiv.Whole.GlueF6Step.runHypF6_not_bad6 hrh hR) hb hvb hsc hcodeV
      (by rw [hins]) hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc (hLG x rfl).1 (hLG x rfl).2 hCG hT hst
      hcode hnc hli ⟨_, hli, hmn⟩ with
    ⟨μ', l', ρ', σ', s'', hok, htk, hside⟩ | ⟨msg, why, s'', -, hLub⟩
  · have hblk := hok.2.2.2.2.2.2.2.2.2.2.1 (Module.call {} m)
      (Equiv.Sim.CodeSim4.declCallOk_self m (oracleOf6 p m "todo"))
    have hE2 : ∀ (t : Term),
        (blockStep (instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t (fc.env.push .unit) [])).run
            (oracleOf6 p m "todo") s' =
          (blockStep (instsB {} m (Module.call {} m) cl.f cl.fn fc.blk t ρ' [])).run
            (oracleOf6 p m "todo") s'' := by
      intro t
      rw [← hK t [], hblk t []]
    have hss : s'' = s' := by
      have e0 := hE2 (.br ⟨fc.blk, []⟩)
      rw [instsB_br_nil hb, instsB_br_nil hb] at e0
      injection e0 with _ e1
      injection e1 with _ e2
      exact e2.symm
    subst hss
    have hρ : ρ' = fc.env.push .unit := by
      apply Array.ext_getElem?; intro k
      cases h1 : ρ'[k]? with
      | some v =>
        exact (Equiv.Whole.RelF4.env_read_of_instsB_nil _ hb (fun tm => hE2 tm) h1).symm
      | none =>
        cases h2 : (fc.env.push .unit)[k]? with
        | none => rfl
        | some v =>
          rw [Equiv.Whole.RelF4.env_read_of_instsB_nil _ hb (fun tm => (hE2 tm).symm) h2] at h1
          cases h1
    subst hρ
    obtain ⟨x', hμ, hVS, hcal', hlog, -, hS', hM'⟩ := walk_lib_ok6_at p ws m F genv
      (oracleOf6 p m "todo") hCW hcP hp hrh
      (Equiv.Whole.MemPtrsCodeF6W.memPtrsCode6_of_runHypF6W hp hrh F)
      hH hS hG hGLog hLib hR hb hvb hcur hsc hcodeV (by rw [hins]) hI hCR' hrunV hFV hFL hMF hGL hAd
      hPd hinv hrunL hfuel hpos hRt hAc (hLG x rfl) hCG (hUO x rfl) hT hcode hnc hli hok htk hside
    exact ⟨.unit, μ', x', cv, cl, rfl,
      Equiv.Sim.CallF3.plainVS_of_plainV Equiv.Sim.InstrF2.plainV_unit, hμ, hVS, hcal', hlog,
      rfl, rfl, rfl, rfl, hS', dd, ww, hH,
      Equiv.Whole.RelF4.globalsInv_mono hμ hG, GlueF4.globalsLogInv_mono hμ hGLog, hLib, hM',
      Equiv.Whole.RelF4.os_of_run (Module.call_keepsOs {} m
        (Equiv.Whole.WalkOkF6.noOsCalls_of_corrWith hCW (Equiv.Corr.declsBuiltin_of_corr5 hcP.1
          (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp))) c) hrun hos0,
      Equiv.Whole.F6Mutations.Reach6.steps hR hVS⟩
  · exfalso
    have e0 := hLub (Module.call {} m) (Equiv.Sim.CodeSim4.declCallOk_self m (oracleOf6 p m "todo"))
      (.br ⟨fc.blk, []⟩) []
    rw [hK, instsB_br_nil hb] at e0
    cases e0

end Equiv.Whole.ArgvStrEq
