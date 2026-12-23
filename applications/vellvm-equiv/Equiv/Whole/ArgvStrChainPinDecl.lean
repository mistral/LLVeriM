import Equiv.Whole.ArgvStrChainCaller
import Equiv.Whole.ArgvStrShape

/-!
# A declaration's call returns into its caller: `RetF6` at a `decl` link

`ArgvStrChain` pins `CallF6` at a declaration callee (`c.code = .decl d`) as the suspended caller
`fc`'s `MidF6R` at `fc.blk`, prefix `isp` (`isp.length = fc.pc`) and `fc.env`, at the pending call's
state `s0`, whose head call `c'` (`c'.callee = .external d`) `beginCall` turns into `c` at `s0`. It
pins `RetF6` at the link `decl c s0 sv sl dt fc` (`RetF6Decl`) as that caller resumed: `r = .ret w`
and `MidF6R` at `fc.blk`, `isp ++ [.call c']`, `fc.env.push w` and the returned state.

Case 6 (`ArgvStrChainEnv`) takes the step between them as its named premise
`RetF6OfCallDecl`. This file states it from two **arms**, one per pair of library functions:

* `DeclResumeArm B` (the interface): at `ChainCtx μ`, a declaration `dc` of `m` that is a built-in
  `b` with `B b`, the caller's `MidF6R` at the head call `c'` that `beginCall` turns into `c` at `s0`,
  and `Module.call {} m c` at `s0` returning `r` at `s'`, there are `w`, `μ' ≥ μ` and `x'` with
  `VSteps6 x x'` (same callers, `LogExt`) such that `r = .ret w`, `w` is plain at `s'` (`PlainVS`), and
  the caller's `MidF6R` holds at `isp ++ [.call c']`, `fc.env.push w`, `s'`, `μ'`, `x'` on a segment
  with the same `s0`, `dt` and function.
  * `B := puts ∨ putchar`: (`GlueF6Step.LibStep6`,
    `CallLibF6.callPuts6`/`callPutchar6`, at pinned `MidBlockF6At` witnesses).
  * `B := malloc ∨ free`: (`WalkLibF6.LibStep6`, `OtherIntrWildF6.libStep6_heapW`,
    `walk_lib_ok6_at`).
* `retF6_of_callF6_decl_of_arms (hP) (hM)`: the two arms give `RetF6OfCallDecl`'s body. At F6 every
  declaration is one of the four built-ins (`Corr.DeclsBuiltin`, from `InF6`/`CorrP`), and an `.ok`
  run of `Module.call` at `c.code = .decl d` has `m.decls[d]? = some dc` (`decl_of_call_ok`). `RetF6`'s
  decl arm excludes `.unwind`: each arm gives `r = .ret w` (F6's library calls do not unwind,
  `StrShape.noUnwind`; `not_retF6_decl_unwind`). `ChainCtx` moves to `μ'` (`MemMap.Le` keeps
  `blockOf`, and `μ'.ι` is injective by the resumed `MidF6R`'s `MemF6`), and the suspended stack
  moves by `stackMove` (`ArgvStrChainCaller`).

The statement of `retF6_of_callF6_decl_of_arms` is `ArgvStrChainEnv.RetF6OfCallDecl`'s body
(`ArgvStrChainEnv`) verbatim. The arms are composed in `ArgvStrChainPinDeclCompose`
(`retF6OfCallDecl_of_free`), and `ArgvStrChainPinDeclFreePin` closes it: `retF6OfCallDecl :
RetF6OfCallDecl := retF6OfCallDecl_of_free freeRunPin`, with no premise.

Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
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

/-! ## 1. The interface: one arm per pair of library functions -/

/-- **A declaration's call resumes its caller** (the interface of the declaration arms), for
the built-ins `b` with `B b`: at `ChainCtx μ`, the suspended caller `fc` related by `MidF6R` at its
head call `c'` (`c'.callee = .external d`; `beginCall` turns it into `c` at `s0`, state kept), and the
call `c` of declaration `dc` returning `r` at `s'`, the caller resumes: `r = .ret w` with `w` plain at
`s'` (`PlainVS`, at `Who.main`; case 5's `callResult`), and `MidF6R`
holds at `isp ++ [.call c']`, `fc.env.push w`, `s'`, at `μ' ≥ μ` and a position `x'` that `x` steps
to (same callers, log extended), on a segment with the same `s0`, `dt` and function. -/
def DeclResumeArm (B : Libc.Fn → Prop) : Prop :=
  ∀ p ws m F genv f fn l1 s1, ChainSetting p ws m F genv f fn l1 s1 →
    ∀ (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c : CallTarget) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 s' : St) (l : List Event) (r : Ret),
      ChainCtx p ws m μ s1.mem.blocks.size → c.code = .decl d → m.decls[d]? = some dc →
      (∃ b, dc.builtin? = some b ∧ B b) → cl.f = fc.fn → isp.length = fc.pc →
      headInst m fc = some (.call c') → c'.callee = .external d →
      (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run (oracleOf6 p m "todo") s0) =
        .ret [] (.ok (.inl c), s0) →
      MidF6R p ws m F genv (oracleOf6 p m "todo") Rq6 AddrAgreeNoArgv fc.blk isp fc.env s0 μ x cv cl →
      (haveI : Who := Who.main; Module.call {} m c).run (oracleOf6 p m "todo") s0 =
        .ret l (.ok r, s') →
      ∃ (w : Val) (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL), r = .ret w ∧
        (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := oracleOf6 p m "todo") s' w) ∧ μ.Le μ' ∧
        VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧ LogExt x.log x'.log ∧
        cv'.s0 = cv.s0 ∧ cl'.s0 = cl.s0 ∧ cv'.dt = cv.dt ∧ cl'.f = cl.f ∧
        MidF6R p ws m F genv (oracleOf6 p m "todo") Rq6 AddrAgreeNoArgv fc.blk (isp ++ [.call c'])
          (fc.env.push w) s' μ' x' cv' cl'

/-- **Arms combine**: an arm for `B₁` and an arm for `B₂` give the arm for `B₁ ∨ B₂` (so the
`malloc` and `free` arms are proved separately). -/
theorem declResumeArm_or {B₁ B₂ : Libc.Fn → Prop} (h₁ : DeclResumeArm B₁) (h₂ : DeclResumeArm B₂) :
    DeclResumeArm fun b => B₁ b ∨ B₂ b := by
  intro p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx hc hdc hB
  obtain ⟨b, hb, hb' | hb'⟩ := hB
  · exact h₁ p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx hc hdc
      ⟨b, hb, hb'⟩
  · exact h₂ p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx hc hdc
      ⟨b, hb, hb'⟩

/-! ## 2. Helpers -/

/-- `MidF6R`'s `MemF6` keeps `μ.ι` injective. -/
theorem midF6R_inj {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {Rq : VPos → List Equiv.Whole.F6.Req6} {Ad : PtrMap → Mem → Prop} {lb : Label}
    {isp : List Inst} {ρ : Env} {s : St} {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL}
    (h : MidF6R p ws m F genv o Rq Ad lb isp ρ s μ x cv cl) : μ.ι.Injective := by
  obtain ⟨_, _, _, _, _, _, _, hMB, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, hMF, -⟩ := hMB
  exact hMF.inv.rel.inj

/-- **An `.ok` call of a declaration names an existing declaration**: otherwise `init`'s
`Module.decl?` fails (ill-formed), and so does the call. -/
theorem decl_of_call_ok {m : Module} {o : Orc} {c : CallTarget} {d : DeclId} {s0 s' : St}
    {l : List Event} {r : Ret} (hc : c.code = .decl d)
    (h : (haveI : Who := Who.main; Module.call {} m c).run o s0 = .ret l (.ok r, s')) :
    ∃ dc, m.decls[d]? = some dc := by
  letI : Who := Who.main
  cases hd : m.decls[d]? with
  | some dc => exact ⟨dc, rfl⟩
  | none =>
    exfalso
    have hi : (IR.init {} m c : M CallFrame).run o s0 =
        .ret [] (.error (.illFormed "call: no such declaration"), s0) := by
      unfold IR.init; rw [hc]
      have : m.decl? d = (throwIllFormed "call: no such declaration" : M Decl) := by
        unfold Module.decl?; rw [hd]
      dsimp only; rw [this]; rfl
    unfold Module.call at h
    rw [callBig_unfold] at h
    change (IR.init {} m c >>= _).run o s0 = _ at h
    rw [SemM.run_bind_error hi] at h
    cases h

/-! ## 3. The wrapper -/

/-- **`RetF6OfCallDecl` from the two arms** (`ArgvStrChainEnv.RetF6OfCallDecl`'s body, verbatim): a
pending declaration call related by `CallF6` at `s0` that returned `r` at `s'` gives `RetF6` at the
link `decl c s0 sv sl dt fc`, at `μ' ≥ μ` and `x'`, with `ChainCtx` kept and the suspended stack moved
(`stackMove`). The declaration is one of F6's four built-ins (`Corr.DeclsBuiltin`), so one of the
arms applies. -/
theorem retF6_of_callF6_decl_of_arms
    (hP : DeclResumeArm fun b => b = .puts ∨ b = .putchar)
    (hM : DeclResumeArm fun b => b = .malloc ∨ b = .free) :
    ∀ p ws m F genv f fn l1 s1, ChainSetting p ws m F genv f fn l1 s1 →
      ∀ (μ : MemMap) (x : VPos) (c : CallTarget) (d : DeclId) (s0 s' : St) (l : List Event)
        (r : Ret) (st : List CallFrame) (sv : FusedS) (sl : St) (dt : dtyp) (fc : FnFrame),
        ChainCtx p ws m μ s1.mem.blocks.size → c.code = .decl d →
        CallF6 p ws m F genv (oracleOf6 p m "todo") μ x (.decl c s0 sv sl dt fc) c s0 →
        (haveI : Who := Who.main; Module.call {} m c).run (oracleOf6 p m "todo") s0 =
          .ret l (.ok r, s') →
        StackF6 p ws m F genv (oracleOf6 p m "todo") μ x (.decl c s0 sv sl dt fc) st →
        ∃ (μ' : MemMap) (x' : VPos), ChainCtx p ws m μ' s1.mem.blocks.size ∧
          RetF6 p ws m F genv (oracleOf6 p m "todo") μ' x' (.decl c s0 sv sl dt fc) r s' ∧
          StackF6 p ws m F genv (oracleOf6 p m "todo") μ' x' (.decl c s0 sv sl dt fc) st := by
  intro p ws m F genv f fn l1 s1 hSet μ x c d s0 s' l r st sv sl dt fc hCtx hc hCF hrun hSt
  obtain ⟨sv', sl', dt', fc', hlk, cv, cl, isp, c', hv, hl, hdt, hclf, hisp, hhead, hcal, hbc, hMR⟩ :=
    (callF6_decl_iff hc).1 hCF
  cases hlk
  obtain ⟨dc, hdc⟩ := decl_of_call_ok hc hrun
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hSet.1.2.1.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hSet.1.1)
  obtain ⟨b, hb, hb4⟩ := hdb d dc hdc
  have hArm : ∃ (w : Val) (μ' : MemMap) (x' : VPos) (cv' : SegV) (cl' : SegL), r = .ret w ∧
      (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := oracleOf6 p m "todo") s' w) ∧ μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      LogExt x.log x'.log ∧ cv'.s0 = cv.s0 ∧ cl'.s0 = cl.s0 ∧ cv'.dt = cv.dt ∧ cl'.f = cl.f ∧
      MidF6R p ws m F genv (oracleOf6 p m "todo") Rq6 AddrAgreeNoArgv fc.blk (isp ++ [.call c'])
        (fc.env.push w) s' μ' x' cv' cl' := by
    rcases hb4 with h | h | h | h
    · exact hM p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx hc hdc
        ⟨b, hb, .inl h⟩ hclf hisp hhead hcal hbc hMR hrun
    · exact hM p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx hc hdc
        ⟨b, hb, .inr h⟩ hclf hisp hhead hcal hbc hMR hrun
    · exact hP p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx hc hdc
        ⟨b, hb, .inl h⟩ hclf hisp hhead hcal hbc hMR hrun
    · exact hP p ws m F genv f fn l1 s1 hSet μ x d dc c c' fc cv cl isp s0 s' l r hCtx hc hdc
        ⟨b, hb, .inr h⟩ hclf hisp hhead hcal hbc hMR hrun
  obtain ⟨w, μ', x', cv', cl', rfl, hpw, hle, hVS, hcl, hlog, hv', hl', hdt', hf', hM'⟩ := hArm
  obtain ⟨hCW, hp, hrh, -, ⟨b2, hb2⟩, ⟨b1, hb1⟩⟩ := hCtx
  exact ⟨μ', x', ⟨hCW, hp, hrh, midF6R_inj hM', ⟨b2, hle.ι _ _ hb2⟩, ⟨b1, hle.ι _ _ hb1⟩⟩,
    retF6_decl_iff.2 ⟨w, rfl, hpw, cv', cl', isp, c', hf'.trans hclf, hisp, hM', hv'.trans hv,
      hl'.trans hl, hdt'.trans hdt⟩,
    stackMove p m _ ws F genv μ μ' x x' _ st hSt hle hVS hcl hlog⟩

end Equiv.Whole.ArgvStrEq
