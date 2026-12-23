import Equiv.Whole.ArgvStrChain

/-!
# argc-drop C: coverage of the chain cases

`chainCases_cover : ChainCover` is `ArgvStrChain`'s coverage premise of `chainStmt_of_cases`.
It shows that every machine step `machineT {} m o y = .ret l' (.inl y')` from a reached
configuration `y` with `ChainF6 … y` is in one of the cases 2 to 6. The proof splits on the
machine state `y.1`. Only two states are in no case:
* `.ret r []` and a pending call of a block address. These have no `.inl` step
  (`machineT_ret_nil_not_inl`, `machineT_call_block_not_inl`).
* A function frame whose head is a call of an `.indirect` callee. `ChainF6` refutes it
  (`chainF6_head_not_indirect`): `MidBlockF6At` relates the head by `CodeRel`, and `CalleeRel` has
  no `.indirect` case (`instRel_not_indirect`).

No premise: the theorem is `ChainCover` itself. Axioms: `propext`, `Classical.choice`,
`Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Whole.F6 (oracleOf6)
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

namespace Equiv.Whole.ArgvStrEq

/-! ## 1. Machine facts -/

/-- `.ret r []` ends the run: no `.inl` step. -/
theorem machineT_ret_nil_not_inl {m : Module} {o : Orc} {r : Ret} {s : St} {l : List Event}
    {y : MCfg} : machineT {} m o (.ret r [], s) ≠ .ret l (.inl y) := by
  intro h
  unfold machineT SemM.cstep at h
  simp only [mstep_ret_nil, SemM.run_pure] at h
  cases h

/-- A pending call of a block address is UB (`init`): no `.inl` step. -/
theorem machineT_call_block_not_inl {m : Module} {o : Orc} {c : CallTarget} {st : List CallFrame}
    {s : St} {f : FnId} {lb : Label} (hc : c.code = .block f lb) {l : List Event} {y : MCfg} :
    machineT {} m o (.call c st, s) ≠ .ret l (.inl y) := by
  intro h
  unfold machineT SemM.cstep at h
  simp only [mstep_call, SemM.run_map] at h
  have hi : (haveI : Who := Who.main; ((sem {} m).init c : M CallFrame)) =
      ub "call: the callee is a block address" := by
    simp only [sem, LLVM2Lean.IR.init, hc]
  rw [hi, ub, SemM.run_throw] at h
  cases h

/-! ## 2. No indirect call at a related frame -/

/-- A related instruction is never a call of an `.indirect` callee (`CalleeRel` relates `@s` only to
a definition, a declaration or a memory intrinsic). -/
theorem instRel_not_indirect {m : Module} {sc : Equiv.Corr.Scope}
    {id : Vellvm.Syntax.LLVMAst.instr_id} {ins : Equiv.Corr.VInstr} {md : Equiv.Corr.VMd}
    {c : Call} {q : Opd} (hI : Equiv.Corr.InstRel m sc id ins md (.call c))
    (hq : c.callee = .indirect q) : False := by
  cases hI with
  | op he => cases he
  | call hC =>
    obtain ⟨s, -, -, hR, -⟩ := hC
    rw [hq] at hR
    cases hR

/-- **At a `ChainF6` function frame, the head is not an `.indirect` call**: `FrameF6At`'s
`MidBlockF6At` relates the rest of the block (`b.insts = isp ++ isr`, `isp.length = fr.pc`) by
`CodeRel`, so the head `isr[0]` is `InstRel`-related. -/
theorem chainF6_head_not_indirect {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue} {o : Orc}
    {sb : BlockId} {fr : FnFrame} {st : List CallFrame} {s : St} {c : Call} {q : Opd}
    (hC : ChainF6 p ws m F genv o sb (.exec (.fn fr) st, s))
    (hhd : headInst m fr = some (.call c)) (hq : c.callee = .indirect q) : False := by
  obtain ⟨μ, x, -, -, ⟨cv, cl, isp, -, hfn, hlen, -, d, w, hH, -, -, -, hM, -⟩, -⟩ := hC
  obtain ⟨b, vb, sc0, pre, rest, isr, stv, hb, -, -, -, -, hins, hCR, -⟩ := hM
  have hf : m.funcs[fr.fn]? = some cl.fn := hfn ▸ hH.1
  have hi : b.insts[fr.pc]? = some (.call c) := by
    simpa [headInst, hf, hb] using hhd
  rw [hins, ← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
  cases hCR with
  | nil => simp at hi
  | cons hI _ _ =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact instRel_not_indirect hI hq

/-! ## 3. Coverage -/

/-- **Coverage of the chain cases** (`ChainCover`): every step that continues from a related,
reached configuration is in one of the cases 2 to 6. By machine state:
* `.call c st`: `c.code = .fn g` is case 4, `.decl d` case 6; `.block` is UB at `init`
  (`machineT_call_block_not_inl`).
* `.exec (.fn fr) st`: no head is case 3; a non-call head or an `.intrinsic` call is case 2; a
  `.defined`/`.external` call is case 4; an `.indirect` call is refuted from `ChainF6`
  (`chainF6_head_not_indirect`).
* `.exec (.env e) st` is case 6.
* `.ret r (.fn fr :: st)` is case 5, `.ret r (.env e :: st)` case 6; `.ret r []` ends the run
  (`machineT_ret_nil_not_inl`). -/
theorem chainCases_cover : ChainCover := by
  intro p ws m F genv f fn l s1 _hS y y' l' _hR hC hst
  obtain ⟨y1, s⟩ := y
  match y1, hC, hst with
  | .call c st, _, hst =>
    match hcc : c.code with
    | .fn g => exact .inr (.inr (.inl (.inr ⟨c, st, g, rfl, hcc⟩)))
    | .decl d => exact .inr (.inr (.inr (.inr (.inl ⟨c, st, d, rfl, hcc⟩))))
    | .block g lb => exact absurd hst (machineT_call_block_not_inl hcc)
  | .exec (.fn fr) st, hC, _ =>
    match hh : headInst m fr with
    | none => exact .inr (.inl ⟨fr, st, rfl, hh⟩)
    | some i =>
      by_cases hk : ∃ c, i = .call c
      · obtain ⟨c, rfl⟩ := hk
        match hq : c.callee with
        | .intrinsic ii =>
          exact .inl ⟨fr, st, .call c, rfl, hh, fun c' hc' => by
            cases hc'; exact ⟨ii, hq⟩⟩
        | .defined g =>
          exact .inr (.inr (.inl (.inl ⟨fr, st, c, rfl, hh, .inl ⟨g, hq⟩⟩)))
        | .external d =>
          exact .inr (.inr (.inl (.inl ⟨fr, st, c, rfl, hh, .inr ⟨d, hq⟩⟩)))
        | .indirect q => exact (chainF6_head_not_indirect hC hh hq).elim
      · exact .inl ⟨fr, st, i, rfl, hh, fun c hc => absurd ⟨c, hc⟩ hk⟩
  | .exec (.env e) st, _, _ => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨e, st, rfl⟩)))))
  | .ret r (.fn fr :: st), _, _ => exact .inr (.inr (.inr (.inl ⟨r, fr, st, rfl⟩)))
  | .ret r (.env e :: st), _, _ => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨r, e, st, rfl⟩)))))
  | .ret r [], _, hst => exact absurd hst machineT_ret_nil_not_inl

end Equiv.Whole.ArgvStrEq
