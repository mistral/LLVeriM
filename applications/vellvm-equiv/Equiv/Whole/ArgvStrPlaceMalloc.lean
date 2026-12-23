import Equiv.Whole.ArgvStrPlaceTick
import Equiv.Whole.ArgvStrAccInst
import Equiv.Whole.OtherIntrStepF6
import Equiv.Whole.GlueF6Step

/-!
# F4's `malloc` arm at the caller's block position

`StrPlace.malloc` (`ArgvStrLock`, F4) asks, at an environment frame acting for `malloc` of `k` bytes
whose success answer (at the tick) is not `1`, that the oracle's answer at the tick after is `PlaceAt`
at size `k` and alignment `16`. This file proves it **at the caller's position**: from one
`R_F6` mid-block position (`ArgvStrAccInst.MidBlockF6At`) whose Vellvm head is a call of `malloc`.
The chain holds the environment frame against that position and supplies the three
correspondence facts (the frame's first argument is the call's first operand's value at `(s, ρ)`, the
frame's internal tick is `tick s .int`, and the occupied ranges are `s.mem`'s; for the last,
`placeAt_congr_occupied`).

* `strPlace_malloc_of_mid` (generic in the position's dead list, block invariant and `wild`, at the
  oracle invariant over `Rq6`, given `¬ BadPlace F x`): the L-side instruction at the position is a
  `call cc`; the success answer `o.int (tick s .int)` is not `1`; `cc`'s first operand has an
  `i64` value at `(s, ρ)` (so the last clause is not vacuous); and for every such value `k`,
  `PlaceAt s.mem k.toNat 16 (o.int (tick s .int + 1))`.
* `strPlace_malloc_of_mid6`: the same at `R_F6`'s setting (`wild = true`, `deadF4`, `InvF6`), with
  `Reach6 p F x` and `RunHypF6 p` in place of `¬ BadPlace` (`GlueF6Step.runHypF6_not_bad6`).
* `placeAt_congr_occupied`: `PlaceAt` reads only the occupied ranges.

Route: `OtherIntrF6.mallocHead6_decode` decodes the head (the call's literal `i64` argument `nn`, the
L-side `call cc`, Vellvm's step from `x`); `Rq6 x` at a `malloc` head is
`[.base .free, .place (nextAddr x.st.1 8).toNat]`; `¬ BadPlace`'s `malloc` disjunct gives `PlaceOk`
at size `(litInt nn % 2^64).toNat` (as in `OtherIntrF6.mallocArm6`); `ArgvStrPlaceTick.placeAt_tick`
at `j = 1` and `int_at_tick` at `j = 0` give the two answers; the operand is the constant
`.int 64 (litBV 64 nn)` (`InstRel.call`'s `ArgsRel`), so `k = litBV 64 nn`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RunHypF3 (VPos FTab)
open Equiv.Whole.RelF6 (MemF6 InvF6)
open Equiv.Whole.F6 (Reach6 VStep6 Rq6 Req6 OracleFrom6 RunHypF6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`PlaceAt` reads only the occupied ranges**: two memories with the same `occupied` give the
same `PlaceAt`. -/
theorem placeAt_congr_occupied {mem mem' : Mem} (hocc : mem'.occupied = mem.occupied)
    {size align c : Nat} (h : PlaceAt mem size align c) : PlaceAt mem' size align c := by
  unfold PlaceAt at h ⊢
  rw [hocc]; exact h

/-- **F4's `malloc` arm at the caller's position.** At an `R_F6` mid-block position
(`MidBlockF6At` at the oracle invariant over `Rq6`, any dead list `dead`, block invariant `inv` and
`wild`) whose Vellvm head `i` calls `malloc`, and where `x` is not a `BadPlace`: the L-side
instruction at the position (index `isp.length` of block `lb`) is a call `cc`, the success answer at
the tick is not `1`, `cc`'s first operand has a value `.int 64 (.val k)` at `(s, ρ)` (the constant
`litBV 64 nn` of the call's literal size), and for every such value `k` of that operand, the
answer at the tick after is `PlaceAt s.mem k.toNat 16` (`StrPlace.malloc`'s conclusion, at the
caller's memory and tick). -/
theorem strPlace_malloc_of_mid {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) {μ : MemMap} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : Equiv.Whole.RelF1.HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    {dead : List local_id} {inv : Env → Mem → Prop} {x : VPos} {wild : Bool} {lb : Label}
    {isp : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d dead cv cl
      (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o x) inv (some x) wild lb isp ρ s)
    (hB : ¬ F6.BadPlace F x) {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    (hcode : x.top.code = i :: c)
    (hli : GlueF4.libIntr? i = some (string.ofString "malloc")) :
    ∃ (b : Block) (cc : LLVM2Lean.IR.Call) (isr : List Inst),
      cl.fn.blocks[lb]? = some b ∧ b.insts = isp ++ .call cc :: isr ∧
      b.insts[isp.length]? = some (.call cc) ∧
      o.int (FVM.HasTicks.tick s .int) ≠ 1 ∧
      (∃ (a : Arg) (k : BitVec 64), cc.args.head? = some a ∧ OpdVal o s ρ a.val (.int 64 (.val k))) ∧
      ∀ (a : Arg) (k : BitVec 64), cc.args.head? = some a →
        OpdVal o s ρ a.val (.int 64 (.val k)) →
          PlaceAt s.mem k.toNat 16 (o.int (FVM.HasTicks.tick s .int + 1)) := by
  letI : Who := Who.main
  obtain ⟨b, vb, sc0, pre, rest, isr, st, hb, hvb, -, hsc, hcodeV, hins, hCR, -, -, -, -, hMF, -, -,
    -, -, -, -, hPos, -, -, -, -, -, hT⟩ := hM
  obtain ⟨-, hcx, -, hst⟩ := hPos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | @cons _ _ _ _ _ iL isr' hI _ _ =>
  obtain ⟨y, t, sz, nn, anns, pa, cc, rfl, rfl, rfl, h64, -, -, -, -, -, -, -, -, -, ⟨x', hs⟩, -⟩ :=
    Equiv.Whole.OtherIntrF6.mallocHead6_decode p ws m F genv o hC hp hH hb hvb hsc hcodeV hins hI hT
      hst hcode hli
  -- `Rq6` at the `malloc` head
  have hhm : (GlueF4.headMalloc x).isSome = true := by
    unfold GlueF4.headMalloc; rw [hcode]
    simp [Equiv.Sim.MallocSim4.isMallocExp_malloc]
  have hRq : Rq6 x = [.base .free, .place (Equiv.Whole.RunHypF3.nextAddr x.st.1
      GlueF4.mallocAlign.toNat).toNat] := by
    unfold Rq6; rw [hcode]; simp only [hhm, ite_true]
  -- the success answer at `j = 0`
  have hok : o.int (FVM.HasTicks.tick s .int) ≠ 1 := by
    have h0 := int_at_tick hT hs (j := 0) (by rw [hRq]; rfl)
    rw [Nat.add_zero] at h0
    rw [h0]; simp [Equiv.Whole.F6.Req6.ans, Equiv.Ops.FOracle.Req.ans]
  -- `PlaceOk` from `¬ BadPlace` (its `malloc` disjunct), as in `OtherIntrF6.mallocArm6`
  obtain ⟨xv, hxv⟩ : ∃ v, v = Vellvm.Numeric.Integers.repr sz
      (Vellvm.Semantics.Attributes.denote_int_syntax nn) := ⟨_, rfl⟩
  have hpl : F6.PlaceOk x.st.1 (Equiv.Corr.litInt nn % 2 ^ 64).toNat F6.mallocAlignL
      (Equiv.Whole.RunHypF3.nextAddr x.st.1 GlueF4.mallocAlign.toNat) := by
    refine Classical.byContradiction fun hno => hB ?_
    refine .inr ⟨DTYPE_Base (DTYPE_I sz), EXP_Integer nn,
      DVALUE_Base (.DVALUE_I sz xv), .DVALUE_I sz xv, ?_, ?_, rfl, ?_⟩
    · unfold GlueF4.headMalloc; rw [hcode]
      simp [Equiv.Sim.MallocSim4.isMallocExp_malloc]
    · apply Equiv.Whole.RelF3Excused.evalTo_atom3
      simp [Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal,
        denote_int_syntax_as_int, coerce_integer_to_int, hxv]
      rfl
    · have hun : (Vellvm.Numeric.Integers.unsigned sz xv).toInt = Equiv.Corr.litInt nn % 2 ^ 64 := by
        rw [hxv, Equiv.Bridge.Int.unsigned_repr_toInt]
        simp only [Equiv.Corr.litInt]
        simp only [Vellvm.Semantics.Attributes.denote_int_syntax, h64]
      rw [dvalue_base_int_unsigned, Equiv.Bridge.Num.Z_to_N_toNat]
      exact fun h => hno (by rw [← hun]; exact h)
  -- the L-side operand is the constant `litBV 64 nn`
  cases hI with
  | call hCall =>
  have hA := hCall.args
  generalize hca : cc.args = as at hA
  generalize hcps : (Equiv.Corr.calleeAttrs m cc.callee).1 = cps at hA
  cases hA with
  | @cons _ _ _ _ a' _ _ _ _ _ hO hA' =>
  generalize hav : a'.val = av at hO
  cases hO with
  | const hc =>
  cases hc with
  | int =>
  have hval : ∀ k : BitVec 64, OpdVal o s ρ a'.val (.int 64 (.val k)) → k = Equiv.Corr.litBV 64 nn := by
    intro k hv
    rw [hav] at hv
    obtain ⟨l, s', hrun⟩ := hv
    rw [h64] at hrun
    simp only [LLVM2Lean.IR.Opd.eval_const, LLVM2Lean.IR.Const.eval_int] at hrun
    simp only [FVM.SemM.run_pure, FVM.T.ret.injEq, Prod.mk.injEq, Except.ok.injEq,
      Val.int.injEq] at hrun
    have h2 := hrun.2.1.2
    cases h2; rfl
  refine ⟨b, cc, isr', hb, hins, by simp [hins], hok,
    ⟨a', Equiv.Corr.litBV 64 nn, by rw [hca]; rfl, by
      rw [hav, h64]; exact ⟨[], s, by simp only [LLVM2Lean.IR.Opd.eval_const,
        LLVM2Lean.IR.Const.eval_int]; rfl⟩⟩, ?_⟩
  intro a k ha hv
  rw [hca] at ha
  simp only [List.head?_cons, Option.some.injEq] at ha
  subst ha
  have hk := hval k hv
  subst hk
  have hnb : (Equiv.Corr.litBV 64 nn).toNat = (Equiv.Corr.litInt nn % 2 ^ 64).toNat := by
    simp only [Equiv.Corr.litBV, BitVec.toNat_ofInt]
    simp only [Equiv.Corr.litInt]
    norm_cast
  rw [← hst] at hMF
  have hpl' := placeAt_tick hT hs (j := 1) (by rw [hRq]; rfl) hMF hpl
  rw [hnb]
  exact hpl'

/-- **F4's `malloc` arm at `R_F6`'s setting**:
`strPlace_malloc_of_mid` at `wild = true`, the dead list `deadF4 (lower p) d` and the block
invariant `InvF6 μ (argvOf d) x cl · · true`, with `¬ BadPlace F x` from `Reach6 p F x` and
`RunHypF6 p` (`GlueF6Step.runHypF6_not_bad6`; `BadPlace` is `Bad6`'s second disjunct). -/
theorem strPlace_malloc_of_mid6 {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module} {F : FTab}
    {genv : rmap dvalue} {o : Orc} (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hp : Equiv.Fragment.InF6 p) (hRH : RunHypF6 p) {μ : MemMap} {w : FnWit} {d : VDef}
    {cv : SegV} {cl : SegL}
    (hH : Equiv.Whole.RelF1.HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    {x : VPos} (hR : Reach6 p F x) {lb : Label} {isp : List Inst} {ρ : Env} {s : St}
    (hM : MidBlockF6At (Equiv.Corr.lower p) μ F m o genv w d
      (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (OracleFrom6 (VStep6 (Equiv.Corr.lower p) F) Rq6 o x)
      (fun ρ mem => InvF6 μ (Equiv.Corr.argvOf d) x cl ρ mem true) (some x) true lb isp ρ s)
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} (hcode : x.top.code = i :: c)
    (hli : GlueF4.libIntr? i = some (string.ofString "malloc")) :
    ∃ (b : Block) (cc : LLVM2Lean.IR.Call) (isr : List Inst),
      cl.fn.blocks[lb]? = some b ∧ b.insts = isp ++ .call cc :: isr ∧
      b.insts[isp.length]? = some (.call cc) ∧
      o.int (FVM.HasTicks.tick s .int) ≠ 1 ∧
      (∃ (a : Arg) (k : BitVec 64), cc.args.head? = some a ∧ OpdVal o s ρ a.val (.int 64 (.val k))) ∧
      ∀ (a : Arg) (k : BitVec 64), cc.args.head? = some a →
        OpdVal o s ρ a.val (.int 64 (.val k)) →
          PlaceAt s.mem k.toNat 16 (o.int (FVM.HasTicks.tick s .int + 1)) :=
  strPlace_malloc_of_mid hC hp hH hM
    (fun hb => GlueF6Step.runHypF6_not_bad6 hRH hR (.inr (.inl hb))) hcode hli

end Equiv.Whole.ArgvStrEq
