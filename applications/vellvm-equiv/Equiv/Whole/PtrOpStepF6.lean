import Equiv.Whole.WalkStepF6
import Equiv.Whole.WalkOkF6
import Equiv.Sim.InstrF6Ptr
import Equiv.Sim.OpdPtrF6
import Equiv.Corr.FactsF6Heads
import Equiv.Whole.GlueF6Step
import Equiv.Whole.GlueF6NullBlk
import Equiv.Whole.GepFactsF6
import Equiv.Whole.StepSideF6
import Equiv.Sim.InstrF6Mem
import Equiv.Whole.AARelocSinkOpd
import Equiv.Whole.RelF6ReadersAA

import Equiv.Whole.LogClosedAt
/-!
# F6a's address-operation code step (`WalkStepF6.PtrOpStep6`)

`PtrOpStep6` is `WalkStep6` at a head of class `ptrOp`: `ptrtoint`, `inttoptr`, the other
impure conversions, and `icmp` at `ptr`. `ptrOpStep6` proves it **on F6a** (`F6.InF6a`, the scope of
`equiv_F6a`): the premise `hi2p : F6.noIntToPtr p = true` rules out every `inttoptr` head. Full-F6
`inttoptr` needs a `PtrRel` for LLVM2Lean's stamped `noprov` and an F6 form of `LocalsLiveF6`.
The proof is `ptrOpSimNI6`, which needs no `hi2p` and excludes `inttoptr` heads by `isI2P = false`;
`PtrOpI2PF6` uses it for the full-F6 form from the named `inttoptr` arm.

## Route

* `ptrtoint` and `icmp ptr`: per-instruction steps `InstrF6Ptr.ptrtoint_step` and
  `InstrF6Ptr.icmpPtr_step`, lifted through the walk.
* An `unsupported` (no-claim) outcome of LLVM2Lean comes from observing an `unnamed_addr` block
  (`Mem.unnamedAt`). Through `hun` it is `F6.BadUnnamedObs`, so the segment is `ExcusedV6`.
* `ptrtoaddr`/`addrspacecast` have no `Corr.InstRel` case (`convTr` maps only `ptrtoint`/`inttoptr`),
  so `Mid6`'s `CodeRel` excludes them.

## Premises (each one's discharger)

| premise | statement | discharged by |
|---------|-----------|---------------|
| `hC` | `CorrWith ws (lower p) m` for the conclusion's `ws` | `StepParts6`'s `hS` (as for `OpStep6`) |
| `hc`, `hp`, `hrun` | `CorrP p m`, `InF6 p`, `RunHypF6 p` | `equiv_F6_of_parts'` (as for `TermStep6`) |
| `hi2p` | `F6.noIntToPtr p = true` | `InF6a`'s second conjunct |
| `hr` | `PtrToIntRange6 p`, read at the head through `evalTo_atom5'` | `RunHypF6`'s `StoreInRange` `BadPtrIntRange` arm: `ptrToIntRange6_of_runHyp` (this file); `ptrOpStep6'` takes it so |
| `hAS` | `ArgvSealedOpd p F` (`hna` at the program level; `InstrF6Mem.ArgvSealedOpd`'s text), read per operand through `notArgvVal_of_sealed` | `ArgvSealedF6.argvSealed_opd`, from `CorrWith` (`hC`), `hp`, `NoWildAccess p` (`hrun`'s clause 4) and its own premises `hS0 : EntrySealedP p`, `hOD : OpDeepAids p` and `hPG : ProvGe2 p F`, which the glue supplies |
| `hMPS`, `hSBR` | `MemPtrsCodeF6.MemPtrsCode6 p F`, `StoreNoBVR6 p ws m F genv o` | `walkStep6On_of_sim`'s own named premises, passed through as `OpStepF6.opStep6` does |
| `hgl` (inside, both arms) — closed | `GlueF6NullBlk.GlueInvF6 μ s.mem` = `NullBlk` ∧ `NoLabelMapped`: `hN`, `hlab` of the steps | `MemF6.glue`: `hMF.glue` |
| `hun` (inside, both arms) — closed | `RelF6.UnnamedOk6`: a mapped `unnamed` block is an `unnamed_addr` aid | `CodeStep6`'s `hUO`; rule 6: `GlueF6Step.unnamedOk6_of_none` / `not_unnamedOk6` |

Status: both arms (`icmp ptr`, `ptrtoint`) are proved; the other conversions are refuted
(`Pure`/`Bitcast`/`Ptrtoaddr`/`Addrspacecast` by `cls6`/`convTr`, `Inttoptr` by `hi2p`). Nothing is
left open: `hgl` (one `have` per arm, about the intro'd `μ`/`s`) is `hMF.glue` (`MemF6.glue`), and
`hun` is `CodeStep6`'s `hUO`.
`LocalsLive6` is `GepFactsF6.localsLive6_of_liveF6`, the same lemma as `InstrF6Mem`'s.
`hna` is the theorem premise `hAS`. The proof uses `walkStep6On_of_sim`.
Both arms' `StepSide6` is `stepSide6_intRes`, a use of `StepSideF6.stepSide6_fresh` with
`hroot`/`hleaf` vacuous for an integer result.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith CorrP FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt EvalTo)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 RunHypF6 UnnamedAid)
open Equiv.Whole.WalkStepF6 (PtrOpStep6 cls6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

namespace Equiv.Whole.PtrOpStepF6

/-! ## The run premises -/

/-- **`hr` at the run level**: at a reached `ptrtoint ptr e to iN`, the width is at most 64 or the
operand's Vellvm address lies in `[0, 2^64)` (`InstrF6Ptr.ptrtoint_step`'s `hr`). `RunHypF6`
gives it: `ptrToIntRange6_of_runHyp`. -/
def PtrToIntRange6 (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach6 p F x →
    ∀ (iid : instr_id) (t : dtyp) (e : exp dtyp) (sz : positive) (md : Equiv.Corr.VMd) (c : code dtyp)
      (v : dvalue),
      x.top.code = ((iid, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) t e (DTYPE_Base (DTYPE_I sz)))), md) :: c →
      EvalTo F (some t) e x.st v →
      sz.toNat ≤ 64 ∨ ∀ pp, v = DVALUE_Base (DVALUE_Pointer pp) → Equiv.Bridge.InRange64 pp

/-- **`hr` from the run hypotheses**: `RunHypF6`'s clause 2,
`StoreInRange`, has the arm `¬ BadPtrIntRange`. A wide `ptrtoint`
whose operand is a pointer outside `[0, 2^64)` would be a `BadPtrIntRange` witness. So the glue
discharges `hr` with no new obligation. -/
theorem ptrToIntRange6_of_runHyp {p : Equiv.Fragment.Prog} {Adm : Prop}
    (hrun : Equiv.Whole.F6.RunHypF6X Adm p) : PtrToIntRange6 p := by
  intro F x hR iid t e sz md c v hc hv
  by_cases hsz : sz.toNat ≤ 64
  · exact .inl hsz
  · refine .inr fun pp hpp => ?_
    subst hpp
    exact Classical.byContradiction fun hn =>
      (hrun.2.2.1 F x hR).2 ⟨iid, t, e, sz, md, c, pp, hc, by omega, hv, hn⟩

/-! **`ArgvSealedOpd`, `hna` at the program level**: one premise, as `storeSim6`'s `hAS`. No
operand of a reachable head evaluates to a value with an `argv` aid. One definition,
`InstrF6Mem.ArgvSealedOpd`, is exported here. Its discharge is `ArgvSealedF6.argvSealed_opd`:
`fun x i c op v hx hcode ho he => ArgvSealedF6.argvSealed_opd hC hp hS0 hW hOD hPG hx hcode ho he`
with `hOD : OpDeepAids p` and `hPG : ProvGe2 p F` as its premises. -/
export Equiv.Sim.InstrF6Mem (ArgvSealedOpd)

/-- **`ArgvSealedOpd` at an exemption `E`**: no
operand of a reachable head evaluates to a value with an aid in `E`. At `E := ArgvAid` it is
`ArgvSealedOpd` (`argvSealedOpd_eq`, `rfl`). At the relocation route's `ArgvAid ∨ R` it is the
`NotExemptVal (ArgvAid ∨ R)` stand-in that `NotRelocVal` replaces; it stays a named premise. -/
def ExemptSealedOpd (E : N → Prop) (p : Equiv.Fragment.Prog)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) : Prop :=
  ∀ (x : Equiv.Whole.RunHypF3.VPos) (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp)
    (op : dtyp × exp dtyp) (v : dvalue),
    Equiv.Whole.F6.Reach6 p F x → x.top.code = i :: c → op ∈ Equiv.Corr.instrOpdsD i.1.2 →
    Equiv.Whole.RunHypF3.EvalTo F (some op.1) op.2 x.st v →
    ∀ k ∈ Equiv.Whole.RelF3.dvAids v, ¬ E k

/-- `ArgvSealedOpd` is `ExemptSealedOpd ArgvAid`, definitionally. -/
theorem argvSealedOpd_eq (p : Equiv.Fragment.Prog) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) :
    ArgvSealedOpd p F = ExemptSealedOpd Equiv.Whole.RelF6.ArgvAid p F := rfl

/-- `ExemptSealedOpd E` in `InstrF6Ptr`'s form (`NotExemptVal E`) at an operand's F5 atom value
(`notArgvVal_of_sealed` generic in `E`). The arms read the head form instead
(`AARelocSink.exemptHeadOpd_ptrtoint`/`_icmp`); the sealed form's operand read is the one that
`AARelocSinkOpd`'s docstrings cite. -/
theorem notExemptVal_of_sealed {E : N → Prop} {p : Equiv.Fragment.Prog}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    (hAS : ExemptSealedOpd E p F) {x : VPos} {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    {op : dtyp × exp dtyp} (hx : Reach6 p F x) (hcode : x.top.code = i :: c)
    (ho : op ∈ Equiv.Corr.instrOpdsD i.1.2) {v : dvalue}
    (hv : Equiv.Sim.OpdF5.atomVal5 (Equiv.Sim.VInstr.locals x.st) (Equiv.Sim.VInstr.globals x.st)
      (some op.1) op.2 = some v) : Equiv.Sim.InstrF6Ptr.NotExemptVal E v := by
  intro q aid hq hqa
  have he : EvalTo F (some op.1) op.2 x.st v := fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r _ _ k _ _ hv
  refine hAS x i c op v hx hcode ho he aid ?_
  subst hq
  rcases q with ⟨a, pr⟩
  simp only at hqa
  subst hqa
  simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?]

/-- **`ExemptSealedOpd` gives the head form**':
the operands of `F6.headAddrObs` are operands of the head (`AARelocSink.headAddrObs_sub`), so every
`ExemptSealedOpd E` gives `AARelocSink.ExemptHeadOpd E` (`exemptHeadOpd_of_sealed`,
generic in `E`). The `_rq` arms are the `_hd` arms through it. -/
theorem exemptHeadOpd_of_exemptSealed {E : N → Prop} {p : Equiv.Fragment.Prog}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} (hAS : ExemptSealedOpd E p F) :
    Equiv.Whole.AARelocSink.ExemptHeadOpd E p F := by
  intro x hx _ _ o ho v hv q aid hq hqa
  obtain ⟨i, c, hc⟩ : ∃ i c, x.top.code = i :: c := by
    revert ho; simp only [Equiv.Whole.F6.headAddrObs]; split <;> simp_all
  refine hAS x i c o v hx hc (Equiv.Whole.AARelocSink.headAddrObs_sub hc ho) hv aid ?_
  subst hq
  obtain ⟨a, pr⟩ := q
  simp only at hqa
  subst hqa
  simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?]

/-- `ArgvSealedOpd` in `InstrF6Ptr`'s form (`NotArgvVal`) at an operand's F5 atom value. -/
theorem notArgvVal_of_sealed {p : Equiv.Fragment.Prog} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    (hAS : ArgvSealedOpd p F) {x : VPos} {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp}
    {op : dtyp × exp dtyp} (hx : Reach6 p F x) (hcode : x.top.code = i :: c)
    (ho : op ∈ Equiv.Corr.instrOpdsD i.1.2) {v : dvalue}
    (hv : Equiv.Sim.OpdF5.atomVal5 (Equiv.Sim.VInstr.locals x.st) (Equiv.Sim.VInstr.globals x.st)
      (some op.1) op.2 = some v) : Equiv.Sim.InstrF6Ptr.NotArgvVal v := by
  intro q aid hq hqa
  have he : EvalTo F (some op.1) op.2 x.st v := fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r _ _ k _ _ hv
  refine hAS x i c op v hx hcode ho he aid ?_
  subst hq
  rcases q with ⟨a, pr⟩
  simp only at hqa
  subst hqa
  simp [Equiv.Whole.RelF3.dvAids, Equiv.Bridge.VPtr.aid?]

/- `hun` is `GlueF6Step.UnnamedOk6`. Rule 6: `GlueF6Step.unnamedOk6_of_none` (instance) and
`not_unnamedOk6` (mutation).
Aliases: the elaborator's `unnamed` name set also takes aliases of unnamed symbols
(`Frontend/Elab/Module.lean`, the `rm.aliases` loop). An alias gets no block of its own: it names
its aliasee's symbol. The `unnamed` bit of a block is set only by `initModuleL`, from
`g.isConst && g.unnamedAddr` for a global and `unnamedFns` for a definition (`IR/Spec/MemModel/Init.lean`).
These are exactly `F6.UnnamedAid`'s two cases. Under `Corr` there are no aliases anyway (`global?`
requires `!g.g_alias`), so `UnnamedAid` covering only globals and definitions loses nothing. -/
open Equiv.Whole.GlueF6Step (UnnamedOk6)

/-! ## The no-claim outcomes: an `unnamed_addr` block

LLVM2Lean's `ptrtoint` and pointer `icmp` refuse (`unsupported`) only on a pointer into an
`unnamed` block, when the operand is related to a Vellvm pointer, the null block is present
(`hN`) and no mapped block is a label block (`hlab`). Such a pointer is `PtrRel.alloc`'s: a Vellvm
pointer of one allocation `aid`, mapped to that block. -/

section NoClaim
open Equiv.Bridge (PtrMap ValRel PtrRel)
open Equiv.Ops.PtrIntAgree (ptrVal_cases plainP_of_ptrRel labelOff?_of_ptrRel ptrIcmp_run_plain
  castVal_ptrtoint_val_run castVal_ptrtoint_np_run)
open Equiv.Sim.InstrF4Mem (EvalsTo)
variable [Who]

/-- A Vellvm pointer of one allocation `aid` whose block LLVM2Lean marks `unnamed`. -/
def UnnamedVal (ι : PtrMap) (mem : Mem) (v : dvalue) : Prop :=
  ∃ a aid blk base, v = DVALUE_Base (DVALUE_Pointer (a, some [aid])) ∧
    ι.blockOf aid = some (blk, base) ∧ mem.unnamedAt blk = true

omit [Who] in
theorem nullBlk_unnamed_label {mem : Mem} (hN : NullBlk mem) :
    mem.unnamedAt 0 = false ∧ mem.labelAt 0 = false := by
  obtain ⟨k0, hk0, -, hk0u, hk0l⟩ := hN
  exact ⟨by simp [Mem.unnamedAt, hk0, hk0u], by simp [Mem.labelAt, hk0, hk0l]⟩

/-- **LLVM2Lean's `ptrtoint` cast on a related pointer**: an integer, or the operand is an
`UnnamedVal`. -/
theorem ptrtoint_cast_cases {ι : PtrMap} (fl : CastFlags) (b : Nat) {v : dvalue} {pp : PPtr}
    (o : Orc) (s : St) (hN : NullBlk s.mem)
    (hlab : ∀ aid b base, ι.blockOf aid = some (b, base) → s.mem.labelAt b = false)
    (hv : ValRel ι (DTYPE_Base DTYPE_Pointer) v (.ptr pp)) :
    (∃ w s', (castVal .ptrtoint fl .ptr (.int b) (.ptr pp) : M Val).run o s =
        .ret [] (.ok (.int b w), s')) ∨ UnnamedVal ι s.mem v := by
  obtain ⟨hu0, hl0⟩ := nullBlk_unnamed_label hN
  have hnp : ∀ pp : PPtr, (∀ q, pp ≠ .val q) → ∃ w s',
      (castVal .ptrtoint fl .ptr (.int b) (.ptr pp) : M Val).run o s = .ret [] (.ok (.int b w), s') :=
    fun pp hp => ⟨_, _, castVal_ptrtoint_np_run fl b pp o s hp⟩
  rcases ptrVal_cases hv with ⟨p, rfl, hp⟩ | ⟨rfl, rfl⟩
  · cases hp with
    | alloc a aid blk base hι =>
      rw [castVal_ptrtoint_val_run]
      cases hu : s.mem.unnamedAt blk
      · left
        simp only [hlab aid blk base hι, StG.addrCaptureBarred_nil, Bool.false_eq_true,
          ↓reduceIte]
        exact ⟨_, _, rfl⟩
      · exact .inr ⟨a, aid, blk, base, rfl, hι, hu⟩
    | nullBlock a =>
      left; rw [castVal_ptrtoint_val_run]
      simp only [hu0, hl0, StG.addrCaptureBarred_nil, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, _, rfl⟩
    | nullBlockWild a =>
      left; rw [castVal_ptrtoint_val_run]
      simp only [hu0, hl0, StG.addrCaptureBarred_nil, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, _, rfl⟩
    | noprovNil a res sole => exact .inl (hnp _ fun _ h => by cases h)
    | noprovWild a res sole => exact .inl (hnp _ fun _ h => by cases h)
  · exact .inl (hnp _ fun _ h => by cases h)

/-- **A refused `ptrtoint` instruction** reads an `UnnamedVal`. -/
theorem ptrtoint_exec_err {ι : PtrMap} (sz : positive) (fl : CastFlags) {v : dvalue} {pp : PPtr}
    (ρ : Env) (a : Opd) (fp : FpCfg) (sl : I2PSlice) (o : Orc) (s : St) (hN : NullBlk s.mem)
    (hlab : ∀ aid b base, ι.blockOf aid = some (b, base) → s.mem.labelAt b = false)
    (he : EvalsTo ρ a o s (.ptr pp)) (hv : ValRel ι (DTYPE_Base DTYPE_Pointer) v (.ptr pp))
    {e : Outcome} {s' : St}
    (hrun : (Inst.exec ρ (.cast .ptrtoint fl .ptr (.int sz.toNat) a) [] fp sl : M Val).run o s =
      .ret [] (.error e, s')) :
    UnnamedVal ι s.mem v := by
  rcases ptrtoint_cast_cases fl sz.toNat o s hN hlab hv with ⟨w, s'', hc⟩ | h
  · simp only [LLVM2Lean.IR.Inst.exec] at hrun
    rw [he, FVM.SemM.run_bind_ok hc, Equiv.Ops.provRes_int] at hrun
    cases hrun
  · exact h

/-- **A refused pointer `icmp`** reads an `UnnamedVal` in one of its operands. -/
theorem icmpPtr_err {ι : PtrMap} (c : icmp) (ss : Bool) {v₁ v₂ : dvalue} {a b : PPtr}
    (o : Orc) (s : St) (hN : NullBlk s.mem)
    (hlab : ∀ aid b base, ι.blockOf aid = some (b, base) → s.mem.labelAt b = false)
    (h₁ : ValRel ι (DTYPE_Base DTYPE_Pointer) v₁ (.ptr a))
    (h₂ : ValRel ι (DTYPE_Base DTYPE_Pointer) v₂ (.ptr b)) {e : Outcome} {s' : St}
    (hrun : (icmpVal (Equiv.Ops.icmpPred c) ss .ptr (.ptr a) (.ptr b) : M Val).run o s =
      .ret [] (.error e, s')) :
    UnnamedVal ι s.mem v₁ ∨ UnnamedVal ι s.mem v₂ := by
  obtain ⟨hu0, -⟩ := nullBlk_unnamed_label hN
  have hpu : ∀ (x : PPtr) (s : St), (pure x : M PPtr).run o s = .ret [] (.ok x, s) := fun _ _ => rfl
  have hpv : ∀ (x : Val) (s : St), (pure x : M Val).run o s = .ret [] (.ok x, s) := fun _ _ => rfl
  have hpl : ∀ {v pp}, ValRel ι (DTYPE_Base DTYPE_Pointer) v (.ptr pp) →
      Equiv.Ops.PtrIntAgree.PlainP pp ∧ pp.labelOff? s.mem = none := by
    intro v pp h
    rcases ptrVal_cases h with ⟨p, -, hp⟩ | ⟨-, rfl⟩
    · exact ⟨plainP_of_ptrRel hp, labelOff?_of_ptrRel hN hlab hp⟩
    · exact ⟨trivial, rfl⟩
  obtain ⟨hpa, hla⟩ := hpl h₁
  obtain ⟨hpb, hlb⟩ := hpl h₂
  have hU : ∀ {v pp}, ValRel ι (DTYPE_Base DTYPE_Pointer) v (.ptr pp) →
      pp.unnamedF (s.mem.fixedP pp) = true → UnnamedVal ι s.mem v := by
    intro v pp h hu
    rcases ptrVal_cases h with ⟨p, rfl, hp⟩ | ⟨-, rfl⟩
    · cases hp with
      | alloc a aid blk base hι => exact ⟨a, aid, blk, base, rfl, hι, by simpa using hu⟩
      | nullBlock a => simp [hu0] at hu
      | nullBlockWild a => simp [hu0] at hu
      | noprovNil => simp [PPtr.unnamedF] at hu
      | noprovWild => simp [PPtr.unnamedF] at hu
    · simp [PPtr.unnamedF] at hu
  have hP := ptrIcmp_run_plain (Equiv.Ops.icmpPred c) ss a b o s hpa hpb hla hlb
  split at hP
  · rename_i hcond
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hcond
    rcases hcond with ⟨hu, -⟩ | ⟨hu, -⟩
    · exact .inl (hU h₁ hu)
    · exact .inr (hU h₂ hu)
  · simp only [icmpVal, Val.asPtr, SemM.run_bind, hpu, hpv, T.ret_bind, hP] at hrun
    cases hrun

/-- **A refused pointer `icmp` instruction** (`icmpPtr_err` through the operands). -/
theorem icmpPtr_exec_err {ι : PtrMap} (c : icmp) (ss : Bool) {v₁ v₂ : dvalue} {pa pb : PPtr}
    (ρ : Env) (a b : Opd) (fp : FpCfg) (sl : I2PSlice) (o : Orc) (s : St) (hN : NullBlk s.mem)
    (hlab : ∀ aid b base, ι.blockOf aid = some (b, base) → s.mem.labelAt b = false)
    (he₁ : EvalsTo ρ a o s (.ptr pa)) (he₂ : EvalsTo ρ b o s (.ptr pb))
    (h₁ : ValRel ι (DTYPE_Base DTYPE_Pointer) v₁ (.ptr pa))
    (h₂ : ValRel ι (DTYPE_Base DTYPE_Pointer) v₂ (.ptr pb)) {e : Outcome} {s' : St}
    (hrun : (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) [] fp sl : M Val).run o s =
      .ret [] (.error e, s')) :
    UnnamedVal ι s.mem v₁ ∨ UnnamedVal ι s.mem v₂ := by
  simp only [LLVM2Lean.IR.Inst.exec, Equiv.Sim.InstrF6Ptr.icmpTr_eq] at hrun
  rw [he₁, he₂] at hrun
  exact icmpPtr_err c ss o s hN hlab h₁ h₂ hrun

omit [Who] in
/-- **Two related LLVM2Lean pointers of one Vellvm pointer have one address**: the same block for an
allocation, and `ofInt a` for the null block (`NullBlk`'s address `0`) and for `noprov`. -/
theorem addr?_eq_of_ptrRel {ι : PtrMap} {m : Mem} (hN : NullBlk m) {p : Equiv.Bridge.VPtr}
    {pa pb : PPtr} (ha : PtrRel ι p pa) (hb : PtrRel ι p pb) : pa.addr? m = pb.addr? m := by
  obtain ⟨k0, hk0, hk0a, -, -⟩ := hN
  have hz : ∀ a : Z, (PPtr.val ⟨0, BitVec.ofInt 64 a.toInt, []⟩).addr? m = some (BitVec.ofInt 64 a.toInt) := by
    intro a
    simp only [PPtr.addr?_val, Mem.addrOf, hk0, Option.map_some, hk0a]
    exact congrArg some (BitVec.zero_add _)
  cases ha with
  | alloc a aid b base hι =>
    cases hb with
    | alloc _ _ b' base' hι' => rw [hι] at hι'; cases hι'; rfl
  | nullBlock a =>
    cases hb with
    | nullBlock => rfl
    | noprovNil => rw [hz]; rfl
  | noprovNil a =>
    cases hb with
    | nullBlock => rw [hz]; rfl
    | noprovNil => rfl
  | noprovWild a =>
    cases hb with
    | noprovWild => rfl
    | nullBlockWild => rw [hz]; rfl
  | nullBlockWild a =>
    cases hb with
    | noprovWild => rw [hz]; rfl
    | nullBlockWild => rfl

/-- **A pointer `icmp` of two operands related to one Vellvm value** (`icmp e, e` with two
LLVM2Lean operands): no address premise. Both sides compare one address with itself
(`ReadersAA.evalBits_self`); LLVM2Lean returns a related value, or refuses on an `UnnamedVal`. -/
theorem icmpPtr_self_exec {ι : PtrMap} (c : icmp) (ss : Bool) {v : dvalue} {pa pb : PPtr}
    (ρ : Env) (a b : Opd) (fp : FpCfg) (sl : I2PSlice) (o : Orc) (s : St) (hN : NullBlk s.mem)
    (hmap : ∀ aid b base, ι.blockOf aid = some (b, base) → ∃ k, s.mem.meta? b = some k)
    (hlab : ∀ aid b base, ι.blockOf aid = some (b, base) → s.mem.labelAt b = false)
    (he₁ : EvalsTo ρ a o s (.ptr pa)) (he₂ : EvalsTo ρ b o s (.ptr pb))
    (h₁ : ValRel ι (DTYPE_Base DTYPE_Pointer) v (.ptr pa))
    (h₂ : ValRel ι (DTYPE_Base DTYPE_Pointer) v (.ptr pb)) :
    ∃ vres, Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v v =
        pure vres ∧
      ((∃ w, (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) [] fp sl : M Val).run o s =
          .ret [] (.ok w, s) ∧ ValRel ι (DTYPE_Base (DTYPE_I 1)) vres w) ∨
        UnnamedVal ι s.mem v) := by
  have hpl : ∀ {pp}, ValRel ι (DTYPE_Base DTYPE_Pointer) v (.ptr pp) →
      Equiv.Ops.PtrIntAgree.PlainP pp ∧ pp.labelOff? s.mem = none := by
    intro pp h
    rcases ptrVal_cases h with ⟨p, -, hp⟩ | ⟨-, rfl⟩
    · exact ⟨plainP_of_ptrRel hp, labelOff?_of_ptrRel hN hlab hp⟩
    · exact ⟨trivial, rfl⟩
  obtain ⟨hpa, hla⟩ := hpl h₁
  obtain ⟨hpb, hlb⟩ := hpl h₂
  have hres : ∃ vres, Vellvm.Semantics.Operations.Compare.eval_icmp ss c
      (DTYPE_Base DTYPE_Pointer) v v = pure vres ∧
      ValRel ι (DTYPE_Base (DTYPE_I 1)) vres (.int 1 (match pa.addr? s.mem, pb.addr? s.mem with
        | some x, some y => (Equiv.Ops.icmpPred c).eval ss (.val x) (.val y)
        | _, _ => .poison)) := by
    rcases ptrVal_cases h₁ with ⟨p1, rfl, hp1⟩ | ⟨rfl, rfl⟩
    · rcases ptrVal_cases h₂ with ⟨p2, hp2e, hp2⟩ | ⟨h2, -⟩
      · cases hp2e
        refine ⟨_, Equiv.Ops.PtrIntAgree.eval_icmp_ptr ss c p1 p1, ?_⟩
        obtain ⟨x, hx⟩ := Equiv.Whole.RelF6.ReadersAA.addr?_some_of_ptrRel hN hmap hp1
        rw [← addr?_eq_of_ptrRel hN hp1 hp2, hx]
        simp only [ICmpPred.eval_val_val]
        rw [Equiv.Whole.RelF6.ReadersAA.evalBits_self (Equiv.Ops.icmpPred c) ss x
          (BitVec.ofInt 64 p1.1.toInt)]
        exact Equiv.Ops.toDvb_rel ι 1 _
      · cases h2
    · rcases ptrVal_cases h₂ with ⟨p2, hp2e, -⟩ | ⟨-, rfl⟩
      · cases hp2e
      · exact ⟨_, Equiv.Ops.PtrIntAgree.eval_icmp_ptr_poisonLR ss c, .poison _ (.int 1) rfl⟩
  obtain ⟨vres, hv, hrel⟩ := hres
  refine ⟨vres, hv, ?_⟩
  have hx : ∀ r, (icmpVal (Equiv.Ops.icmpPred c) ss .ptr (.ptr pa) (.ptr pb) : M Val).run o s = r →
      (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) [] fp sl : M Val).run o s = r := by
    intro r h
    simp only [LLVM2Lean.IR.Inst.exec, Equiv.Sim.InstrF6Ptr.icmpTr_eq]
    rw [he₁, he₂]
    exact h
  have hP := ptrIcmp_run_plain (Equiv.Ops.icmpPred c) ss pa pb o s hpa hpb hla hlb
  have hpu : ∀ (x : PPtr) (s : St), (pure x : M PPtr).run o s = .ret [] (.ok x, s) := fun _ _ => rfl
  have hpv : ∀ (x : Val) (s : St), (pure x : M Val).run o s = .ret [] (.ok x, s) := fun _ _ => rfl
  split at hP
  · have hrun : (icmpVal (Equiv.Ops.icmpPred c) ss .ptr (.ptr pa) (.ptr pb) : M Val).run o s =
        .ret [] (.error (.unsupported "icmp on the address of an unnamed_addr constant or function"), s) := by
      simp only [icmpVal, Val.asPtr, SemM.run_bind, hpu, hpv, T.ret_bind, hP]
      rfl
    exact .inr ((icmpPtr_err c ss o s hN hlab h₁ h₂ hrun).elim id id)
  · refine .inl ⟨_, hx _ ?_, hrel⟩
    simp only [icmpVal, Val.asPtr, SemM.run_bind, hpu, hpv, T.ret_bind, hP]
    rfl

end NoClaim

/-! ## The per-instruction steps, F6a

`InstrF6Ptr.ptrtoint_step`/`icmpPtr_step` with the outcome split: LLVM2Lean's instruction returns
an integer related to Vellvm's result (at `s` or `s.expose q`, the invariants kept), or it refuses
and the operand is an `UnnamedVal`. -/

section Steps
open Vellvm.Semantics.Handlers.Local (local_env)
open Vellvm.Syntax.LLVMAst (global_id local_id)
open Equiv.Sim.OpdF5 (atomVal5)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Equiv.Sim.InstrF4Mem (GlobalOpd)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Bridge (VState ValRel)
open Equiv.Sim.InstrF6Ptr (NotArgvVal addrAt_of_noArgv keep_expose ptrtoint_exec icmpPtr_exec)
variable [Who]

/-- **F6a's `ptrtoint` step, outcome split** (`InstrF6Ptr.ptrtoint_step`'s premises). -/
theorem ptrtoint_step6 {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e : exp dtyp} {a : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (sz : positive) (fl : CastFlags) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e a)
    (ha : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.cast .ptrtoint fl .ptr (.int sz.toNat) a) = .ok ())
    (hNp : Equiv.Sim.InstrF3.NoNoprov ρ)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF6 μ σ s.mem (Ad := Ad)) (hN : NullBlk s.mem)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false)
    (hna : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v → Equiv.Sim.InstrF6Ptr.NotExemptVal E v)
    (hr : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v →
      sz.toNat ≤ 64 ∨ ∀ p, v = DVALUE_Base (DVALUE_Pointer p) → Equiv.Bridge.InRange64 p) :
    ∃ v vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v ∧
      convert_impure Ptrtoint (DTYPE_Base DTYPE_Pointer) v (DTYPE_Base (DTYPE_I sz)) = pure vres ∧
      ((∃ w s', (Inst.exec ρ (.cast .ptrtoint fl .ptr (.int sz.toNat) a) [] fp sl : M Val).run o s =
          .ret [] (.ok w, s') ∧ ValRel μ.ι (DTYPE_Base (DTYPE_I sz)) vres w ∧
          (s' = s ∨ ∃ q, s' = s.expose q) ∧
          MemF6 μ σ s'.mem (Ad := Ad) ∧ GlobalsLive4 μ m genv s') ∨
        UnnamedVal μ.ι s.mem v) := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc : Opd.check m Γ a (.ptr 0) = .ok () := hops (a, .ptr 0) (by simp [Inst.opdTys])
  obtain ⟨v, pp, hv4, hev, hrel⟩ := Equiv.Sim.OpdPtrF6.opd_ptr_val6 o hE hO
    (Equiv.Sim.InstrF5Mem.atomD4_of_opdRel_ptr5 hO (gl := gl) (by
      simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at ha; exact ha.2)) hNp hG hgo hc
  have hv := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hv4
  obtain ⟨vres, hcv, x, s', hrun, hok, hs'⟩ := ptrtoint_exec sz fl ρ a fp sl o s
    (Equiv.Sim.InstrF6Ptr.addrAt_of_except (Equiv.Whole.RelF6.AdCarry.read hM.addr) (hna v hv)) hN hM.inv.rel.mapped hev hrel (hr v hv)
  refine ⟨v, vres, hv, hcv, ?_⟩
  cases x with
  | ok w =>
    have hs2 : s' = s ∨ ∃ q, s' = s.expose q := by
      rcases hs' with h | ⟨q, -, h⟩
      · exact .inl h
      · exact .inr ⟨q, h⟩
    refine .inl ⟨w, s', hrun, hok, hs2, ?_⟩
    rcases hs' with rfl | ⟨q, -, rfl⟩
    · exact ⟨hM, hG⟩
    · rw [St.mem_expose]
      exact ⟨Equiv.Sim.MemEscapeF6.MemF6.escape hM q.blk, Equiv.Sim.MemEscapeF6.GlobalsLive4.expose hG q⟩
  | error e' => exact .inr (ptrtoint_exec_err sz fl ρ a fp sl o s hN hlab hev hrel hrun)

/-- **F6a's pointer `icmp` step, outcome split** (`InstrF6Ptr.icmpPtr_step`'s premises): the state
is unchanged. -/
theorem icmpPtr_step6 {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e₁ e₂ : exp dtyp} {a b : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (c : icmp) (ss : Bool) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO₁ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e₁ a)
    (hO₂ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e₂ b)
    (ha₁ : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e₁) = true)
    (ha₂ : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e₂) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) = .ok ())
    (hNp : Equiv.Sim.InstrF3.NoNoprov ρ)
    (hG : GlobalsLive4 μ m genv s) (hgo₁ : GlobalOpd m e₁) (hgo₂ : GlobalOpd m e₂)
    (hM : MemF6 μ σ s.mem (Ad := Ad)) (hN : NullBlk s.mem)
    (hna₁ : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₁ = some v → Equiv.Sim.InstrF6Ptr.NotExemptVal E v)
    (hna₂ : ∀ v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₂ = some v → Equiv.Sim.InstrF6Ptr.NotExemptVal E v)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false) :
    ∃ v₁ v₂ vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₁ = some v₁ ∧
      atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₂ = some v₂ ∧
      Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v₁ v₂ =
        pure vres ∧
      ((∃ w, (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) [] fp sl : M Val).run o s =
          .ret [] (.ok w, s) ∧ ValRel μ.ι (DTYPE_Base (DTYPE_I 1)) vres w) ∨
        UnnamedVal μ.ι s.mem v₁ ∨ UnnamedVal μ.ι s.mem v₂) := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc₁ : Opd.check m Γ a (.ptr 0) = .ok () := hops (a, .ptr 0) (by simp [Inst.opdTys])
  have hc₂ : Opd.check m Γ b (.ptr 0) = .ok () := hops (b, .ptr 0) (by simp [Inst.opdTys])
  obtain ⟨v₁, pa, hv₁', hev₁, hrel₁⟩ := Equiv.Sim.OpdPtrF6.opd_ptr_val6 o hE hO₁
    (Equiv.Sim.InstrF5Mem.atomD4_of_opdRel_ptr5 hO₁ (gl := gl) (by
      simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at ha₁; exact ha₁.2)) hNp hG hgo₁ hc₁
  obtain ⟨v₂, pb, hv₂', hev₂, hrel₂⟩ := Equiv.Sim.OpdPtrF6.opd_ptr_val6 o hE hO₂
    (Equiv.Sim.InstrF5Mem.atomD4_of_opdRel_ptr5 hO₂ (gl := gl) (by
      simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at ha₂; exact ha₂.2)) hNp hG hgo₂ hc₂
  have hv₁ := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hv₁'
  have hv₂ := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hv₂'
  obtain ⟨vres, hcv, x, hrun, hok⟩ := icmpPtr_exec c ss ρ a b fp sl o s
    (Equiv.Sim.InstrF6Ptr.addrAt_of_except (Equiv.Whole.RelF6.AdCarry.read hM.addr) (hna₁ v₁ hv₁))
    (Equiv.Sim.InstrF6Ptr.addrAt_of_except (Equiv.Whole.RelF6.AdCarry.read hM.addr) (hna₂ v₂ hv₂)) hN
    hM.inv.rel.mapped hlab hev₁ hev₂ hrel₁ hrel₂
  refine ⟨v₁, v₂, vres, hv₁, hv₂, hcv, ?_⟩
  cases x with
  | ok w => exact .inl ⟨w, hrun, hok⟩
  | error e' => exact .inr (icmpPtr_exec_err c ss ρ a b fp sl o s hN hlab hev₁ hev₂ hrel₁ hrel₂ hrun)

/-- **F6a's pointer `icmp e, e` step** (`icmpPtr_step6` at one Vellvm operand): no address premise
(`icmpPtr_self_exec`), so no `NotExemptVal`. The state is unchanged. -/
theorem icmpPtr_step6_self {Ad} {μ : MemMap} {σ : VState} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e : exp dtyp} {a b : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (c : icmp) (ss : Bool) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO₁ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e a)
    (hO₂ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e b)
    (ha : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) = .ok ())
    (hNp : Equiv.Sim.InstrF3.NoNoprov ρ)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF6 μ σ s.mem (Ad := Ad)) (hN : NullBlk s.mem)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false) :
    ∃ v vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v ∧
      Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v v =
        pure vres ∧
      ((∃ w, (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) [] fp sl : M Val).run o s =
          .ret [] (.ok w, s) ∧ ValRel μ.ι (DTYPE_Base (DTYPE_I 1)) vres w) ∨
        UnnamedVal μ.ι s.mem v) := by
  obtain ⟨hops, -⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  have hc₁ : Opd.check m Γ a (.ptr 0) = .ok () := hops (a, .ptr 0) (by simp [Inst.opdTys])
  have hc₂ : Opd.check m Γ b (.ptr 0) = .ok () := hops (b, .ptr 0) (by simp [Inst.opdTys])
  have hd : Equiv.Corr.atomD5 gl e = true := by
    simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at ha; exact ha.2
  obtain ⟨v₁, pa, hv₁', hev₁, hrel₁⟩ := Equiv.Sim.OpdPtrF6.opd_ptr_val6 o hE hO₁
    (Equiv.Sim.InstrF5Mem.atomD4_of_opdRel_ptr5 hO₁ (gl := gl) hd) hNp hG hgo hc₁
  obtain ⟨v₂, pb, hv₂', hev₂, hrel₂⟩ := Equiv.Sim.OpdPtrF6.opd_ptr_val6 o hE hO₂
    (Equiv.Sim.InstrF5Mem.atomD4_of_opdRel_ptr5 hO₂ (gl := gl) hd) hNp hG hgo hc₂
  have hv₁ := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hv₁'
  have hv₂ := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hv₂'
  rw [hv₁] at hv₂
  cases hv₂
  obtain ⟨vres, hcv, hr⟩ := icmpPtr_self_exec c ss ρ a b fp sl o s hN hM.inv.rel.mapped hlab
    hev₁ hev₂ hrel₁ hrel₂
  exact ⟨v₁, vres, hv₁, hcv, hr⟩

/-- **F6a's pointer `icmp` step at the head form**:
`icmpPtr_step6` with `NotExemptVal` only when `e₁ ≠ e₂` (`AARelocSink.exemptHeadOpd_icmp`'s shape);
`icmp e, e` goes through `icmpPtr_step6_self`. -/
theorem icmpPtr_step6_hd {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {e₁ e₂ : exp dtyp} {a b : Opd} (o : Orc)
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (c : icmp) (ss : Bool) (fp : FpCfg) (sl : I2PSlice)
    (hE : Equiv.Sim.Instr.EnvRel μ.ι sc Γ l ρ)
    (hO₁ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e₁ a)
    (hO₂ : Equiv.Corr.OpdRel m sc (DTYPE_Base DTYPE_Pointer) e₂ b)
    (ha₁ : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e₁) = true)
    (ha₂ : Equiv.Corr.tatomD5 gl (DTYPE_Base DTYPE_Pointer, e₂) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) = .ok ())
    (hNp : Equiv.Sim.InstrF3.NoNoprov ρ)
    (hG : GlobalsLive4 μ m genv s) (hgo₁ : GlobalOpd m e₁) (hgo₂ : GlobalOpd m e₂)
    (hM : MemF6 μ σ s.mem (Ad := Ad)) (hN : NullBlk s.mem)
    (hna : e₁ ≠ e₂ → ∀ e v, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e = some v →
      e ∈ [e₁, e₂] → Equiv.Sim.InstrF6Ptr.NotExemptVal E v)
    (hlab : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → s.mem.labelAt b = false) :
    ∃ v₁ v₂ vres, atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₁ = some v₁ ∧
      atomVal5 l genv (some (DTYPE_Base DTYPE_Pointer)) e₂ = some v₂ ∧
      Vellvm.Semantics.Operations.Compare.eval_icmp ss c (DTYPE_Base DTYPE_Pointer) v₁ v₂ =
        pure vres ∧
      ((∃ w, (Inst.exec ρ (.icmp (Equiv.Corr.icmpTr c) ss .ptr a b) [] fp sl : M Val).run o s =
          .ret [] (.ok w, s) ∧ ValRel μ.ι (DTYPE_Base (DTYPE_I 1)) vres w) ∨
        UnnamedVal μ.ι s.mem v₁ ∨ UnnamedVal μ.ι s.mem v₂) := by
  by_cases hab : e₁ = e₂
  · subst hab
    obtain ⟨v, vres, hv, hcv, hr⟩ := icmpPtr_step6_self o c ss fp sl hE hO₁ hO₂ ha₁ hw hNp hG hgo₁
      hM hN hlab
    exact ⟨v, v, vres, hv, hv, hcv, hr.imp_right .inl⟩
  · exact icmpPtr_step6 o c ss fp sl hE hO₁ hO₂ ha₁ ha₂ hw hNp hG hgo₁ hgo₂ hM hN
      (fun v h => hna hab e₁ v h (by simp)) (fun v h => hna hab e₂ v h (by simp)) hlab

end Steps

/-! ## From an `UnnamedVal` operand to `F6.BadUnnamedObs` -/

section Excuse
open Equiv.Sim.OpdF5 (atomVal5)

/-- `EvalTo` of an F5 atom (`CallDefF5Aux.evalTo_atom5`). -/
theorem evalTo_atom5' {F : Equiv.Whole.RunHypF3.FTab} {t : Option dtyp} {e : exp dtyp} {s : FusedS}
    {v : dvalue} (h : atomVal5 (locals s) (globals s) t e = some v) : EvalTo F t e s v :=
  fun r _ k => Equiv.Sim.OpdF5.VRun_atom5 r t e k s v h

/-- No `EXP_Null` atom is an `UnnamedVal`: `null` has provenance `nil_prov = some []`. -/
theorem atomVal5_null_ne {l : Vellvm.Semantics.Handlers.Local.local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {t : Option dtyp} {a : Z} {aid : N}
    (h : atomVal5 l genv t EXP_Null = some (DVALUE_Base (DVALUE_Pointer (a, some [aid])))) : False := by
  simp only [atomVal5, Equiv.Sim.InstrF3.atomVal3, Option.some.injEq] at h
  injection h with h
  injection h with h
  have h2 : (Vellvm.Semantics.Interfaces.Pointer.null : Equiv.Bridge.VPtr).2 = some [aid] :=
    congrArg Prod.snd h
  change (some [] : Option (List N)) = some [aid] at h2
  simp at h2

/-- **A `ptrtoint` of an `UnnamedVal` is `BadUnnamedObs`**, with `hun`. -/
theorem badUnnamed_ptrtoint {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {μ : MemMap}
    {mem : Mem} {iid : instr_id} {t : dtyp} {e : exp dtyp} {dt' : dtyp} {md : Equiv.Corr.VMd}
    {c : code dtyp} {v : dvalue}
    (hc : x.top.code = ((iid, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) t e dt')), md) :: c)
    (hun : UnnamedOk6 q μ x.st mem)
    (hv : atomVal5 (locals x.st) (globals x.st) (some t) e = some v)
    (hU : UnnamedVal μ.ι mem v) : Equiv.Whole.F6.BadUnnamedObs q F x := by
  obtain ⟨a, aid, blk, base, rfl, hb, hu⟩ := hU
  refine .inl ⟨(t, e), _, a, aid, ?_, evalTo_atom5' hv, rfl, hun aid blk base hb hu⟩
  simp [Equiv.Whole.F6.headAddrObs, hc]

/-- **A pointer `icmp` with an `UnnamedVal` operand is `BadUnnamedObs`**, with `hun`. Such an
operand is not `null`, so `headAddrObs`'s filter keeps it. -/
theorem badUnnamed_icmp {q : mcfg dtyp} {F : Equiv.Whole.RunHypF3.FTab} {x : VPos} {μ : MemMap}
    {mem : Mem} {iid : instr_id} {ss : Bool} {cc : icmp} {t : dtyp} {e₁ e₂ : exp dtyp}
    {md : Equiv.Corr.VMd} {c : code dtyp} {v₁ v₂ : dvalue}
    (hc : x.top.code = ((iid, INSTR_Op (OP_ICmp ss cc t e₁ e₂)), md) :: c)
    (hun : UnnamedOk6 q μ x.st mem)
    (hv₁ : atomVal5 (locals x.st) (globals x.st) (some t) e₁ = some v₁)
    (hv₂ : atomVal5 (locals x.st) (globals x.st) (some t) e₂ = some v₂)
    (hU : UnnamedVal μ.ι mem v₁ ∨ UnnamedVal μ.ι mem v₂) : Equiv.Whole.F6.BadUnnamedObs q F x := by
  have key : ∀ e v, atomVal5 (locals x.st) (globals x.st) (some t) e = some v →
      (t, e) ∈ [(t, e₁), (t, e₂)] → UnnamedVal μ.ι mem v → Equiv.Whole.F6.BadUnnamedObs q F x := by
    intro e v hv hm hU
    obtain ⟨a, aid, blk, base, rfl, hb, hu⟩ := hU
    refine .inl ⟨(t, e), _, a, aid, ?_, evalTo_atom5' hv, rfl, hun aid blk base hb hu⟩
    have hne : e ≠ EXP_Null := by rintro rfl; exact atomVal5_null_ne (l := locals x.st) (genv := globals x.st) (t := some t) hv
    simp only [Equiv.Whole.F6.headAddrObs, hc, List.mem_filter]
    refine ⟨hm, ?_⟩
    cases e <;> simp_all
  rcases hU with h | h
  · exact key e₁ v₁ hv₁ (by simp) h
  · exact key e₂ v₂ hv₂ (by simp) h

end Excuse

/-! ## The instruction facts (`InF6`, through `FactsF6.instrX6_of_mem`) -/

section Facts
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX

/-- **The facts of an F6 `ptrtoint`/pointer `icmp`** in a block of `lower p`: its operands are F5
atoms (`opF6`'s `atomX 6`, through `instrX6_of_mem`). -/
theorem ptrOp_facts6 {p : Prog} (hp : InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {x : raw_id} {op : exp dtyp} {md}
    (hi : ((IId x, INSTR_Op op), md) ∈ b.blk_code) :
    (∀ dt e dt', op = OP_Conversion (CONV_Impure Ptrtoint) dt e dt' →
      dt = DTYPE_Base DTYPE_Pointer ∧ (∃ sz, dt' = DTYPE_Base (DTYPE_I sz)) ∧
      Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e = true) ∧
    (∀ ss c e₁ e₂, op = OP_ICmp ss c (DTYPE_Base DTYPE_Pointer) e₁ e₂ →
      Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e₁ = true ∧
      Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e₂ = true) := by
  obtain ⟨ha, id0, i0, hx, he⟩ := Equiv.Corr.FactsF6.instrX6_of_mem hp hd hb hi
  rw [Equiv.Corr.LowerF4.globNamesD_lower]
  generalize (resolve_module_refs p).flatMap type_defs_of = env at *
  cases i0 <;> simp [resolve_instr, tfmap] at he
  rename_i op0
  subst he
  have hop : opX 6 false (Equiv.Corr.FactsF6.envOf p).gl op0 = true := by
    cases id0 with
    | IVoid _ => simp [instrX, instrOk, instrF3] at hx
    | IId _ =>
      simp only [instrX, Bool.or_eq_true] at hx
      rcases hx with (h | h) | h
      · simp only [instrOk] at h; simp [opX, h]
      · simpa using h
      · simp [instrF3] at h
  have hat : ∀ a, atomX 6 (Equiv.Corr.FactsF6.envOf p).gl a = true →
      Equiv.Corr.atomD5 ((globals p).map (·.g_ident)) (ft_exp (typ_to_dtyp env) a) = true :=
    fun a h => Equiv.Corr.LowerF5.atomD5_ft _ _ a (Equiv.Corr.FactsF6.atomX_six _ _ h)
  refine ⟨fun dt e dt' h => ?_, fun ss c e₁ e₂ h => ?_⟩
  · cases op0 <;> simp [tfmap, ft_exp] at h
    obtain ⟨rfl, hdt, rfl, hdt'⟩ := h
    rename_i t0 a0 t1
    subst hdt hdt'
    simp [opX, opOk, opF2, opF3, opF5, opF6] at hop
    obtain ⟨⟨h1, h2⟩, h3⟩ := hop
    cases t0 <;> simp [ptrTy] at h1
    cases t1 <;> simp [intTy] at h2
    exact ⟨Equiv.Corr.typ_to_dtyp_Pointer _ _, ⟨_, Equiv.Corr.typ_to_dtyp_I _ _⟩, hat _ h3⟩
  · cases op0 with
    | OP_ICmp ss0 c0 t0 a0 b0 =>
      simp only [ft_exp, exp.OP_ICmp.injEq] at h
      obtain ⟨rfl, rfl, ht, rfl, rfl⟩ := h
      simp [opX, opOk, opF2, opF3, opF5, opF6] at hop
      rcases hop with ((⟨hi, -⟩ | ⟨⟨hi, -⟩, -⟩) | ⟨⟨-, h1⟩, h2⟩)
      · cases t0 <;> simp [intTy] at hi
        rw [Equiv.Corr.typ_to_dtyp_I] at ht; cases ht
      · cases t0 with
        | TYPE_Vector n u =>
          cases u <;> simp [vecIntTy] at hi
          rw [Equiv.Corr.typ_to_dtyp_VecI] at ht; cases ht
        | _ => simp [vecIntTy] at hi
      · exact ⟨hat _ h1, hat _ h2⟩
    | _ => simp [tfmap, ft_exp] at h

/-- `F6.noIntToPtr` rules out every `inttoptr` in the lowered blocks. -/
theorem noIntToPtr_lower {p : Prog} (hi2p : Equiv.Whole.F6.noIntToPtr p = true) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {id : instr_id} {t t' : dtyp} {e : exp dtyp} {md}
    (hi : ((id, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) t e t')), md) ∈ b.blk_code) : False := by
  obtain ⟨d0, hd0, rfl⟩ := Equiv.Corr.FactsF6.lower_def_mem hd
  rw [Equiv.Corr.LowerF4.lowerDef_blks, List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  simp only [Prod.mk.injEq] at he
  have h := he.1.2
  unfold Equiv.Whole.F6.noIntToPtr at hi2p
  simp only [List.all_eq_true] at hi2p
  have h2 := hi2p d0 hd0 b0 hb0 _ hm
  cases i0 <;> simp [resolve_instr, tfmap] at h
  rename_i op0
  cases op0 <;> simp [tfmap, ft_exp] at h
  rename_i conv _ _ _
  obtain ⟨rfl, -⟩ := h
  simp at h2

/-- **An `inttoptr` head** (`ptrOpSimNI6` excludes it; full F6's arm is `PtrOpI2PF6.I2PSim6`). -/
def isI2P : instr dtyp → Bool
  | INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) _ _ _) => true
  | _ => false

/-- On F6a (`noIntToPtr`) no instruction of `lower p` is an `inttoptr` head. -/
theorem isI2P_false_of_noIntToPtr {p : Prog} (hi2p : Equiv.Whole.F6.noIntToPtr p = true)
    {d : Equiv.Corr.VDef} (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {id : instr_id} {ins : instr dtyp} {md}
    (hi : ((id, ins), md) ∈ b.blk_code) : isI2P ins = false := by
  unfold isI2P
  split
  · exact (noIntToPtr_lower hi2p hd hb hi).elim
  · rfl

end Facts

/-! ## The ok finish of an integer result (`ptrtoint`, pointer `icmp`)

Both arms end with a new integer local, the memory unchanged or `escape`d at one block (`ptrtoint`'s
`expose`), and the counter unchanged. `LivePtr6.escape`/`LocalsLive6.escape` are
`MemEscapeF6.LivePtr4.escape` at `WalkOkF6.LivePtr6`. -/

section IntRes
open Vellvm.Semantics.LLVMEvents Equiv.Sim.InstrF3
open Equiv.Bridge (VState ValRel TyRel)
open Equiv.Whole.WalkOkF6 (LocalsLive6 LivePtr6 CodeSim6A CodeLeaf6)
open Equiv.Whole.RelF6 (MemF6)

theorem intVal_facts {ι : Equiv.Bridge.PtrMap} {sz} {v : dvalue} {w : Val}
    (h : ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v w) :
    (∀ p, ¬ PtrIn p v) ∧ Equiv.Whole.RelF3.valNoprov w = false := by
  generalize hd : (DTYPE_Base (DTYPE_I sz) : dtyp) = d at h
  cases h with
  | int => exact ⟨fun p hp => (by cases hp), rfl⟩
  | poison dt t ht =>
    subst hd
    refine ⟨fun p hp => (by cases hp), ?_⟩
    simp [Equiv.Bridge.toTy?] at ht
    subst ht
    rfl
  | _ => cases hd

theorem LivePtr6.escape {μ : MemMap} {m : Mem} {p : Equiv.Bridge.VPtr} (h : LivePtr6 μ m p) (b' : BlockId) :
    LivePtr6 μ (m.escape b') p := by
  open Equiv.Sim.MemEscapeF6 in
  rcases h with h | h | h | h
  · obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hh, hp⟩ := h
    obtain ⟨k', hk', he⟩ := escape_fwd (b' := b') hk
    exact .inl ⟨addr, aid, b, base, k', rfl, hb, hk', (he.map (·.kind) fun _ => rfl).trans hs,
      (he.map (·.hidden) fun _ => rfl).trans hh, hp⟩
  · obtain ⟨addr, aid, b, base, k, fam, rfl, hb, hk, hs, hp⟩ := h
    obtain ⟨k', hk', he⟩ := Equiv.Sim.MemEscapeF6.escape_fwd (b' := b') hk
    exact .inr (.inl ⟨addr, aid, b, base, k', fam, rfl, hb, hk',
      (he.map (·.kind) fun _ => rfl).trans hs, hp⟩)
  · obtain ⟨addr, aid, b, base, k, rfl, hb, hk, hs, hl, hh, hp⟩ := h
    obtain ⟨k', hk', he⟩ := Equiv.Sim.MemEscapeF6.escape_fwd (b' := b') hk
    exact .inr (.inr (.inl ⟨addr, aid, b, base, k', rfl, hb, hk', (he.map (·.kind) fun _ => rfl) ▸ hs,
      (he.map (·.live) fun _ => rfl).trans hl, (he.map (·.hidden) fun _ => rfl).trans hh, hp⟩))
  · exact .inr (.inr (.inr h))

theorem LocalsLive6.escape {μ : MemMap} {m : Mem} {ex l ρ} (h : LocalsLive6 μ m ex l ρ) (b' : BlockId) :
    LocalsLive6 μ (m.escape b') ex l ρ :=
  ⟨fun x v hx hex p hp => LivePtr6.escape (h.1 x v hx hex p hp) b', h.2⟩

/-- A new integer local keeps `LocalsLive6`. -/
theorem LocalsLive6.addInt {μ : MemMap} {m : Mem} {ex : Option Vellvm.Syntax.LLVMAst.local_id}
    {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} {x : Vellvm.Syntax.LLVMAst.local_id} {v : dvalue} {w : Val}
    (h : LocalsLive6 μ m ex l ρ) (hv : ∀ p, ¬ PtrIn p v)
    (hw : Equiv.Whole.RelF3.valNoprov w = false) :
    LocalsLive6 μ m ex (Maps.add x v l) (ρ.push w) := by
  refine ⟨fun y u hy hey p hp => ?_, fun u hu => ?_⟩
  · rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; exact absurd hp (hv p)
    · simp only [hxy, ite_false] at hy; exact h.1 y u hy hey p hp
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h.2 u hu
    · exact hw

/-- `CodeLeaf6` of a new integer local, any `μ`/states with the same `μ`. -/
theorem CodeLeaf6.addInt {m : Module} {μ : MemMap} {s s' : St} {ex} {l : Vellvm.Semantics.Handlers.Local.local_env}
    {x : Vellvm.Syntax.LLVMAst.local_id} {v : dvalue} (hv : ∀ p, ¬ PtrIn p v) :
    CodeLeaf6 m μ μ s s' ex l (Maps.add x v l) := by
  intro y u hy hey addr aid hu
  rw [Equiv.Sim.RMLaw.lookup_add] at hy
  by_cases hxy : x = y
  · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; exact absurd hu (hv _)
  · simp only [hxy, ite_false] at hy
    exact .inl ⟨y, u, addr, hy, hey, hu⟩


section
variable [Who]
/-- **An integer-result step** (shared by `ptrtoint` and pointer `icmp`): ok with the new local
related, the state unchanged or exposed at one block, the counter unchanged. -/
theorem intRes_sim6 {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env} {σ : VState} {s s' : St}
    {x : Vellvm.Syntax.LLVMAst.local_id} {ins : instr dtyp} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {Side : MemMap → Vellvm.Semantics.Handlers.Local.local_env → Env → VState → St → Prop}
    {ex : Option Vellvm.Syntax.LLVMAst.local_id} {sz : positive} {vres : dvalue} {w : Val}
    (hE : EnvRel μ.ι sc Γ l ρ) (hx : x ∉ sc.filterMap id)
    (hty : TyRel (DTYPE_Base (DTYPE_I sz)) i.resultTy) (hok : ValRel μ.ι (DTYPE_Base (DTYPE_I sz)) vres w)
    (hL : LocalsLive6 μ s.mem ex l ρ) (hfr : s.mem.frames ≠ [])
    (hna : ∀ t anns, ins ≠ INSTR_Alloca t anns)
    (hs : s' = s ∨ ∃ q, s' = s.expose q) (hM : MemF6 μ σ s'.mem false Ad)
    (hV : ∀ {T O : Type} (r : Runner T O) (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l → globals st = genv →
      TauTo (r.run (ITree.bind (denote_code [((IId x, ins), md)] va) kv) st)
        (r.run (kv ()) (withLocals st (Maps.add x vres l))))
    (hstep : ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (FVM.blockStep (instsB cfg m call f fn lb t ρ ([i] ++ rest))).run o s =
        (FVM.blockStep (instsB cfg m call f fn lb t (ρ.push w) rest)).run o s')
    (hpost : Side μ (Maps.add x vres l) (ρ.push w) σ s') :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((IId x, ins), md)] [i] false Ad := by
  obtain ⟨hnp, hnw⟩ := intVal_facts hok
  have hE2 := Equiv.Sim.Instr.EnvRel.push hE hx hty hok
  have hl : ∀ y, some y ∉ Equiv.Corr.codeSlots [((IId x, ins), md)] →
      Maps.lookup y (Maps.add x vres l) = Maps.lookup y l := by
    intro y hy
    refine Equiv.Sim.RMLaw.lookup_add_ne _ _ fun h => hy ?_
    subst h; simp [Equiv.Corr.codeSlots, Equiv.Corr.slotOf]
  refine .inl ⟨μ, Maps.add x vres l, ρ.push w, σ, s',
    ⟨MemMap.Le.refl _, ?_, hM, ?_, AllocaNew.refl _ _ _ _, AllocaFresh.single hna, ?_,
      fun fs fr h => ⟨fr, h⟩, ?_, ?_, hstep, CodeLeaf6.addInt hnp⟩, ?_, hpost⟩
  · simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf] using hE2
  · rcases hs with rfl | ⟨q, rfl⟩
    · exact LocalsLive6.addInt hL hnp hnw
    · rw [St.mem_expose]; exact LocalsLive6.escape (LocalsLive6.addInt hL hnp hnw) q.blk
  · rcases hs with rfl | ⟨q, rfl⟩
    · exact Equiv.Whole.GlueF6Step.CodeKeep6.of4 (Equiv.Sim.CodeSim4.CodeKeep4.of3
        (CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩)
          (fun _ fr h b hb => ⟨fr, h, hb⟩)))
    · rw [St.mem_expose]; exact Equiv.Whole.GlueF6Step.CodeKeep6.escape q.blk hl
  · rcases hs with rfl | ⟨q, rfl⟩
    · exact LFrameStep.refl hfr
    · have h := LFrameStep.refl hfr
      exact ⟨by simpa [St.mem_expose] using h.1, rfl, rfl, rfl, rfl, rfl⟩
  · intro T O r va kv st h1 h2 h3
    have := hV r va kv st h1 h2 h3
    subst h1
    exact this
  · rcases hs with rfl | ⟨q, rfl⟩ <;> rfl
end


/-- **`StepSide6` of an operation head with an integer result**: `StepSideF6.stepSide6_fresh` with
`hroot`/`hleaf` vacuous (an `i_sz` value has no pointer, so no allocation and no root value), the
map unchanged, and the state unchanged or exposed (`RecKeep6.escape`, `St.acts_expose`). -/
theorem stepSide6_intRes {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    (hC : CorrWith ws (Equiv.Corr.lower p) m) {x : VPos} {w : FnWit} {d : VDef}
    {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL}
    (hH : Equiv.Whole.RelF1.HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl)
    {lb : Label} {b : Block} {vb : VBlock} {sc0 : Equiv.Corr.Scope} {pre c : code dtyp}
    {x0 : Vellvm.Syntax.LLVMAst.local_id} {op : exp dtyp} {md : Equiv.Corr.VMd}
    (hb : cl.fn.blocks[lb]? = some b) (hvb : Equiv.Whole.Scope.vblockOf w d lb = some vb)
    (hsc : w.scopes[lb]? = some (sc0 ++ Equiv.Corr.codeSlots vb.blk_code))
    (hcodeV : vb.blk_code = pre ++ ((IId x0, INSTR_Op op), md) :: c)
    {μ : MemMap} {Γ : Ctx} {ρ : Env} {s s' : St} {sz : positive} {vres : dvalue} {wv : Val}
    (hE : EnvRel μ.ι (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
      (sc0 ++ Equiv.Corr.codeSlots pre)) Γ (Equiv.Sim.VInstr.locals x.st) ρ)
    (hRt : Equiv.Whole.RelF4.RootsF4 μ d (sc0 ++ Equiv.Corr.codeSlots pre) (Equiv.Sim.VInstr.locals x.st) ρ s)
    (hok : ValRel μ.ι (DTYPE_Base (DTYPE_I sz)) vres wv)
    (hs : s' = s ∨ ∃ q, s' = s.expose q) :
    Equiv.Whole.WalkOkF6.StepSide6 (Equiv.Corr.lower p) F x ((IId x0, INSTR_Op op), md)
      (Equiv.Corr.argvOf d) d (sc0 ++ Equiv.Corr.codeSlots (pre ++ [((IId x0, INSTR_Op op), md)])) μ
      (Maps.add x0 vres (Equiv.Sim.VInstr.locals x.st)) (ρ.push wv) x.st.1 s' := by
  obtain ⟨hnp, -⟩ := intVal_facts hok
  have hlen : (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size := by
    simpa only [Equiv.Whole.RelF4.maskSc_length] using hE.1
  have hK : Equiv.Whole.GlueF6Step.RecKeep6 s.mem s'.mem ∧ s'.acts = s.acts := by
    rcases hs with rfl | ⟨q, rfl⟩
    · exact ⟨Equiv.Whole.GlueF6Step.RecKeep6.refl _, rfl⟩
    · rw [St.mem_expose]; exact ⟨Equiv.Whole.GlueF6Step.RecKeep6.escape _ q.blk, LLVM2Lean.IR.Own.St.acts_expose s q⟩
  exact Equiv.Whole.StepSideF6.stepSide6_fresh hC hH hb hvb hsc hcodeV (fun t a h => by cases h) hRt hlen
    (Equiv.Bridge.MemMap.Le.refl _) hK.1 hK.2
    (fun _ a h => hnp a (by subst h; exact .base))
    (fun aid ha => absurd (Equiv.Whole.RelF3.ptrIn_of_mem_dvAids ha).choose_spec (hnp _))

end IntRes

/-! ## The class theorem -/

section
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **The per-instruction simulation of an address operation other than `inttoptr`** (`cls6 = ptrOp`
and `isI2P = false`, on full F6): `ptrOpSim6`'s proof with the `inttoptr` arm refuted by the head's
predicate instead of `noIntToPtr`.
At the head form `AARelocSink.ExemptHeadOpd E` (L4's interface): an
`icmp e, e` head needs no `NotExemptVal` (`icmpPtr_step6_hd`). -/
theorem ptrOpSimNI6_hd (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hr : PtrToIntRange6 p)
    {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] (hAS : Equiv.Whole.AARelocSink.ExemptHeadOpd E p F)
    {Bx : VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .ptrOp ∧ isI2P i.1.2 = false) false Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hPI
  obtain ⟨hP, hnI⟩ := hPI
  cases hI with
  | op hX =>
    rename_i x0 e0
    cases hX with
    | icmp hty hO₁ hO₂ =>
      rename_i ss cmp dt e₁ e₂ t a b'
      have hdt : dt = DTYPE_Base DTYPE_Pointer := by
        cases dt <;> simp [cls6] at hP
        rename_i bt; cases bt <;> simp [cls6] at hP; rfl
      subst hdt
      cases hty
      obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
      have hRq : Equiv.Whole.F6.Rq6 x = [] := by
        simp [Equiv.Whole.F6.Rq6, Equiv.Whole.F6.opReqs, hcode]
      rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]), hRq]
      have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
          Equiv.Corr.instrMentionsD y (.INSTR_Op (.OP_ICmp ss cmp (DTYPE_Base DTYPE_Pointer) e₁ e₂)) = false := by
        intro y hy
        have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
        simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
        have := h0.1.2 _ him
        simpa using this
      have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
        (Equiv.Corr.InstRel.op (x := x0) (md := md) (Equiv.Corr.ExpInstRel.icmp (ss := ss) (cmp := cmp) .ptr hO₁ hO₂))
      cases hIm with
      | op hX' =>
      cases hX' with
      | icmp _ hO₁' hO₂' =>
      subst hst
      letI : Who := Who.main
      have hX' := Equiv.Corr.ExpInstRel.icmp (ss := ss) (cmp := cmp) Equiv.Bridge.TyRel.ptr hO₁' hO₂'
      -- premises (module docstring's table): `MemF6.glue` for `GlueInvF6`,
      -- `CodeStep6`'s `hUO` for `hun`; `NotArgvVal` from the premise `hAS`
      have hgl : Equiv.Whole.GlueF6NullBlk.GlueInvF6 μ s.mem := hMF.glue
      have hLC : Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x :=
        Equiv.Whole.AALogClosed.logClosedAt_of hcode
          (fun y hy => Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hbm him)
          hLG hMIL
      have hna : e₁ ≠ e₂ → ∀ e v, Equiv.Sim.OpdF5.atomVal5 (locals x.st) genv (some (DTYPE_Base DTYPE_Pointer)) e = some v →
          e ∈ [e₁, e₂] → Equiv.Sim.InstrF6Ptr.NotExemptVal E v := fun hab e v hv he =>
        Equiv.Whole.AARelocSink.exemptHeadOpd_icmp hAS hR hLC hcode hab e v (by rw [hFV.2.1]; exact hv) he
      have hun : UnnamedOk6 (Equiv.Corr.lower p) μ x.st s.mem := hUO
      have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
      have hNd : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
          [Equiv.Corr.slotOf (.IId x0)]).filterMap _root_.id).Nodup := by
        refine hN0.sublist ?_
        rw [List.filterMap_append, List.filterMap_append]
        exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
      have hx : x0 ∉ (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap id := by
        rw [List.filterMap_append] at hNd
        intro hm
        exact (List.nodup_append.1 hNd).2.2 _ hm _ (by simp [Equiv.Corr.slotOf]) rfl
      have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
      have hfr : s.mem.frames ≠ [] := by
        obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
      have hL := Equiv.Whole.GepFactsF6.localsLive6_of_liveF6 hinv.1
      obtain ⟨ha₁, ha₂⟩ := (ptrOp_facts6 hp hdm hbm him).2 ss cmp e₁ e₂ rfl
      have hgo : ∀ e, Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e = true →
          Equiv.Sim.InstrF4Mem.GlobalOpd m e := by
        intro e he
        cases e
        case EXP_Ident i =>
          cases i
          case ID_Global g =>
            exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using he)
          all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
        all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
      obtain ⟨sl, hstI⟩ := Equiv.Sim.CodeCall.stepI_op' hX' {} cl.f cl.fn lb ρ
      have hgv : Equiv.Sim.VInstr.globals x.st = genv := hFV.2.1
      obtain ⟨v₁, v₂, vres, hv₁, hv₂, hcv, hres⟩ := icmpPtr_step6_hd (gl := Equiv.Corr.globNamesD (Equiv.Corr.lower p))
        o cmp ss ({} : SemCfg).fp sl hE hO₁' hO₂'
        (by simp [Equiv.Corr.tatomD5, Equiv.Corr.tyD5, ha₁]) (by simp [Equiv.Corr.tatomD5, Equiv.Corr.tyD5, ha₂])
        hw hL.2 hGL (hgo _ ha₁) (hgo _ ha₂) hMF hgl.1 hna hgl.2
      rcases hres with ⟨wv, hrun, hok⟩ | hU
      · refine intRes_sim6 {} cl.f cl.fn lb o genv hE hx (sz := 1) (Equiv.Bridge.TyRel.int 1) hok hL hfr
          (fun _ _ h => by cases h) (.inl rfl) hMF ?_ ?_ ?_
        · intro T O r va kv st h1 h2 h3
          rw [denote_code_cons, bind_bind]
          simp only [denote_code_nil, bind_ret_l]
          have := Equiv.Sim.InstrF6Ptr.VRun_instr_icmp6 r x0 ss cmp _ e₁ e₂ md va (fun _ => kv ()) st v₁ v₂ vres
            (by rw [h2, h3]; exact hv₁) (by rw [h2, h3]; exact hv₂) hcv
          rw [h2] at this
          exact this
        · intro call tm rest
          simp only [List.singleton_append, LLVM2Lean.IR.instsB, hstI, LLVM2Lean.IR.execK,
            FVM.blockStep_lift_bind]
          exact LLVM2Lean.IR.run_bind_ret hrun
        · exact stepSide6_intRes hC hH hb hvb hsc hcodeV hE hRt hok (.inl rfl)
      · exact absurd (badUnnamed_icmp (F := F) hcode hun
          (by rw [hgv]; exact hv₁) (by rw [hgv]; exact hv₂) hU) (hrun.noUnnamed F x hR)
    | cast hconv hts htd hO =>
      rename_i conv dt dt' e0' cop fl src dst a
      obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
      cases conv with
      | CONV_Pure c => simp [cls6] at hP
      | CONV_Bitcast => simp [Equiv.Corr.convTr] at hconv
      | CONV_Impure c =>
      cases c with
      | Inttoptr => simp [isI2P] at hnI
      | Ptrtoaddr => simp [Equiv.Corr.convTr] at hconv
      | Addrspacecast => simp [Equiv.Corr.convTr] at hconv
      | Ptrtoint =>
      simp only [Equiv.Corr.convTr, Option.some.injEq, Prod.mk.injEq] at hconv
      obtain ⟨rfl, rfl⟩ := hconv
      obtain ⟨rfl, ⟨sz, rfl⟩, ha⟩ := (ptrOp_facts6 hp hdm hbm him).1 _ _ _ rfl
      cases hts; cases htd
      have hRq : Equiv.Whole.F6.Rq6 x = [] := by
        simp [Equiv.Whole.F6.Rq6, Equiv.Whole.F6.opReqs, hcode]
      rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]), hRq]
      have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
          Equiv.Corr.instrMentionsD y (.INSTR_Op (.OP_Conversion (.CONV_Impure .Ptrtoint)
            (DTYPE_Base DTYPE_Pointer) e0' (DTYPE_Base (DTYPE_I sz)))) = false := by
        intro y hy
        have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hp hdm hy hbm
        simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
        have := h0.1.2 _ him
        simpa using this
      have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
        (Equiv.Corr.InstRel.op (x := x0) (md := md)
          (Equiv.Corr.ExpInstRel.cast (conv := .CONV_Impure .Ptrtoint) (fl := {}) rfl
            Equiv.Bridge.TyRel.ptr (Equiv.Bridge.TyRel.int sz) hO))
      cases hIm with
      | op hX' =>
      cases hX' with
      | cast _ _ _ hO' =>
      subst hst
      letI : Who := Who.main
      have hX' := Equiv.Corr.ExpInstRel.cast (conv := .CONV_Impure .Ptrtoint) (fl := {}) rfl
        Equiv.Bridge.TyRel.ptr (Equiv.Bridge.TyRel.int sz) hO'
      -- premises (module docstring's table): `MemF6.glue` for `GlueInvF6`,
      -- `CodeStep6`'s `hUO` for `hun`; `NotArgvVal` from the premise `hAS`
      have hgl : Equiv.Whole.GlueF6NullBlk.GlueInvF6 μ s.mem := hMF.glue
      have hLC : Equiv.Whole.AALogClosed.LogClosedAt (Equiv.Corr.lower p) x :=
        Equiv.Whole.AALogClosed.logClosedAt_of hcode
          (fun y hy => Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hp hdm) hy hbm him)
          hLG hMIL
      have hna : ∀ v, Equiv.Sim.OpdF5.atomVal5 (locals x.st) genv (some (DTYPE_Base DTYPE_Pointer)) e0' = some v →
          Equiv.Sim.InstrF6Ptr.NotExemptVal E v := fun v hv =>
        Equiv.Whole.AARelocSink.exemptHeadOpd_ptrtoint hAS hR hLC hcode v (by rw [hFV.2.1]; exact hv)
      have hun : UnnamedOk6 (Equiv.Corr.lower p) μ x.st s.mem := hUO
      have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
      have hNd : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre) ++
          [Equiv.Corr.slotOf (.IId x0)]).filterMap _root_.id).Nodup := by
        refine hN0.sublist ?_
        rw [List.filterMap_append, List.filterMap_append]
        exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
      have hx : x0 ∉ (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap id := by
        rw [List.filterMap_append] at hNd
        intro hm
        exact (List.nodup_append.1 hNd).2.2 _ hm _ (by simp [Equiv.Corr.slotOf]) rfl
      have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
      have hfr : s.mem.frames ≠ [] := by
        obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
      have hL := Equiv.Whole.GepFactsF6.localsLive6_of_liveF6 hinv.1
      have hgo : ∀ e, Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e = true →
          Equiv.Sim.InstrF4Mem.GlobalOpd m e := by
        intro e he
        cases e
        case EXP_Ident i =>
          cases i
          case ID_Global g =>
            exact Equiv.Sim.TermF4Edge.globalOpd_of_mem hC (by simpa [Equiv.Corr.atomD5] using he)
          all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
        all_goals intro h; simp [Equiv.Sim.LocalsLive4.isGlobalD] at h
      obtain ⟨sl, hstI⟩ := Equiv.Sim.CodeCall.stepI_op' hX' {} cl.f cl.fn lb ρ
      have hgv : Equiv.Sim.VInstr.globals x.st = genv := hFV.2.1
      have hr' : ∀ v, Equiv.Sim.OpdF5.atomVal5 (locals x.st) genv (some (DTYPE_Base DTYPE_Pointer)) e0' = some v →
          sz.toNat ≤ 64 ∨ ∀ pp, v = DVALUE_Base (DVALUE_Pointer pp) → Equiv.Bridge.InRange64 pp :=
        fun v hv => hr F x hR _ _ _ _ _ _ v hcode (evalTo_atom5' (by rw [hgv]; exact hv))
      obtain ⟨v, vres, hv, hcv, hres⟩ := ptrtoint_step6 (gl := Equiv.Corr.globNamesD (Equiv.Corr.lower p))
        o sz {} ({} : SemCfg).fp sl hE hO'
        (by simp [Equiv.Corr.tatomD5, Equiv.Corr.tyD5, ha]) hw hL.2 hGL (hgo _ ha) hMF hgl.1 hgl.2 hna hr'
      rcases hres with ⟨w', s', hrun, hok, hs2, hM', hG'⟩ | hU
      · refine intRes_sim6 {} cl.f cl.fn lb o genv hE hx (sz := sz) (Equiv.Bridge.TyRel.int sz) hok hL hfr
          (fun _ _ h => by cases h) hs2 hM' ?_ ?_ ?_
        · intro T O r va kv st h1 h2 h3
          rw [denote_code_cons, bind_bind]
          simp only [denote_code_nil, bind_ret_l]
          have := Equiv.Sim.InstrF6Ptr.VRun_instr_ptrtoint r x0 _ _ e0' md va (fun _ => kv ()) st v vres
            (by rw [h2, h3]; exact hv) hcv
          rw [h2] at this
          exact this
        · intro call tm rest
          simp only [List.singleton_append, LLVM2Lean.IR.instsB, hstI, LLVM2Lean.IR.execK,
            FVM.blockStep_lift_bind]
          exact LLVM2Lean.IR.run_bind_ret hrun
        · exact stepSide6_intRes hC hH hb hvb hsc hcodeV hE hRt hok hs2
      · exact absurd (badUnnamed_ptrtoint (F := F) hcode hun
          (by rw [hgv]; exact hv) hU) (hrun.noUnnamed F x hR)
    | _ => simp_all [cls6]
  | call _ => simp [cls6] at hP
  | alloca => simp [cls6] at hP
  | load => simp [cls6] at hP
  | store => simp [cls6] at hP

/-- **`ptrOpSimNI6_rq`**: `ptrOpSimNI6_hd` at `ExemptSealedOpd E` (`exemptHeadOpd_of_exemptSealed`). -/
theorem ptrOpSimNI6_rq (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    (hr : PtrToIntRange6 p)
    {Rq : VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] (hAS : ExemptSealedOpd E p F)
    {Bx : VPos → Prop} :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .ptrOp ∧ isI2P i.1.2 = false) false Rq Ad Bx :=
  ptrOpSimNI6_hd p ws m F genv o hC hc hp hrun hr hRqN (exemptHeadOpd_of_exemptSealed hAS)

/-- **`ptrOpSimNI6` at `Rq6`** (`ptrOpSimNI6_rq` by `rqStd_rq6`). -/
theorem ptrOpSimNI6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hr : PtrToIntRange6 p) (hAS : ArgvSealedOpd p F) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .ptrOp ∧ isI2P i.1.2 = false) :=
  ptrOpSimNI6_rq p ws m F genv o hC hc hp hrun hr Equiv.Whole.F6.rqStd_rq6 hAS

/-- **The per-instruction simulation of an address operation** (`cls6 = ptrOp`, on F6a): the
`CodeStep6` that `WalkOkF6.walkStep6On_of_sim` lifts to `PtrOpStep6`. `ptrOpSimNI6` at a head that
`hi2p` shows is not an `inttoptr` (`isI2P_false_of_noIntToPtr`). -/
theorem ptrOpSim6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hi2p : Equiv.Whole.F6.noIntToPtr p = true) (hr : PtrToIntRange6 p) (hAS : ArgvSealedOpd p F) :
    Equiv.Whole.WalkOkF6.CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .ptrOp) := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hP
  obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
  exact ptrOpSimNI6 p ws m F genv o hC hc hp hrun hr hAS hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV
    hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli
    ⟨hP, isI2P_false_of_noIntToPtr hi2p hdm hbm him⟩

/-- **`PtrOpStep6` on F6a** (module docstring: route and premises). `hi2p` restricts it to F6a:
no `inttoptr` head. `hC` is the `CorrWith` for the
conclusion's `ws` that `walkStep6On_of_sim` needs (`CorrP` gives only some `ws'`); `StepParts6`'s
`hS` supplies it, as for `OpStep6`/`LoadStep6`/`StoreStep6`. `hMPS`/`hSBR` are
`walkStep6On_of_sim`'s own named premises (`MemPtrsCodeF6`), passed through as
`OpStepF6.opStep6` does. -/
theorem ptrOpStep6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o)
    (hi2p : Equiv.Whole.F6.noIntToPtr p = true) (hr : PtrToIntRange6 p) (hAS : ArgvSealedOpd p F) :
    PtrOpStep6 p ws m F genv o :=
  Equiv.Whole.WalkOkF6.walkStep6On_of_sim p ws m F genv o hC hc hp hrun hMPS hSBR
    (fun _ h => Equiv.Whole.WalkOkF6.libIntr_none_of_cls h (by decide))
    (ptrOpSim6 p ws m F genv o hC hc hp hrun hi2p hr hAS)

/-- **`PtrOpStep6` with `hr` discharged**: `ptrOpStep6` at `ptrToIntRange6_of_runHyp hrun`. -/
theorem ptrOpStep6' (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : CorrP p m)
    (hp : Equiv.Fragment.InF6 p) (hrun : RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o)
    (hi2p : Equiv.Whole.F6.noIntToPtr p = true) (hAS : ArgvSealedOpd p F) :
    PtrOpStep6 p ws m F genv o :=
  ptrOpStep6 p ws m F genv o hC hc hp hrun hMPS hSBR hi2p (ptrToIntRange6_of_runHyp hrun) hAS

end

end Equiv.Whole.PtrOpStepF6
