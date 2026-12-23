import Equiv.Sim.MemIntrSite
import Equiv.Corr.MemIntrCallExamples

/-!
# The memset call site on `memset.ll`'s own pair (rule 6)

`memsetSite_sim3` applied to the call instruction of `memset.ll` as both sides have it: Vellvm's
lowered `call void @llvm.memset.p0.i64(ptr %a, i8 7, i64 4, i1 false)` (`instV`, from
`memsetV`) and LLVM2Lean's `.call` (`instL`, from `memsetM`, which `corrP_memset` relates). The
call carries no tail annotation, so its `TailKind` is `.none` (`tailTr none`, `instL_tail`): the
site lemmas admit `.none` and `.notail`. Every syntactic premise is discharged on the files
(`decide +kernel`/`rfl`); what is left are the premises on the states at the call (environment,
`MemF3`, the operands' values and the access check), which the dispatch supplies.
-/

open LLVM2Lean LLVM2Lean.IR
open Equiv.Ops.MemIntrStepExamples
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes

namespace Equiv.Sim.MemIntrSiteExamples

/-- LLVM2Lean's call instruction in `memset.ll` (`main`, block 0, after the `alloca`). -/
def instL : Inst := memsetM.funcs[0]!.blocks[0]!.insts[1]!
def callL : Call := match instL with | .call c => c | _ => default
/-- Vellvm's lowered call instruction in `memset.ll`. -/
def instV := (memsetV.m_definitions[0]!).df_instrs.blks[0]!.blk_code[1]!
def argsV : List ((dtyp × exp dtyp) × List param_attr) :=
  match instV.1.2 with | INSTR_Call _ a _ _ => a | _ => []

/-- The call is an untagged-attribute `memset` with tail kind `.none` and the C convention. -/
theorem instL_eq :
    instL = .call ⟨.intrinsic .memset, callL.fty, callL.args, {}, {}, .none, {}, none⟩ := by rfl
/-- Corr's tail relation on it: no `ANN_tail` on Vellvm's side, `.none` on LLVM2Lean's. -/
theorem instL_tail :
    Equiv.Corr.tailTr (Vellvm.Utils.ListUtil.find_option ann_tail ([] : List (annotation dtyp))) =
      callL.tail := by rfl
theorem instV_eq : instV = ((.IVoid 0, INSTR_Call (DTYPE_Base .DTYPE_Void,
    .EXP_Ident (.ID_Global (.Name (string% "llvm.memset.p0.i64")))) argsV [] []), instV.2) := by rfl
theorem memIntrCallOk_instV : Equiv.Corr.memIntrCallOk instV.1 = true := by decide +kernel

theorem hat : callL.args.all (fun a => a.attrs == {}) = true := by decide +kernel
theorem hmd : metadata_range instV.2 = none := by decide +kernel
/-- `hpa` from `memIntrCallOk` itself, through `memIntrCallOk_parts` (not by a separate `decide`). -/
theorem hpa : argsV.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true := by
  have h := memIntrCallOk_instV
  rw [instV_eq] at h
  exact (Equiv.Corr.memIntrCallOk_parts h).1
theorem hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic
    (string% "llvm.memset.p0.i64") = some .Intr_memset := by rfl
theorem hfty : callL.fty.params = [.ptr 0, .int 8, .int 64, .int 1] ∧ callL.fty.ret = .void := by
  decide +kernel
theorem hlenL : callL.args.length = 4 := by decide +kernel
theorem hlenV : argsV.length = 4 := by decide +kernel

open FVM ITree
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Equiv.Sim.VInstr Equiv.Sim.Call Equiv.Sim.VIntr Equiv.Sim.InstrF3 Equiv.Sim.Instr
open Equiv.Bridge (VState MemMap PtrMap)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **`memsetSite_sim3` on `memset.ll`'s call**: the pair of instructions Corr relates is a
`CodeSim3` step, given the state premises at the call. -/
theorem memsetSite_memset [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {o : Orc} {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option Vellvm.Syntax.LLVMAst.local_id} {l : Vellvm.Semantics.Handlers.local_env} {ρ : Env} {σ : VState}
    {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : Equiv.Sim.InstrF3.LocalsLive μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs)
    (hpad : μ.PadOf gs)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (v : Vellvm.Numeric.Integers.bit_int 8) (lsz : positive)
    (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hdvs : argsV.mapM (fun p => atomVal l (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, some [aid])), .DVALUE_Base (.DVALUE_I 8 v),
        .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (hbulk : cfg.bulkLimit = none) (nb : BitVec 64)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat →
      Equiv.Ops.AccessOk s.mem (Equiv.Ops.blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (hev : ∀ p ∈ callL.args.zip [.ptr (.val (Equiv.Ops.blockPtr b addr base)),
        .int 8 (.val (Equiv.Bridge.Int.toBV 8 v)), .int 64 (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.InstrF2.PlainV p.2)
    (hfree : s.accessFree = true) :
    CodeSim3 cfg m f fn lb o μ sc Γ ex l ρ σ s [instV] [instL] := by
  rw [instV_eq, instL_eq]
  exact Equiv.Sim.MemIntrSite.memsetSite_sim3 hE hM hL0 hfr gs hpad 0 _ _ argsV [] instV.2 hint hpa rfl
    rfl hmd addr aid b base hι hlo hoff v lsz len vsz vol hlenV hdvs callL.fty 64 _ _ _ hfty.1
    hfty.2 hbulk callL.args none nb hn hacc hat (Or.inl rfl) hlenL hev hfree

end Equiv.Sim.MemIntrSiteExamples
