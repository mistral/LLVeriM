import Equiv.Ops.MemInv
import Equiv.Ops.HeapNotDeadF4
import LLVM2Lean.IR.Sem.RunSimp

namespace Equiv.Ops
open LLVM2Lean LLVM2Lean.IR FVM

section


/-- The effect check on the fast path (`StG.accessFree`) answers nothing and keeps the state. -/
theorem run_checkEffect_free {ptr : PPtr} {n : Nat} {write defer : Bool}
    {o : Orc} {s : St} (h : s.accessFree = true) :
    (checkEffect ptr n write defer : M (List Nat)).run o s = T.ret [] (.ok [], s) := by
  unfold checkEffect
  rw [SemM.run_bind, run_get]
  simp only [T.ret_bind, T.prepend_nil, h, ↓reduceIte]
  rfl

end

variable [Who]

theorem memsetExec_run (fty : FnTy) (w : Nat) (a b d : Ty) (hp : fty.params = [a, b, .int w, d])
    (q : Ptr) (v : PVal 8) (nb : BitVec w) (fp : FpCfg) (o : Orc) (s : St)
    (hfree : s.accessFree = true) :
    (Intrinsic.exec .memset [.ptr (.val q), .int 8 v, .int w (.val nb), .int 1 (.val 0)] fty
      { bulkLimit := none, fp := fp }
      : M Val).run o s =
      match s.mem.memset (.val q) v nb.toNat with
      | .ok m => .ret [] (.ok .unit, s.setMem m)
      | .error e => .ret [] (.error e, s) := by
  unfold Intrinsic.exec
  simp [hp, memLen, immBool, PVal.getDefined, volatileBulk, volatileAfter]
  have hw : ∀ (o : Orc) (s : St), ((fun _ => Val.unit) <$> (memWrite fun x => x.memset (PPtr.val q) v nb.toNat : M Unit)).run o s =
      match s.mem.memset (PPtr.val q) v nb.toNat with
      | .ok m => .ret [] (.ok .unit, s.setMem m)
      | .error e => .ret [] (.error e, s) := by
    intro o s
    rw [SemM.run_map, run_memWrite]
    cases s.mem.memset (PPtr.val q) v nb.toNat <;> rfl
  split
  · exact hw o s
  · rw [SemM.run_bind]
    rw [show (discard (checkEffect (PPtr.val q) nb.toNat true) : M Unit) =
      (fun _ => ()) <$> checkEffect (PPtr.val q) nb.toNat true from rfl]
    rw [SemM.run_map, run_checkEffect_free hfree]
    simp only [T.ret_bind, T.map_ret, T.prepend_nil]
    exact hw o s

section Agree
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Handlers.Intrinsics
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- The run of `Intrinsic.exec .memset` as a function of `Mem.memset`'s result `r`. -/
def memsetOut (s : St) : Except Outcome (Unit × Mem) → T Event (Except Outcome Val × St)
  | .ok (_, m) => .ret [] (.ok .unit, s.setMem m)
  | .error e => .ret [] (.error e, s)

theorem memsetExec_run' (fty : FnTy) (w : Nat) (a b d : Ty) (hp : fty.params = [a, b, .int w, d])
    (q : Ptr) (v : PVal 8) (nb : BitVec w) (fp : FpCfg) (o : Orc) (s : St)
    (hfree : s.accessFree = true) :
    (Intrinsic.exec .memset [.ptr (.val q), .int 8 v, .int w (.val nb), .int 1 (.val 0)] fty
      { bulkLimit := none, fp := fp }
      : M Val).run o s = memsetOut s ((s.mem.memset (.val q) v nb.toNat).map ((), ·)) := by
  rw [memsetExec_run fty w a b d hp q v nb fp o s hfree]
  cases s.mem.memset (.val q) v nb.toNat <;> rfl

/-- **LLVM2Lean's `llvm.memset` call against Vellvm's `handle_memset`, `i8` value.** -/
theorem memsetExec_agree (μ : MemMap) (gs) (vs : VState) (s : St) (h : MemInv μ vs s.mem)
    (hc : CopyStack s.mem) (hpad : μ.PadOf gs) (addr : Z) (aid : N) (b : BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (v : Vellvm.Numeric.Integers.bit_int 8) (lsz : positive)
    (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (fty : FnTy) (w : Nat) (ta tb td : Ty) (hp : fty.params = [ta, tb, .int w, td])
    (nb : BitVec w) (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (fp : FpCfg) (o : Orc) (hfree : s.accessFree = true) :
    ∃ r, (Intrinsic.exec .memset [.ptr (.val (blockPtr b addr base)), .int 8 (.val (Int.toBV 8 v)),
        .int w (.val nb), .int 1 (.val 0)] fty
        { bulkLimit := none, fp := fp } : M Val).run o s = memsetOut s r ∧
      MemResultRel.Strict (fun (vs', _) (_, m') => MemInv μ vs' m' ∧ CopyStack m')
        (runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_I 8 v,
          .DVALUE_I lsz len, .DVALUE_I vsz vol]) vs) r := by
  refine ⟨_, memsetExec_run' fty w ta tb td hp _ _ nb fp o s hfree, ?_⟩
  exact (MemInv.memset μ gs vs s.mem h hpad addr aid b base hι hlo hoff v lsz len vsz vol
    nb.toNat hn hacc).imp fun _ ⟨_, m'⟩ _ hL hI => by
      obtain ⟨_, hL', he⟩ := except_map_ok hL; cases he
      exact ⟨hI, hc.memset hL'⟩

/-- **LLVM2Lean's `llvm.memset` call against Vellvm's `handle_memset`, `poison` value.** -/
theorem memsetExec_agree_poison (μ : MemMap) (gs) (vs : VState) (s : St) (h : MemInv μ vs s.mem)
    (hc : CopyStack s.mem) (hpad : μ.PadOf gs) (addr : Z) (aid : N) (b : BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (fty : FnTy) (w : Nat) (ta tb td : Ty) (hp : fty.params = [ta, tb, .int w, td])
    (nb : BitVec w) (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (fp : FpCfg) (o : Orc) (hfree : s.accessFree = true) :
    ∃ r, (Intrinsic.exec .memset [.ptr (.val (blockPtr b addr base)), .int 8 .poison,
        .int w (.val nb), .int 1 (.val 0)] fty
        { bulkLimit := none, fp := fp } : M Val).run o s = memsetOut s r ∧
      MemResultRel.Strict (fun (vs', _) (_, m') => MemInv μ vs' m' ∧ CopyStack m')
        (runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_Poison,
          .DVALUE_I lsz len, .DVALUE_I vsz vol]) vs) r := by
  refine ⟨_, memsetExec_run' fty w ta tb td hp _ _ nb fp o s hfree, ?_⟩
  exact (MemInv.memset_poison μ gs vs s.mem h hpad addr aid b base hι hlo hoff lsz len vsz vol
    nb.toNat hn hacc).imp fun _ ⟨_, m'⟩ _ hL hI => by
      obtain ⟨_, hL', he⟩ := except_map_ok hL; cases he
      exact ⟨hI, hc.memset hL'⟩

end Agree

end Equiv.Ops
