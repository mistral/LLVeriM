import Equiv.Ops.MemIntrStep
import Equiv.Ops.MemMove

/-!
# `llvm.memcpy` and `llvm.memmove` call sites

As `memsetExec_agree` (`MemIntrStep.lean`): LLVM2Lean's `Intrinsic.exec .memcpy`/`.memmove` with
`volatile = false`, no bulk tag and no call-site attributes, on the effect-check fast path
(`StG.accessFree`), is `Mem.memcpy`/`Mem.memmove` and nothing else (`copyExec_run`). Against
Vellvm's `handle_memcpy`/`handle_memmove` it gives both sides' UB, or `MemInv μ` and `CopyStack`
kept (`MemInv.memcpy`, `MemInv.memmove`, `CopyStack.memcpy`/`memmove` of `HeapNotDeadF4`).

* `memcpy`: overlapping ranges are UB on both sides (`memcpy_core`, through `Mem.Wf`).
* `memmove`: overlapping ranges are defined on both sides (`memmove_core`).
-/

namespace Equiv.Ops
open LLVM2Lean LLVM2Lean.IR FVM

theorem readInits_free {p : PPtr} {n : Nat} {s : St} (h : s.accessFree = true) :
    s.readInits p n = none := by
  unfold StG.readInits; cases p <;> simp [h, StG.unmarkedInits]

/-- The read check on the fast path answers nothing and keeps the state. -/
theorem run_checkRead_free {p : PPtr} {n : Nat} {o : Orc} {s : St}
    (h : s.accessFree = true) :
    (checkRead p n : M (List Nat × Option InitPz)).run o s = T.ret [] (.ok ([], none), s) := by
  unfold checkRead
  rw [SemM.run_bind, run_get]
  simp only [T.ret_bind, T.prepend_nil, readInits_free h]
  rw [SemM.run_bind, run_checkEffect_free (defer := true) h]
  simp only [T.ret_bind, T.prepend_nil]
  rfl

variable [Who]

/-- **The run of `Intrinsic.exec .memcpy`/`.memmove`** on the fast path, as a function of
`Mem.memcpy`/`Mem.memmove`'s result. -/
theorem copyExec_run (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove) (fty : FnTy) (w : Nat)
    (a b d : Ty) (hp : fty.params = [a, b, .int w, d])
    (q r : Ptr) (nb : BitVec w) (fp : FpCfg) (o : Orc) (s : St)
    (hfree : s.accessFree = true) :
    (Intrinsic.exec i [.ptr (.val q), .ptr (.val r), .int w (.val nb), .int 1 (.val 0)] fty
      { bulkLimit := none, fp := fp }
      : M Val).run o s =
      memsetOut s ((if i = .memmove then s.mem.memmove (.val q) (.val r) nb.toNat
        else s.mem.memcpy (.val q) (.val r) nb.toNat).map ((), ·)) := by
  have hw : ∀ (f : Mem → Except Outcome Mem) (s : St),
      ((memWrite f : M Unit) >>= fun _ => (fun _ => Val.unit) <$> (pure () : M Unit)).run o s =
        memsetOut s ((f s.mem).map ((), ·)) := by
    intro f s
    rw [SemM.run_bind, run_memWrite]
    cases f s.mem <;> rfl
  rcases hi with rfl | rfl <;>
  unfold Intrinsic.exec <;>
  simp [hp, memLen, immBool, PVal.getDefined, volatileBulk, volatileAfter, checkInlineRanges] <;>
  split
  all_goals first
    | exact hw _ s
    | (rw [SemM.run_bind, run_checkRead_free hfree]
       simp only [T.ret_bind, T.prepend_nil]
       rw [SemM.run_bind,
         show (discard (checkEffect (PPtr.val q) nb.toNat true) : M Unit) =
           (fun _ => ()) <$> checkEffect (PPtr.val q) nb.toNat true from rfl,
         SemM.run_map, run_checkEffect_free hfree]
       simp only [T.ret_bind, T.map_ret, T.prepend_nil, Except.map]
       exact hw _ s)

section Agree
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Handlers.Intrinsics
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **LLVM2Lean's `llvm.memcpy` call against Vellvm's `handle_memcpy`.** Overlapping ranges are UB
on both sides; otherwise `MemInv μ` and `CopyStack` are kept. -/
theorem memcpyExec_agree (μ : MemMap) (gs) (vs : VState) (s : St) (h : MemInv μ vs s.mem)
    (hc : CopyStack s.mem) (hpad : μ.PadOf gs)
    (da : Z) (daid : N) (db : BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (fty : FnTy) (w : Nat) (ta tb td : Ty) (hp : fty.params = [ta, tb, .int w, td])
    (nb : BitVec w) (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat → AccessOk s.mem (blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat → AccessOk s.mem (blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false)
    (fp : FpCfg) (o : Orc) (hfree : s.accessFree = true) :
    ∃ r, (Intrinsic.exec .memcpy [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)] fty
        { bulkLimit := none, fp := fp } : M Val).run o s = memsetOut s r ∧
      MemResultRel.Strict (fun (vs', _) (_, m') => MemInv μ vs' m' ∧ CopyStack m')
        (runMemE (handle_memcpy [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
          .DVALUE_I lsz len, .DVALUE_I vsz vol]) vs) r := by
  refine ⟨_, copyExec_run .memcpy (.inl rfl) fty w ta tb td hp _ _ nb fp o s hfree, ?_⟩
  simp only [show (Intrinsic.memcpy = Intrinsic.memmove) = False from by simp, ite_false]
  exact (MemInv.memcpy μ gs vs s.mem h hpad da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
    hslo hsoff lsz len vsz vol nb.toNat hn hdacc hsacc hnopad).imp fun _ ⟨_, m'⟩ _ hL hI => by
      obtain ⟨_, hL', he⟩ := except_map_ok hL; cases he
      exact ⟨hI, hc.memcpy hL'⟩

/-- **LLVM2Lean's `llvm.memmove` call against Vellvm's `handle_memmove`.** The ranges may overlap;
`MemInv μ` and `CopyStack` are kept. -/
theorem memmoveExec_agree (μ : MemMap) (vs : VState) (s : St) (h : MemInv μ vs s.mem)
    (hc : CopyStack s.mem)
    (da : Z) (daid : N) (db : BlockId) (dbase : Z)
    (hdι : μ.ι.blockOf daid = some (db, dbase)) (hdlo : dbase.toInt ≤ da.toInt)
    (hdoff : da.toInt - dbase.toInt < 2 ^ 64)
    (sa : Z) (said : N) (sb : BlockId) (sbase : Z)
    (hsι : μ.ι.blockOf said = some (sb, sbase)) (hslo : sbase.toInt ≤ sa.toInt)
    (hsoff : sa.toInt - sbase.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (fty : FnTy) (w : Nat) (ta tb td : Ty) (hp : fty.params = [ta, tb, .int w, td])
    (nb : BitVec w) (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hdacc : 0 < nb.toNat → AccessOk s.mem (blockPtr db da dbase) nb.toNat 1 (μ.size daid) true)
    (hsacc : 0 < nb.toNat → AccessOk s.mem (blockPtr sb sa sbase) nb.toNat 1 (μ.size said) false)
    (hnopad : ∀ i < nb.toNat, μ.pad sb ((blockPtr sb sa sbase).off.toNat + i) = false)
    (fp : FpCfg) (o : Orc) (hfree : s.accessFree = true) :
    ∃ r, (Intrinsic.exec .memmove [.ptr (.val (blockPtr db da dbase)), .ptr (.val (blockPtr sb sa sbase)),
        .int w (.val nb), .int 1 (.val 0)] fty
        { bulkLimit := none, fp := fp } : M Val).run o s = memsetOut s r ∧
      MemResultRel.Strict (fun (vs', _) (_, m') => MemInv μ vs' m' ∧ CopyStack m')
        (runMemE (handle_memmove [.DVALUE_Pointer (da, some [daid]), .DVALUE_Pointer (sa, some [said]),
          .DVALUE_I lsz len, .DVALUE_I vsz vol]) vs) r := by
  refine ⟨_, copyExec_run .memmove (.inr rfl) fty w ta tb td hp _ _ nb fp o s hfree, ?_⟩
  simp only [ite_true]
  exact (MemInv.memmove μ vs s.mem h da daid db dbase hdι hdlo hdoff sa said sb sbase hsι
    hslo hsoff lsz len vsz vol nb.toNat hn hdacc hsacc hnopad).imp fun _ ⟨_, m'⟩ _ hL hI => by
      obtain ⟨_, hL', he⟩ := except_map_ok hL; cases he
      exact ⟨hI, hc.memmove hL'⟩

end Agree

end Equiv.Ops
