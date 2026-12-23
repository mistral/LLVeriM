import Equiv.Sim.MemIntrSim4
import Equiv.Sim.InstrF3LoadGep

/-! # memIntr_sim4's C cases: `poison`/`null` operands and length `0`

Call-site lemmas (`CodeSim4`) behind `MemIntrSim4Dispatch.memIntr_sim4_C`, which proves
`memIntr_sim4_null` / `memIntr_sim4_len0` (and so `memIntr_sim4`'s C cases); in the shape of `MemIntrSim4.memsetSite_sim4` /
`memcpySite_sim4` (`hdvs` over `atomVal4`, `hev` at `PlainVAt`, `hn`, `hfree`, `hbulk`):

* `memsetSite_C4`, `copySite_C4` (`CopyFam`: memcpy or memmove): the length is `0` (both sides
  do nothing, whatever the operands are: `memIntrSite_noop4`), or an operand is no allocation's on
  both sides (`BadV` on Vellvm: `poison` or empty provenance; `BadL` on LLVM2Lean: `poison` or
  block `0`) and both sides are UB (`memIntrSite_bothUB4`).
* `memsetSite_lenPoison4`, `copySite_lenPoison4`: a `poison` length is UB on both sides.

Operand facts come from `InstrF4Mem.addr_opd4`'s `AddrCase4` through `addrCase4_opdV` /
`addrCase4_ptrL` / `addrCase4_badL`. Vellvm side: `runMemE_*` (empty provenance fails
`write_bytes`/`read_bytes`' ownership check under `MemRel`); LLVM2Lean side: `Mem.check`'s
block-`0` UB, `memset_len0`/`memcpy_len0`/`memmove_len0`. -/

namespace Equiv.Ops
open LLVM2Lean LLVM2Lean.IR FVM

variable [Who]

theorem memsetExec_run_poison (fty : FnTy) (w : Nat) (a b d : Ty) (hp : fty.params = [a, b, .int w, d])
    (v : PVal 8) (nb : BitVec w) (fp : FpCfg) (o : Orc) (s : St)
    (hfree : s.accessFree = true) :
    (Intrinsic.exec .memset [.ptr .poison, .int 8 v, .int w (.val nb), .int 1 (.val 0)] fty { bulkLimit := none, fp := fp }
      : M Val).run o s = memsetOut s ((s.mem.memset .poison v nb.toNat).map ((), ·)) := by
  unfold Intrinsic.exec
  simp [hp, memLen, immBool, PVal.getDefined, volatileBulk, volatileAfter, PPtr.resolveP]
  have hw : ∀ (o : Orc) (s : St), ((fun _ => Val.unit) <$> (memWrite fun x => x.memset PPtr.poison v nb.toNat : M Unit)).run o s =
      memsetOut s ((s.mem.memset PPtr.poison v nb.toNat).map ((), ·)) := by
    intro o s
    rw [SemM.run_map, run_memWrite]
    cases s.mem.memset PPtr.poison v nb.toNat <;> rfl
  split
  · exact hw o s
  · rw [SemM.run_bind]
    rw [show (discard (checkEffect PPtr.poison nb.toNat true) : M Unit) =
      (fun _ => ()) <$> checkEffect PPtr.poison nb.toNat true from rfl]
    rw [SemM.run_map, run_checkEffect_free hfree]
    simp only [T.ret_bind, T.map_ret, T.prepend_nil]
    exact hw o s

theorem copyExec_run_pp (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove) (fty : FnTy) (w : Nat)
    (a b d : Ty) (hp : fty.params = [a, b, .int w, d])
    (q r : PPtr) (hq : q = .poison ∨ ∃ x, q = .val x) (hr : r = .poison ∨ ∃ x, r = .val x)
    (nb : BitVec w) (fp : FpCfg) (o : Orc) (s : St)
    (hfree : s.accessFree = true) :
    (Intrinsic.exec i [.ptr q, .ptr r, .int w (.val nb), .int 1 (.val 0)] fty { bulkLimit := none, fp := fp }
      : M Val).run o s =
      memsetOut s ((if i = .memmove then s.mem.memmove q r nb.toNat
        else s.mem.memcpy q r nb.toNat).map ((), ·)) := by
  have hw : ∀ (f : Mem → Except Outcome Mem) (s : St),
      ((memWrite f : M Unit) >>= fun _ => (fun _ => Val.unit) <$> (pure () : M Unit)).run o s =
        memsetOut s ((f s.mem).map ((), ·)) := by
    intro f s
    rw [SemM.run_bind, run_memWrite]
    cases f s.mem <;> rfl
  have hq' : (q.resolveP nb.toNat : M PPtr) = pure q := by
    rcases hq with rfl | ⟨x, rfl⟩ <;> simp [PPtr.resolveP]
  have hr' : (r.resolveP nb.toNat : M PPtr) = pure r := by
    rcases hr with rfl | ⟨x, rfl⟩ <;> simp [PPtr.resolveP]
  have hci : (checkInlineRanges i q r nb.toNat : M Unit) = pure () := by
    rcases hi with rfl | rfl <;> rfl
  rcases hi with rfl | rfl <;>
  unfold Intrinsic.exec <;>
  simp [hp, memLen, immBool, PVal.getDefined, volatileBulk, volatileAfter, hq', hr'] <;>
  simp only [checkInlineRanges, pure_bind] <;>
  split
  all_goals first
    | exact hw _ s
    | (rw [SemM.run_bind, run_checkRead_free hfree]
       simp only [T.ret_bind, T.prepend_nil]
       rw [SemM.run_bind,
         show (discard (checkEffect q nb.toNat true) : M Unit) =
           (fun _ => ()) <$> checkEffect q nb.toNat true from rfl,
         SemM.run_map, run_checkEffect_free hfree]
       simp only [T.ret_bind, T.map_ret, T.prepend_nil, Except.map]
       exact hw _ s)

/-- LLVM2Lean's `llvm.memset` with a `poison` length is UB (`memLen`). -/
theorem memsetExec_run_lenPoison (fty : FnTy) (w : Nat) (a b d : Ty) (hp : fty.params = [a, b, .int w, d])
    (q : PPtr) (v : PVal 8) (fp : FpCfg) (o : Orc) (s : St) :
    (Intrinsic.exec .memset [.ptr q, .int 8 v, .int w .poison, .int 1 (.val 0)] fty { bulkLimit := none, fp := fp }
      : M Val).run o s = memsetOut s (.error (.ub "memory intrinsic: poison length")) := by
  unfold Intrinsic.exec
  simp [hp, memLen, PVal.getDefined]
  rfl

/-- LLVM2Lean's `llvm.memcpy`/`memmove` with a `poison` length is UB (`memLen`). -/
theorem copyExec_run_lenPoison (i : Intrinsic) (hi : i = .memcpy ∨ i = .memmove) (fty : FnTy) (w : Nat)
    (a b d : Ty) (hp : fty.params = [a, b, .int w, d]) (q r : PPtr) (fp : FpCfg) (o : Orc) (s : St) :
    (Intrinsic.exec i [.ptr q, .ptr r, .int w .poison, .int 1 (.val 0)] fty { bulkLimit := none, fp := fp }
      : M Val).run o s = memsetOut s (.error (.ub "memory intrinsic: poison length")) := by
  rcases hi with rfl | rfl <;> unfold Intrinsic.exec <;> simp [hp, memLen, PVal.getDefined] <;> rfl

end Equiv.Ops

namespace Equiv.Sim.MemIntrSite
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Memory
open Equiv.Bridge (VState MemMap PtrMap)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- Vellvm's `write_bytes` of no byte does nothing. -/
theorem write_bytes_nil (σ : VState) (p : Equiv.Bridge.VPtr) :
    Equiv.Ops.runMemE (write_bytes p []) σ = .raise_ret (σ, ()) := by
  obtain ⟨a, pr⟩ := p
  simp only [write_bytes, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift]
  rfl

/-- Vellvm's `read_bytes` of no byte reads nothing. -/
theorem read_bytes_zero (σ : VState) (p : Equiv.Bridge.VPtr) :
    Equiv.Ops.runMemE (read_bytes p (N.ofNat 0)) σ = .raise_ret (σ, []) := by
  obtain ⟨a, pr⟩ := p
  simp only [read_bytes, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift]
  rfl

/-- Vellvm's `write_bytes` of at least one byte through a pointer with empty provenance is UB
(`InstrF3.write_byte_noprov_ub` at its first byte). -/
theorem write_bytes_noprov_ub (σ : VState) (addr : Z) (x : Vellvm.Semantics.MemoryBytes.memory_byte)
    (xs : List Vellvm.Semantics.MemoryBytes.memory_byte) {μ : MemMap} {m : LLVM2Lean.IR.Mem}
    (hrel : Equiv.Bridge.MemRel μ σ m) :
    ∃ e, Equiv.Ops.runMemE (write_bytes (addr, some []) (x :: xs)) σ = .raise_ub e := by
  simp only [write_bytes, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift]
  rw [Equiv.Ops.AllocaAux.get_consecutive_ptrs_eq, Equiv.Ops.N_length_toNat]
  rw [List.length_cons, List.range_succ_eq_map, List.map_cons]
  obtain ⟨e, he⟩ := Equiv.Sim.InstrF3.write_byte_noprov_ub σ (Z.ofInt (addr.toInt + ((0:Nat):Int))) x hrel
  refine ⟨e, ?_⟩
  rw [Equiv.Ops.AllocaAux.EOU_map_ret, Equiv.Ops.AllocaAux.EOU_bind_ret]
  dsimp only
  rw [Equiv.Ops.zip_acc_eq, List.zip_cons_cons]
  show Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (Write_byte _ _) _) σ = _
  rw [Equiv.Ops.runMemE_bind, he]; rfl

/-- Vellvm's `read_bytes` of at least one byte through a pointer with empty provenance is UB
(`InstrF3LoadGep.read_byte_noprov_ub` at its first byte). -/
theorem read_bytes_noprov_ub (σ : VState) (addr : Z) (n : N) (hn : 0 < n.toNat)
    {μ : MemMap} {m : LLVM2Lean.IR.Mem} (hrel : Equiv.Bridge.MemRel μ σ m) :
    ∃ e, Equiv.Ops.runMemE (read_bytes (addr, some []) n) σ = .raise_ub e := by
  obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn).symm⟩
  simp only [read_bytes, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift]
  rw [Equiv.Ops.AllocaAux.get_consecutive_ptrs_eq]
  rw [hk, List.range_succ_eq_map, List.map_cons]
  obtain ⟨e, he⟩ := Equiv.Sim.InstrF3.read_byte_noprov_ub σ (Z.ofInt (addr.toInt + ((0:Nat):Int))) hrel
  refine ⟨e, ?_⟩
  rw [Equiv.Ops.AllocaAux.EOU_map_ret, Equiv.Ops.AllocaAux.EOU_bind_ret]
  show (Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (read_byte _) _) σ) = _
  rw [Equiv.Ops.runMemE_bind]
  show (do let y ← Equiv.Ops.runMemE (Read_byte _) σ; _) = _
  rw [he]; rfl

end Equiv.Sim.MemIntrSite

namespace Equiv.Sim.MemIntrSite
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Handlers.Memory
open Equiv.Bridge (VState MemMap PtrMap)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- The fill values `handle_memset` accepts: an `i8`, or `poison`. -/
def FillV (x : dvalue_base) : Prop := (∃ v : Vellvm.Numeric.Integers.bit_int 8, x = .DVALUE_I 8 v) ∨ x = .DVALUE_Poison

theorem runMemE_memset_poisonDst (σ : VState) (x : dvalue_base) (hx : FillV x)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) :
    ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat = 0 →
      Equiv.Ops.runMemE (handle_memset [.DVALUE_Poison, x, .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ =
        .raise_ret (σ, ())) ∧
    ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat ≠ 0 →
      ∃ e, Equiv.Ops.runMemE (handle_memset [.DVALUE_Poison, x, .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ =
        .raise_ub e) := by
  have hb : N.eqb (Z.to_N (Vellvm.Numeric.Integers.unsigned lsz len)) N0 =
      ((Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat == 0) := by
    rw [Equiv.Bridge.Num.N_eqb_toNat, Equiv.Bridge.Num.Z_to_N_toNat]; rfl
  have hz : (N.toNat 0) = 0 := rfl
  rcases hx with ⟨v, rfl⟩ | rfl <;>
  · constructor
    · intro h0
      simp only [handle_memset, show Pos.eqb 8 8 = true from rfl, ite_true, Equiv.Sim.memS_bind_eq,
        Equiv.Ops.runMemE_bind, Equiv.Ops.AllocaAux.runMemE_pure,
        Equiv.Ops.AllocaAux.EOU_bind_ret, Equiv.Bridge.Num.N_eqb_toNat, Equiv.Bridge.Num.Z_to_N_toNat]
      split
      · rfl
      · rename_i hc; exact absurd (by rw [hz]; exact beq_iff_eq.2 h0) hc
    · intro h0
      simp only [handle_memset, show Pos.eqb 8 8 = true from rfl, ite_true, Equiv.Sim.memS_bind_eq,
        Equiv.Ops.runMemE_bind, Equiv.Ops.AllocaAux.runMemE_pure,
        Equiv.Ops.AllocaAux.EOU_bind_ret, Equiv.Bridge.Num.N_eqb_toNat, Equiv.Bridge.Num.Z_to_N_toNat]
      split
      · rename_i hc; rw [hz] at hc; exact absurd (beq_iff_eq.1 hc) h0
      · exact ⟨_, rfl⟩

/-- A pointer argument of Vellvm's copy handler: `poison` or a pointer. -/
def PtrArgV (a : dvalue_base) : Prop := a = .DVALUE_Poison ∨ ∃ p, a = .DVALUE_Pointer p

theorem runMemE_transfer_len0 (σ : VState) (ov : Bool) (da sa : dvalue_base) (hd : PtrArgV da)
    (hs : PtrArgV sa)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (h0 : (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat = 0) :
    Equiv.Ops.runMemE (handle_memtransfer ov [da, sa, .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ =
      .raise_ret (σ, ()) := by
  have hz : (N.toNat 0) = 0 := rfl
  rcases hd with rfl | ⟨⟨da, dpr⟩, rfl⟩ <;> rcases hs with rfl | ⟨⟨sa, spr⟩, rfl⟩
  case inr.inr =>
    have hrw : Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind
        (read_bytes (sa, spr) (N.ofNat 0)) (write_bytes (da, dpr))) σ = .raise_ret (σ, ()) := by
      rw [Equiv.Ops.runMemE_bind, read_bytes_zero]; exact write_bytes_nil σ _
    cases ov
    · have := (Equiv.Ops.runMemE_memcpy σ da sa dpr spr lsz len vsz vol 0 h0.symm).1 (by omega)
      exact this.trans hrw
    · exact (Equiv.Ops.runMemE_memmove σ da sa dpr spr lsz len vsz vol 0 h0.symm).trans hrw
  all_goals
    simp only [handle_memtransfer, Equiv.Sim.memS_bind_eq,
      Equiv.Ops.runMemE_bind, Equiv.Ops.AllocaAux.runMemE_pure,
      Equiv.Ops.AllocaAux.EOU_bind_ret, Equiv.Bridge.Num.N_eqb_toNat, Equiv.Bridge.Num.Z_to_N_toNat]
    split
    · rfl
    · rename_i hc; exact absurd (by rw [hz]; exact beq_iff_eq.2 h0) hc

/-- Vellvm's `handle_memset` with a `poison` length is UB. -/
theorem runMemE_memset_lenPoison (σ : VState) (d x : dvalue_base) (hx : FillV x) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) :
    ∃ e, Equiv.Ops.runMemE (handle_memset [d, x, .DVALUE_Poison, .DVALUE_I vsz vol]) σ = .raise_ub e := by
  rcases hx with ⟨v, rfl⟩ | rfl <;>
  · simp only [handle_memset, show Pos.eqb 8 8 = true from rfl, ite_true, Equiv.Sim.memS_bind_eq,
      Equiv.Ops.runMemE_bind, Equiv.Ops.AllocaAux.runMemE_pure, Equiv.Ops.AllocaAux.EOU_bind_ret]
    exact ⟨_, rfl⟩

/-- Vellvm's `handle_memtransfer` with a `poison` length is UB. -/
theorem runMemE_transfer_lenPoison (σ : VState) (ov : Bool) (da sa : dvalue_base) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) :
    ∃ e, Equiv.Ops.runMemE (handle_memtransfer ov [da, sa, .DVALUE_Poison, .DVALUE_I vsz vol]) σ =
      .raise_ub e := by
  simp only [handle_memtransfer, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind]
  exact ⟨_, rfl⟩

/-- Vellvm's `handle_memset` at length `0` through `poison` or a pointer does nothing. -/
theorem runMemE_memset_len0 (σ : VState) (d x : dvalue_base) (hd : PtrArgV d) (hx : FillV x)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (h0 : (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat = 0) :
    Equiv.Ops.runMemE (handle_memset [d, x, .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ =
      .raise_ret (σ, ()) := by
  rcases hd with rfl | ⟨p, rfl⟩
  · exact (runMemE_memset_poisonDst σ x hx lsz len vsz vol).1 h0
  · rcases hx with ⟨v, rfl⟩ | rfl
    · rw [Equiv.Ops.runMemE_memset_i8, h0]; exact write_bytes_nil σ p
    · rw [Equiv.Ops.runMemE_memset_poison, h0]; exact write_bytes_nil σ p

/-- A Vellvm pointer argument that is no allocation's: `poison`, or a pointer with empty
provenance. -/
def BadV (a : dvalue_base) : Prop := a = .DVALUE_Poison ∨ ∃ addr : Z, a = .DVALUE_Pointer (addr, some [])

/-- Vellvm's non-empty `handle_memset` through `poison` or a pointer with empty provenance is UB. -/
theorem runMemE_memset_bad_ub (σ : VState) (d x : dvalue_base) (hd : BadV d) (hx : FillV x)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (h0 : (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat ≠ 0)
    {μ : MemMap} {m : LLVM2Lean.IR.Mem} (hrel : Equiv.Bridge.MemRel μ σ m) :
    ∃ e, Equiv.Ops.runMemE (handle_memset [d, x, .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ =
      .raise_ub e := by
  rcases hd with rfl | ⟨addr, rfl⟩
  · exact (runMemE_memset_poisonDst σ x hx lsz len vsz vol).2 h0
  · obtain ⟨k, hk⟩ : ∃ k, (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h0)).symm⟩
    rcases hx with ⟨v, rfl⟩ | rfl
    · rw [Equiv.Ops.runMemE_memset_i8, hk, List.replicate_succ]
      exact write_bytes_noprov_ub σ addr _ _ hrel
    · rw [Equiv.Ops.runMemE_memset_poison, hk, List.replicate_succ]
      exact write_bytes_noprov_ub σ addr _ _ hrel

/-- A Vellvm pointer argument of the F4 dispatch: no allocation's (`BadV`), or an allocation's
`(addr, some [aid])`. -/
def OpdV (a : dvalue_base) : Prop := BadV a ∨ ∃ (addr : Z) (aid : N), a = .DVALUE_Pointer (addr, some [aid])

/-- Vellvm's read of the source then write at the destination, with at least one byte and one of
the two pointers with empty provenance, is UB. -/
theorem readWrite_noprov_ub (σ : VState) (da sa : Z) (dpr spr : Option (List N)) (n : N)
    (hn : 0 < n.toNat)
    (hb : spr = some [] ∨ (dpr = some [] ∧ ∃ said, spr = some [said]))
    {μ : MemMap} {m : LLVM2Lean.IR.Mem} (hrel : Equiv.Bridge.MemRel μ σ m) :
    ∃ e, Equiv.Ops.runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind
      (read_bytes (sa, spr) n) (write_bytes (da, dpr))) σ = .raise_ub e := by
  rw [Equiv.Ops.runMemE_bind]
  rcases hb with rfl | ⟨rfl, said, rfl⟩
  · obtain ⟨e, he⟩ := read_bytes_noprov_ub σ sa n hn hrel
    rw [he]; exact ⟨e, rfl⟩
  · by_cases hall : ∀ i < n.toNat, Equiv.Ops.OwnedAt (Equiv.Ops.memV σ) said (Z.ofInt (sa.toInt + i))
    · obtain ⟨vbs, hl, -, hr⟩ := Equiv.Ops.runMemE_read_bytes σ sa said n hall
      rw [hr]
      obtain ⟨x, xs, rfl⟩ : ∃ x xs, vbs = x :: xs := by
        cases vbs with
        | nil => simp at hl; omega
        | cons x xs => exact ⟨x, xs, rfl⟩
      exact write_bytes_noprov_ub σ da x xs hrel
    · obtain ⟨i, hi, hno⟩ : ∃ i < n.toNat,
          ¬ Equiv.Ops.OwnedAt (Equiv.Ops.memV σ) said (Z.ofInt (sa.toInt + i)) := by
        simpa using hall
      obtain ⟨e, he⟩ := Equiv.Ops.runMemE_read_bytes_ub σ sa said n
        (fun i _ => hrel.owned_or_not said _) ⟨i, hi, (hrel.owned_or_not said _).resolve_left hno⟩
      rw [he]; exact ⟨e, rfl⟩

/-- Vellvm's non-empty `memcpy`/`memmove` with an operand that is `poison` or has empty provenance
(the other `poison` or a pointer of `OpdV`) is UB. -/
theorem runMemE_transfer_bad_ub (σ : VState) (ov : Bool) (da sa : dvalue_base) (hd : OpdV da)
    (hs : OpdV sa) (hb : BadV da ∨ BadV sa)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (h0 : (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat ≠ 0)
    {μ : MemMap} {m : LLVM2Lean.IR.Mem} (hrel : Equiv.Bridge.MemRel μ σ m) :
    ∃ e, Equiv.Ops.runMemE (handle_memtransfer ov [da, sa, .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ =
      .raise_ub e := by
  have hz : (N.toNat 0) = 0 := rfl
  -- the pointer/pointer case
  have hpp : ∀ (da' sa' : Z) (dpr spr : Option (List N)),
      (spr = some [] ∨ (dpr = some [] ∧ ∃ said, spr = some [said])) →
      ∃ e, Equiv.Ops.runMemE (handle_memtransfer ov [.DVALUE_Pointer (da', dpr),
        .DVALUE_Pointer (sa', spr), .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ = .raise_ub e := by
    intro da' sa' dpr spr hpr
    have hrw := readWrite_noprov_ub σ da' sa' dpr spr
      (N.ofNat (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
      (by rw [Equiv.Bridge.Num.N_toNat_ofNat]; omega) hpr hrel
    cases ov
    · by_cases hov : (da'.toInt = sa'.toInt ∨ ¬ (da'.toInt ≤ sa'.toInt +
          (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat - 1 ∧
          sa'.toInt ≤ da'.toInt + (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat - 1))
      · rw [show handle_memtransfer false _ = handle_memcpy _ from rfl,
          (Equiv.Ops.runMemE_memcpy σ da' sa' dpr spr lsz len vsz vol _ rfl).1 hov]
        exact hrw
      · exact (Equiv.Ops.runMemE_memcpy σ da' sa' dpr spr lsz len vsz vol _ rfl).2 hov
    · rw [show handle_memtransfer true _ = handle_memmove _ from rfl,
        Equiv.Ops.runMemE_memmove σ da' sa' dpr spr lsz len vsz vol _ rfl]
      exact hrw
  -- a poison operand
  have hpoison : ∀ (a b : dvalue_base), (a = .DVALUE_Poison ∧ PtrArgV b) ∨ (PtrArgV a ∧ b = .DVALUE_Poison) →
      ∃ e, Equiv.Ops.runMemE (handle_memtransfer ov [a, b, .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ =
        .raise_ub e := by
    intro a b hab
    rcases hab with ⟨rfl, rfl | ⟨q, rfl⟩⟩ | ⟨rfl | ⟨q, rfl⟩, rfl⟩ <;>
    · simp only [handle_memtransfer, Equiv.Sim.memS_bind_eq,
        Equiv.Ops.runMemE_bind, Equiv.Ops.AllocaAux.runMemE_pure,
        Equiv.Ops.AllocaAux.EOU_bind_ret, Equiv.Bridge.Num.N_eqb_toNat, Equiv.Bridge.Num.Z_to_N_toNat]
      split
      · rename_i hc; rw [hz] at hc; exact absurd (beq_iff_eq.1 hc) h0
      · exact ⟨_, rfl⟩
  have hpv : ∀ a, OpdV a → PtrArgV a := by
    rintro a ((rfl | ⟨x, rfl⟩) | ⟨x, y, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  rcases hb with (rfl | ⟨d0, rfl⟩) | (rfl | ⟨s0, rfl⟩)
  · exact hpoison _ _ (.inl ⟨rfl, hpv _ hs⟩)
  · rcases hs with (rfl | ⟨s0, rfl⟩) | ⟨s0, said, rfl⟩
    · exact hpoison _ _ (.inr ⟨.inr ⟨_, rfl⟩, rfl⟩)
    · exact hpp _ _ _ _ (.inl rfl)
    · exact hpp _ _ _ _ (.inr ⟨rfl, said, rfl⟩)
  · exact hpoison _ _ (.inr ⟨hpv _ hd, rfl⟩)
  · rcases hd with (rfl | ⟨d0, rfl⟩) | ⟨d0, daid, rfl⟩
    · exact hpoison _ _ (.inl ⟨rfl, .inr ⟨_, rfl⟩⟩)
    · exact hpp _ _ _ _ (.inl rfl)
    · exact hpp _ _ _ _ (.inl rfl)

end Equiv.Sim.MemIntrSite

namespace Equiv.Sim.MemIntrSiteNull

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.LocalsLive4 (LocalsLive4)
open Equiv.Sim.MemIntrSite (memHandler MemIntrFam)
open Equiv.Sim.MemIntrSim4 (memIntrSite_core4 memIntrSite_core4X)
open Equiv.Bridge (MemMap VState)
open Equiv.Corr (CodeRel InstRel)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg FnTy Arg CallConv TailKind Outcome Intrinsic)
open FVM (Orc)
set_option autoImplicit false
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

variable [Who]

/-- **A memory-intrinsic call that does nothing on both sides** (`CodeSim4`'s `CodeOk4`): Vellvm's
handler returns `σ` unchanged (`hR`), LLVM2Lean's `Intrinsic.exec` keeps the memory (`hx`). The
F3 invariants carry over unchanged (`MemF3`'s `inv`, `canon`, `vab.zero`, `nofrag`). -/
theorem memIntrSite_noop4X {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (i : Intrinsic) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hx : (Intrinsic.exec i vs fty cfg : M Val).run o s = Equiv.Ops.memsetOut s (.ok ((), s.mem)))
    (hR : Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ, ()))
    (hP : P μ l (s.setMem s.mem)) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] := by
  refine memIntrSite_core4X hE hM hL0 hfr n dt fname args anns md fam hint hfam hpa hfa hra hmd bs hl hdvs
    i fty largs cc vs hret hbulk hat htk hlen hev (.ok s.mem) hx ?_ ?_ ?_ ?_ ?_ (fun m' h => by cases h; exact hP)
  · show Equiv.Ops.MemResultRel.Strict _ _ (.ok ((), s.mem))
    rw [hR]; exact .val (σ, ()) ((), s.mem) hM.inv
  · exact .inl ⟨σ, hR, fun _ fr h => ⟨fr, h⟩⟩
  · intro m' h; cases h; exact ⟨fun _ => rfl, rfl⟩
  · intro σ' u m' h h'
    rw [hR] at h; cases h; cases h'; exact hM.canon
  · intro σ' u m' h h'
    rw [hR] at h; cases h; cases h'; exact ⟨hM.vab.zero, hM.nofrag⟩

/-- `memIntrSite_noop4X` at `P := True` (its `CodeSim4` statement). -/
theorem memIntrSite_noop4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (i : Intrinsic) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hx : (Intrinsic.exec i vs fty cfg : M Val).run o s = Equiv.Ops.memsetOut s (.ok ((), s.mem)))
    (hR : Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ret (σ, ())) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] :=
  (memIntrSite_noop4X (P := fun _ _ _ => True) hE hM hL0 hfr n dt fname args anns md fam hint hfam hpa hfa hra hmd bs hl hdvs i fty largs cc vs hret hbulk hat htk hlen hev hx hR trivial).to4

/-- **A memory-intrinsic call that is UB on both sides** (`CodeSim4`'s UB alternative): Vellvm's
handler raises UB (`hR`), LLVM2Lean's `Intrinsic.exec` stops with UB (`hx`). -/
theorem memIntrSite_bothUB4X {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (i : Intrinsic) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (why : String)
    (hx : (Intrinsic.exec i vs fty cfg : M Val).run o s = Equiv.Ops.memsetOut s (.error (.ub why)))
    (msg : string) (hR : Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ub msg) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] := by
  refine memIntrSite_core4X hE hM hL0 hfr n dt fname args anns md fam hint hfam hpa hfa hra hmd bs hl hdvs
    i fty largs cc vs hret hbulk hat htk hlen hev (.error (.ub why)) hx ?_ (.inr ⟨msg, hR⟩) ?_ ?_ ?_
    (fun m' h => by cases h)
  · show Equiv.Ops.MemResultRel.Strict _ _ (.error (.ub why))
    rw [hR]; exact .ub msg why
  · intro m' h; cases h
  · intro σ' u m' h; rw [hR] at h; cases h
  · intro σ' u m' h; rw [hR] at h; cases h

/-- `memIntrSite_bothUB4X` at `P := True` (its `CodeSim4` statement). -/
theorem memIntrSite_bothUB4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hfam : MemIntrFam fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (i : Intrinsic) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) (vs : List Val)
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = vs.length)
    (hev : ∀ p ∈ largs.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (why : String)
    (hx : (Intrinsic.exec i vs fty cfg : M Val).run o s = Equiv.Ops.memsetOut s (.error (.ub why)))
    (msg : string) (hR : Equiv.Ops.runMemE (memHandler fam bs) σ = .raise_ub msg) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] :=
  (memIntrSite_bothUB4X (P := fun _ _ _ => True) hE hM hL0 hfr n dt fname args anns md fam hint hfam hpa hfa hra hmd bs hl hdvs i fty largs cc vs hret hbulk hat htk hlen hev why hx msg hR).to4

/-! ### LLVM2Lean: a `poison` or `null` operand of a non-empty access is UB -/

/-- LLVM2Lean's image of a pointer argument that is no allocation's: `poison`, or a pointer into
block `0` (`null`, or a `getelementptr` off it; `AddrCase4`'s first two cases). -/
def BadL (w : LLVM2Lean.IR.PPtr) : Prop := w = .poison ∨ ∃ off tags, w = .val ⟨0, off, tags⟩

/-- A pointer argument's LLVM2Lean value: `poison` or a pointer with provenance. -/
def PtrL (w : LLVM2Lean.IR.PPtr) : Prop := w = .poison ∨ ∃ p, w = .val p

omit [Who] in
theorem check_blk0_ub (mm : LLVM2Lean.IR.Mem) (off : BitVec 64) (tags) (len a : Nat)
    (acc : LLVM2Lean.IR.Mem.Access) : ∃ why, mm.check ⟨0, off, tags⟩ len a acc = .error (.ub why) :=
  ⟨"null pointer dereference", by unfold LLVM2Lean.IR.Mem.check; simp⟩

omit [Who] in
/-- LLVM2Lean's non-empty `memset` through a `poison` or `null` destination is UB. -/
theorem memset_bad_ub (mm : LLVM2Lean.IR.Mem) (w : LLVM2Lean.IR.PPtr) (hw : BadL w)
    (v : LLVM2Lean.IR.PVal 8) (len : Nat) (h0 : len ≠ 0) :
    ∃ why, mm.memset w v len = .error (.ub why) := by
  rcases hw with rfl | ⟨off, tags, rfl⟩
  · refine ⟨"memory access through a poison pointer", ?_⟩
    unfold LLVM2Lean.IR.Mem.memset
    simp [h0, LLVM2Lean.IR.Mem.deref, LLVM2Lean.IR.Mem.ub, Bind.bind, Except.bind]
  · obtain ⟨why, hc⟩ := check_blk0_ub mm off tags len 1 .write
    refine ⟨why, ?_⟩
    unfold LLVM2Lean.IR.Mem.memset
    simp [h0, LLVM2Lean.IR.Mem.deref, hc, Bind.bind, Except.bind]

omit [Who] in
theorem check_blk0 (mm : LLVM2Lean.IR.Mem) (off : BitVec 64) (tags) (len a : Nat)
    (acc : LLVM2Lean.IR.Mem.Access) :
    mm.check ⟨0, off, tags⟩ len a acc = .error (.ub "null pointer dereference") := by
  unfold LLVM2Lean.IR.Mem.check; simp

omit [Who] in
theorem check_write_ub (mm : LLVM2Lean.IR.Mem) (d : LLVM2Lean.IR.Ptr) (len : Nat) (h0 : len ≠ 0) {e}
    (h : mm.check d len 1 .write = .error e) : ∃ why, e = .ub why :=
  LLVM2Lean.IR.Mem.check_error_ub h (.inl rfl) h0

/-- One operand is `BadL`, the other `PtrL`. -/
def BadPair (dst src : LLVM2Lean.IR.PPtr) : Prop := (BadL dst ∧ PtrL src) ∨ (PtrL dst ∧ BadL src)

omit [Who] in
/-- LLVM2Lean's non-empty `memcpy` with a `poison` or `null` operand is UB. -/
theorem memcpy_bad_ub (mm : LLVM2Lean.IR.Mem) (dst src : LLVM2Lean.IR.PPtr) (hb : BadPair dst src)
    (len : Nat) (h0 : len ≠ 0) : ∃ why, mm.memcpy dst src len = .error (.ub why) := by
  rcases hb with ⟨hd | ⟨o, t, rfl⟩, hs | ⟨q, rfl⟩⟩ | ⟨hd | ⟨d, rfl⟩, hs | ⟨o, t, rfl⟩⟩ <;>
    (try subst hd) <;> (try subst hs)
  all_goals unfold LLVM2Lean.IR.Mem.memcpy
  all_goals simp only [h0, ↓reduceIte, LLVM2Lean.IR.Mem.deref, LLVM2Lean.IR.Mem.ub,
    LLVM2Lean.IR.Mem.bulkRefusal, LLVM2Lean.IR.Mem.firstUB, check_blk0, Bind.bind, Except.bind]
  all_goals first
    | exact ⟨_, rfl⟩
    | skip
  all_goals (
    rcases hc : mm.check d len 1 .write with e | kd
    · obtain ⟨w, rfl⟩ := check_write_ub mm d len h0 hc
      exact ⟨w, rfl⟩
    · obtain ⟨w, hw⟩ := LLVM2Lean.IR.Mem.copySrc_of_error_ub (kd := kd) (d := d)
        (check_blk0 mm o t len 1 .read)
      simp only [hw]; exact ⟨w, rfl⟩)

omit [Who] in
/-- LLVM2Lean's non-empty `memmove` with a `poison` or `null` operand is UB. -/
theorem memmove_bad_ub (mm : LLVM2Lean.IR.Mem) (dst src : LLVM2Lean.IR.PPtr) (hb : BadPair dst src)
    (len : Nat) (h0 : len ≠ 0) : ∃ why, mm.memmove dst src len = .error (.ub why) := by
  rcases hb with ⟨hd | ⟨o, t, rfl⟩, hs | ⟨q, rfl⟩⟩ | ⟨hd | ⟨d, rfl⟩, hs | ⟨o, t, rfl⟩⟩ <;>
    (try subst hd) <;> (try subst hs)
  all_goals unfold LLVM2Lean.IR.Mem.memmove
  all_goals simp only [h0, ↓reduceIte, LLVM2Lean.IR.Mem.deref, LLVM2Lean.IR.Mem.ub,
    LLVM2Lean.IR.Mem.bulkRefusal, LLVM2Lean.IR.Mem.firstUB, check_blk0, Bind.bind, Except.bind]
  all_goals first
    | exact ⟨_, rfl⟩
    | skip
  all_goals (
    rcases hc : mm.check d len 1 .write with e | kd
    · obtain ⟨w, rfl⟩ := check_write_ub mm d len h0 hc
      exact ⟨w, rfl⟩
    · exact ⟨_, rfl⟩)

/-! ### The operands: `AddrCase4`'s three cases -/

open Equiv.Sim.MemIntrSite (FillV PtrArgV BadV OpdV)

omit [Who] in
theorem addrCase4_opdV {μ : MemMap} {mm : LLVM2Lean.IR.Mem} {a : dvalue_base} {w : LLVM2Lean.IR.PPtr}
    (h : Equiv.Sim.InstrF4Mem.AddrCase4 μ mm (.DVALUE_Base a) w) : OpdV a := by
  rcases h with ⟨h, -⟩ | ⟨addr, h, -⟩ | ⟨addr, aid, b, base, h, -⟩ <;> cases h
  · exact .inl (.inl rfl)
  · exact .inl (.inr ⟨addr, rfl⟩)
  · exact .inr ⟨addr, aid, rfl⟩

omit [Who] in
theorem addrCase4_ptrL {μ : MemMap} {mm : LLVM2Lean.IR.Mem} {a : dvalue_base} {w : LLVM2Lean.IR.PPtr}
    (h : Equiv.Sim.InstrF4Mem.AddrCase4 μ mm (.DVALUE_Base a) w) : PtrL w := by
  rcases h with ⟨-, rfl⟩ | ⟨addr, -, rfl⟩ | ⟨addr, aid, b, base, -, -, rfl, -⟩
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

omit [Who] in
theorem addrCase4_badL {μ : MemMap} {mm : LLVM2Lean.IR.Mem} {a : dvalue_base} {w : LLVM2Lean.IR.PPtr}
    (h : Equiv.Sim.InstrF4Mem.AddrCase4 μ mm (.DVALUE_Base a) w) (hb : BadV a) : BadL w := by
  rcases h with ⟨-, rfl⟩ | ⟨addr, -, rfl⟩ | ⟨addr, aid, b, base, h, -⟩
  · exact .inl rfl
  · exact .inr ⟨_, _, rfl⟩
  · cases h; rcases hb with h | ⟨_, h⟩ <;> cases h

/-! ### LLVM2Lean's runs at a `PtrL` operand -/

theorem memsetExec_run_ptrL (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty)
    (hp : fty.params = [ta, tb, .int w, td]) (q : LLVM2Lean.IR.PPtr) (hq : PtrL q)
    (v : LLVM2Lean.IR.PVal 8) (nb : BitVec w) (fp : LLVM2Lean.IR.FpCfg) (o : Orc) (s : St)
    (hfree : s.accessFree = true) :
    (Intrinsic.exec .memset [.ptr q, .int 8 v, .int w (.val nb), .int 1 (.val 0)] fty { bulkLimit := none, fp := fp }
      : M Val).run o s = Equiv.Ops.memsetOut s ((s.mem.memset q v nb.toNat).map ((), ·)) := by
  rcases hq with rfl | ⟨x, rfl⟩
  · exact Equiv.Ops.memsetExec_run_poison fty w ta tb td hp v nb fp o s hfree
  · exact Equiv.Ops.memsetExec_run' fty w ta tb td hp x v nb fp o s hfree

omit [Who] in
theorem memset_len0 (mm : LLVM2Lean.IR.Mem) (q : LLVM2Lean.IR.PPtr) (v : LLVM2Lean.IR.PVal 8) :
    mm.memset q v 0 = .ok mm := by
  unfold LLVM2Lean.IR.Mem.memset; rfl

omit [Who] in
theorem memcpy_len0 (mm : LLVM2Lean.IR.Mem) (q r : LLVM2Lean.IR.PPtr) : mm.memcpy q r 0 = .ok mm := by
  unfold LLVM2Lean.IR.Mem.memcpy; rfl

omit [Who] in
theorem memmove_len0 (mm : LLVM2Lean.IR.Mem) (q r : LLVM2Lean.IR.PPtr) : mm.memmove q r 0 = .ok mm := by
  unfold LLVM2Lean.IR.Mem.memmove; rfl

/-! ### The F4 call sites (`CodeSim4`) of the C cases -/

/-- **`llvm.memset` at length `0`, or through a `poison`/`null` destination** (`CodeSim4`).
Vellvm's arguments are `d` (an `addr_opd4` operand,
`OpdV`), a fill value `x`, the length and the volatile flag; LLVM2Lean's are `q` (`PtrL`), any
`i8` value, `nb` (the same length) and `i1 0`. Either the length is `0` (both sides do nothing, any
destination), or the destination is no allocation's on both sides (`BadV d`, `BadL q`: both sides
are UB at a non-zero length). -/
theorem memsetSite_C4X {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (d x : dvalue_base) (hd : OpdV d) (hx : FillV x)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base d, .DVALUE_Base x, .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (q : LLVM2Lean.IR.PPtr) (hq : PtrL q)
    (v : LLVM2Lean.IR.PVal 8) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hcase : nb.toNat = 0 ∨ (BadV d ∧ BadL q))
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr q, .int 8 v, .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : P μ l (s.setMem s.mem)) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] := by
  have hx' := memsetExec_run_ptrL fty w ta tb td hp q hq v nb cfg.fp o s hfree
  have hpd : PtrArgV d := by
    rcases hd with (rfl | ⟨a, rfl⟩) | ⟨a, i, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  by_cases h0 : nb.toNat = 0
  · refine memIntrSite_noop4X hE hM hL0 hfr n dt fname args anns md .Intr_memset hint (Or.inr (Or.inr rfl))
      hpa hfa hra hmd [d, x, .DVALUE_I lsz len, .DVALUE_I vsz vol] hl hdvs .memset fty largs cc
      [.ptr q, .int 8 v, .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev ?_ ?_ hP
    · rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inl rfl) _ _ hbulk, hx', h0, memset_len0]; rfl
    · exact Equiv.Sim.MemIntrSite.runMemE_memset_len0 σ d x hpd hx lsz len vsz vol (hn ▸ h0)
  · obtain ⟨hbd, hbq⟩ := hcase.resolve_left h0
    obtain ⟨why, hw⟩ := memset_bad_ub s.mem q hbq v nb.toNat h0
    obtain ⟨msg, hR⟩ := Equiv.Sim.MemIntrSite.runMemE_memset_bad_ub σ d x hbd hx lsz len vsz vol
      (hn ▸ h0) hM.inv.rel
    exact memIntrSite_bothUB4X hE hM hL0 hfr n dt fname args anns md .Intr_memset hint
      (Or.inr (Or.inr rfl)) hpa hfa hra hmd [d, x, .DVALUE_I lsz len, .DVALUE_I vsz vol] hl hdvs
      .memset fty largs cc [.ptr q, .int 8 v, .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk
      hlen hev why (by rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inl rfl) _ _ hbulk, hx', hw]; rfl) msg hR

/-- `memsetSite_C4X` at `P := True` (its `CodeSim4` statement). -/
theorem memsetSite_C4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (d x : dvalue_base) (hd : OpdV d) (hx : FillV x)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base d, .DVALUE_Base x, .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (q : LLVM2Lean.IR.PPtr) (hq : PtrL q)
    (v : LLVM2Lean.IR.PVal 8) (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hcase : nb.toNat = 0 ∨ (BadV d ∧ BadL q))
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr q, .int 8 v, .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] :=
  (memsetSite_C4X (P := fun _ _ _ => True) hE hM hL0 hfr n dt fname args anns md hint hpa hfa hra hmd d x hd hx lsz len vsz vol hl hdvs fty w ta tb td hp hret hbulk largs cc q hq v nb hn hcase hat htk hlen hev hfree trivial).to4

/-- **`llvm.memset` with a `poison` length** (`CodeSim4`):
UB on both sides, whatever the destination. -/
theorem memsetSite_lenPoison4X {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (d x : dvalue_base) (hx : FillV x) (vsz : positive) (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base d, .DVALUE_Base x, .DVALUE_Base .DVALUE_Poison, .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (q : LLVM2Lean.IR.PPtr) (v : LLVM2Lean.IR.PVal 8)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr q, .int 8 v, .int w .poison, .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] := by
  obtain ⟨msg, hR⟩ := Equiv.Sim.MemIntrSite.runMemE_memset_lenPoison σ d x hx vsz vol
  exact memIntrSite_bothUB4X hE hM hL0 hfr n dt fname args anns md .Intr_memset hint
    (Or.inr (Or.inr rfl)) hpa hfa hra hmd [d, x, .DVALUE_Poison, .DVALUE_I vsz vol] hl hdvs
    .memset fty largs cc [.ptr q, .int 8 v, .int w .poison, .int 1 (.val 0)] hret hbulk hat htk
    hlen hev _ (by rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inl rfl) _ _ hbulk]
                   exact Equiv.Ops.memsetExec_run_lenPoison fty w ta tb td hp q v cfg.fp o s) msg hR

/-- `memsetSite_lenPoison4X` at `P := True` (its `CodeSim4` statement). -/
theorem memsetSite_lenPoison4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_memset)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (d x : dvalue_base) (hx : FillV x) (vsz : positive) (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base d, .DVALUE_Base x, .DVALUE_Base .DVALUE_Poison, .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (q : LLVM2Lean.IR.PPtr) (v : LLVM2Lean.IR.PVal 8)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr q, .int 8 v, .int w .poison, .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic .memset, fty, largs, {}, {}, tk, {}, cc⟩] :=
  (memsetSite_lenPoison4X (P := fun _ _ _ => True) hE hM hL0 hfr n dt fname args anns md hint hpa hfa hra hmd d x hx vsz vol hl hdvs fty w ta tb td hp hret hbulk largs cc q v hat htk hlen hev).to4

/-- The copy intrinsics, Vellvm's family and LLVM2Lean's intrinsic: `memcpy` (`ov = false`) or
`memmove` (`ov = true`). -/
def CopyFam (ov : Bool) (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family) (i : Intrinsic) : Prop :=
  (ov = false ∧ fam = .Intr_memcpy ∧ i = .memcpy) ∨ (ov = true ∧ fam = .Intr_memmove ∧ i = .memmove)

omit [Who] in
theorem CopyFam.fam {ov fam i} (h : CopyFam ov fam i) : MemIntrFam fam := by
  rcases h with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)

omit [Who] in
theorem CopyFam.handler {ov fam i} (h : CopyFam ov fam i) (bs : List dvalue_base) :
    memHandler fam bs = handle_memtransfer ov bs := by
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rfl

omit [Who] in
theorem CopyFam.intr {ov fam i} (h : CopyFam ov fam i) : i = .memcpy ∨ i = .memmove := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact .inl rfl
  · exact .inr rfl

/-- **`llvm.memcpy`/`memmove` at length `0`, or with a `poison`/`null` operand** (`CodeSim4`).
Vellvm's pointer arguments `da`/`sa` are
`addr_opd4` operands (`OpdV`), LLVM2Lean's `q`/`r` (`PtrL`). Either the length is `0` (both sides
do nothing), or one operand is no allocation's on both sides (both sides UB at a non-zero
length). -/
theorem copySite_C4X {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam) (ov : Bool) (i : Intrinsic) (hfi : CopyFam ov fam i)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da sa : dvalue_base) (hd : OpdV da) (hs : OpdV sa)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base da, .DVALUE_Base sa, .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (q r : LLVM2Lean.IR.PPtr) (hq : PtrL q) (hr : PtrL r)
    (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hcase : nb.toNat = 0 ∨ (BadV da ∧ BadL q) ∨ (BadV sa ∧ BadL r))
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr q, .ptr r, .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true)
    (hP : P μ l (s.setMem s.mem)) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] := by
  have hx' := Equiv.Ops.copyExec_run_pp i hfi.intr fty w ta tb td hp q r hq hr nb cfg.fp o s hfree
  have hpv : ∀ a, OpdV a → PtrArgV a := by
    rintro a ((rfl | ⟨x, rfl⟩) | ⟨x, y, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  by_cases h0 : nb.toNat = 0
  · refine memIntrSite_noop4X hE hM hL0 hfr n dt fname args anns md fam hint hfi.fam
      hpa hfa hra hmd [da, sa, .DVALUE_I lsz len, .DVALUE_I vsz vol] hl hdvs i fty largs cc
      [.ptr q, .ptr r, .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev ?_ ?_ hP
    · rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inr hfi.intr) _ _ hbulk, hx', h0, memcpy_len0, memmove_len0]; split <;> rfl
    · rw [hfi.handler]
      exact Equiv.Sim.MemIntrSite.runMemE_transfer_len0 σ ov da sa (hpv _ hd) (hpv _ hs) lsz len vsz vol
        (hn ▸ h0)
  · have hc := hcase.resolve_left h0
    have hbL : BadPair q r := by
      rcases hc with ⟨-, hb⟩ | ⟨-, hb⟩
      · exact .inl ⟨hb, hr⟩
      · exact .inr ⟨hq, hb⟩
    obtain ⟨why, hw⟩ : ∃ why, (if i = .memmove then s.mem.memmove q r nb.toNat
        else s.mem.memcpy q r nb.toNat) = .error (.ub why) := by
      split
      · exact memmove_bad_ub s.mem q r hbL _ h0
      · exact memcpy_bad_ub s.mem q r hbL _ h0
    obtain ⟨msg, hR⟩ := Equiv.Sim.MemIntrSite.runMemE_transfer_bad_ub σ ov da sa hd hs
      (hc.imp (·.1) (·.1)) lsz len vsz vol (hn ▸ h0) hM.inv.rel
    exact memIntrSite_bothUB4X hE hM hL0 hfr n dt fname args anns md fam hint hfi.fam hpa hfa hra hmd
      [da, sa, .DVALUE_I lsz len, .DVALUE_I vsz vol] hl hdvs i fty largs cc
      [.ptr q, .ptr r, .int w (.val nb), .int 1 (.val 0)] hret hbulk hat htk hlen hev why
      (by rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inr hfi.intr) _ _ hbulk, hx', hw]; rfl) msg (by rw [hfi.handler]; exact hR)

/-- `copySite_C4X` at `P := True` (its `CodeSim4` statement). -/
theorem copySite_C4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam) (ov : Bool) (i : Intrinsic) (hfi : CopyFam ov fam i)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da sa : dvalue_base) (hd : OpdV da) (hs : OpdV sa)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base da, .DVALUE_Base sa, .DVALUE_Base (.DVALUE_I lsz len), .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (q r : LLVM2Lean.IR.PPtr) (hq : PtrL q) (hr : PtrL r)
    (nb : BitVec w)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hcase : nb.toNat = 0 ∨ (BadV da ∧ BadL q) ∨ (BadV sa ∧ BadL r))
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr q, .ptr r, .int w (.val nb), .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2)
    (hfree : s.accessFree = true) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] :=
  (copySite_C4X (P := fun _ _ _ => True) hE hM hL0 hfr n dt fname args anns md fam ov i hfi hint hpa hfa hra hmd da sa hd hs lsz len vsz vol hl hdvs fty w ta tb td hp hret hbulk largs cc q r hq hr nb hn hcase hat htk hlen hev hfree trivial).to4

/-- **`llvm.memcpy`/`memmove` with a `poison` length** (`CodeSim4`): UB on both sides, whatever
the operands. -/
theorem copySite_lenPoison4X {P : MemMap → local_env → St → Prop} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam) (ov : Bool) (i : Intrinsic) (hfi : CopyFam ov fam i)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da sa : dvalue_base) (vsz : positive) (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base da, .DVALUE_Base sa, .DVALUE_Base .DVALUE_Poison, .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (q r : LLVM2Lean.IR.PPtr)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr q, .ptr r, .int w .poison, .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2) :
    CodeSim4X P cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] := by
  obtain ⟨msg, hR⟩ := Equiv.Sim.MemIntrSite.runMemE_transfer_lenPoison σ ov da sa vsz vol
  exact memIntrSite_bothUB4X hE hM hL0 hfr n dt fname args anns md fam hint hfi.fam hpa hfa hra hmd
    [da, sa, .DVALUE_Poison, .DVALUE_I vsz vol] hl hdvs i fty largs cc
    [.ptr q, .ptr r, .int w .poison, .int 1 (.val 0)] hret hbulk hat htk hlen hev _
    (by rw [Equiv.Sim.MemIntrSite.exec_memIntr_cfg (.inr hfi.intr) _ _ hbulk]
        exact Equiv.Ops.copyExec_run_lenPoison i hfi.intr fty w ta tb td hp q r cfg.fp o s) msg
    (by rw [hfi.handler]; exact hR)

/-- `copySite_lenPoison4X` at `P := True` (its `CodeSim4` statement). -/
theorem copySite_lenPoison4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ [])
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd) (fam) (ov : Bool) (i : Intrinsic) (hfi : CopyFam ov fam i)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some fam)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (da sa : dvalue_base) (vsz : positive) (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (hl : args.length = 4)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base da, .DVALUE_Base sa, .DVALUE_Base .DVALUE_Poison, .DVALUE_Base (.DVALUE_I vsz vol)])
    (fty : FnTy) (w : Nat) (ta tb td : LLVM2Lean.IR.Ty) (hp : fty.params = [ta, tb, .int w, td])
    (hret : fty.ret = .void) (hbulk : cfg.bulkLimit = none)
    (largs : List Arg) (cc : Option CallConv) (q r : LLVM2Lean.IR.PPtr)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    {tk : TailKind} (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 4)
    (hev : ∀ p ∈ largs.zip [.ptr q, .ptr r, .int w .poison, .int 1 (.val 0)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2) :
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.intrinsic i, fty, largs, {}, {}, tk, {}, cc⟩] :=
  (copySite_lenPoison4X (P := fun _ _ _ => True) hE hM hL0 hfr n dt fname args anns md fam ov i hfi hint hpa hfa hra hmd da sa vsz vol hl hdvs fty w ta tb td hp hret hbulk largs cc q r hat htk hlen hev).to4

end Equiv.Sim.MemIntrSiteNull
