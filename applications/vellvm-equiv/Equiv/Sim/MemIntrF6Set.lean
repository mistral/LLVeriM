import Equiv.Sim.MemIntrF6Copy
import LLVM2Lean.Kit.MemOps.Memset

/-!
# `llvm.memset` at F6

The `memset` twin of `MemIntrF6Copy` (its `memcpy`/`memmove` at F6). A `memset` writes no pointer
byte on either side, so `MemF6`'s lock is kept as follows:

* `PtrBytesOk` (Vellvm): every pointer byte after the write was there before, with the same owner
  (`PtrRun.write_bytes_noPtr`; the fill bytes are `BYTE_I` or poison bytes).
* `FragsIn` (LLVM2Lean): the write lies in the destination block (`LLVMKit.MemOps.memset_eq_ok`
  and `Mem.check_eq_ok_iff`), so `MemIntrF6Copy.CopyL` holds and `CopyL.fragsIn` applies.
* `PtrBytesFrag` (the third conjunct): the builder `MemF6.fill` takes it at the new state as a
  premise `hF`. `MemF6.memset`/`memset_poison` discharge it (`ptrBytesFrag_fill`, by
  `PtrBytesFrag.write` with no fragment written, so `FragFacing` is vacuous) from the destination's
  geometry `b base hι hlo hoff`, `hn` (the byte count is Vellvm's length) and LLVM2Lean's write at
  `.val (blockPtr b a base)`. `memset_step6`/`memset_poison_step6` already have these, so their
  statements are unchanged.

The other fields of `MemF6` are `MemIntrF6Copy.MemF6.copy`'s: Vellvm's write is `setRange` over owned
addresses (`write_shape`) and LLVM2Lean's keeps the block records and the frames.

Results:

* `MemF6.fill`: `MemF6` after a write of non-pointer bytes on both sides of this shape;
* `MemF6.memset`, `MemF6.memset_poison`: after a successful `memset` of an `i8` / of `poison`;
* `memset_step6`, `memset_poison_step6`: the per-instruction form (as `memcpy_step6`), LLVM2Lean's
  `Intrinsic.exec .memset` against Vellvm's `handle_memset`: UB on both sides, or
  `MemF6 ∧ LocalsLive4 ∧ GlobalsLive4` at the new states.

The rule-6 instance and mutation are in `MemIntrF6SetExamples.lean`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Sim.MemIntrF6Set
set_option autoImplicit false

open Equiv.Bridge Equiv.Ops
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Handlers.Intrinsics
open Vellvm.Semantics.MemoryBytes (memory_byte)
open LLVM2Lean.IR (Mem BlockId)
open Equiv.Whole.RelF6 (MemF6 LockF6 AdCarry)
open Equiv.Sim.MemIntrF6Copy (CopyL write_shape none_setRange vlive_setRange vcover_setRange)

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **LLVM2Lean's successful `memset` is a write inside one block** (`CopyL`). -/
theorem copyL_memset {m m' : Mem} {D : LLVM2Lean.IR.Ptr} {v : LLVM2Lean.IR.PVal 8} {n : Nat}
    (h : Mem.memset m (.val D) v n = .ok m') : CopyL m m' := by
  by_cases h0 : n = 0
  · subst h0; unfold Mem.memset at h; simp only [↓reduceIte] at h; cases h; exact .inl rfl
  · obtain ⟨kd, hd, rfl⟩ := LLVMKit.MemOps.memset_eq_ok h h0
    obtain ⟨-, hkd, -, -, -, hsz, -⟩ := LLVM2Lean.IR.Mem.check_eq_ok_iff.mp hd
    exact .inr ⟨_, _, _, kd, hkd, by rw [List.length_replicate]; exact hsz, rfl⟩

/-- **`MemF6` after a write of non-pointer bytes** on both sides: Vellvm writes `bs` through
`(a, some [aid])` (`write_bytes`), none of them a pointer byte; LLVM2Lean writes inside one block
(`CopyL`); `MemInv` holds after the step. -/
theorem MemF6.fill {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    {μ : MemMap} {σ σ' : VState} {m m' : Mem} (hM : MemF6 μ σ m wild Ad)
    (hI : MemInv μ σ' m') (a : Z) (aid : N) (bs : List memory_byte)
    (hbs : ∀ b ∈ bs, ∀ p i, b ≠ .BYTE_Pointer p i) {u : Unit}
    (hw : runMemE (write_bytes (a, some [aid]) bs) σ = .raise_ret (σ', u))
    (hL : CopyL m m') (hF : PtrBytesFrag μ σ' m' wild) : MemF6 μ σ' m' wild Ad := by
  have hP := write_bytes_noPtr hM.inv.rel a aid bs hbs hw
  obtain ⟨hown, hσ⟩ := write_shape hM.inv.rel a aid bs hw
  have hms := hL.metaSame
  have hfr := hL.frames
  have hback : ∀ b k, m'.meta? b = some k → m.meta? b = some k := fun b k hk => by
    rw [← hms b]; exact hk
  refine
    { inv := hI
      sb := hM.sb.of_metaSame hms
      nc := hM.nc.of_metaSame hms
      lock := ⟨Equiv.Sim.MemIntrF6Copy.ptrBytesOk_of_old hM.lock.1 hP, hL.fragsIn hM.lock.2.1, hF⟩
      vab := ⟨fun aid' b base k hb hk => hM.vab.base aid' b base k hb (hback b k hk), ?_⟩
      padG := fun b o hp => by
        obtain ⟨k, hk, hs⟩ := hM.padG b o hp
        exact ⟨k, by rw [hms b]; exact hk, hs⟩
      addr := AdCarry.of_addr hM.addr fun b k' hk' => ⟨k', hback b k' hk', rfl, rfl⟩
      place := hM.place.of_fixed fun b k' hk' => ⟨k', (hms b) ▸ hk', rfl, id⟩
      glue := ⟨Equiv.Whole.GlueF6NullBlk.nullBlk_of_meta hM.glue.1 (hms 0),
        hM.glue.2.fixedKept hM.inv.rel.mapped fun b k hk => ⟨k, (hms b).trans hk, rfl⟩⟩
      heap := hM.heap.congr hms
      stackSz := hM.stackSz.congr hms
      live := ?_
      owned := fun b k hk hs hl => by
        obtain ⟨fr, hf, hb⟩ := hM.owned b k (hback b k hk) hs hl
        exact ⟨fr, by rw [hfr]; exact hf, hb⟩
      vcover := ?_ }
  · subst hσ
    exact none_setRange hown _ hM.vab.zero
  · intro aid' b base hb
    subst hσ
    rw [vlive_setRange hown aid', hM.live aid' b base hb, hms b]
  · subst hσ
    exact vcover_setRange hM.vcover hown

/-- LLVM2Lean's successful `memset` through `blockPtr b a base`, the empty one included, is the
`writeBytes` of `n` fill bytes at the pointer's offset. -/
theorem memset_writeBytes {m m' : Mem} {b : BlockId} {a base : Z} {v : LLVM2Lean.IR.PVal 8} {n : Nat}
    (h : Mem.memset m (.val (blockPtr b a base)) v n = .ok m') :
    m' = m.writeBytes b (blockPtr b a base).off.toNat (List.replicate n (LLVM2Lean.IR.MemInst.setByte v)) := by
  by_cases h0 : n = 0
  · subst h0; unfold Mem.memset at h; simp only [↓reduceIte] at h; cases h
    simp only [List.replicate, LLVM2Lean.IR.Mem.writeBytes, LLVM2Lean.IR.Mem.writeList]
  · obtain ⟨kd, -, rfl⟩ := LLVMKit.MemOps.memset_eq_ok h h0
    rfl

/-- **`PtrBytesFrag` after a fill** (`PtrBytesFrag.write`): Vellvm writes `n` non-pointer bytes
through `(a, some [aid])`, LLVM2Lean `n` fill bytes at the same offset of `aid`'s block, so
`FragFacing` is vacuous. -/
theorem ptrBytesFrag_fill {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    {μ : MemMap} {σ σ' : VState} {m m' : Mem}
    (hM : MemF6 μ σ m wild Ad)
    (a : Z) (aid : N) (b : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (hlo : base.toInt ≤ a.toInt) (hoff : a.toInt - base.toInt < 2 ^ 64)
    (bs : List memory_byte) (hbs : ∀ x ∈ bs, ∀ p i, x ≠ .BYTE_Pointer p i) {u : Unit}
    (hw : runMemE (write_bytes (a, some [aid]) bs) σ = .raise_ret (σ', u))
    (v : LLVM2Lean.IR.PVal 8) (n : Nat) (hn : bs.length = n)
    (hL : Mem.memset m (.val (blockPtr b a base)) v n = .ok m') : PtrBytesFrag μ σ' m' wild := by
  rw [memset_writeBytes hL, blockPtr_off_toNat b a base (by omega) hoff]
  cases wild
  · exact hM.lock.2.2.write hM.inv.rel a aid b base hι hlo bs _ (by rw [List.length_replicate, hn])
      (fun i h1 _ p j he => absurd he (hbs _ (List.getElem_mem h1) p j)) hw
  · exact hM.lock.2.2.fill_noPtrW hM.inv.rel a aid b base hι hlo bs _ (by rw [List.length_replicate, hn])
      hbs hw

/-- **`MemF6` after `memset` of an `i8`** (successful on both sides). -/
theorem MemF6.memset {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {wild : Bool} {μ : MemMap} {σ σ' : VState} {m m' : Mem}
    (hM : MemF6 μ σ m wild Ad)
    (hI : MemInv μ σ' m') (a : Z) (aid : N) (b : BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ a.toInt)
    (hoff : a.toInt - base.toInt < 2 ^ 64)
    (v : Vellvm.Numeric.Integers.bit_int 8) (lsz : positive)
    (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (lv : LLVM2Lean.IR.PVal 8) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat) {u : Unit}
    (hr : runMemE (handle_memset [.DVALUE_Pointer (a, some [aid]), .DVALUE_I 8 v,
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ = .raise_ret (σ', u))
    (hL : Mem.memset m (.val (blockPtr b a base)) lv n = .ok m') : MemF6 μ σ' m' wild Ad := by
  rw [runMemE_memset_i8] at hr
  have hbs : ∀ x : memory_byte, x ∈ List.replicate (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat
      (.BYTE_I (Vellvm.Numeric.Integers.repr 8 (Vellvm.Numeric.Integers.unsigned 8 v))) →
      ∀ p i, x ≠ .BYTE_Pointer p i := fun x hx p i => by
    rw [(List.mem_replicate.mp hx).2]; exact fun h => by cases h
  exact MemF6.fill hM hI a aid _ hbs hr (copyL_memset hL)
    (ptrBytesFrag_fill hM a aid b base hι hlo hoff _ hbs hr lv n (by rw [List.length_replicate, hn]) hL)

/-- **`MemF6` after `memset` of `poison`** (successful on both sides). -/
theorem MemF6.memset_poison {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {wild : Bool} {μ : MemMap} {σ σ' : VState} {m m' : Mem}
    (hM : MemF6 μ σ m wild Ad)
    (hI : MemInv μ σ' m') (a : Z) (aid : N) (b : BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ a.toInt)
    (hoff : a.toInt - base.toInt < 2 ^ 64) (lsz : positive)
    (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz) (lv : LLVM2Lean.IR.PVal 8) (n : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat) {u : Unit}
    (hr : runMemE (handle_memset [.DVALUE_Pointer (a, some [aid]), .DVALUE_Poison,
      .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ = .raise_ret (σ', u))
    (hL : Mem.memset m (.val (blockPtr b a base)) lv n = .ok m') : MemF6 μ σ' m' wild Ad := by
  rw [runMemE_memset_poison] at hr
  have hbs : ∀ x : memory_byte, x ∈ List.replicate (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat
      Vellvm.Semantics.MemoryBytes.poison_memory_byte →
      ∀ p i, x ≠ .BYTE_Pointer p i := fun x hx p i => by
    rw [(List.mem_replicate.mp hx).2]; exact fun h => by cases h
  exact MemF6.fill hM hI a aid _ hbs hr (copyL_memset hL)
    (ptrBytesFrag_fill hM a aid b base hι hlo hoff _ hbs hr lv n (by rw [List.length_replicate, hn]) hL)

/-! ## The per-instruction form -/

section Step
open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4)
open Vellvm.Semantics.Handlers.Local (local_env)
open Vellvm.Syntax.LLVMAst (local_id)

variable [Who]

/-- **F6's `llvm.memset` step, `i8` value** (`memsetExec_agree` with `MemF6` for `MemInv`): UB on
both sides, or `MemF6`, `LocalsLive4` and `GlobalsLive4` at the new states. -/
theorem memset_step6 {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {genv} {ex : Option local_id}
    {l : local_env} {ρ : Env} (gs) (s : St)
    (hM : MemF6 μ σ s.mem (Ad := Ad)) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hpad : μ.PadOf gs) (addr : Z) (aid : N) (b : BlockId) (base : Z)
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
        .int w (.val nb), .int 1 (.val 0)] fty { bulkLimit := none, fp := fp } : M Val).run o s = memsetOut s r ∧
      MemResultRel.Strict (fun (σ', _) (_, m') =>
          MemF6 μ σ' m' (Ad := Ad) ∧ LocalsLive4 μ m' ex l ρ ∧ GlobalsLive4 μ m genv (s.setMem m'))
        (runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_I 8 v,
          .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ) r := by
  refine ⟨_, memsetExec_run' fty w ta tb td hp _ _ nb fp o s hfree, ?_⟩
  exact (MemInv.memset μ gs σ s.mem hM.inv hpad addr aid b base hι hlo hoff v lsz len vsz vol
    nb.toNat hn hacc).imp fun ⟨σ', u⟩ ⟨_, m'⟩ hr hL' hI => by
      obtain ⟨_, hL'', he⟩ := except_map_ok hL'; cases he
      exact ⟨MemF6.memset hM hI addr aid b base hι hlo hoff v lsz len vsz vol _ _ hn hr hL'',
        Equiv.Sim.MemIntrF6Copy.keep_copy hL hG (copyL_memset hL'')⟩

/-- **F6's `llvm.memset` step, `poison` value.** As `memset_step6`. -/
theorem memset_poison_step6 {Ad E New} [Equiv.Whole.RelF6.AdCarry Ad E New] {μ : MemMap} {σ : VState} {m : Module} {genv} {ex : Option local_id}
    {l : local_env} {ρ : Env} (gs) (s : St)
    (hM : MemF6 μ σ s.mem (Ad := Ad)) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hpad : μ.PadOf gs) (addr : Z) (aid : N) (b : BlockId) (base : Z)
    (hι : μ.ι.blockOf aid = some (b, base)) (hlo : base.toInt ≤ addr.toInt)
    (hoff : addr.toInt - base.toInt < 2 ^ 64)
    (lsz : positive) (len : Vellvm.Numeric.Integers.bit_int lsz) (vsz : positive)
    (vol : Vellvm.Numeric.Integers.bit_int vsz)
    (fty : FnTy) (w : Nat) (ta tb td : Ty) (hp : fty.params = [ta, tb, .int w, td])
    (nb : BitVec w) (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned lsz len).toInt.toNat)
    (hacc : 0 < nb.toNat → AccessOk s.mem (blockPtr b addr base) nb.toNat 1 (μ.size aid) true)
    (fp : FpCfg) (o : Orc) (hfree : s.accessFree = true) :
    ∃ r, (Intrinsic.exec .memset [.ptr (.val (blockPtr b addr base)), .int 8 .poison,
        .int w (.val nb), .int 1 (.val 0)] fty { bulkLimit := none, fp := fp } : M Val).run o s = memsetOut s r ∧
      MemResultRel.Strict (fun (σ', _) (_, m') =>
          MemF6 μ σ' m' (Ad := Ad) ∧ LocalsLive4 μ m' ex l ρ ∧ GlobalsLive4 μ m genv (s.setMem m'))
        (runMemE (handle_memset [.DVALUE_Pointer (addr, some [aid]), .DVALUE_Poison,
          .DVALUE_I lsz len, .DVALUE_I vsz vol]) σ) r := by
  refine ⟨_, memsetExec_run' fty w ta tb td hp _ _ nb fp o s hfree, ?_⟩
  exact (MemInv.memset_poison μ gs σ s.mem hM.inv hpad addr aid b base hι hlo hoff lsz len vsz vol
    nb.toNat hn hacc).imp fun ⟨σ', u⟩ ⟨_, m'⟩ hr hL' hI => by
      obtain ⟨_, hL'', he⟩ := except_map_ok hL'; cases he
      exact ⟨MemF6.memset_poison hM hI addr aid b base hι hlo hoff lsz len vsz vol _ _ hn hr hL'',
        Equiv.Sim.MemIntrF6Copy.keep_copy hL hG (copyL_memset hL'')⟩

end Step

end Equiv.Sim.MemIntrF6Set
