import Equiv.Whole.ArgvStrAccess

/-!
# `MemStrEq` along L's memory primitives (step (iii), part 1)

Step (iii) carries `ArgvStrEq sb` (step (i)) along the lock-step of the two L runs. Every
instruction step changes L's memory through a few primitives: writes of bytes (`writeBytes`), updates
of a block's record (`modifyMeta`, e.g. `setLive` at a stack end), and appends (`newBlock`, through
`alloc`). This file shows that each primitive, applied to both memories **off the string block
`sb`**, keeps `MemStrEq sb`, and that the reads the semantics makes off `sb` agree.

* `writeBytes`: a write into any block (`MemStrEq` says nothing about `sb`'s bytes).
* `modifyMeta_ne`: an update of a block other than `sb` that keeps its address and size (`setLive`).
* `newBlock`: an append. It re-establishes `MemStrEq.mark`: `newBlock` sets the
  mark to `hwm`, which is equal on both sides, so after it the marks are equal.
* `byteAt_ne`, `readBytes_ne`, `meta?_ne`, `hwm_eq`: the reads off `sb`.
* `opdBlk_ne_argv6` / `opdBlk_ne_str6` (in `ArgvStrAccess`'s namespace): step (ii)'s bridge for
  **any operand** of the head instruction with a single allocation id, call arguments included.
  For `free` the single id comes from `FreeOk`; `puts`'s argument
  is a module global (`libArgsOkD`), so not `argv`'s.

`sb ≠ b` at an access is step (ii)'s `accessBlk_ne_str6` (`ArgvStrAccess`). Still to do:
the per-instruction composition; the link between `ι.blockOf 2` (the string; aid 1 is
the array) and `ArgvStrEq`'s `sb`; `place` under `AddrAdmissible`; and the
exclusion of the thread-library readers of `mark`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

variable {sb : Nat} {m m' : Mem}

/-- `notNewest` and the inequalities it gives, over `Nat` (`BlockId` is an `abbrev` that `omega`
does not unfold). -/
theorem MemStrEq.last_ne (h : MemStrEq sb m m') : (m.blocks.size - 1 : Nat) ≠ sb := by
  have h' : @LT.lt Nat instLTNat (@HAdd.hAdd Nat Nat Nat instHAdd sb 1) m.blocks.size := h.notNewest
  intro e
  have e' : @Eq Nat (m.blocks.size - 1) sb := e
  omega

theorem MemStrEq.size_ne (h : MemStrEq sb m m') : sb ≠ (m.blocks.size : Nat) := by
  have h' : @LT.lt Nat instLTNat (@HAdd.hAdd Nat Nat Nat instHAdd sb 1) m.blocks.size := h.notNewest
  intro e
  have e' : @Eq Nat sb m.blocks.size := e
  omega

theorem MemStrEq.notNewest' (h : MemStrEq sb m m') : sb + 1 < m.blocks.size + 1 := by
  have h' : @LT.lt Nat instLTNat (@HAdd.hAdd Nat Nat Nat instHAdd sb 1) m.blocks.size := h.notNewest
  omega

/-- The memory fields other than the records, the bytes and the mark are equal. -/
theorem MemStrEq.frames (h : MemStrEq sb m m') : m'.frames = m.frames := by
  rw [h.rest]

theorem MemStrEq.meta?_ne (h : MemStrEq sb m m') {b : Nat} (hb : b ≠ sb) :
    m'.meta? b = m.meta? b := h.meta_ne b hb

theorem MemStrEq.byteAt_ne (h : MemStrEq sb m m') {b : Nat} (hb : b ≠ sb) (o : Nat) :
    m'.byteAt b o = m.byteAt b o := by
  simp only [Mem.byteAt, Std.ExtTreeMap.getD_eq_getD_getElem?, h.bytes_ne (b, o) hb]

theorem MemStrEq.readBytes_ne (h : MemStrEq sb m m') {b : Nat} (hb : b ≠ sb) (o n : Nat) :
    m'.readBytes b o n = m.readBytes b o n := by
  simp only [Mem.readBytes, h.byteAt_ne hb]

/-- The newest block is the same record on both sides (`sb` is not the newest). -/
theorem MemStrEq.back? (h : MemStrEq sb m m') : m'.blocks.back? = m.blocks.back? := by
  rw [Array.back?_eq_getElem?, Array.back?_eq_getElem?, h.size]
  exact h.meta_ne (m.blocks.size - 1) h.last_ne

theorem MemStrEq.hwm_eq (h : MemStrEq sb m m') : m'.hwm = m.hwm := h.hwm

/-- **The same write on both sides** keeps `MemStrEq sb`, at any block: `MemStrEq` does not
constrain `sb`'s bytes. -/
theorem MemStrEq.writeBytes (h : MemStrEq sb m m') (b : Nat) (o : Nat)
    (bs : List Byte) : MemStrEq sb (m.writeBytes b o bs) (m'.writeBytes b o bs) := by
  refine ⟨?_, h.size, h.notNewest, h.meta_ne, h.meta_sb, fun key hk => ?_, h.hwm, h.mark⟩
  · have := h.rest
    simp only [Mem.writeBytes]
    rw [this]
  · simp only [Mem.writeBytes, Mem.getElem?_writeList]
    split
    · rfl
    · exact h.bytes_ne key hk

/-- **An update of a record off `sb`** that keeps the block's address and size keeps
`MemStrEq sb` (`setLive`, `markCopy`, `setRegion`). -/
theorem MemStrEq.modifyMeta_ne (h : MemStrEq sb m m') {b : Nat} (hb : b ≠ sb)
    (f : BlockMeta → BlockMeta) (hf : ∀ k, (f k).addr = k.addr ∧ (f k).size = k.size) :
    MemStrEq sb (m.modifyMeta b f) (m'.modifyMeta b f) := by
  have hmeta : ∀ c, c ≠ sb → (m'.modifyMeta b f).meta? c = (m.modifyMeta b f).meta? c := by
    intro c hc
    simp only [Mem.meta?, Mem.modifyMeta, Array.getElem?_modify]
    have := h.meta_ne c hc
    simp only [Mem.meta?] at this
    rw [this]
  have hback : ∀ (x : Mem), x.blocks.size = m.blocks.size →
      (x.modifyMeta b f).blocks.back? = (x.blocks.back?).map (fun k =>
        if b = x.blocks.size - 1 then f k else k) := by
    intro x _
    simp only [Mem.modifyMeta, Array.back?_eq_getElem?, Array.size_modify, Array.getElem?_modify]
    split <;> simp_all
  refine ⟨?_, by simp [Mem.modifyMeta, h.size], by simpa [Mem.modifyMeta] using h.notNewest, hmeta, ?_, h.bytes_ne,
    ?_, ?_⟩
  · have := h.rest
    simp only [Mem.modifyMeta]
    rw [this]
  · obtain ⟨k, k', hk, hk', he⟩ := h.meta_sb
    refine ⟨k, k', ?_, ?_, he⟩
    · simp only [Mem.meta?, Mem.modifyMeta, Array.getElem?_modify, hb, ite_false] at hk ⊢; exact hk
    · simp only [Mem.meta?, Mem.modifyMeta, Array.getElem?_modify, hb, ite_false] at hk' ⊢; exact hk'
  · have hw := h.hwm
    have hB := h.back?
    unfold Mem.hwm at hw ⊢
    rw [hback m rfl, hback m' h.size, hB, h.size]
    have hmk : (m'.modifyMeta b f).mark = m'.mark := rfl
    have hmk' : (m.modifyMeta b f).mark = m.mark := rfl
    rw [hmk, hmk']
    rw [hB] at hw
    cases hbk : m.blocks.back? with
    | none => rw [hbk] at hw; simpa using hw
    | some k =>
      rw [hbk] at hw
      simp only [Option.map_some]
      split <;> (try simp only [(hf k).1, (hf k).2]) <;> exact hw
  · intro k hk
    have hB := h.back?
    rw [hback m rfl] at hk
    cases hbk : m.blocks.back? with
    | none => simp [hbk] at hk
    | some k0 =>
      simp only [hbk, Option.map_some, Option.some.injEq] at hk
      have hm := h.mark k0 hbk
      have hmk : (m'.modifyMeta b f).mark = m'.mark := rfl
      have hmk' : (m.modifyMeta b f).mark = m.mark := rfl
      rw [hmk, hmk', ← hk]
      split <;> (try simp only [(hf k0).1]) <;> exact hm

/-- **An append** keeps `MemStrEq sb`, and re-establishes the mark: `newBlock` sets both marks to
the equal high-water marks. -/
theorem MemStrEq.newBlock (h : MemStrEq sb m m') (k : BlockMeta) :
    (m'.newBlock k).1 = (m.newBlock k).1 ∧
      MemStrEq sb (m.newBlock k).2 (m'.newBlock k).2 := by
  refine ⟨by simp [Mem.newBlock, h.size], ?_⟩
  refine ⟨?_, by simp [Mem.newBlock, h.size], by simpa [Mem.newBlock] using h.notNewest', fun c hc => ?_, ?_,
    h.bytes_ne, ?_, ?_⟩
  · have := h.rest
    simp only [Mem.newBlock]
    rw [this]
  · simp only [Mem.newBlock, Mem.meta?, Array.getElem?_push, h.size]
    have := h.meta_ne c hc
    simp only [Mem.meta?] at this
    rw [this]
  · obtain ⟨k0, k0', hk, hk', he⟩ := h.meta_sb
    refine ⟨k0, k0', ?_, ?_, he⟩
    · have : sb ≠ m.blocks.size := h.size_ne
      simp only [Mem.newBlock, Mem.meta?, Array.getElem?_push, this, ite_false] at hk ⊢
      exact hk
    · have : sb ≠ m'.blocks.size := by rw [h.size]; exact h.size_ne
      simp only [Mem.newBlock, Mem.meta?, Array.getElem?_push, this, ite_false] at hk' ⊢
      exact hk'
  · have hw := h.hwm
    simp only [Mem.newBlock, Mem.hwm, Array.back?_push] at hw ⊢
    simp only [hw]
  · intro k1 _
    simp only [Mem.newBlock, h.hwm]

end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrAccess

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Bridge (PtrMap PtrRel VPtr)
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo)
open Equiv.Whole.F6 (Reach6 NoWildAccess)
open Equiv.Whole.RelF6 (ArgvAid)
open Equiv.Whole.ArgvSealedF6 (EntrySealedP argvSealed_opdF6)

/-- **Any operand with a single allocation id avoids `argv`'s blocks**.
`accessBlk_ne_argvStr6` covers `headAccessOps`; a call's argument (`free`'s pointer, an
environment call's argument) is also an operand of the head instruction (`instrOpdsD`'s call arm),
and `argvSealed_opdF6` covers every such operand. The single id is a premise here (`hA`): for `free`
it comes from `FreeOk`, not from `NoWildAccess`. -/
theorem opdBlk_ne_argv6 {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab} {x : VPos}
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {o : dtyp × exp dtyp} {a : VPtr}
    {ι : PtrMap} {q : LLVM2Lean.IR.PPtr} {aid : N}
    (hc : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p) (hW : NoWildAccess p) (hx : Reach6 p F x)
    (hcode : x.top.code = i :: c) (ho : o ∈ Equiv.Corr.instrOpdsD i.1.2)
    (he : EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer a)))
    (hA : VPtr.aid? a = some aid) (hR : PtrRel ι a q) (hI : ι.Injective) :
    ∃ r : LLVM2Lean.IR.Ptr, q = .val r ∧ (∃ base, ι.blockOf aid = some (r.blk, base)) ∧
      ∀ aid' base', ArgvAid aid' → ι.blockOf aid' = some (r.blk, base') → False := by
  have hn : ¬ ArgvAid aid :=
    argvSealed_opdF6 hc hp hS0 hW hx hcode ho he aid (by simp [Equiv.Whole.RelF3.dvAids, hA])
  exact ptrRel_blk_ne_argv hR hA hn hI

/-- The string block form of `opdBlk_ne_argv6` (the string is aid 2, `accessBlk_ne_str6`). -/
theorem opdBlk_ne_str6 {p : Equiv.Fragment.Prog} {ws : List Equiv.Corr.FnWit}
    {m : LLVM2Lean.IR.Module} {F : FTab} {x : VPos}
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} {o : dtyp × exp dtyp} {a : VPtr}
    {ι : PtrMap} {q : LLVM2Lean.IR.PPtr} {aid : N} {sb : LLVM2Lean.IR.BlockId} {sbase : Z}
    (hc : Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m) (hp : Equiv.Fragment.InF6 p)
    (hS0 : EntrySealedP p) (hW : NoWildAccess p) (hx : Reach6 p F x)
    (hcode : x.top.code = i :: c) (ho : o ∈ Equiv.Corr.instrOpdsD i.1.2)
    (he : EvalTo F (some o.1) o.2 x.st (DVALUE_Base (DVALUE_Pointer a)))
    (hA : VPtr.aid? a = some aid) (hR : PtrRel ι a q) (hI : ι.Injective)
    (hsb : ι.blockOf (N.ofNat 2) = some (sb, sbase)) :
    ∃ r : LLVM2Lean.IR.Ptr, q = .val r ∧ r.blk ≠ sb := by
  obtain ⟨r, hq, -, hne⟩ := opdBlk_ne_argv6 hc hp hS0 hW hx hcode ho he hA hR hI
  exact ⟨r, hq, fun h => hne _ _ (.inr rfl) (h ▸ hsb)⟩

end Equiv.Whole.ArgvStrAccess
