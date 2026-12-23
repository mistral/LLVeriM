import Equiv.Whole.PutsStrF4
import Equiv.Whole.UBFreeF4Converse

/-!
# `puts` leaf (B): Vellvm's bad string byte gives LLVM2Lean's `readCStr` UB

Part (B) of the `converse4_puts` split; part (A) is the callee and the `blockStep` to the Libc
`puts` arm.

`GlueF4.BadPutsByte` at a `puts` head says: the string's bytes `0 … k-1` load on Vellvm's side as
non-zero `i8`s and byte `k` loads as a value that is not an `i8` (poison), each through
`GlueF4.strByteLoad` at `(addr, some [aid])`. Here, under `MemRel` and the per-byte facts of the
`N` bytes from the argument's block pointer `blockPtr bk addr base` (as `PutsStrF4.puts_string_cases`'
`hbyte`, which `RelF4.call_step4_puts`' `hstrF` provides at a global argument), those loads make
LLVM2Lean's `Mem.readCStr` from the related pointer UB:
* byte by byte (`puts_byte_case'`, `load_agree_scalar` at `i8`), each LLVM2Lean load agrees with
  Vellvm's: the same `i8`, or Vellvm's poison and LLVM2Lean's `i8` poison;
* Vellvm's loads are deterministic (`RunsTo.det`), so the bytes before `k` are non-zero `i8`s on
  LLVM2Lean's side and byte `k` is not a defined `i8`;
* `readCStr` passes its prefix (deref, lifetime, read check) and its byte loop is UB at `k`
  (`UBFreeF4Converse.readCStr_go_ub`).
-/
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
namespace Equiv.Whole.UBFreeF4ConversePutsBytes

open Equiv.Ops Equiv.Bridge LLVM2Lean.IR in
/-- **One byte of `puts`' string, both sides, with LLVM2Lean's poison** (`PutsStrF4.puts_byte_case`
with its second case strengthened): either both sides load the same `i8`, or Vellvm's load answers
a non-`i8` value and LLVM2Lean's load answers a value that is not a defined `i8` (`ValRel.poison`:
`Val.poisonOf (.int 8)`). -/
theorem puts_byte_case' (μ : MemMap) (s : VState) (m : Mem) (h : MemRel μ s m)
    (addr : Z) (aid : N) (b : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : 0 ≤ addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hacc : AccessOk m (blockPtr b addr base) 1 1 (μ.size aid) false)
    (hnopad : μ.pad b (blockPtr b addr base).off.toNat = false)
    (hnf : ∀ p i as, Byte.frag p i as ∉ m.readBytes b (blockPtr b addr base).off.toNat 1)
    (k : BlockMeta) (hck : m.check (blockPtr b addr base) 1 1 .read = .ok k) :
    (∃ w : BitVec 8, m.loadU (.int 8) (.val (blockPtr b addr base)) 1 = .ok (.int 8 (.val w)) ∧
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s =
        Ret (s, DVALUE_Base (DVALUE_I 8 (Int.ofBV 8 w)))) ∨
    (∃ d v, Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = Ret (s, d) ∧
      Equiv.Whole.GlueF4.isI8 d = false ∧
      m.loadU (.int 8) (.val (blockPtr b addr base)) 1 = .ok v ∧ ∀ w : BitVec 8, v ≠ .int 8 (.val w)) := by
  have h1 : (Ty.int 8).storeSize = 1 := rfl
  have H := load_agree_scalar μ s m h (.DTYPE_I 8) (.int 8) (TyRel.int 8)
    (Or.inl ⟨8, rfl, by decide⟩) rfl (storeSizeAgree_int 8) (by rw [h1]; decide) addr aid b base hι hoff 1
    (by rw [h1]; exact hacc)
    (fun i hi => by rw [h1] at hi; have : i = 0 := by omega
                    subst this; simpa using hnopad) (by rw [h1]; exact hnf)
  rw [memM_interp_eq_runMemE]
  have hok : ∃ v, m.loadU (.int 8) (.val (blockPtr b addr base)) 1 = .ok v := by
    rw [loadU_val _ _ _ _ rfl, h1, hck]
    have hnf' := frag_not_mem_bytesOf m k (blockPtr b addr base) 1 hnf
    have hr := read_core μ s m h addr aid b base hι (by omega) hoff.2 1 1 (by omega) hacc
      (fun i hi => by have : i = 0 := by omega
                      subst this; simpa using hnopad)
    rw [hck] at hr
    revert hr
    generalize runMemE (read_bytes (addr, some [aid]) (N.ofNat 1)) s = r
    intro hr
    cases hr with
    | val a _ hh =>
      obtain ⟨s', vbs⟩ := a
      obtain ⟨-, -, hlv, hll, hrel, -⟩ := hh
      have hall : Bytes.AllBits (m.bytesOf k (blockPtr b addr base) 1) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        obtain ⟨v, pm, he, -⟩ := byte_val (hrel i (by omega) hi) (fun p j as h => hnf' p j as (h ▸ hx))
        exact ⟨v, pm, he⟩
      simp only [Except.bind]
      rw [Fixed.loadRefusal_of_allBits hall]
      exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hok
  rw [hv] at H
  revert H
  generalize runMemE (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (vptr (addr, some [aid])))) s = r
  intro H
  cases H with
  | val a _ hv' =>
    obtain ⟨σ, d⟩ := a
    obtain ⟨rfl, -, hvr⟩ := hv'
    cases hvr with
    | int _ x =>
      refine .inl ⟨Int.toBV 8 x, hv, ?_⟩
      rw [Int.ofBV_toBV]; rfl
    | poison _ t ht =>
      cases ht
      refine .inr ⟨_, _, rfl, rfl, hv, fun w hw => ?_⟩
      cases hw

open Equiv.Ops Equiv.Bridge LLVM2Lean.IR in
/-- **(B) `puts`' bad byte, LLVM2Lean side**: under `MemRel`, at the argument's block pointer
`blockPtr bk addr base` with the facts of its object's `N` bytes (`hbyte`, as
`PutsStrF4.puts_string_cases`), its block's record `kk` (not dead, `N ≤ kk.size`), where Vellvm's
`i8` loads of the string (`GlueF4.BadPutsByte`'s, at `(addr, some [aid])`) answer non-zero `i8`s
at bytes `j < k` and a non-`i8` at byte `k < N`, LLVM2Lean's `readCStr` from the related pointer
is UB. LLVM2Lean's `loadU` never ends in a non-UB error (e.g. `unsupported` at an address byte) at
the bytes `j ≤ k`: `hbyte`'s no-`frag` clause (with `AccessOk`, no padding and the read check) makes
every such load `.ok` (`puts_byte_case'`, via `Fixed.loadRefusal_of_allBits`), so the loop's only
error is at byte `k`, and it is `Mem.ub`. -/
theorem puts_readCStr_ub (F : Equiv.Whole.RunHypF3.FTab) (μ : MemMap) (s : FusedS) (m : Mem)
    (h : MemRel μ s.1 m)
    (addr : Z) (aid : N) (bk : BlockId) (base : Z) (hι : μ.ι.blockOf aid = some (bk, base))
    (kk : BlockMeta) (N : Nat)
    (hbyte : ∀ i < N,
      (0 ≤ addr.toInt + i - base.toInt ∧ addr.toInt + i - base.toInt < 2 ^ 64) ∧
      AccessOk m ((blockPtr bk addr base).add i) 1 1 (μ.size aid) false ∧
      μ.pad bk ((blockPtr bk addr base).add i).off.toNat = false ∧
      (∀ p j as, Byte.frag p j as ∉ m.readBytes bk ((blockPtr bk addr base).add i).off.toNat 1) ∧
      m.check ((blockPtr bk addr base).add i) 1 1 .read = .ok kk)
    (hkk : m.meta? bk = some kk) (hkl : kk.live ≠ .dead) (hN : N ≤ kk.size)
    (k : Nat) (hk : k < N)
    (hpre : ∀ j < k, ∃ b : Vellvm.Numeric.Integers.bit_int 8,
      Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j))
        s (DVALUE_Base (DVALUE_I 8 b)) s ∧
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = false)
    (d : dvalue)
    (hd : Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat k))
      s d s)
    (hbad : Equiv.Whole.GlueF4.isI8 d = false) :
    ∃ why, m.readCStr (.val (blockPtr bk addr base)) none = .error (.ub why) := by
  -- each byte `i < N`, both sides
  have hcase : ∀ i < N,
      (∃ w : BitVec 8, m.loadU (.int 8) (.val ((blockPtr bk addr base).add i)) 1 =
          .ok (.int 8 (.val w)) ∧
        Equiv.Whole.RunHypF3.RunsTo F (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat i))
          s (DVALUE_Base (DVALUE_I 8 (Int.ofBV 8 w))) s) ∨
      (∃ d' v, Equiv.Whole.RunHypF3.RunsTo F
          (Equiv.Whole.GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat i)) s d' s ∧
        Equiv.Whole.GlueF4.isI8 d' = false ∧
        m.loadU (.int 8) (.val ((blockPtr bk addr base).add i)) 1 = .ok v ∧
        ∀ w : BitVec 8, v ≠ .int 8 (.val w)) := by
    intro i hi
    obtain ⟨hoff, hacc, hpad, hnf, hck⟩ := hbyte i hi
    have hoff' : 0 ≤ (Z.ofInt (addr.toInt + i)).toInt - base.toInt ∧
        (Z.ofInt (addr.toInt + i)).toInt - base.toInt < 2 ^ 64 := by
      rw [Z.toInt_ofInt]; exact hoff
    rw [← Equiv.Whole.LibIOF4.Puts.blockPtr_add] at hacc hpad hnf hck ⊢
    rcases puts_byte_case' μ s.1 m h _ aid bk base hι hoff' hacc hpad hnf kk hck with
      ⟨w, hl, hv⟩ | ⟨d', v, hv, hd', hl, hnv⟩
    · exact .inl ⟨w, hl, Equiv.Whole.PutsStrF4.strByteLoad_runsTo F addr _ i s _ hv⟩
    · exact .inr ⟨d', v, Equiv.Whole.PutsStrF4.strByteLoad_runsTo F addr _ i s _ hv, hd', hl, hnv⟩
  -- the bytes before `k`: non-zero `i8`s on LLVM2Lean's side
  have hpre' : ∀ i' < k, ∃ b : BitVec 8,
      m.loadU (.int 8) (.val ((blockPtr bk addr base).add i')) 1 = .ok (.int 8 (.val b)) ∧ b ≠ 0 := by
    intro i' hi'
    obtain ⟨bv, hbv, hbz⟩ := hpre i' hi'
    rcases hcase i' (by omega) with ⟨w, hl, hv⟩ | ⟨d', v, hv, hd', -, -⟩
    · refine ⟨w, hl, fun hw0 => ?_⟩
      have e := (Equiv.Whole.RunHypF3Reach.RunsTo.det hbv hv).1
      subst hw0
      have : Vellvm.Numeric.Integers.eq 8 bv (Vellvm.Numeric.Integers.zero 8) = true := by
        cases e
        rfl
      rw [this] at hbz; cases hbz
    · have e := (Equiv.Whole.RunHypF3Reach.RunsTo.det hbv hv).1
      subst e; cases hd'
  -- byte `k`: not a defined `i8` on LLVM2Lean's side
  have hbad' : ∃ v, m.loadU (.int 8) (.val ((blockPtr bk addr base).add k)) 1 = .ok v ∧
      ∀ w : BitVec 8, v ≠ .int 8 (.val w) := by
    rcases hcase k hk with ⟨w, -, hv⟩ | ⟨d', v, -, -, hl, hnv⟩
    · have e := (Equiv.Whole.RunHypF3Reach.RunsTo.det hd hv).1
      subst e; cases hbad
    · exact ⟨v, hl, hnv⟩
  -- `readCStr`'s prefix
  have hck : m.check (blockPtr bk addr base) 1 1 .read = .ok kk := by
    have := (hbyte 0 (by omega)).2.2.2.2
    rwa [Ptr.add_zero] at this
  have hh := Mem.hiddenAt_of_check_ok hck
  have hblk : (blockPtr bk addr base).blk = bk := rfl
  rw [hblk] at hh
  unfold Mem.readCStr
  simp only [Mem.deref, Bind.bind, Except.bind, hck, hh, hkk, Option.map_some,
    Option.getD_some, Option.getD_none, Bool.false_eq_true, ↓reduceIte]
  simp only [show (kk.live = .dead) = False from propext ⟨hkl, False.elim⟩, ↓reduceIte]
  exact UBFreeF4Converse.readCStr_go_ub m _ (kk.size + 1) k (by omega) hpre' (.inr hbad') _ 0 #[]
    (Nat.zero_le _)

end Equiv.Whole.UBFreeF4ConversePutsBytes
