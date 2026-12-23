import Equiv.Ops.MemInvInitF4Defs

/-!
# `argv`'s late pairing over a mapped memory

`argv_pair_mapped`: `MemInvInitMain.argv_pair` without `VEntryF3.unmapped`. Before `argvSetup`,
`μ` may map other allocations (globals), whose LLVM2Lean bytes hold no pointer fragment
(`NoFrag`). `argvSetup`'s string and array are paired with Vellvm's ids 2 and 1, and every entry
fact carries over to the extended map.
-/

namespace Equiv.Ops.MemInvInitF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV


theorem lt_of_meta {m : Mem} {b : BlockId} {k : BlockMeta} (h : m.meta? b = some k) :
    b < m.blocks.size := by
  unfold Mem.meta? at h
  rcases Nat.lt_or_ge b m.blocks.size with h' | h'
  · exact h'
  · rw [Array.getElem?_eq_none h'] at h; cases h


/-- `argvSetup`'s two new blocks leave every old block's record and bytes unchanged. -/
theorem argv_old {m m1 mB : Mem} {n1 n2 c c2 : Nat} {str arr : Ptr} {bs1 bs2 : List Byte}
    (e1 : m.allocGlobal n1 8 false c = .ok (str, m1))
    (e2 : (m1.writeBytes str.blk 0 bs1).allocGlobal n2 8 false c2 = .ok (arr, mB))
    {b : BlockId} (hb : b < m.blocks.size) :
    (mB.writeBytes arr.blk 0 bs2).meta? b = m.meta? b ∧
      ∀ o, (mB.writeBytes arr.blk 0 bs2).byteAt b o = m.byteAt b o := by
  obtain ⟨x1, -, hstr, hm1⟩ := Mem.alloc_eq_ok e1
  obtain ⟨x2, -, harr, hmB⟩ := Mem.alloc_eq_ok e2
  have hb' : (b : Nat) < m.blocks.size := hb
  have h1 : b ≠ m.blocks.size := Nat.ne_of_lt hb'
  have h2 : b ≠ (m1.writeBytes str.blk 0 bs1).blocks.size := by
    rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hm1]
    exact Nat.ne_of_lt (by simp; exact Nat.lt_succ_of_lt hb')
  have h2' : arr.blk ≠ b := by rw [harr]; exact h2.symm
  have h1' : str.blk ≠ b := by rw [hstr]; exact h1.symm
  refine ⟨?_, fun o => ?_⟩
  · rw [LLVM2Lean.IR.Mem.meta?_writeBytes, hmB, Mem.meta?_push, if_neg h2,
      LLVM2Lean.IR.Mem.meta?_writeBytes, hm1, Mem.meta?_push, if_neg h1]
  · rw [Mem.byteAt_writeBytes, dif_neg (fun h => h2' h.1), hmB]
    show (m1.writeBytes str.blk 0 bs1).byteAt b o = _
    rw [Mem.byteAt_writeBytes, dif_neg (fun h => h1' h.1), hm1]
    rfl

/-- **`argv`'s late pairing over a mapped memory** (module docstring). The new map `μ0` extends
`μ`'s entries (same blocks, same padding), maps `argv` (id 1 at 8) to LLVM2Lean's array, and
keeps every entry fact; `μ0` is `μ` with `argv`'s two ids added (`argv_pair_mapped_eq`). -/
theorem argv_pair_mapped_eq {μ : MemMap} {σ : VState} {m m1 mB : Mem}
    (h0 : MemInv μ σ m) (hn : NoCopy m) (hns : NoStack m) (hnf : NoFrag m) (hsb : SizeBound μ m)
    (hvb : VAddrBound μ σ m) (hpg : PadG μ m)
    (hst : ∃ g, Memory_stack_frame_stack (state_memory_stack σ) = .Singleton g)
    (hvo1 : VOnly μ.ι μ.vo (N.ofNat 1)) (hvo2 : VOnly μ.ι μ.vo (N.ofNat 2)) (hargs : ArgsBytes σ)
    {c c2 : Nat} {str arr : Ptr}
    (e1 : m.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1))
    (e2 : (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false c2 =
      .ok (arr, mB)) :
    let mF := mB.writeBytes arr.blk 0 (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0))
    ∃ μ0, μ0 = (μ.extend (N.ofNat 2) str.blk (Z.ofInt 16) 5).extend (N.ofNat 1) arr.blk (Z.ofInt 8) 8 ∧
      (∀ aid e, μ.ι.blockOf aid = some e → μ0.ι.blockOf aid = some e) ∧
      (∀ aid e, μ.ι.blockOf aid = some e → μ0.size aid = μ.size aid) ∧ μ0.pad = μ.pad ∧ MemInv μ0 σ mF ∧ SizeBound μ0 mF ∧
      NoCopy mF ∧ NoStack mF ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val arr) ∧
      PtrFragCanon μ0 σ mF ∧ VAddrBound μ0 σ mF ∧ PadG μ0 mF := by
  dsimp only
  obtain ⟨g, hst⟩ := hst
  have h12 : N.ofNat 1 ≠ N.ofNat 2 := by decide
  have rd : ∀ a mb (aid : N), (aid = N.ofNat 1 ∨ aid = N.ofNat 2) →
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) a = some (mb, some aid) →
      rdA4 a = some (mb, some aid) :=
    fun a mb aid ha h => (hargs a mb aid ha).1 h
  have rd' : ∀ a mb (aid : N), (aid = N.ofNat 1 ∨ aid = N.ofNat 2) →
      rdA4 a = some (mb, some aid) →
      read_byte_raw_mem (Memory_stack_memory (state_memory_stack σ)) a = some (mb, some aid) :=
    fun a mb aid ha h => (hargs a mb aid ha).2 h
  have hold : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → b < m.blocks.size := by
    intro aid b base hb
    obtain ⟨k, hk⟩ := h0.rel.mapped aid b base hb
    exact lt_of_meta hk
  have hne1 : ∀ aid e, μ.ι.blockOf aid = some e → aid ≠ N.ofNat 1 := by
    rintro aid e hb rfl; rw [hvo1.2] at hb; cases hb
  have hne2 : ∀ aid e, μ.ι.blockOf aid = some e → aid ≠ N.ofNat 2 := by
    rintro aid e hb rfl; rw [hvo2.2] at hb; cases hb
  obtain ⟨x1, -, hstr, hm1⟩ := Mem.alloc_eq_ok e1
  obtain ⟨x2, -, harr, hmB⟩ := Mem.alloc_eq_ok e2
  -- the string
  have h2 := h0.pair_late hst hvo2 (Z.ofInt 16) 5
    (fun a mb h => a4_own2 a mb (rd a mb _ (Or.inr rfl) h))
    (fun o ho => let ⟨mb, h⟩ := a4_full2 o ho; ⟨mb, rd' _ mb _ (Or.inr rfl) h⟩)
    e1 (Or.inl rfl) (Or.inl (by rw [len_todo]; decide)) (MemInvLateExamples.strBytes "todo")
    (by simp [MemInvLateExamples.strBytes])
    (fun o mb ho _ h => ByteRel.mono (fun _ _ h => by cases h)
      (MemInvLateExamples.hrel_of (size := 5) (ι := PtrMap.empty) a4_str o mb ho ho
        (rd _ mb _ (Or.inr rfl) h)))
  -- the array
  have hvo1' : VOnly (μ.extend (N.ofNat 2) str.blk (Z.ofInt 16) 5).ι
      (μ.extend (N.ofNat 2) str.blk (Z.ofInt 16) 5).vo (N.ofNat 1) :=
    ⟨hvo1.1, by simp only [MemMap.extend, if_neg h12]; exact hvo1.2⟩
  have hstrR : ∀ ι : PtrMap, ι.blockOf (N.ofNat 2) = some (str.blk, Z.ofInt 16) →
      PtrRel ι (Z.ofInt 16, some [N.ofNat 2]) (.val str) := by
    intro ι hb
    have := PtrRel.alloc (ι := ι) (Z.ofInt 16) (N.ofNat 2) str.blk (Z.ofInt 16) hb
    have e : (⟨str.blk, BitVec.ofInt 64 ((Z.ofInt 16).toInt - (Z.ofInt 16).toInt), []⟩ : Ptr) =
        str := by rw [hstr]; simp
    rwa [e] at this
  have h3 := h2.pair_late hst hvo1' (Z.ofInt 8) 8
    (fun a mb h => a4_own1 a mb (rd a mb _ (Or.inl rfl) h))
    (fun o ho => let ⟨mb, h⟩ := a4_full1 o ho; ⟨mb, rd' _ mb _ (Or.inl rfl) h⟩)
    e2 (Or.inl rfl) (Or.inl (by decide))
    (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0))
    (by simp [encode, LLVM2Lean.IR.PPtr.encode])
    (fun o mb ho _ h => by
      have ha := List.all_eq_true.1 a4_arg o (List.mem_range.2 ho)
      rw [show read_byte_raw_mem (Memory_stack_memory (state_memory_stack MemInvVOnlyExamples.a4))
        (Z.ofInt ((Z.ofInt 8).toInt + o)) = some (mb, some (N.ofNat 1)) from
          rd _ mb _ (Or.inl rfl) h] at ha
      have hmb := ptrByte?_eq ha
      subst hmb
      have hget : (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)).getD o
          Byte.poison = .frag str ⟨o, ho⟩ 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by
          simp [encode, LLVM2Lean.IR.PPtr.encode]; exact ho)]
        rw [show encode .ptr (.ptr (.val str)) = str.frags 0 from rfl, frags_getElem str o ho]
        rfl
      rw [hget]
      have key : ∀ i : N, i.toNat = o →
          ByteRel ((μ.extend (N.ofNat 2) str.blk (Z.ofInt 16) 5).extend (N.ofNat 1) arr.blk
            (Z.ofInt 8) 8).ι (.BYTE_Pointer (Z.ofInt 16, some [N.ofNat 2]) i) (.frag str ⟨o, ho⟩ 0) := by
        intro i hi; subst hi
        exact .frag _ str i ho (hstrR _ (by simp [MemMap.extend, h12.symm]))
      exact key _ (Equiv.Bridge.Num.N_toNat_ofNat o))
  have hOld := fun {b : BlockId} (hb : b < m.blocks.size) =>
    argv_old (bs2 := encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)) e1 e2 hb
  refine ⟨(μ.extend (N.ofNat 2) str.blk (Z.ofInt 16) 5).extend (N.ofNat 1) arr.blk (Z.ofInt 8) 8, rfl, ?_, ?_, rfl, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro aid e hb
    simp only [MemMap.extend]
    rw [if_neg (hne1 aid e hb), if_neg (hne2 aid e hb)]; exact hb
  · intro aid e hb
    simp only [MemMap.extend]
    rw [if_neg (hne1 aid e hb), if_neg (hne2 aid e hb)]
  · intro aid b base k hb hk hal
    simp only [MemMap.extend] at hb ⊢
    by_cases a1 : aid = N.ofNat 1
    · rw [if_pos a1] at hb ⊢; cases hb
      simp only [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
      rw [hmB, Mem.meta?_push, if_pos (by rw [harr])] at hk; cases hk; exact Nat.le_refl _
    · rw [if_neg a1] at hb ⊢
      by_cases a2 : aid = N.ofNat 2
      · rw [if_pos a2] at hb ⊢; cases hb
        simp only [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
        have hne : str.blk ≠ (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).blocks.size := by
          rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hm1, hstr]; simp
        rw [hmB, Mem.meta?_push, if_neg hne, LLVM2Lean.IR.Mem.meta?_writeBytes, hm1, Mem.meta?_push,
          if_pos (by rw [hstr])] at hk
        cases hk; show "todo".toUTF8.toList.length + 1 ≤ 2 * 5; rw [len_todo]; decide
      · rw [if_neg a2] at hb ⊢
        rw [(hOld (hold _ _ _ hb)).1] at hk
        exact hsb aid b base k hb hk hal
  · intro b k hk hal
    simp only [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
    exact NoCopy.alloc (fun b k hk hal => by
      simp only [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
      exact NoCopy.alloc hn e1 b k hk hal) e2 b k hk hal
  · exact ((hns.allocGlobal e1).writeBytes _ _ _ |>.allocGlobal e2).writeBytes _ _ _
  · have := PtrRel.alloc (ι := ((μ.extend (N.ofNat 2) str.blk (Z.ofInt 16) 5).extend (N.ofNat 1)
      arr.blk (Z.ofInt 8) 8).ι) (Z.ofInt 8) (N.ofNat 1) arr.blk (Z.ofInt 8)
      (by simp [MemMap.extend])
    have e : (⟨arr.blk, BitVec.ofInt 64 ((Z.ofInt 8).toInt - (Z.ofInt 8).toInt), []⟩ : Ptr) =
        arr := by rw [harr]; simp
    rwa [e] at this
  · intro x1 x2 p1 p2 q h1 h2
    have hp' : ∀ x p, FragAt ((μ.extend (N.ofNat 2) str.blk (Z.ofInt 16) 5).extend (N.ofNat 1)
        arr.blk (Z.ofInt 8) 8) σ (mB.writeBytes arr.blk 0
          (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0))) x p q →
        p = (Z.ofInt 16, some [N.ofNat 2]) := by
      rintro x p ⟨i, aid, b, base, k, j, as, hr, hb, -, -, hby⟩
      have ha : aid = N.ofNat 1 ∨ aid = N.ofNat 2 := by
        simp only [MemMap.extend] at hb
        by_cases a1 : aid = N.ofNat 1
        · exact Or.inl a1
        · by_cases a2 : aid = N.ofNat 2
          · exact Or.inr a2
          · rw [if_neg a1, if_neg a2] at hb
            rw [(hOld (hold _ _ _ hb)).2] at hby
            exact absurd hby (hnf _ _ _ _ _)
      exact a4_ptr (rd _ _ _ ha hr)
    rw [hp' _ _ h1, hp' _ _ h2]
  · refine ⟨fun aid b base k hb hk => ?_, hvb.zero⟩
    simp only [MemMap.extend] at hb
    by_cases a1 : aid = N.ofNat 1
    · rw [if_pos a1] at hb; cases hb
      simp only [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
      rw [hmB, Mem.meta?_push, if_pos (by rw [harr])] at hk; cases hk
      exact ⟨by decide, show (Z.ofInt 8).toInt + ((16 : Nat) : Int) < 2 ^ 63 by decide⟩
    · rw [if_neg a1] at hb
      by_cases a2 : aid = N.ofNat 2
      · rw [if_pos a2] at hb; cases hb
        simp only [LLVM2Lean.IR.Mem.meta?_writeBytes] at hk
        have hne : str.blk ≠ (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).blocks.size := by
          rw [LLVM2Lean.IR.Mem.blocks_writeBytes, hm1, hstr]; simp
        rw [hmB, Mem.meta?_push, if_neg hne, LLVM2Lean.IR.Mem.meta?_writeBytes, hm1, Mem.meta?_push,
          if_pos (by rw [hstr])] at hk
        cases hk; show 0 < (Z.ofInt 16).toInt ∧ (Z.ofInt 16).toInt + ("todo".toUTF8.toList.length + 1 : Nat) < 2 ^ 63
        rw [len_todo]; decide
      · rw [if_neg a2] at hb
        rw [(hOld (hold _ _ _ hb)).1] at hk
        exact hvb.base aid b base k hb hk
  · intro b o hp
    obtain ⟨k, hk, hks⟩ := hpg b o hp
    exact ⟨k, (hOld (lt_of_meta hk)).1.trans hk, hks⟩


/-- **`argv`'s late pairing over a mapped memory** (module docstring). The new map `μ0` extends
`μ`'s entries (same blocks, same padding), maps `argv` (id 1 at 8) to LLVM2Lean's array, and
keeps every entry fact. -/
theorem argv_pair_mapped {μ : MemMap} {σ : VState} {m m1 mB : Mem}
    (h0 : MemInv μ σ m) (hn : NoCopy m) (hns : NoStack m) (hnf : NoFrag m) (hsb : SizeBound μ m)
    (hvb : VAddrBound μ σ m) (hpg : PadG μ m)
    (hst : ∃ g, Memory_stack_frame_stack (state_memory_stack σ) = .Singleton g)
    (hvo1 : VOnly μ.ι μ.vo (N.ofNat 1)) (hvo2 : VOnly μ.ι μ.vo (N.ofNat 2)) (hargs : ArgsBytes σ)
    {c c2 : Nat} {str arr : Ptr}
    (e1 : m.allocGlobal ("todo".toUTF8.toList.length + 1) 8 false c = .ok (str, m1))
    (e2 : (m1.writeBytes str.blk 0 (MemInvLateExamples.strBytes "todo")).allocGlobal 16 8 false c2 =
      .ok (arr, mB)) :
    let mF := mB.writeBytes arr.blk 0 (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0))
    ∃ μ0, (∀ aid e, μ.ι.blockOf aid = some e → μ0.ι.blockOf aid = some e) ∧
      (∀ aid e, μ.ι.blockOf aid = some e → μ0.size aid = μ.size aid) ∧ μ0.pad = μ.pad ∧ MemInv μ0 σ mF ∧ SizeBound μ0 mF ∧
      NoCopy mF ∧ NoStack mF ∧ PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val arr) ∧
      PtrFragCanon μ0 σ mF ∧ VAddrBound μ0 σ mF ∧ PadG μ0 mF := by
  obtain ⟨μ0, -, h⟩ := argv_pair_mapped_eq h0 hn hns hnf hsb hvb hpg hst hvo1 hvo2 hargs e1 e2
  exact ⟨μ0, h⟩

end Equiv.Ops.MemInvInitF4
