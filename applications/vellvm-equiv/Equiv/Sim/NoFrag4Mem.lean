import Equiv.Sim.NoFrag4Code
import LLVM2Lean.Kit.MemOps.Copy

/-!
# `NoFrag4` across `malloc`, `free` and the memory intrinsics

`NoFrag4Code` covers the code steps that are not calls; this file covers the memory-level effect
of the call sites for `malloc`, `free`, `llvm.memset`, `llvm.memcpy` and `llvm.memmove`. The
call/return frame boundary and the entry are not covered here.

* `noFrag4_free`: `Mem.free` changes only a block record (`setLive`), no byte; locals and `μ` stay.
* `noFrag4_memset`: the fill byte is never a fragment (`Ops.memset_ok`).
* `noFrag4_memcpy`/`noFrag4_memmove`: the bytes written are the source's (or poison, from a dead
  source, `srcByte`), so no new fragment byte appears when the **source block holds none**
  (`hsrc`). `hsrc` follows from `NoFrag4` itself when the source is a leaf of a local other than
  `ex` (`noFrag_block_of_leaf`) or a global's block (`noFrag_block_of_global`): the two kinds of
  address operand (`atomD4`). A copy out of `ex`'s block (`argv`'s array, which holds
  fragments) is not covered; `argv` is kept `NotArgv`.
* `noFrag4_malloc`: a fresh heap block, holding no byte in a well-formed memory, is mapped by the
  new allocation only; the new local is a pointer into it. `noFrag4_malloc_extend` instantiates it
  at `MemMap.extend` (the map `MallocSim4.memF3_malloc` gives).

Each lemma is stated at the memory operation's result `m'` and the state `s.setMem m'` that the
call site continues from (`HeapCallSim4`, `MemIntrSite`: `memsetOut`).
-/

open Vellvm.Syntax.LLVMAst Vellvm.Semantics.DynamicValues Vellvm.Semantics.Handlers.Local
open Equiv.Sim.InstrF3 (PtrIn)
open Equiv.Bridge (MemMap)
open LLVM2Lean.IR (St Mem Ptr PPtr)
open Equiv.Sim.InstrF4Mem (NoFrag4)
open Equiv.Sim.NoFrag4Code (NoNewFrag noFrag4_setMem)
set_option autoImplicit false

namespace Equiv.Sim.NoFrag4Mem

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite in
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The source of a copy -/

/-- **A leaf's block holds no fragment byte**: under `NoFrag4`, the block a local other than `ex`
points into (through `μ`) has no fragment byte. -/
theorem noFrag_block_of_leaf {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    (hN : NoFrag4 μ s ex l) {x : local_id} {v : dvalue} (hx : Maps.lookup x l = some v)
    (hex : ex ≠ some x) {a : Z} {aid : N} (hp : PtrIn (a, some [aid]) v)
    {b : LLVM2Lean.IR.BlockId} {base : Z} (hb : μ.ι.blockOf aid = some (b, base)) :
    ∀ o q j as, s.mem.byteAt b o ≠ .frag q j as :=
  fun o q j as hf => (hN b o q j as hf).2 x v hx hex _ hp a aid base rfl hb

/-- **A global's block holds no fragment byte** under `NoFrag4`. -/
theorem noFrag_block_of_global {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    (hN : NoFrag4 μ s ex l) {g : Nat} {pl : Ptr} (hpl : s.addrs.globals[g]? = some pl) :
    ∀ o q j as, s.mem.byteAt pl.blk o ≠ .frag q j as :=
  fun o q j as hf => (hN pl.blk o q j as hf).1 g pl hpl rfl

/-! ## `free`, `memset` -/

/-- `free` writes no byte. -/
theorem noNewFrag_free {m m' : Mem} {fam : LLVM2Lean.IR.Fam} {p : PPtr}
    (h : m.free fam p = .ok m') : NoNewFrag m m' := by
  rcases LLVM2Lean.IR.MemInst.free_ok h with rfl | ⟨q, k, -, -, -, rfl⟩
  · exact NoNewFrag.refl _
  · exact fun _ _ _ _ _ hf => hf

/-- **`free` keeps `NoFrag4`**: a `void` call, locals and `μ` unchanged, no byte written. -/
theorem noFrag4_free {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {fam : LLVM2Lean.IR.Fam} {p : PPtr} {m' : Mem} (hN : NoFrag4 μ s ex l)
    (h : s.mem.free fam p = .ok m') : NoFrag4 μ (s.setMem m') ex l :=
  noFrag4_setMem hN (noNewFrag_free h)

/-- **`llvm.memset` keeps `NoFrag4`**: the fill byte is bits or poison. -/
theorem noFrag4_memset {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {dst : PPtr} {v : LLVM2Lean.IR.PVal 8} {n : Nat} {m' : Mem} (hN : NoFrag4 μ s ex l)
    (h : s.mem.memset dst v n = .ok m') : NoFrag4 μ (s.setMem m') ex l :=
  noFrag4_setMem hN (Equiv.Ops.memset_ok h).2

/-! ## `memmove`, `memcpy` -/

/-- A `memmove` whose source block holds no fragment byte writes none. -/
theorem noNewFrag_memmove {m m' : Mem} {dst src : PPtr} {n : Nat}
    (h : m.memmove dst src n = .ok m')
    (hsrc : ∀ sp, src = .val sp → ∀ o q j as, m.byteAt sp.blk o ≠ .frag q j as) :
    NoNewFrag m m' := by
  by_cases hn : n = 0
  · subst hn
    rw [LLVM2Lean.IR.MemInst.memmove_zero] at h
    cases h
    exact NoNewFrag.refl _
  · obtain ⟨d, sp, rfl, rfl⟩ := LLVM2Lean.IR.Mem.memmove_ok_val h hn
    intro b o q j as hf
    rw [LLVMKit.MemOps.byteAt_memmove h] at hf
    split at hf
    · exfalso
      unfold LLVMKit.MemOps.srcByte at hf
      split at hf
      · simp [LLVM2Lean.IR.Byte.poison] at hf
      · exact hsrc sp rfl _ q j as hf
    · exact hf

/-- **`llvm.memmove` keeps `NoFrag4`** when its source block holds no fragment byte (`hsrc`; from
`noFrag_block_of_leaf` or `noFrag_block_of_global`). -/
theorem noFrag4_memmove {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {dst src : PPtr} {n : Nat} {m' : Mem} (hN : NoFrag4 μ s ex l)
    (h : s.mem.memmove dst src n = .ok m')
    (hsrc : ∀ sp, src = .val sp → ∀ o q j as, s.mem.byteAt sp.blk o ≠ .frag q j as) :
    NoFrag4 μ (s.setMem m') ex l :=
  noFrag4_setMem hN (noNewFrag_memmove h hsrc)

/-- **`llvm.memcpy` keeps `NoFrag4`** when its source block holds no fragment byte
(`LLVMKit.MemOps.memmove_of_memcpy`). -/
theorem noFrag4_memcpy {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {dst src : PPtr} {n : Nat} {m' : Mem} (hN : NoFrag4 μ s ex l)
    (h : s.mem.memcpy dst src n = .ok m')
    (hsrc : ∀ sp, src = .val sp → ∀ o q j as, s.mem.byteAt sp.blk o ≠ .frag q j as) :
    NoFrag4 μ (s.setMem m') ex l :=
  noFrag4_memmove hN (LLVMKit.MemOps.memmove_of_memcpy h) hsrc

/-! ## `malloc` -/

/-- A fresh `malloc` block reads as poison everywhere (a well-formed memory stores no byte outside
an existing block); every other byte is unchanged. -/
theorem byteAt_malloc {m m' : Mem} {fam : LLVM2Lean.IR.Fam} {size al c : Nat} {ok : Bool}
    {q : Ptr} (hw : m.Wf) (h : m.malloc fam size al ok c = .ok (q, m')) (hq : q ≠ Ptr.null) :
    (∀ b o, m'.byteAt b o = m.byteAt b o) ∧ ∀ o, m'.byteAt q.blk o = LLVM2Lean.IR.Byte.poison := by
  obtain ⟨-, hfresh, -, -, -, hcont⟩ := LLVM2Lean.IR.Mem.malloc_fresh h hq
  have hb : ∀ b o, m'.byteAt b o = m.byteAt b o := fun b o => by
    simp only [LLVM2Lean.IR.Mem.byteAt, hcont]
  refine ⟨hb, fun o => ?_⟩
  rw [hb]
  unfold LLVM2Lean.IR.Mem.byteAt
  apply Std.ExtTreeMap.getD_eq_fallback
  intro hmem
  obtain ⟨k, hk, -⟩ := hw.contents _ _ hmem
  rw [hfresh] at hk
  cases hk

/-- **`malloc` keeps `NoFrag4`**: no byte changes; the new allocation `aid`, and every allocation
the step newly maps, lands on the fresh block, which holds no byte; the new local `x` is a pointer
of allocation `aid`. -/
theorem noFrag4_malloc {μ μ' : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {x : local_id} {fam : LLVM2Lean.IR.Fam} {size al c : Nat} {ok : Bool} {q : Ptr} {m' : Mem}
    {a : Z} {aid : N}
    (hN : NoFrag4 μ s ex l) (hle : μ.Le μ') (hw : s.mem.Wf)
    (h : s.mem.malloc fam size al ok c = .ok (q, m')) (hq : q ≠ Ptr.null)
    (hnew : ∀ aid e, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some e → e.1 = q.blk)
    (hι : ∀ e, μ'.ι.blockOf aid = some e → e.1 = q.blk) :
    NoFrag4 μ' (s.setMem m') ex
      (Maps.add x (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) l) := by
  obtain ⟨hb, hq0⟩ := byteAt_malloc hw h hq
  intro b o q' j as hf
  have hbq : b ≠ q.blk := by
    rintro rfl
    have := hq0 o
    change m'.byteAt q.blk o = _ at hf
    rw [this] at hf
    simp [LLVM2Lean.IR.Byte.poison] at hf
  have hf0 : s.mem.byteAt b o = .frag q' j as := by
    change m'.byteAt b o = _ at hf
    rwa [hb] at hf
  obtain ⟨hG, hL⟩ := hN b o q' j as hf0
  refine ⟨hG, ?_⟩
  rintro y u hy hey p hp addr aid' base rfl hab
  rw [Equiv.Sim.RMLaw.lookup_add] at hy
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true] at hy
    cases hy
    cases hp
    exact hbq (hι _ hab)
  · simp only [hxy, ite_false] at hy
    cases hμ : μ.ι.blockOf aid' with
    | none => exact hbq (hnew aid' _ hμ hab)
    | some e =>
      have he := hle.ι aid' e hμ
      rw [hab] at he
      cases he
      exact hL y u hy hey _ hp addr aid' base rfl hμ

/-- **`malloc` at `MemMap.extend`** (the map `MallocSim4.memF3_malloc` gives): `μ` extended by the
fresh allocation `aid` onto the new block. -/
theorem noFrag4_malloc_extend {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {x : local_id} {fam : LLVM2Lean.IR.Fam} {size al c : Nat} {ok : Bool} {q : Ptr} {m' : Mem}
    {a addr : Z} {aid : N} {n : Nat}
    (hN : NoFrag4 μ s ex l) (hle : μ.Le (μ.extend aid q.blk addr n)) (hw : s.mem.Wf)
    (h : s.mem.malloc fam size al ok c = .ok (q, m')) (hq : q ≠ Ptr.null) :
    NoFrag4 (μ.extend aid q.blk addr n) (s.setMem m') ex
      (Maps.add x (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) l) := by
  refine noFrag4_malloc hN hle hw h hq (fun aid' e h1 h2 => ?_) (fun e he => ?_)
  · by_cases ha : aid' = aid
    · subst ha
      simp only [MemMap.extend, ite_true] at h2
      cases h2
      rfl
    · simp only [MemMap.extend, ha, ite_false] at h2
      rw [h1] at h2
      cases h2
  · simp only [MemMap.extend, ite_true] at he
    cases he
    rfl

end Equiv.Sim.NoFrag4Mem
