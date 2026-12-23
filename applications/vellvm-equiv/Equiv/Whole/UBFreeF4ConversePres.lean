import Equiv.Whole.UBFreeF4ConverseExact

/-!
# Layer 2: the three extra invariants kept by store, free and malloc

`UBFreeF4Converse4.converse4_stmt` reads `MidBlockF4`'s invariant as `InvF4 ∧ LogExact ∧
ConstExact ∧ HeapAlivePos ∧ IntrUnbound`. Only the middle three (`Exact3`) are kept here: `InvF4`
comes from the existing walk lemmas, and `IntrUnbound q genv` reads only `genv`, so every step keeps
it unchanged. The entry half is `UBFreeF4ConverseEntry`; the `alloca` step has the `AlignLCand`
trace. This file keeps the three across the memory effect of a `store`, a `free` and a `malloc`.

The step cores are `UBFreeF4ConverseExact.exact_frame` and `exact_malloc`. The steps here discharge
their memory premises (`FixedFwd`, `HeapAliveBack`, and the new block's facts for `malloc`) from
LLVM2Lean's own memory operation, and take the Vellvm side (`hlog`, `hg`, `μ.Le μ'`, and for `malloc`
the map entry and log update) as the walk supplies it:

* `exact_step_meta`: any step keeping every block record (loads, arithmetic, `puts`).
* `exact_step_store`: `Mem.store` writes bytes only (`store_meta`: same block array).
* `exact_step_free`: `Mem.free` leaves the memory unchanged or sets one block `freed` (`setLive`),
  which changes no fixed field and makes no block alive.
* `exact_step_malloc`: a non-null `Mem.malloc fam n 16` result is a fresh alive heap block of size
  `n` and alignment 16 (`malloc_fresh`), all other blocks unchanged; `0 < n` is F4's `libArgsOk`.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.UBFreeF4ConversePres

open Equiv.Bridge (MemMap)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Equiv.Sim.VInstr
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (VPos LogE)
open Equiv.Whole.GlueF4 (logG globalLogE)
open Equiv.Whole.UBFreeF4 (AlignLCand)
open Equiv.Whole.UBFreeF4Converse4 (Exact3 FixedFwd HeapAliveBack exact_frame exact_malloc)
open LLVM2Lean.IR (Mem BlockMeta)

set_option autoImplicit false

/-- **Any step that keeps every block record** (`MetaKept`-style: loads, arithmetic, `getelementptr`,
`putchar`/`puts`, branches): the catch-all for the non-alloca, non-heap steps. -/
theorem exact_step_meta (q : mcfg dtyp) {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    (hm : ∀ b, mem'.meta? b = mem.meta? b)
    (hle : μ.Le μ') (hlog : x'.log = x.log) (hg : globals x'.st = globals x.st) :
    Exact3 q μ x mem → Exact3 q μ' x' mem' :=
  exact_frame q hle (fun b k hk => ⟨k, by rw [hm]; exact hk, rfl⟩)
    (fun b k' _ hk _ hl => ⟨k', by rw [← hm]; exact hk, rfl, hl⟩) hlog hg

/-- **`store`**: the block array is unchanged. -/
theorem exact_step_store (q : mcfg dtyp) {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {t : LLVM2Lean.IR.Ty} {p : LLVM2Lean.IR.PPtr} {v : LLVM2Lean.IR.Val} {a : Nat}
    (hs : mem.store t p v a = .ok mem')
    (hle : μ.Le μ') (hlog : x'.log = x.log) (hg : globals x'.st = globals x.st) :
    Exact3 q μ x mem → Exact3 q μ' x' mem' := by
  have hm : ∀ b, mem'.meta? b = mem.meta? b := by
    intro b
    simp only [Mem.meta?, (Mem.store_meta hs).1]
  exact exact_step_meta q hm hle hlog hg

/-- `free`'s memory: unchanged, or one block set `freed`. -/
theorem free_shape {mem mem' : Mem} {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr}
    (hf : mem.free fam p = .ok mem') : mem' = mem ∨ ∃ b, mem' = mem.setLive b .freed := by
  cases p with
  | poison => cases hf
  | noprov a0 r0 s0 =>
    simp only [Mem.free] at hf
    by_cases h0 : a0 = 0
    · simp only [h0, ite_true, Except.ok.injEq] at hf; exact Or.inl hf.symm
    · simp only [h0, ite_false] at hf; cases hf
  | val q0 =>
    simp only [Mem.free] at hf
    by_cases hn : q0 = LLVM2Lean.IR.Ptr.null
    · simp only [hn, ite_true, Except.ok.injEq] at hf; exact Or.inl hf.symm
    · simp only [hn, ite_false] at hf
      cases hk : mem.meta? q0.blk with
      | none => simp only [hk] at hf; cases hf
      | some k =>
        simp only [hk] at hf
        by_cases h1 : q0.off ≠ 0
        · rw [if_pos h1] at hf; cases hf
        · rw [if_neg h1] at hf
          by_cases h2 : k.live = .freed
          · rw [if_pos h2] at hf; cases hf
          · rw [if_neg h2] at hf
            by_cases h3 : k.kind ≠ .heap fam
            · rw [if_pos h3] at hf; cases hf
            · rw [if_neg h3, Except.ok.injEq] at hf
              exact Or.inr ⟨_, hf.symm⟩

/-- **`free`**: no fixed field changes, and no block becomes alive. -/
theorem exact_step_free (q : mcfg dtyp) {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {fam : LLVM2Lean.IR.Fam} {p : LLVM2Lean.IR.PPtr}
    (hf : mem.free fam p = .ok mem')
    (hle : μ.Le μ') (hlog : x'.log = x.log) (hg : globals x'.st = globals x.st) :
    Exact3 q μ x mem → Exact3 q μ' x' mem' := by
  rcases free_shape hf with rfl | ⟨b0, rfl⟩
  · exact exact_frame q hle (fun b k hk => ⟨k, hk, rfl⟩)
      (fun b k' fam hk _ hl => ⟨k', hk, rfl, hl⟩) hlog hg
  · refine exact_frame q hle (fun b k hk => ?_) (fun b k' fam' hk _ hl => ?_) hlog hg
    · by_cases h : b0 = b
      · subst h
        exact ⟨{ k with live := .freed }, by simp [Mem.setLive, hk], rfl⟩
      · exact ⟨k, by rw [Mem.setLive, Mem.meta?_modifyMeta_ne _ _ h]; exact hk, rfl⟩
    · by_cases h : b0 = b
      · subst h
        simp only [Mem.setLive, Mem.meta?_modifyMeta_self, Option.map_eq_some_iff] at hk
        obtain ⟨k0, -, rfl⟩ := hk
        cases hl
      · rw [Mem.setLive, Mem.meta?_modifyMeta_ne _ _ h] at hk
        exact ⟨k', hk, rfl, hl⟩

/-- **`malloc`** (LLVM2Lean's `heapAlloc`: alignment 16), non-null result `p`: a fresh alive heap
block of `n` bytes. The walk supplies Vellvm's side: the map entry of the new allocation at `p`'s
block and `logAfterLib`'s log update. -/
theorem exact_step_malloc (q : mcfg dtyp) {μ μ' : MemMap} {x x' : VPos} {mem mem' : Mem}
    {fam : LLVM2Lean.IR.Fam} {n : N} {ok : Bool} {c : Nat} {p : LLVM2Lean.IR.Ptr}
    {aid : N} {base : Z}
    (hm : mem.malloc fam n.toNat 16 ok c = .ok (p, mem')) (hp : p ≠ LLVM2Lean.IR.Ptr.null)
    (hpos : 0 < n.toNat)
    (hle : μ.Le μ') (hι : μ'.ι.blockOf aid = some (p.blk, base))
    (hlog : x'.log = fun a => if a = aid then some ⟨base, n, GlueF4.mallocAlign⟩ else x.log a)
    (hg : globals x'.st = globals x.st) :
    Exact3 q μ x mem → Exact3 q μ' x' mem' := by
  obtain ⟨-, hnone, ⟨a, hnew⟩, hold, -, -⟩ := Mem.malloc_fresh hm hp
  refine exact_malloc q hle (fun b k hk => ?_) (fun b k' fam' hk _ hl => ?_) hι hnew rfl rfl hpos
    hlog hg
  · have hb : b ≠ p.blk := by rintro rfl; rw [hnone] at hk; cases hk
    exact ⟨k, by rw [hold b hb]; exact hk, rfl⟩
  · by_cases hb : b = p.blk
    · exact Or.inl hb
    · rw [hold b hb] at hk
      exact Or.inr ⟨k', hk, rfl, hl⟩

end Equiv.Whole.UBFreeF4ConversePres
