import Equiv.Sim.CodeSim4
import Equiv.Ops.HeapCallSiteExamples

/-!
# `MallocBoundI` and `DeclCallOk`: an instance and a mutation each

* `MallocBoundI` (the excuse that `ExcusedI4` adds to F3's) holds at Vellvm's initial state for
  `call ptr @malloc(i64 9223372036854775808)`, the call of `docs/hypotheses/f4-examples/mallocbig.ll`.
  The request `2^63` breaks `AllocOk`'s first conjunct (`mallocBig_excused`). Two mutations:
  `malloc(i64 16)` at the same state is within the budget (`malloc16_not_excused`), and the same
  call of `@free` is not a `malloc` (`freeBig_not_excused`).
* `DeclCallOk` holds for `Module.call {} m` (`CodeSim4.declCallOk_self`). On `heapProg` it pins the
  `malloc` site's answer (`declCallOk_malloc`). Mutation: a callee that is UB on every target is
  rejected, because `heapProg`'s `malloc(16)` returns a pointer (`not_declCallOk_ubCall`).
-/

namespace Equiv.Sim.CodeSim4.Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Interfaces.Memory (initial_state)
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Sim.CodeSim4

set_option autoImplicit false
set_option maxRecDepth 100000

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## `MallocBoundI` -/

/-- `i64`. -/
abbrev i64 : dtyp := .DTYPE_Base (.DTYPE_I 64)
/-- `2^63 = 9223372036854775808`, as in `mallocbig.ll`. -/
abbrev n63 : int_syntax := Number.IntDecimal (Decimal.Pos (Decimal.D9 (Decimal.D2 (Decimal.D2
  (Decimal.D3 (Decimal.D3 (Decimal.D7 (Decimal.D2 (Decimal.D0 (Decimal.D3 (Decimal.D6 (Decimal.D8
  (Decimal.D5 (Decimal.D4 (Decimal.D7 (Decimal.D7 (Decimal.D5 (Decimal.D8 (Decimal.D0
  (Decimal.D8 Decimal.Nil))))))))))))))))))))
/-- `16`. -/
abbrev n16 : int_syntax := Number.IntDecimal (Decimal.Pos (Decimal.D1 (Decimal.D6 Decimal.Nil)))

/-- `%p = call ptr @g(i64 n)`. -/
def callG (g : String) (n : int_syntax) : (instr_id × instr dtyp) × Equiv.Corr.VMd :=
  ((.IId (.Name (string.ofString "p")),
    .INSTR_Call (.DTYPE_Base .DTYPE_Pointer, .EXP_Ident (.ID_Global (.Name (string.ofString g))))
      [((i64, .EXP_Integer n), [])] [] []), [])

/-- Vellvm's initial state. -/
abbrev σ0 : Equiv.Bridge.VState := initial_state

/-- The value of the literal `n` at `i64`. -/
def lit (n : int_syntax) : Option dvalue := InstrF2.atomVal2 Maps.empty (some i64) (.EXP_Integer n)

theorem isMalloc_malloc :
    Equiv.Whole.GlueF4.isMallocExp (.EXP_Ident (.ID_Global (.Name (string.ofString "malloc")))) = true := by
  decide +kernel

theorem isMalloc_free :
    Equiv.Whole.GlueF4.isMallocExp (.EXP_Ident (.ID_Global (.Name (string.ofString "free")))) = false := by
  decide +kernel

/-- The unsigned request of a base value, as `MallocBoundI` reads it; `none` off base values. -/
def reqOf : Option dvalue → Option Nat
  | some (.DVALUE_Base vb) => some (Z.to_N (dvalue_base_int_unsigned vb)).toNat
  | _ => none

theorem reqOf_63 : reqOf (lit n63) = some (2 ^ 63) := by decide +kernel
theorem reqOf_16 : reqOf (lit n16) = some 16 := by decide +kernel

/-- Vellvm's initial state holds no byte. -/
theorem vlive_σ0 : Equiv.Whole.RunHypF3.vlive σ0 = 0 := by decide +kernel

/-- Vellvm's first `malloc` address at its initial state is `8`. -/
theorem nextAddr_σ0 : Equiv.Whole.RunHypF3.nextAddr σ0 Equiv.Whole.GlueF4.mallocAlign.toNat = 8 := by
  have h : Vellvm.Utils.IntMaps.IM_greatest_key (Memory_stack_memory (state_memory_stack σ0)) = none := by
    simp [Vellvm.Utils.IntMaps.IM_greatest_key, σ0, initial_state, empty_memory_stack, memory_empty,
      Vellvm.Utils.IntMaps.empty, Vellvm.Utils.IntMaps.IM.empty]
  have h8 : Equiv.Whole.GlueF4.mallocAlign.toNat = 8 := rfl
  simp only [Equiv.Whole.RunHypF3.nextAddr, h8, next_key_with_alignment, h]
  decide +kernel

/-- **Instance**: `malloc(i64 2^63)` at Vellvm's initial state is excused: the request is `2^63`. -/
theorem mallocBig_excused : MallocBoundI σ0 Maps.empty (callG "malloc" n63) := by
  refine ⟨isMalloc_malloc, ?_⟩
  have hr := reqOf_63
  match hv : lit n63, hr with
  | some (.DVALUE_Base vb), hr =>
    refine ⟨_, vb, hv, rfl, ?_⟩
    simp only [reqOf, Option.some.injEq] at hr
    intro h; have := h.1; omega

/-- **Mutation** (the request): `malloc(i64 16)` at the same state is within the budget. -/
theorem malloc16_not_excused : ¬ MallocBoundI σ0 Maps.empty (callG "malloc" n16) := by
  rintro ⟨-, v, vb, hv, hb, hn⟩
  have hl : lit n16 = some v := hv
  have hr := reqOf_16
  rw [hl] at hr
  cases v with
  | DVALUE_Base vb' =>
    cases hb
    simp only [reqOf, Option.some.injEq] at hr
    apply hn
    rw [hr, vlive_σ0, nextAddr_σ0]
    decide
  | _ => cases hb

/-- **Mutation** (the callee): the same call of `@free` is not a `malloc`. -/
theorem freeBig_not_excused : ¬ MallocBoundI σ0 Maps.empty (callG "free" n63) := by
  rintro ⟨h, -⟩; rw [isMalloc_free] at h; cases h

/-! ## `DeclCallOk` -/

local instance : Who := Who.main

open Equiv.Ops.HeapCallSiteExamples (heapProg malloc_site_inst)
open Equiv.Ops.HeapCallExecExamples (s0 q1)

/-- **Instance**: every `DeclCallOk` callee answers `heapProg`'s `malloc(16)` with block 1's
pointer, as `Module.call {} heapProg` does (`declCallOk_self` is the callee itself). -/
theorem declCallOk_malloc (call : CallTarget → M Ret) (h : DeclCallOk heapProg Orc.zero call) :
    ∃ s', (call ⟨.decl 0, [.int 64 (.val 16#64)], [], {}⟩).run Orc.zero s0 =
      .ret [] (.ok (.ret (.ptr (.val q1))), s') := by
  obtain ⟨s', hr, -, -⟩ := malloc_site_inst []
  exact ⟨s', (h 0 _ _ _ _).trans hr⟩

example : DeclCallOk heapProg Orc.zero (Module.call {} heapProg) := declCallOk_self _ _

/-- A callee that is UB on every target. -/
def ubCall : CallTarget → M Ret := fun _ => ub "ubCall"

/-- **Mutation**: `ubCall` is not `DeclCallOk` on `heapProg`: it is UB on the `malloc(16)` that
`Module.call {} heapProg` answers with a pointer. -/
theorem not_declCallOk_ubCall : ¬ DeclCallOk heapProg Orc.zero ubCall := by
  intro h
  obtain ⟨s', hs⟩ := declCallOk_malloc ubCall h
  have hu : (ubCall ⟨.decl 0, [.int 64 (.val 16#64)], [], {}⟩).run Orc.zero s0 =
      .ret [] (.error (.ub "ubCall"), s0) := rfl
  rw [hu] at hs; cases hs

/-! ## `AllocaNew4` and `RecKeep4` (statement delta; rule-6 pairs) -/

/-- A live `malloc` block of 16 bytes at address 4096. -/
def hk : BlockMeta := { size := 16, align := 16, addr := 4096, kind := .heap .malloc, live := .alive }
/-- A live stack block of 16 bytes. -/
def sk : BlockMeta := { size := 16, align := 16, addr := 8192, kind := .stack, live := .alive }

/-- The memory with the null block and `k` at block 1. -/
def mem1 (k : BlockMeta) : Mem := { blocks := #[BlockMeta.null, k], contents := ∅, frames := [] }

/-- `MemMap.empty` with allocation `0` mapped to block `1` at address 4096. -/
def μ1 : Equiv.Bridge.MemMap := (Equiv.Ops.MemMap.empty).extend 0 1 4096 16

/-- **Instance**: `malloc` maps a new allocation to block 1, new in this step (absent from
`Mem.empty`) and a `malloc` block afterwards; no `alloca` in the code. -/
theorem allocaNew4_malloc :
    AllocaNew4 Equiv.Ops.MemMap.empty μ1 Mem.empty (mem1 hk) [] Maps.empty := by
  intro aid b base _ h1
  simp only [μ1, Equiv.Bridge.MemMap.extend] at h1
  split at h1
  · cases h1; exact .inr ⟨by decide, hk, rfl, rfl⟩
  · simp [Equiv.Ops.MemMap.empty, Equiv.Bridge.PtrMap.empty] at h1

/-- **Mutation**: the same mapping where block 1 already existed before the step (an old heap block
re-mapped) is refused: it is no `alloca` of `[]` and not new. -/
theorem not_allocaNew4_old :
    ¬ AllocaNew4 Equiv.Ops.MemMap.empty μ1 (mem1 hk) (mem1 hk) [] Maps.empty := by
  intro h
  rcases h 0 1 4096 (by simp [Equiv.Ops.MemMap.empty, Equiv.Bridge.PtrMap.empty])
    (by simp [μ1, Equiv.Bridge.MemMap.extend]) with ⟨_, _, _, _, _, hm, _⟩ | ⟨hs, _⟩
  · simp at hm
  · exact absurd hs (by decide)

/-- **Mutation**: a new block that is a stack block is refused (no `alloca` in the code). -/
theorem not_allocaNew4_stack :
    ¬ AllocaNew4 Equiv.Ops.MemMap.empty μ1 Mem.empty (mem1 sk) [] Maps.empty := by
  intro h
  rcases h 0 1 4096 (by simp [Equiv.Ops.MemMap.empty, Equiv.Bridge.PtrMap.empty])
    (by simp [μ1, Equiv.Bridge.MemMap.extend]) with ⟨_, _, _, _, _, hm, _⟩ | ⟨-, k, hk', hkk⟩
  · simp at hm
  · have : k = sk := by simpa [mem1, Mem.meta?] using hk'.symm
    subst this; cases hkk

/-- **Instance**: `free`'s record change (`setLive … .freed` on a live heap block). -/
theorem recKeep4_free : RecKeep4 (mem1 hk) ((mem1 hk).setLive 1 .freed) := by
  intro b k h
  match b, h with
  | 0, h => exact .inl (by simpa [mem1, Mem.setLive, Mem.modifyMeta, Mem.meta?] using h)
  | 1, h =>
    have : k = hk := by simpa [mem1, Mem.meta?] using h.symm
    subst this
    exact .inr ⟨⟨.malloc, rfl⟩, rfl, by simp [mem1, Mem.setLive, Mem.modifyMeta, Mem.meta?]⟩
  | n + 2, h => simp [mem1, Mem.meta?] at h

/-- **Mutation**: the same change on a stack block is refused. -/
theorem not_recKeep4_stack : ¬ RecKeep4 (mem1 sk) ((mem1 sk).setLive 1 .freed) := by
  intro h
  rcases h 1 sk (by simp [mem1, Mem.meta?]) with h' | ⟨⟨fam, hf⟩, -⟩
  · simp [mem1, Mem.setLive, Mem.modifyMeta, Mem.meta?, sk] at h'
  · cases hf

end Equiv.Sim.CodeSim4.Examples
