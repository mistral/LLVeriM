import Equiv.Whole.GlueF6Unnamed
import Equiv.Whole.F6Corpus
import Equiv.Ops.MemF3Examples

/-!
# Rule 6 for `GlueF6Unnamed` (`UnnamedOk6`)

The program is `unnamed_ptrtoint.ll` (`@g = private unnamed_addr constant i32 7`). The LLVM2Lean
memory is `mem1`: `Mem.empty` plus one block `1` at address 4096, which is `@g`'s `unnamed` constant
block (`gBlk`). The map is `μAt 4096`, which maps allocation `1` to block `1`. The Vellvm global
environment `genvG` binds `@g` to `(4096, some [1])`.

* **Instance** `unnamedOk6_g`: `UnnamedOk6` holds at every Vellvm state with that environment. The
  mapped `unnamed` block is `@g`'s, and `@g` is an `unnamed_addr` constant.
* **Instance** `unnamedOk6_named`: the same map over a block that is not `unnamed` satisfies
  `UnnamedOk6` for any program and state (`unnamedOk6_of_none`). This is the population's case.
* **Mutation** `not_unnamedOk6_noGenv`: the same memory and map with `@g` unbound in Vellvm's
  environment break `UnnamedOk6`. The `unnamed` block then belongs to no `unnamed_addr` symbol of
  Vellvm.
* **Mutation** `not_unnamedOk6_named`: the same memory, map and environment, but over
  `named_ptrtoint.ll`, which has no `unnamed_addr` symbol, break it. LLVM2Lean marks the block, but
  the program does not.
-/

namespace Equiv.Whole.GlueF6UnnamedExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.CFG Vellvm.Semantics.InterpretationStack
open Equiv Equiv.Corr Equiv.Bridge Vellvm.Syntax.RawIdMaps
open Equiv.Whole.F6 (UnnamedAid)
open Equiv.Whole.F6Corpus
open Equiv.Whole.GlueF6Step (UnnamedOk6 unnamedOk6_of_none not_unnamedOk6)
open Equiv.Ops.MemF3Examples (blk mem1 μAt)
open LLVM2Lean.IR (Mem BlockMeta Ptr)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `@g`'s block: an `unnamed` constant at address 4096. -/
def gBlk : BlockMeta := { blk .const with unnamed := true }

/-- Vellvm's global environment with `@g` at `(4096, some [1])`. -/
def genvG : rmap dvalue :=
  RM.add (Name (string.ofString "g")) (DVALUE_Base (DVALUE_Pointer (Z.ofInt 4096, some [1]))) RM.empty

theorem find_genvG :
    RM.find (Name (string.ofString "g")) genvG =
      some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 4096, some [1]))) := by
  simp only [RM.find, RM.add, genvG]
  exact Std.TreeMap.getElem?_insert_self

theorem find_empty (i : raw_id) : RM.find i (RM.empty : RM.t dvalue) = none := by
  unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]

theorem globals_g : unnamed_ptrtointV.m_globals = [unnamed_ptrtointV.m_globals.head!] := rfl

theorem blockOf_1 : (μAt 4096).ι.blockOf 1 = some (1, Z.ofInt 4096) := by decide +kernel

/-- `μAt 4096` maps only allocation `1`, to block `1`. -/
theorem blockOf_eq {aid : N} {b : LLVM2Lean.IR.BlockId} {base : Z}
    (hb : (μAt 4096).ι.blockOf aid = some (b, base)) : aid = 1 ∧ b = 1 := by
  revert hb
  simp only [μAt, MemMap.ofList, PtrMap.ofList, List.find?]
  split <;> intro hb <;> simp_all

theorem unnamedAt_g : (mem1 gBlk).unnamedAt 1 = true := rfl

/-- `@g` is an `unnamed_addr` aid of `unnamed_ptrtoint.ll` under `genvG`. -/
theorem unnamedAid_g (s : FusedS) (hs : s.2.2 = genvG) :
    UnnamedAid (lower unnamed_ptrtointP) s 1 := by
  rw [lower_unnamed_ptrtoint]
  refine ⟨Name (string.ofString "g"), DVALUE_Pointer (Z.ofInt 4096, some [1]), Z.ofInt 4096,
    Or.inl ⟨unnamed_ptrtointV.m_globals.head!, by rw [globals_g]; exact List.mem_singleton_self _,
      by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_, rfl⟩
  rw [hs]; exact find_genvG

/-- **Instance**: `@g`'s `unnamed` block, mapped from allocation `1`, satisfies `UnnamedOk6`. -/
theorem unnamedOk6_g (s : FusedS) (hs : s.2.2 = genvG) :
    UnnamedOk6 (lower unnamed_ptrtointP) (μAt 4096) s (mem1 gBlk) := by
  intro aid b base hb _
  obtain ⟨rfl, -⟩ := blockOf_eq hb
  exact unnamedAid_g s hs

/-- **Instance** (the population's case): a mapped block that is not `unnamed`. -/
theorem unnamedOk6_named (q : mcfg dtyp) (s : FusedS) :
    UnnamedOk6 q (μAt 4096) s (mem1 (blk .stack)) :=
  unnamedOk6_of_none fun aid b base _ => by
    obtain ⟨-, rfl⟩ := blockOf_eq ‹_›
    rfl

/-- **Mutation**: `@g` unbound in Vellvm's environment. -/
theorem not_unnamedOk6_noGenv (s : FusedS) (hs : s.2.2 = RM.empty) :
    ¬ UnnamedOk6 (lower unnamed_ptrtointP) (μAt 4096) s (mem1 gBlk) :=
  not_unnamedOk6 blockOf_1 unnamedAt_g fun ⟨n, gv, c, _, hl, _⟩ => by
    rw [hs] at hl; exact absurd (find_empty n ▸ hl : (none : Option dvalue) = some gv) nofun

/-- **Mutation**: the program `named_ptrtoint.ll` has no `unnamed_addr` symbol. -/
theorem not_unnamedOk6_named (s : FusedS) :
    ¬ UnnamedOk6 (lower named_ptrtointP) (μAt 4096) s (mem1 gBlk) :=
  not_unnamedOk6 blockOf_1 unnamedAt_g fun ⟨n, gv, c, h, _, _⟩ => by
    rw [lower_named_ptrtoint] at h
    rcases h with ⟨g, hg, -, -, hu⟩ | ⟨d, hd, -, hu⟩
    · revert g hu; decide +kernel
    · revert d hd hu; decide +kernel

/-! ## Corpus instances at real entry memories

The items above build `mem1 gBlk` by hand. The items below use the memory that LLVM2Lean's
`initModule` actually produces (zero oracle, kernel evaluation) for two corpus programs:

* **Instance** `unnamedOk6_named_ptrtoint_entry`: `named_ptrtoint.ll` is `InF6`
  (`F6Corpus.inF6_named_ptrtoint`) and has no `unnamed_addr` global. No block of its entry memory
  is `unnamed`, so `UnnamedOk6` holds for every map and Vellvm state (`unnamedOk6_of_none`). This
  is the common case of the population, but not the only one: `unnamed_puts_st.ll` below is `InF6`
  and its entry memory has an `unnamed` block.
* `pg_ua` is `unnamed_puts_st.ll` (`@c = private unnamed_addr constant [2 x i8]`,
  stored into `@g` at run time). At its entry memory, `@c`'s block `1` is `unnamed`
  (`initModule_ua`); `ua_entry_pair` bundles the three items on that memory. Under the map `μAt 4096` (allocation `1` to block `1`):
  - **Instance** `unnamedOk6_ua_entry`: with `@c` bound to `(4096, some [1])` in Vellvm's
    environment, `UnnamedOk6` holds, because `@c` is an `unnamed_addr` constant.
  - **Mutation** `not_unnamedOk6_ua_noGenv`: with `@c` unbound, it fails.
  - **Mutation** `not_unnamedOk6_ua_named`: over `named_puts.ll` (the same program with `@c` not
    `unnamed_addr`), it fails.

Only the LLVM2Lean memories are the real entry ones. The map `μAt 4096` and Vellvm's environment
`genvC` are chosen by hand to match it (allocation `1` at address 4096); the real-run map and
environment come with the glue entry (`unnamedOk6_initModule`).
-/

section Corpus

open LLVM2Lean FVM LLVM2Lean.IR

/-- `named_ptrtoint.ll`'s `initModule` run at the zero oracle ends with no `unnamed` block. -/
theorem initModule_named_ptrtoint : ∃ s1 : St,
    (letI : Who := Who.main; (initModule named_ptrtointM : M Unit)).run Orc.zero
      { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
    s1.mem.blocks.all (fun k => !k.unnamed) = true := by
  letI : Who := Who.main
  have h : (match (initModule named_ptrtointM : M Unit).run Orc.zero { mem := Mem.empty } with
      | .ret [] (.ok (), s) => s.mem.blocks.all (fun k => !k.unnamed) | _ => false) = true := by
    decide +kernel
  split at h
  · rename_i s1 heq; exact ⟨s1, heq, h⟩
  · cases h

/-- A memory none of whose blocks is `unnamed` has `unnamedAt b = false` at every `b`. -/
theorem unnamedAt_false_of_all {m : Mem} (h : m.blocks.all (fun k => !k.unnamed) = true)
    (b : LLVM2Lean.IR.BlockId) : m.unnamedAt b = false := by
  simp only [Mem.unnamedAt, Mem.meta?]
  cases hb : m.blocks[b]? with
  | none => rfl
  | some k =>
    have hk : k ∈ m.blocks := Array.mem_of_getElem? hb
    have := (Array.all_eq_true_iff_forall_mem.1 h) k hk
    simpa using this

/-- **Instance** (an `InF6` corpus program's entry memory): `UnnamedOk6` holds at
`named_ptrtoint.ll`'s entry memory for every map and Vellvm state. -/
theorem unnamedOk6_named_ptrtoint_entry : ∃ s1 : St,
    (letI : Who := Who.main; (initModule named_ptrtointM : M Unit)).run Orc.zero
      { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
    Equiv.Fragment.InF6 named_ptrtointP ∧
    ∀ (μ : MemMap) (s : FusedS), UnnamedOk6 (lower named_ptrtointP) μ s s1.mem := by
  obtain ⟨s1, hrun, hall⟩ := initModule_named_ptrtoint
  exact ⟨s1, hrun, inF6_named_ptrtoint, fun _ _ =>
    unnamedOk6_of_none fun _ b _ _ => unnamedAt_false_of_all hall b⟩

/-- `pg_ua`'s (`unnamed_puts_st.ll`'s) `initModule` run at the zero oracle: `@c`'s block `1` is
`unnamed`. -/
theorem initModule_ua : ∃ s1 : St,
    (letI : Who := Who.main; (initModule unnamed_puts_stM : M Unit)).run Orc.zero
      { mem := Mem.empty } = .ret [] (.ok (), s1) ∧ s1.mem.unnamedAt 1 = true := by
  letI : Who := Who.main
  have h : (match (initModule unnamed_puts_stM : M Unit).run Orc.zero { mem := Mem.empty } with
      | .ret [] (.ok (), s) => s.mem.unnamedAt 1 | _ => false) = true := by
    decide +kernel
  split at h
  · rename_i s1 heq; exact ⟨s1, heq, h⟩
  · cases h

/-- Vellvm's global environment with `@c` at `(4096, some [1])`. -/
def genvC : rmap dvalue :=
  RM.add (Name (string.ofString "c")) (DVALUE_Base (DVALUE_Pointer (Z.ofInt 4096, some [1]))) RM.empty

theorem find_genvC :
    RM.find (Name (string.ofString "c")) genvC =
      some (DVALUE_Base (DVALUE_Pointer (Z.ofInt 4096, some [1]))) := by
  simp only [RM.find, RM.add, genvC]
  exact Std.TreeMap.getElem?_insert_self

theorem globals_ua_head : unnamed_puts_stV.m_globals.head! ∈ unnamed_puts_stV.m_globals := by
  obtain ⟨g, r, h⟩ : ∃ g r, unnamed_puts_stV.m_globals = g :: r := ⟨_, _, rfl⟩
  rw [h]; exact List.mem_cons_self

/-- **Instance** at `pg_ua`'s entry memory: `@c`'s `unnamed` block, mapped from allocation `1`,
with `@c` bound to allocation `1` in Vellvm's environment. -/
theorem unnamedOk6_ua_entry {s1 : St} (s : FusedS) (hs : s.2.2 = genvC) :
    UnnamedOk6 (lower unnamed_puts_stP) (μAt 4096) s s1.mem := by
  intro aid b base hb _
  obtain ⟨rfl, -⟩ := blockOf_eq hb
  rw [lower_unnamed_puts_st]
  refine ⟨Name (string.ofString "c"), DVALUE_Pointer (Z.ofInt 4096, some [1]), Z.ofInt 4096,
    Or.inl ⟨unnamed_puts_stV.m_globals.head!, globals_ua_head,
      by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_, rfl⟩
  rw [hs]; exact find_genvC

/-- **Mutation** at `pg_ua`'s entry memory: `@c` unbound in Vellvm's environment. -/
theorem not_unnamedOk6_ua_noGenv {s1 : St} (hu : s1.mem.unnamedAt 1 = true) (s : FusedS)
    (hs : s.2.2 = RM.empty) :
    ¬ UnnamedOk6 (lower unnamed_puts_stP) (μAt 4096) s s1.mem :=
  not_unnamedOk6 blockOf_1 hu fun ⟨n, gv, c, _, hl, _⟩ => by
    rw [hs] at hl; exact absurd (find_empty n ▸ hl : (none : Option dvalue) = some gv) nofun

/-- **Mutation** at `pg_ua`'s entry memory: over `named_puts.ll`, whose `@c` is not
`unnamed_addr`. -/
theorem not_unnamedOk6_ua_named {s1 : St} (hu : s1.mem.unnamedAt 1 = true) (s : FusedS) :
    ¬ UnnamedOk6 (lower named_putsP) (μAt 4096) s s1.mem :=
  not_unnamedOk6 blockOf_1 hu fun ⟨n, gv, c, h, _, _⟩ => by
    rw [lower_named_puts] at h
    rcases h with ⟨g, hg, -, -, hu⟩ | ⟨d, hd, -, hu⟩
    · revert g hu; decide +kernel
    · revert d hd hu; decide +kernel

/-- The `pg_ua` rule-6 pair on the real entry memory. -/
theorem ua_entry_pair : ∃ s1 : St,
    (letI : Who := Who.main; (initModule unnamed_puts_stM : M Unit)).run Orc.zero
      { mem := Mem.empty } = .ret [] (.ok (), s1) ∧
    (∀ s : FusedS, s.2.2 = genvC → UnnamedOk6 (lower unnamed_puts_stP) (μAt 4096) s s1.mem) ∧
    (∀ s : FusedS, s.2.2 = RM.empty → ¬ UnnamedOk6 (lower unnamed_puts_stP) (μAt 4096) s s1.mem) ∧
    (∀ s : FusedS, ¬ UnnamedOk6 (lower named_putsP) (μAt 4096) s s1.mem) := by
  obtain ⟨s1, hrun, hu⟩ := initModule_ua
  exact ⟨s1, hrun, unnamedOk6_ua_entry, not_unnamedOk6_ua_noGenv hu, not_unnamedOk6_ua_named hu⟩

end Corpus

end Equiv.Whole.GlueF6UnnamedExamples
