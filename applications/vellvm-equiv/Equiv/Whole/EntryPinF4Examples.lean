import Equiv.Whole.GlueF4
import Equiv.Whole.ExamplesRunF4
import Equiv.Ops.MemInvInitF4Examples2

/-!
# `EntryPin4` on a corpus program, and F3's `EntryPin` failing there

Program: `data/p3d-programs/F4/global_array.ll` (`@a = global [3 x i32] [10, 20, 30]`,
`i32 @main()`), Vellvm's module `qG = F4_global_arrayV = lower F4_global_arrayP`, LLVM2Lean's
`mG = F4_global_arrayM`.

1. **Instance.** `modF4_G`, `hba_G` discharge `entryPin4_F4`'s premises, so every `VPre qG` state
   (the state `interpreter_main_entry_F4` reaches before `@main`'s frame) satisfies
   `GlueF4.EntryPin4 qG` (`entryPin4_G`); such a state exists (`vpre_G`, Vellvm's concrete global
   environment run `genv_G`). `lowBound qG = 53` (`lowBound_G`).
2. **Mutation: F3's pin fails on the same states.** On every `VPre qG` state Vellvm has
   `VLive = 33` live bytes (`vlive_G`: `build_main_args`' 13, `@main`'s 8-byte pointer slot, `@a`'s
   12), while `EntryPin4`'s provenance bound gives `prov ≤ 2 + 1 + 0 + 1 = 4`. So F3's
   `EntryBound.live` (`VLive ≤ 8 · prov ≤ 32`) fails (`not_entryBound_G`), hence there is no
   `VEntryF3` (`not_vEntryF3_G`) and `RunHypF3.EntryPin qG s0` is false (`not_entryPin_G`): the F3
   pin, which `Reach4` had as its only entry pin, excludes the entry state of this F4 program.
   This is why `Reach4`'s pin is the disjunction `EntryPin ∨ EntryPin4`: the bound of `EntryPin4`
   (`VLive < lowBound q = 53`, keys in `(0, 53)`) is relative to the module, not to the provenance
   counter.

3. **`GenvPin`** (`Reach4`'s separate environment conjunct). Instance: every
   entry state binds `@a` inside `(0, 53]` (`genvPin_G`, from `genvPin_F4`). Mutation: the same
   state with `@a` rebound at `53 = lowBound qG` fails it (`not_genvPin_rebindA`, `53 + 12 > 53`)
   while keeping `EntryPin4` (`entryPin4_rebindA`), so `GenvPin` is not implied by `EntryPin4`.
4. **`EntryPin4` itself failing**: a state with provenance counter `5 > 4`
   (`not_entryPin4_provBump`), and a state with a byte at an address `≥ 53` (`not_entryPin4_far_G`).
   Headroom: keys and live bytes below `2^62` on every entry (`entry_small_G`, `EntryPin4.small`).

`#print axioms entryPin4_G not_entryPin_G genvPin_G not_genvPin_rebindA entryPin4_rebindA
not_entryPin4_provBump
not_entryPin4_far_G entry_small_G`: propext, Classical.choice, Quot.sound (or fewer).
-/

namespace Equiv.Whole.EntryPinF4Examples

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Equiv.Ops.MemInvInitF4 Equiv.Ops.MainEntryF4Examples Equiv.Ops.MemInvInitF4Examples
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

def qG : mcfg dtyp := Equiv.Whole.ExamplesRunF4.F4_global_arrayV
def mG : LLVM2Lean.IR.Module := Equiv.Whole.ExamplesRunF4.F4_global_arrayM

theorem lower_G : Equiv.Corr.lower Equiv.Whole.ExamplesRunF4.F4_global_arrayP = qG :=
  Equiv.Whole.ExamplesRunF4.lower_F4_global_array

theorem hba_G : mcfg_block_addresses qG = [] := by decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_G : ModF4 qG mG where
  globals := Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by decide +kernel
  nodup := by decide +kernel
  noKernel := by decide +kernel

theorem lowBound_G : lowBound qG = 53 := by decide +kernel

/-! ## 1. The instance -/

/-- **`EntryPin4` on every entry state of `global_array.ll`.** -/
theorem entryPin4_G {s0 : FusedS} (hV : VPre qG s0) : Equiv.Whole.GlueF4.EntryPin4 qG s0 :=
  Equiv.Whole.GlueF4.entryPin4_F4 modF4_G hba_G hV

/-! ## Vellvm's global environment, concretely -/

def gA : global dtyp := qG.m_globals[0]!
theorem qG_globals : qG.m_globals = [gA] := by
  unfold gA qG Equiv.Whole.ExamplesRunF4.F4_global_arrayV; with_unfolding_all rfl
def dG : declaration dtyp := (qG.m_definitions[0]!).df_prototype
theorem eD_G : qG.m_declarations ++ qG.m_definitions.map df_prototype = [dG] := by
  unfold dG qG Equiv.Whole.ExamplesRunF4.F4_global_arrayV; with_unfolding_all rfl
theorem dG_name : dc_name dG = xMain := by
  unfold dG qG Equiv.Whole.ExamplesRunF4.F4_global_arrayV; with_unfolding_all rfl

def envG (s1 : FusedS) : FusedS := allocBind (allocBind s1 xMain MemInvInitF4Examples.ptrT) gA.g_ident gA.g_typ

set_option maxRecDepth 100000 in
theorem genv_G (s1 : FusedS) (h : AInv [] s1) :
    ∃ s3 ws, TopRet (build_global_environment qG) s1 s3 () ∧ VStores (envG s1).1 ws s3.1 := by
  have h2 := h.allocBind xMain MemInvInitF4Examples.ptrT (by simp)
  have h3 := h2.allocBind gA.g_ident gA.g_typ (by decide +kernel)
  have hgi := GInitF4.ginit_iniOf modF4_G.globals modF4_G.ok
  rw [qG_globals] at hgi
  obtain ⟨s3, r3, -, -, -, ws, -, hws⟩ := globals_init_run [gA] _ _ h3 (by simp [globTab])
    (by decide +kernel) (by decide +kernel) GInitF4.iniOf hgi
  refine ⟨s3, ws, ?_, hws⟩
  unfold build_global_environment
  rw [hba_G, eD_G, qG_globals]
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec []))
      (allocBind s1 xMain MemInvInitF4Examples.ptrT) (allocBind s1 xMain MemInvInitF4Examples.ptrT) () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have rG : TopRet (allocate_globals [gA]) (allocBind s1 xMain MemInvInitF4Examples.ptrT) (envG s1) () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.seq (allocate_global_step gA _ h2.1 (by decide +kernel) (by decide +kernel)).1
      (TopRet.ret () _)
  have rD : TopRet (allocate_declarations [dG]) s1 (allocBind s1 xMain MemInvInitF4Examples.ptrT) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    have := decl_step dG s1 (by rw [dG_name]; decide +kernel)
    rw [dG_name] at this
    exact TopRet.seq this (TopRet.ret () _)
  exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))

/-- An entry state exists. -/
theorem vpre_G : ∃ s0, VPre qG s0 := by
  obtain ⟨s1, a, h1, hA, -⟩ := main_args_a4
  obtain ⟨s3, -, r3, -⟩ := genv_G s1 hA
  exact ⟨s3, s1, a, h1, r3⟩

/-! ## 2. The mutation: F3's `EntryPin` fails -/

open Vellvm.Utils.IntMaps in
theorem size_eq_of_find {A B : Type} (M1 : IM.t A) (M2 : IM.t B)
    (h : ∀ k, (IM.find k M1).isSome = (IM.find k M2).isSome) :
    (IM.elements M1).length = (IM.elements M2).length := by
  let T1 : Std.TreeMap Z A IM.cmp := M1
  let T2 : Std.TreeMap Z B IM.cmp := M2
  show (Std.TreeMap.toList T1).length = (Std.TreeMap.toList T2).length
  rw [Std.TreeMap.length_toList, Std.TreeMap.length_toList, ← Std.TreeMap.length_keys, ← Std.TreeMap.length_keys]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup Std.TreeMap.nodup_keys Std.TreeMap.nodup_keys]
  intro k
  rw [Std.TreeMap.mem_keys, Std.TreeMap.mem_keys, Std.TreeMap.mem_iff_isSome_getElem?, Std.TreeMap.mem_iff_isSome_getElem?]
  have := h k
  have e1 : T1.get? k = IM.find k M1 := rfl
  have e2 : T2.get? k = IM.find k M2 := rfl
  show (T1.get? k).isSome = true ↔ (T2.get? k).isSome = true
  rw [e1, e2, this]

/-- Stores keep the number of Vellvm's bindings. -/
theorem VStores.vlive {σ σ' ws} (h : VStores σ ws σ') : VLive σ' = VLive σ := by
  have hp := Equiv.Ops.MemInvInitF4.VStores.pres h
  unfold VLive
  apply size_eq_of_find
  intro k
  have := congrArg Option.isSome (hp k).1
  simpa [Option.isSome_map, read_byte_raw_mem] using this

def s4 : FusedS := (MemInvVOnlyExamples.a4, ((Build_stack_frame Maps.empty none none, []), Maps.empty))

theorem vlive_envG4 : VLive (envG s4).1 = 33 := by
  unfold envG allocBind; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

/-- **33 live bytes on every entry state** (13 from `build_main_args`, 8 for `@main`'s slot, 12 for
`@a`). -/
theorem vlive_G {s0 : FusedS} (hV : VPre qG s0) : VLive s0.1 = 33 := by
  obtain ⟨s1, a, h1, hr⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1 h1'
  obtain ⟨s3, ws, r3, hws⟩ := genv_G s1 hA
  obtain ⟨rfl, -⟩ := TopRet_det hr r3
  rw [VStores.vlive hws]
  have e : (envG s1).1 = (envG s4).1 := by
    unfold envG
    rw [allocBind_fst (allocBind s1 _ _), allocBind_fst s1, h4]; rfl
  rw [e, vlive_envG4]

/-- **F3's `EntryBound` fails on every entry state**: `33 > 8 · 4`. -/
theorem not_entryBound_G {s0 : FusedS} (hV : VPre qG s0) : ¬ EntryBound.EntryBound s0.1 := by
  intro hb
  have hp := (entryPin4_G hV).2
  have hl := hb.live
  rw [vlive_G hV] at hl
  have : qG.m_definitions.length + qG.m_declarations.length + qG.m_globals.length = 2 := by decide +kernel
  omega

theorem not_vEntryF3_G {s0 : FusedS} (hV : VPre qG s0) : ¬ ∃ μ, VEntryF3 μ s0.1 :=
  fun ⟨_, h⟩ => not_entryBound_G hV h.bound

/-- **F3's `EntryPin` excludes every entry state of `global_array.ll`**; `EntryPin4` holds
there (`entryPin4_G`). -/
theorem not_entryPin_G {s0 : FusedS} (hV : VPre qG s0) : ¬ Equiv.Whole.RunHypF3.EntryPin qG s0 :=
  fun h => not_vEntryF3_G hV h.1

/-- Both on one state. -/
theorem entryPin4_not_entryPin_G : ∃ s0, VPre qG s0 ∧ Equiv.Whole.GlueF4.EntryPin4 qG s0 ∧
    ¬ Equiv.Whole.RunHypF3.EntryPin qG s0 :=
  let ⟨s0, hV⟩ := vpre_G; ⟨s0, hV, entryPin4_G hV, not_entryPin_G hV⟩

/-! ## 3. `GenvPin`: instance and mutation -/

/-- **`GenvPin` on every entry state of `global_array.ll`**: `@a` is bound inside `(0, 53]`. -/
theorem genvPin_G {s0 : FusedS} (hV : VPre qG s0) : Equiv.Whole.GlueF4.GenvPin qG s0 :=
  Equiv.Whole.GlueF4.genvPin_F4 modF4_G hba_G hV

theorem SS_gA : SS gA.g_typ = 12 := by
  unfold gA qG Equiv.Whole.ExamplesRunF4.F4_global_arrayV; decide +kernel

/-- An entry state's environment with `@a` rebound at `lowBound qG = 53`, i.e. past every key of
the entry's memory (`EntryPin4`'s `KeysBelow`). -/
def rebindA (s0 : FusedS) : FusedS :=
  (s0.1, (s0.2.1, Maps.add gA.g_ident (vptr (Z.ofInt 53, some [N.ofNat 3])) s0.2.2))

/-- **Mutation: `GenvPin` fails once `@a` is bound at `lowBound`** (`53 + 12 > 53`), on any state,
in particular on `rebindA s0` for an entry state `s0` (the memory and `EntryPin4` unchanged). -/
theorem not_genvPin_rebindA (s0 : FusedS) : ¬ Equiv.Whole.GlueF4.GenvPin qG (rebindA s0) := by
  intro h
  obtain ⟨a, aid, hb, -, hl⟩ := h gA (by rw [qG_globals]; simp)
  simp only [rebindA, lookup_add_self] at hb
  have ha : a = Z.ofInt 53 := by
    unfold vptr at hb; injection hb with hb; injection hb with hb; injection hb with hb
    exact (Prod.mk.inj hb).1.symm
  subst ha
  rw [SS_gA, lowBound_G] at hl
  have : (Z.ofInt 53).toInt = 53 := by decide +kernel
  rw [this] at hl
  omega

/-- `EntryPin4` does not read the environment, so the mutation keeps it: `GenvPin` is the only
conjunct of `Reach4`'s entry pin that rules out `rebindA s0`. -/
theorem entryPin4_rebindA {s0 : FusedS} (hV : VPre qG s0) :
    Equiv.Whole.GlueF4.EntryPin4 qG (rebindA s0) :=
  (entryPin4_G hV : Equiv.Whole.GlueF4.EntryPin4 qG s0)

/-! ## 3b. `Reach4`'s pin `EntryPinF4` -/

/-- **Instance**: every entry state of `global_array.ll` (a `VPre` state) is pinned by
`EntryPinF4`'s F4 alternative. -/
theorem entryPinF4_G {s0 : FusedS} (hV : VPre qG s0) : Equiv.Whole.GlueF4.EntryPinF4 qG s0 :=
  .inr ⟨entryPin4_G hV, hV⟩

/-- **Mutation**: the rebound state `rebindA s0` keeps `EntryPin4` (`entryPin4_rebindA`) but is
not `EntryPinF4`: `VPre` fixes the entry state (`GlueF4.vpre_det`), and `rebindA s0 ≠ s0` since
`s0` meets `GenvPin` and `rebindA s0` does not. -/
theorem not_entryPinF4_rebindA {s0 : FusedS} (hV : VPre qG s0) :
    ¬ Equiv.Whole.GlueF4.EntryPinF4 qG (rebindA s0) := by
  refine Equiv.Whole.GlueF4.not_entryPinF4_of_ne (by rw [qG_globals]; simp) hV fun he => ?_
  have hG := genvPin_G hV
  rw [← he] at hG
  exact not_genvPin_rebindA s0 hG

/-! ## 4. `EntryPin4` itself failing -/

/-- An entry state with its provenance counter moved to `5`, one past `EntryPin4`'s bound
`2 + |defs| + |decls| + |globals| = 4` on `global_array.ll`. -/
def provBump (s0 : FusedS) : FusedS :=
  ({ s0.1 with state_provenance := N.ofNat 5 }, s0.2)

/-- **Mutation: `EntryPin4` fails on a state whose provenance counter is past the bound.** -/
theorem not_entryPin4_provBump (s0 : FusedS) : ¬ Equiv.Whole.GlueF4.EntryPin4 qG (provBump s0) := by
  intro h
  have hp := h.2
  have e : (N.ofNat 5).toNat = 5 := by decide +kernel
  simp only [provBump] at hp
  have : qG.m_definitions.length + qG.m_declarations.length + qG.m_globals.length = 2 := by decide +kernel
  omega

/-- **Mutation (far key, condition (4))**: on `global_array.ll`, any entry state with
a Vellvm byte at an address `≥ lowBound qG = 53` is not pinned by `EntryPin4`
(`GlueF4.not_entryPin4_of_far_key`). -/
theorem not_entryPin4_far_G {s0 : FusedS} (z : Z) {b}
    (hz : read_byte_raw_mem (memV s0.1) z = some b) (hfar : 53 ≤ z.toInt) :
    ¬ Equiv.Whole.GlueF4.EntryPin4 qG s0 :=
  Equiv.Whole.GlueF4.not_entryPin4_of_far_key z hz (.inl (by rw [lowBound_G]; exact_mod_cast hfar))

/-- **Headroom on `global_array.ll`**: every entry state's keys and live bytes are below `2^62`
(`EntryPin4.small` at `globalsSmall qG`, `53 < 2^62`). -/
theorem entry_small_G {s0 : FusedS} (hV : VPre qG s0) :
    KeysBelow (memV s0.1) (2 ^ 62) ∧ VLive s0.1 < 2 ^ 62 :=
  (entryPin4_G hV).small (by unfold globalsSmall; rw [lowBound_G]; decide)

end Equiv.Whole.EntryPinF4Examples
