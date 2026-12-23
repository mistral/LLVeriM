import Equiv.Whole.ArgvSealedF6
import Equiv.Whole.UBFreeF4AidFreshEntry
import Equiv.Whole.RelF4Walk

/-!
# `EntrySealedP` from the module premise `ModF4`

Discharge of `argvSealed_entry`'s premise `hS0 : EntrySealedP p` (the statement is in
`ArgvSealedF6.lean`):

* `entrySealed_of_modF4`: under `ModF4 q m` (each initialiser an F2/F5 atom at a pointer-free memory
  type) and `mcfg_block_addresses q = []`, every `VPre q` state is `EntrySealed`.
* `entrySealedP_of_modF4`: the same for `lower p`, in `EntrySealedP` form.

The F6 wrapper (`∀ p m, InF6 p → CorrP p m → NoPtrGlob6 p = true → EntrySealedP p`, the
`EntrySealedF6Stmt` part under the `NoPtrGlob6` cut) is `entrySealedP_of_modF4` at
`EntryF6.modF4_of_F6` and `BaFX.mcfg_ba_F6`; it combines both.

`ModF4` is a proof route here, not a necessary premise: `EntrySealedP` also holds for programs with
pointer initialisers (a pointer initialiser carries a global's id, which is neither argv's nor above
the provenance counter). `entrySealedP_of_F6` (`ArgvSealedF6Entry6.lean`) proves it for every `InF6` program
from `GlobInitPtr6`, without `ModF4`. The memory part uses `MemInvVOnlyExamples`' `a4`/`a4_read`/
`a4_prov` (theorems about `build_main_args`), so that file is a proof dependency, not only examples.

The proof follows Vellvm's run (`build_main_args`, then `build_env_split`'s allocations and stores):
* **memory** (`OwnClean`: every byte has an owner, and a byte not owned by `argv` carries no
  allocation id): `build_main_args`' bytes are all `argv`'s (`a4_read`); an allocation writes
  poison bytes (`ownClean_allocStacks`); a store keeps the owners (`store_pres`) and writes the
  serialised initialiser, whose bytes carry no allocation id because they are related to the bits of
  LLVM2Lean's encoding at a pointer-free type (`iniClean_of_modF4`: `ginit_of_const`/`_5`,
  `bitsTy_of_byteTy`/`_memTyD5`, `encode_bits`, `mbAids_of_bytesRel`);
* **globals** (`genv`): every entry is a slot of `build_global_environment` (`Tab`), a pointer with one
  allocation id, at most the provenance counter (`Tab`) and above `build_main_args`' ids 1 and 2
  (`TabRun` against `VAllocs.spec`).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.ArgvSealedF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack
open Equiv.Corr (lower)
open Equiv.Bridge Equiv.Ops Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitF4
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Whole.RelF6 (ArgvAid)
open Vellvm.Semantics.MemoryBytes (memory_byte poison_memory_byte)

set_option autoImplicit false

/-- **The memory half of `EntrySealed`, as an invariant of Vellvm's entry run**: every byte has an
owner, and a byte whose owner is not `argv`'s carries no allocation id. -/
def OwnClean (M : @memory ParamsV) : Prop :=
  ∀ (z : Z) (b : memory_byte × Option N), read_byte_raw_mem M z = some b →
    ∃ w, b.2 = some w ∧ (¬ ArgvAid w → Equiv.Whole.GlueF4.mbAids b.1 = [])

/-- `build_main_args`' memory: every byte is `argv`'s. -/
theorem ownClean_a4 : OwnClean (memV MemInvVOnlyExamples.a4) := by
  intro z b h
  obtain ⟨w, hw, ha⟩ := Examples.a4_read h
  exact ⟨w, hw, fun hn => absurd ha hn⟩

theorem mbAids_poison : Equiv.Whole.GlueF4.mbAids poison_memory_byte = [] := rfl

/-- Allocations write owned poison bytes. -/
theorem ownClean_allocStacks : ∀ (ys : List AllocE) (s : VState), OwnClean (memV s) →
    OwnClean (memV (s.allocStacks ys))
  | [], _, h => h
  | x :: ys, s, h => by
    unfold Equiv.Bridge.VState.allocStacks
    refine ownClean_allocStacks ys _ ?_
    intro z b hb
    rcases read_allocStack_poison s x z with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e] at hb; cases hb; exact ⟨x.1, rfl, fun _ => mbAids_poison⟩
    · rw [e] at hb; exact h z b hb

/-- A store's value serialises to bytes carrying no allocation id. -/
def IniClean (w : dtyp × (Z × N) × dvalue) : Prop :=
  ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes w.1 w.2.2 none = .raise_ret bs →
    ∀ mb ∈ bs, Equiv.Whole.GlueF4.mbAids mb = []

/-- Stores of `IniClean` values keep `OwnClean` (the owners are kept, `store_pres`; a new byte is
one of the serialised bytes, `store_kept`). -/
theorem ownClean_stores {σ σ' : VState} {ws : List (dtyp × (Z × N) × dvalue)}
    (h : MainEntryF4.VStores σ ws σ') (hw : ∀ w ∈ ws, IniClean w) :
    OwnClean (memV σ) → OwnClean (memV σ') := by
  induction h with
  | nil => exact id
  | cons dt a aid v hrun _ ih =>
    intro hO
    refine ih (fun w hm => hw w (List.mem_cons_of_mem _ hm)) ?_
    obtain ⟨bs, hbs, hk⟩ := Equiv.Whole.RelF4.store_kept _ dt _ v hrun
    have hp := Equiv.Ops.MemInvInitF4.store_pres _ dt a aid v hrun
    intro z b hb
    have e := (hp z).1
    rw [hb] at e
    cases hr : read_byte_raw_mem (memV _) z with
    | none => rw [hr] at e; cases e
    | some b0 =>
      rw [hr] at e
      obtain ⟨w, hw0, hcl⟩ := hO z b0 hr
      have e' : b.2 = b0.2 := Option.some.inj e
      refine ⟨w, e'.trans hw0, fun hn => ?_⟩
      rcases hk z b hb with h1 | h1
      · rw [hr] at h1; cases h1; exact hcl hn
      · exact hw _ List.mem_cons_self bs hbs _ h1

/-- **A global's initialiser serialises to bytes carrying no allocation id** under `ModF4`: the
bytes are related to the bits of LLVM2Lean's encoding at a pointer-free type. -/
theorem iniClean_of_modF4 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (hM : ModF4 q m)
    (g : global dtyp) (hg : g ∈ q.m_globals) :
    ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes g.g_typ (GInitF4.iniOf g).1 none =
      .raise_ret bs → ∀ mb ∈ bs, Equiv.Whole.GlueF4.mbAids mb = [] := by
  intro bs hbs
  obtain ⟨gl, -, hr⟩ := forall2_exists_right hM.globals hg
  obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hc⟩, -⟩ := hr
  letI : LLVM2Lean.IR.Who := LLVM2Lean.IR.Who.main
  have hini := GInitF4.ginit_iniOf hM.globals hM.ok g hg
  have hbs' : bs = (GInitF4.iniOf g).2 := by
    obtain ⟨-, -, -, hb1, -⟩ := hini
    rw [hb1] at hbs; cases hbs; rfl
  subst hbs'
  let s : FusedS := (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty))
  rcases hM.ok g hg with ⟨ha, hbt⟩ | ⟨ha, hbt⟩
  · obtain ⟨v, bs', w, t, hgi, -, -, hgood, hbr⟩ :=
      GInitF4.ginit_of_const (H := LLVM2Lean.IR.Mem) Equiv.Bridge.PtrMap.empty g e c he hc (ha e he) hbt
    have hT := Equiv.Ops.MemInvInitF4.bitsTy_of_byteTy (Equiv.Bridge.toTy?_sound hgood.1) hbt
    obtain ⟨-, e2⟩ := GInitF4.GInit.unique s hgi hini
    rw [← e2]
    exact Equiv.Whole.RelF4.mbAids_of_bytesRel hbr (Equiv.Ops.MemInvInitF4.encode_bits t hT w)
  · obtain ⟨v, bs', w, t, hgi, -, -, hgood, hbr⟩ :=
      GInitF5.ginit_of_const5 (H := LLVM2Lean.IR.Mem) Equiv.Bridge.PtrMap.empty g e c he hc (ha e he) hbt
    have hT := Equiv.Ops.MemInvInitF4.bitsTy_of_memTyD5 (Equiv.Bridge.toTy?_sound hgood.1) hbt
    obtain ⟨-, e2⟩ := GInitF4.GInit.unique s hgi hini
    rw [← e2]
    exact Equiv.Whole.RelF4.mbAids_of_bytesRel hbr (Equiv.Ops.MemInvInitF4.encode_bits t hT w)

/-- **`EntrySealed` at every `VPre` state of an F4-premise module** (module docstring). -/
theorem entrySealed_of_modF4 {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) : EntrySealed s0 := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1' h1
  have hal : ∀ g ∈ q.m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => dtyp_eqb_void_of_ok (hM.ok g hg)
  obtain ⟨sA, ys, ws, s', hr, hva, htr, -, hvs, hst, hs2, hAI, -⟩ :=
    build_env_split q hba s1' hM.nodup hal hv GInitF4.iniOf (GInitF4.ginit_iniOf hM.globals hM.ok) hA
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  have hspec := VAllocs.spec hva
  -- memory
  have hOA : OwnClean (memV sA.1) := by
    have e : memV sA.1 = memV (Equiv.Bridge.VState.allocStacks s1'.1 ys) :=
      congrArg Memory_stack_memory hspec.2.2.2.2.2
    rw [e]; exact ownClean_allocStacks ys _ (h4 ▸ ownClean_a4)
  have hws : ∀ w ∈ ws, IniClean w := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hi' : i < q.m_globals.length := hst.1 ▸ hi
    obtain ⟨e1, -, e3⟩ := hst.2 _ (mem_zip_getElem _ _ i hi' hi)
    intro bs hbs
    rw [e1, e3] at hbs
    exact iniClean_of_modF4 hM _ (List.getElem_mem hi') bs hbs
  have hO := ownClean_stores hvs hws hOA
  have hprov : s1'.1.state_provenance.toNat = 2 := by rw [h4]; exact Examples.a4_prov
  refine ⟨fun z b hb => ?_, fun z mb w hb hn k hk => ?_, fun g v hg k hk => ?_⟩
  · obtain ⟨w, hw, -⟩ := hO z b hb; exact ⟨w, hw⟩
  · obtain ⟨w', hw', hcl⟩ := hO z _ hb
    cases hw'
    rw [hcl hn] at hk; cases hk
  · -- `genv`: a slot of `build_global_environment`
    obtain ⟨hT1, hT2, -, -⟩ := hAI.2.2
    have hgL : g ∈ (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++
        globTab q.m_globals).map Prod.fst := by
      refine Classical.byContradiction fun hn => ?_
      rw [hT2 g hn] at hg; cases hg
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hgL
    obtain ⟨addr, aid, hl, -, -, hb, -⟩ := hT1 p hp
    rw [hl] at hg; cases hg
    have e : k = aid := by simpa [Equiv.Whole.AidsDeep.dvAidsDeep, VPtr.aid?] using hk
    subst e
    refine ⟨fun hA2 => ?_, hb⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have hi' : i < ys.length := htr.1 ▸ hi
    obtain ⟨e1, -⟩ := htr.2 _ (mem_zip_getElem _ _ i hi hi')
    rw [← hs2, hl] at e1
    have e2 := (Prod.mk.inj (vptr_inj e1)).2
    simp only [Option.some.injEq, List.cons.injEq, and_true] at e2
    have hf := (hspec.1 _ (List.getElem_mem hi')).1
    rw [hprov, ← e2] at hf
    rcases hA2 with rfl | rfl <;> exact absurd hf (by decide)

/-- **`EntrySealedP` of `lower p`** under `ModF4 (lower p) m`. -/
theorem entrySealedP_of_modF4 {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module}
    (hM : ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = []) : EntrySealedP p :=
  fun _ hV => entrySealed_of_modF4 hM hba hV

end Equiv.Whole.ArgvSealedF6
