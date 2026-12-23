import Equiv.Whole.ArgvSealedF6Entry
import Equiv.Whole.EntryF6PtrLow
import Equiv.Whole.F6MemTypingAidsDeep

/-!
# `EntrySealedP` for every `InF6` program

`entrySealedP_of_modF4` (`ArgvSealedF6Entry.lean`) discharges `argvSealed_entry`'s premise
`EntrySealedP p` under `ModF4`, i.e. behind the `NoPtrGlob6` cut: its initialisers are pointer-free,
so their bytes carry no allocation id. At F6 a global may be initialised with `null` or `@g`
(`@p = global ptr @g`), so its bytes carry `@g`'s allocation id. This file proves the premise for
every `InF6` program, under `GlobInitPtr6 (lower p)` (`globInitPtr6_of_F6`) and no other premise:

* `entrySealed_of_F6`: `InF6 p` and `GlobInitPtr6 (lower p)` give `EntrySealed s0` at every
  `VPre (lower p) s0`;
* `entrySealedP_of_F6`: the same in `EntrySealedP` form.

The run is `entrySealed_of_modF4`'s, at `EntryF6PtrA.build_env_split6`:
* **globals** (clause 3): every `genv` entry is a slot of `build_global_environment` (`Tab`), a
  pointer with one allocation id, at most the provenance counter and above `build_main_args`' ids
  1 and 2 (`TabRun` against `VAllocs.spec`), as at `ModF4`;
* **memory** (clauses 1 and 2, `OwnCleanS`): every byte has an owner, and a byte not owned by
  `argv` carries only ids that are not `argv`'s and at most the counter. `build_main_args`' bytes
  are all `argv`'s (`a4_read`); an allocation writes poison (`ownCleanS_allocStacks`); a store keeps
  the owners and writes the initialiser's serialisation, whose bytes carry only `dvAidsDeep` ids of
  the initialiser (`F6MemTyping.ser_aidsDeep`, no `noBV` premise). The initialiser is the value of
  an F5 atom (`EntryF6PtrLow.globalOkD6`) at the final `genv` (`GInit6`), and an F5 atom's deep ids
  are deep ids of `genv` values (`atomDeep6`), so clause 3 bounds them.

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.ArgvSealedF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Global
open Equiv.Corr (lower)
open Equiv.Fragment (InF6)
open Equiv.Bridge Equiv.Ops Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitF4
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Whole.RelF6 (ArgvAid)
open Equiv.Whole.AidsDeep (dvAidsDeep)
open Equiv.Whole.EntryF6Defs (GlobInitPtr6 GInit6 iniOf6)
open Equiv.Whole.EntryF6PtrLeaves (topRet_ret_inv topRet_bind_inv topRet_eou_inv topRet_gread_inv
  topRet_lread_none lookup_empty_none)
open Vellvm.Semantics.MemoryBytes (memory_byte poison_memory_byte)

set_option autoImplicit false

/-! ## The deep ids of an F5 atom's value -/

mutual
/-- **The deep ids of an F5 atom's value are deep ids of global values**: from a state with no
locals, every `dvAidsDeep` id of the value of an F5 atom (`null`, `@h`, literals, aggregates of
these) has `S` if every deep id of every `genv` value has `S`. `EntryF6PtrLeaves.atomLeaf6`'s walk,
at deep ids. -/
theorem atomDeep6 {S : N → Prop} {gl : List global_id} {genv : global_env}
    (hglob : ∀ h v, Maps.lookup h genv = some v → ∀ k ∈ dvAidsDeep v, S k)
    (dt : dtyp) (e : exp dtyp) (ha : Equiv.Corr.atomD5 gl e = true) (s s' : FusedS) (v : dvalue)
    (hl : ∀ x, Maps.lookup x s.2.1.1.stack_vars = none) (hs : s.2.2 = genv)
    (hev : TopRet (Vellvm.Semantics.Denotation.denote_exp (some dt) e) s s' v) :
    s' = s ∧ ∀ k ∈ dvAidsDeep v, S k := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      simp only [Vellvm.Semantics.Denotation.denote_exp, Vellvm.Semantics.Denotation.lookup_id] at hev
      obtain ⟨rfl, hlk⟩ := topRet_gread_inv hev
      exact ⟨rfl, hglob g v (hs ▸ hlk)⟩
    | ID_Local x =>
      simp only [Vellvm.Semantics.Denotation.denote_exp, Vellvm.Semantics.Denotation.lookup_id] at hev
      exact (topRet_lread_none hev (hl x)).elim
  | EXP_Integer n =>
    simp only [Vellvm.Semantics.Denotation.denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, by rw [int_lit_deep _ _ _ hr]; simp⟩
  | EXP_Float f =>
    simp only [Vellvm.Semantics.Denotation.denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, by rw [float_lit_deep _ _ _ hr]; simp⟩
  | EXP_Bool b =>
    cases b <;> simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq] at hev <;>
      obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev <;> exact ⟨rfl, by simp [dvAidsDeep]⟩
  | EXP_Null =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by rw [null_deep]; simp⟩
  | EXP_Zero_initializer =>
    simp only [Vellvm.Semantics.Denotation.denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, by rw [Equiv.Whole.AidsDeep.deep_default _ _ hr]; simp⟩
  | EXP_Undef =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by rw [Equiv.Whole.AidsDeep.deep_poison]; simp⟩
  | EXP_Poison =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by rw [Equiv.Whole.AidsDeep.deep_poison]; simp⟩
  | EXP_Struct es =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomDeep6L hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    refine ⟨rfl, fun k hk => ?_⟩
    obtain ⟨w, hw, hk⟩ := Equiv.Whole.AidsDeep.deep_canon hk
    exact hvs w hw k hk
  | EXP_Array es =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomDeep6L hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    refine ⟨rfl, fun k hk => ?_⟩
    obtain ⟨w, hw, hk⟩ := Equiv.Whole.AidsDeep.deep_canon hk
    exact hvs w hw k hk
  | EXP_Vector es =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomDeep6L hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    refine ⟨rfl, fun k hk => ?_⟩
    obtain ⟨w, hw, hk⟩ := Equiv.Whole.AidsDeep.deep_canon hk
    exact hvs w hw k hk
  | EXP_Cstring es =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomDeep6L hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    refine ⟨rfl, fun k hk => ?_⟩
    simp only [dvAidsDeep] at hk
    obtain ⟨w, hw, hk⟩ := Equiv.Whole.AidsDeep.mem_dvAidsDeepL_iff.1 hk
    exact hvs w hw k hk
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at ha
/-- `atomDeep6` over a list. -/
theorem atomDeep6L {S : N → Prop} {gl : List global_id} {genv : global_env}
    (hglob : ∀ h v, Maps.lookup h genv = some v → ∀ k ∈ dvAidsDeep v, S k)
    (es : List (dtyp × exp dtyp)) (ha : Equiv.Corr.atomD5L gl es = true) (s s' : FusedS) (vs : List dvalue)
    (hl : ∀ x, Maps.lookup x s.2.1.1.stack_vars = none) (hs : s.2.2 = genv)
    (hev : TopRet (Vellvm.Utils.ListUtil.map_monad
      (fun te => Vellvm.Semantics.Denotation.denote_exp (some te.1) te.2) es) s s' vs) :
    s' = s ∧ ∀ v ∈ vs, ∀ k ∈ dvAidsDeep v, S k := by
  match es, ha with
  | [], _ =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by simp⟩
  | (t, e) :: es, ha =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at ha
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s1, a, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, ha1⟩ := atomDeep6 hglob t e ha.1.2 s s1 a hl hs h1
    obtain ⟨s2, as, h3, h4⟩ := topRet_bind_inv h2
    obtain ⟨rfl, has⟩ := atomDeep6L hglob es ha.2 s1 s2 as hl hs h3
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h4
    refine ⟨rfl, fun w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ha1
    · exact has w hw
end

/-! ## The memory invariant, with a bound on the ids -/

/-- **`OwnClean` with a bound `S`**: every byte has an owner, and every id carried by a byte whose
owner is not `argv`'s has `S`. (`OwnClean` is the case `S := False`.) -/
def OwnCleanS (S : N → Prop) (M : @memory ParamsV) : Prop :=
  ∀ (z : Z) (b : memory_byte × Option N), read_byte_raw_mem M z = some b →
    ∃ w, b.2 = some w ∧ (¬ ArgvAid w → ∀ k ∈ Equiv.Whole.GlueF4.mbAids b.1, S k)

theorem ownCleanS_a4 (S : N → Prop) : OwnCleanS S (memV MemInvVOnlyExamples.a4) := by
  intro z b h
  obtain ⟨w, hw, ha⟩ := Examples.a4_read h
  exact ⟨w, hw, fun hn => absurd ha hn⟩

/-- Allocations write owned poison bytes. -/
theorem ownCleanS_allocStacks (S : N → Prop) : ∀ (ys : List AllocE) (s : VState),
    OwnCleanS S (memV s) → OwnCleanS S (memV (s.allocStacks ys))
  | [], _, h => h
  | x :: ys, s, h => by
    unfold Equiv.Bridge.VState.allocStacks
    refine ownCleanS_allocStacks S ys _ ?_
    intro z b hb
    rcases read_allocStack_poison s x z with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e] at hb; cases hb; exact ⟨x.1, rfl, fun _ k hk => by rw [mbAids_poison] at hk; cases hk⟩
    · rw [e] at hb; exact h z b hb

/-- A store's value serialises to bytes whose ids have `S`. -/
def IniCleanS (S : N → Prop) (w : dtyp × (Z × N) × dvalue) : Prop :=
  ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes w.1 w.2.2 none = .raise_ret bs →
    ∀ mb ∈ bs, ∀ k ∈ Equiv.Whole.GlueF4.mbAids mb, S k

/-- A value whose deep ids have `S` serialises to bytes whose ids have `S` (`ser_aidsDeep`). -/
theorem iniCleanS_of_deep {S : N → Prop} {w : dtyp × (Z × N) × dvalue}
    (h : ∀ k ∈ dvAidsDeep w.2.2, S k) : IniCleanS S w :=
  fun _ hbs mb hmb k hk => h k (Equiv.Whole.F6MemTyping.ser_aidsDeep hbs mb hmb k hk)

/-- Stores of `IniCleanS` values keep `OwnCleanS`. -/
theorem ownCleanS_stores {S : N → Prop} {σ σ' : VState} {ws : List (dtyp × (Z × N) × dvalue)}
    (h : MainEntryF4.VStores σ ws σ') (hw : ∀ w ∈ ws, IniCleanS S w) :
    OwnCleanS S (memV σ) → OwnCleanS S (memV σ') := by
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

/-! ## `EntrySealed` for every `InF6` program -/

/-- **`EntrySealed` at every `VPre` state of an `InF6` program**, under the initialisers'
`GInit6` (`GlobInitPtr6`). Pointer-typed globals
(`@p = global ptr @g`, `null`) are allowed (module docstring). -/
theorem entrySealed_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p))
    {s0 : FusedS} (hV : VPre (lower p) s0) : EntrySealed s0 := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1' h1
  have hok := Equiv.Whole.EntryF6PtrLow.globalOkD6 p hp
  obtain ⟨sA, ys, ws, s', hr, hva, htr, -, hvs, hst, hs2, hAI, -, -, hgi6⟩ :=
    Equiv.Whole.EntryF6PtrA.build_env_split6 (lower p) (Equiv.Whole.BaFX.mcfg_ba_F6 p hp) s1'
      (Equiv.Whole.EntryF6.nodup_of_F6 hp) (Equiv.Whole.EntryF6PtrLeaves.alias_of_F6 hp)
      (fun g hg => Equiv.Whole.EntryF6PtrA.dtyp_eqb_void_of_memTyD6 (hok g hg).2) hgi hA
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  have hspec := VAllocs.spec hva
  have hprov : s1'.1.state_provenance.toNat = 2 := by rw [h4]; exact Examples.a4_prov
  -- the bound every id meets
  let S : N → Prop := fun k => ¬ ArgvAid k ∧ k.toNat ≤ s'.1.state_provenance.toNat
  -- clause 3: `genv`, a slot of `build_global_environment`
  have hG : ∀ (g : raw_id) (v : dvalue), Maps.lookup g s'.2.2 = some v → ∀ k ∈ dvAidsDeep v, S k := by
    intro g v hg k hk
    obtain ⟨hT1, hT2, -, -⟩ := hAI.2.2
    have hgL : g ∈ (declTab ((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype) ++
        globTab (lower p).m_globals).map Prod.fst := by
      refine Classical.byContradiction fun hn => ?_
      rw [hT2 g hn] at hg; cases hg
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hgL
    obtain ⟨addr, aid, hl, -, -, hb, -⟩ := hT1 q hq
    rw [hl] at hg; cases hg
    have e : k = aid := by simpa [dvAidsDeep, VPtr.aid?] using hk
    subst e
    refine ⟨fun hA2 => ?_, hb⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hi' : i < ys.length := htr.1 ▸ hi
    obtain ⟨e1, -⟩ := htr.2 _ (mem_zip_getElem _ _ i hi hi')
    rw [← hs2, hl] at e1
    have e2 := (Prod.mk.inj (vptr_inj e1)).2
    simp only [Option.some.injEq, List.cons.injEq, and_true] at e2
    have hf := (hspec.1 _ (List.getElem_mem hi')).1
    rw [hprov, ← e2] at hf
    rcases hA2 with rfl | rfl <;> exact absurd hf (by decide)
  -- clause 2: the stored initialisers
  have hOA : OwnCleanS S (memV sA.1) := by
    have e : memV sA.1 = memV (Equiv.Bridge.VState.allocStacks s1'.1 ys) :=
      congrArg Memory_stack_memory hspec.2.2.2.2.2
    rw [e]; exact ownCleanS_allocStacks S ys _ (h4 ▸ ownCleanS_a4 S)
  have hws : ∀ w ∈ ws, IniCleanS S w := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hi' : i < (lower p).m_globals.length := hst.1 ▸ hi
    have hg := List.getElem_mem hi'
    obtain ⟨-, -, e3⟩ := hst.2 _ (mem_zip_getElem _ _ i hi' hi)
    refine iniCleanS_of_deep ?_
    rw [e3]
    obtain ⟨e, he, hrun, -, -⟩ := hgi6 _ hg
    let s : FusedS := (s'.1, ((Build_stack_frame Maps.empty none none, []), s'.2.2))
    exact (atomDeep6 hG _ e ((hok _ hg).1 e he) s s _ (fun x => lookup_empty_none x) rfl
      (hrun s rfl)).2
  have hO := ownCleanS_stores hvs hws hOA
  refine ⟨fun z b hb => ?_, fun z mb w hb hn k hk => ?_, hG⟩
  · obtain ⟨w, hw, -⟩ := hO z b hb; exact ⟨w, hw⟩
  · obtain ⟨w', hw', hcl⟩ := hO z _ hb
    cases hw'
    exact hcl hn k hk

/-- **`EntrySealedP` for every `InF6` program** under `GlobInitPtr6 (lower p)`: the discharge of
`argvSealed_entry`'s premise without `NoPtrGlob6`. -/
theorem entrySealedP_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p)) :
    EntrySealedP p :=
  fun _ hV => entrySealed_of_F6 hp hgi hV

end Equiv.Whole.ArgvSealedF6
