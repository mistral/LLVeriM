import Equiv.Whole.F6FullNoInbF6aRun
import Equiv.Whole.ArgvSealedF6Entry6
import Equiv.Whole.EntryF6PtrInit
import Equiv.Whole.F6MemTypingEntry
import Equiv.Whole.MemPtrsEntryF6

/-!
# The entry arm of `NoWildProv6`'s induction

`noWildProv6_entry_proof` proves
`F6FullNoInbF6aRun.noWildProv6_entry_stmt` (its text is unchanged): at `VMainEntry`'s initial
position of an F6a program, no local, memory byte or global carries a pointer with Vellvm's
wildcard provenance `none`. With it, `noWildProv6_reach6_of_entry` closes the `Reach6` induction.

The proof is `ArgvSealedF6.argvSealed_entry` at `ArgvSealedF6Entry6.entrySealed_of_F6`'s run, with
"the provenance is not `none`" in place of the allocation-id bounds:
* **globals**: every `genv` entry is a slot of `build_global_environment` (`Tab`), a pointer
  `(addr, some [aid])`;
* **memory before `@main`'s frame** (`MemNWB`): `build_main_args`' bytes carry only
  `(16, some [2])` (`MemPtrsEntryF6.a4Ok_read`), allocations write poison, and each global's store
  writes the serialisation of an F5 atom's value (`ser_ptrsDeep`), whose deep pointers are `null`
  (`(0, some [])`) or `genv` values (`atomNW6`);
* **`@main`'s frame**: the varargs block is fresh poison, its store writes `canonicalize_agg` of
  `@main`'s arguments `i32 1` and `argv`'s `(8, some [1])`, and the locals are those arguments.

`GlobInitPtr6 (lower p)` comes from `CorrWith` alone (`EntryF6PtrInit.globInitPtr6_of_corrWith`,
of which `EntryF6PtrInit.globInitPtr6_of_F6` is the `CorrP` form), so the arm takes
no premise beyond the statement's. The pins other than `PinF4` are unused (the statement has no
`RunHypF6`).

With the arm, `noWildProv6_reach6_proof` and `noInboundsWild_of_F6a_proof` close
`noWildProv6_reach6_stmt` and `noInboundsWild_of_F6a_stmt` (the assembly may restate them).

Standard axioms only; no `sorry`.
-/

namespace Equiv.Whole.F6FullNoInbF6a

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Global
open Equiv.Corr (CorrWith lower)
open Equiv.Fragment (InF6)
open Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitF4
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
open Equiv.Whole.EntryF6Defs (GlobInitPtr6 GInit6 iniOf6 ginit6_iniOf6)
open Equiv.Whole.EntryF6PtrLeaves (topRet_ret_inv topRet_bind_inv topRet_eou_inv topRet_gread_inv
  topRet_lread_none lookup_empty_none)
open Vellvm.Semantics.MemoryBytes (memory_byte poison_memory_byte)
open Equiv.Whole.MemPtrsF6Defs (mbPtrs)
open Equiv.Bridge (VPtr)

set_option autoImplicit false

/-! ## The deep pointers of an F5 atom's value at the entry -/

mutual
/-- **An F5 atom's value has no wildcard pointer** if no `genv` value has one: from a state with
no locals (`ArgvSealedF6.atomDeep6`'s walk, at deep pointers). -/
theorem atomNW6 {gl : List global_id} {genv : global_env}
    (hglob : ∀ h v, Maps.lookup h genv = some v → ∀ q ∈ dvPtrsDeep v, q.2 ≠ none)
    (dt : dtyp) (e : exp dtyp) (ha : Equiv.Corr.atomD5 gl e = true) (s s' : FusedS) (v : dvalue)
    (hl : ∀ x, Maps.lookup x s.2.1.1.stack_vars = none) (hs : s.2.2 = genv)
    (hev : TopRet (Vellvm.Semantics.Denotation.denote_exp (some dt) e) s s' v) :
    s' = s ∧ ∀ q ∈ dvPtrsDeep v, q.2 ≠ none := by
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
    exact ⟨rfl, by rw [ptrs_int _ _ _ hr]; simp⟩
  | EXP_Float f =>
    simp only [Vellvm.Semantics.Denotation.denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, by rw [ptrs_float _ _ _ hr]; simp⟩
  | EXP_Bool b =>
    cases b <;> simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq] at hev <;>
      obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev <;> exact ⟨rfl, by simp [dvPtrsDeep]⟩
  | EXP_Null =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, null_nw⟩
  | EXP_Zero_initializer =>
    simp only [Vellvm.Semantics.Denotation.denote_exp] at hev
    obtain ⟨hr, rfl⟩ := topRet_eou_inv hev
    exact ⟨rfl, ptrs_default _ _ hr⟩
  | EXP_Undef =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by rw [ptrs_poison]; simp⟩
  | EXP_Poison =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by rw [ptrs_poison]; simp⟩
  | EXP_Struct es =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomNW6L hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    refine ⟨rfl, fun q hq => ?_⟩
    obtain ⟨w, hw, hq⟩ := ptrs_canon hq
    exact hvs w hw q hq
  | EXP_Array es =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomNW6L hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    refine ⟨rfl, fun q hq => ?_⟩
    obtain ⟨w, hw, hq⟩ := ptrs_canon hq
    exact hvs w hw q hq
  | EXP_Vector es =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomNW6L hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    refine ⟨rfl, fun q hq => ?_⟩
    obtain ⟨w, hw, hq⟩ := ptrs_canon hq
    exact hvs w hw q hq
  | EXP_Cstring es =>
    simp only [Vellvm.Semantics.Denotation.denote_exp, ITree.pure_eq, ITree.bind_eq] at hev
    obtain ⟨s1, vs, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, hvs⟩ := atomNW6L hglob es (by simpa [Equiv.Corr.atomD5] using ha) s s1 vs hl hs h1
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h2
    refine ⟨rfl, fun q hq => ?_⟩
    simp only [dvPtrsDeep] at hq
    obtain ⟨w, hw, hq⟩ := mem_dvPtrsDeepL_iff.1 hq
    exact hvs w hw q hq
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at ha
/-- `atomNW6` over a list. -/
theorem atomNW6L {gl : List global_id} {genv : global_env}
    (hglob : ∀ h v, Maps.lookup h genv = some v → ∀ q ∈ dvPtrsDeep v, q.2 ≠ none)
    (es : List (dtyp × exp dtyp)) (ha : Equiv.Corr.atomD5L gl es = true) (s s' : FusedS) (vs : List dvalue)
    (hl : ∀ x, Maps.lookup x s.2.1.1.stack_vars = none) (hs : s.2.2 = genv)
    (hev : TopRet (Vellvm.Utils.ListUtil.map_monad
      (fun te => Vellvm.Semantics.Denotation.denote_exp (some te.1) te.2) es) s s' vs) :
    s' = s ∧ ∀ v ∈ vs, ∀ q ∈ dvPtrsDeep v, q.2 ≠ none := by
  match es, ha with
  | [], _ =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv hev
    exact ⟨rfl, by simp⟩
  | (t, e) :: es, ha =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at ha
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s1, a, h1, h2⟩ := topRet_bind_inv hev
    obtain ⟨rfl, ha1⟩ := atomNW6 hglob t e ha.1.2 s s1 a hl hs h1
    obtain ⟨s2, as, h3, h4⟩ := topRet_bind_inv h2
    obtain ⟨rfl, has⟩ := atomNW6L hglob es ha.2 s1 s2 as hl hs h3
    obtain ⟨rfl, rfl⟩ := topRet_ret_inv h4
    refine ⟨rfl, fun w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ha1
    · exact has w hw
end

/-! ## Memory before `@main`'s frame -/

/-- **No byte of `M` carries a wildcard pointer** (`MemNW`'s clause on a bare memory). -/
def MemNWB (M : @memory ParamsV) : Prop :=
  ∀ (z : Z) (b : memory_byte × Option N), read_byte_raw_mem M z = some b →
    ∀ q ∈ mbPtrs b.1, q.2 ≠ none

/-- `build_main_args`' bytes carry only `(16, some [2])`. -/
theorem memNWB_a4 : MemNWB (Equiv.Ops.memV Equiv.Ops.MemInvVOnlyExamples.a4) := by
  intro z b h q hq
  rw [(Equiv.Whole.MemPtrsEntryF6.a4Ok_read h).1 q hq]
  simp

/-- Allocations write poison bytes. -/
theorem memNWB_allocStacks : ∀ (ys : List Equiv.Ops.AllocE) (s : Equiv.Bridge.VState),
    MemNWB (Equiv.Ops.memV s) → MemNWB (Equiv.Ops.memV (s.allocStacks ys))
  | [], _, h => h
  | x :: ys, s, h => by
    unfold Equiv.Bridge.VState.allocStacks
    refine memNWB_allocStacks ys _ ?_
    intro z b hb
    rcases Equiv.Ops.read_allocStack_poison s x z with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e] at hb; cases hb; intro q hq; rw [mbPtrs_poison] at hq; cases hq
    · rw [e] at hb; exact h z b hb

/-- A value with no deep wildcard pointer serialises to bytes with no wildcard pointer. -/
theorem ser_nw {dt : dtyp} {v : dvalue} {bs : List memory_byte}
    (hv : ∀ q ∈ dvPtrsDeep v, q.2 ≠ none)
    (h : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes dt v none = .raise_ret bs) :
    ∀ mb ∈ bs, ∀ q ∈ mbPtrs mb, q.2 ≠ none :=
  fun mb hmb q hq => hv q (ser_ptrsDeep h mb hmb q hq)

/-- A store of a value with no deep wildcard pointer keeps `MemNWB`. -/
theorem memNWB_store {s s' : Equiv.Bridge.VState} {dt : dtyp} {a v : dvalue} {u : Unit}
    (h : Equiv.Ops.runMemE (handle_memoryM
      (Vellvm.Semantics.LLVMEvents.Store dt a v)) s = .raise_ret (s', u))
    (hv : ∀ q ∈ dvPtrsDeep v, q.2 ≠ none) (hM : MemNWB (Equiv.Ops.memV s)) :
    MemNWB (Equiv.Ops.memV s') := by
  obtain ⟨bs, hbs, hk⟩ := Equiv.Whole.RelF4.store_kept _ dt _ v h
  intro z b hb
  rcases hk z b hb with h1 | h1
  · exact hM z b h1
  · exact ser_nw hv hbs _ h1

/-- Stores of values with no deep wildcard pointer keep `MemNWB`. -/
theorem memNWB_stores {σ σ' : Equiv.Bridge.VState} {ws : List (dtyp × (Z × N) × dvalue)}
    (h : VStores σ ws σ') (hw : ∀ w ∈ ws, ∀ q ∈ dvPtrsDeep w.2.2, q.2 ≠ none) :
    MemNWB (Equiv.Ops.memV σ) → MemNWB (Equiv.Ops.memV σ') := by
  induction h with
  | nil => exact id
  | cons dt a aid v hrun _ ih =>
    intro hO
    exact ih (fun w hm => hw w (List.mem_cons_of_mem _ hm))
      (memNWB_store hrun (hw _ List.mem_cons_self) hO)

/-- **No wildcard pointer before `@main`'s frame**: at every `VPre` state of an `InF6` program
under `GlobInitPtr6`, no global's value and no memory byte carries a wildcard pointer
(`ArgvSealedF6Entry6.entrySealed_of_F6`'s run). -/
theorem entryNW_s0 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p))
    {s0 : FusedS} (hV : VPre (lower p) s0) :
    (∀ (g : raw_id) (v : dvalue), Maps.lookup g s0.2.2 = some v → ∀ q ∈ dvPtrsDeep v, q.2 ≠ none) ∧
      MemNWB (Equiv.Ops.memV s0.1) := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1' h1
  have hok := Equiv.Whole.EntryF6PtrLow.globalOkD6 p hp
  obtain ⟨sA, ys, ws, s', hr, hva, -, -, hvs, hst, -, hAI, -, -, hgi6⟩ :=
    Equiv.Whole.EntryF6PtrA.build_env_split6 (lower p) (Equiv.Whole.BaFX.mcfg_ba_F6 p hp) s1'
      (Equiv.Whole.EntryF6.nodup_of_F6 hp) (Equiv.Whole.EntryF6PtrLeaves.alias_of_F6 hp)
      (fun g hg => Equiv.Whole.EntryF6PtrA.dtyp_eqb_void_of_memTyD6 (hok g hg).2) hgi hA
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  have hspec := Equiv.Ops.VAllocs.spec hva
  -- globals: `genv`'s slots are `(addr, some [aid])`
  have hG : ∀ (g : raw_id) (v : dvalue), Maps.lookup g s'.2.2 = some v →
      ∀ q ∈ dvPtrsDeep v, q.2 ≠ none := by
    intro g v hg q hq
    obtain ⟨hT1, hT2, -, -⟩ := hAI.2.2
    have hgL : g ∈ (declTab ((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype) ++
        globTab (lower p).m_globals).map Prod.fst := by
      refine Classical.byContradiction fun hn => ?_
      rw [hT2 g hn] at hg; cases hg
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hgL
    obtain ⟨addr, aid, hl, -⟩ := hT1 r hr
    rw [hl] at hg; cases hg
    simp only [dvPtrsDeep, List.mem_singleton] at hq
    subst hq; simp
  -- memory: `build_main_args`, the allocations, the initialisers' stores
  have hOA : MemNWB (Equiv.Ops.memV sA.1) := by
    have e : Equiv.Ops.memV sA.1 = Equiv.Ops.memV (Equiv.Bridge.VState.allocStacks s1'.1 ys) :=
      congrArg Memory_stack_memory hspec.2.2.2.2.2
    rw [e]; exact memNWB_allocStacks ys _ (h4 ▸ memNWB_a4)
  have hws : ∀ w ∈ ws, ∀ q ∈ dvPtrsDeep w.2.2, q.2 ≠ none := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hi' : i < (lower p).m_globals.length := hst.1 ▸ hi
    have hg := List.getElem_mem hi'
    obtain ⟨-, -, e3⟩ := hst.2 _ (Equiv.Ops.MemInvInitF4.mem_zip_getElem _ _ i hi' hi)
    rw [e3]
    obtain ⟨e, he, hrun, -, -⟩ := hgi6 _ hg
    let s : FusedS := (s'.1, ((Build_stack_frame Maps.empty none none, []), s'.2.2))
    exact (atomNW6 hG _ e ((hok _ hg).1 e he) s s _ (fun x => lookup_empty_none x) rfl
      (hrun s rfl)).2
  exact ⟨hG, memNWB_stores hvs hws hOA⟩

/-! ## `@main`'s frame -/

/-- A looked-up local of a `foldr`-built environment is one of the bound values. -/
theorem lookup_foldr_mem : ∀ (L : List (raw_id × dvalue)) (y : raw_id) (v : dvalue),
    Maps.lookup y (List.foldr (fun (p : raw_id × dvalue) => Maps.add p.1 p.2)
      (Maps.empty : rmap dvalue) L) = some v → v ∈ L.map Prod.snd
  | [], y, v, h => by
    have h0 : Maps.lookup y (Maps.empty : rmap dvalue) = none := Std.TreeMap.getElem?_emptyc
    simp only [List.foldr_nil] at h
    rw [h0] at h; cases h
  | r :: L, y, v, h => by
    simp only [List.foldr_cons, Equiv.Sim.RMLaw.lookup_add] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_foldr_mem L y v h)

/-- `@main`'s arguments `i32 1` and `argv`'s `(8, some [1])` carry no wildcard pointer. -/
theorem mainArgs_nw : ∀ w ∈ Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1]),
    ∀ q ∈ dvPtrsDeep w.2, q.2 ≠ none := by
  intro w hw q hq
  simp only [Equiv.Sim.VInstr.mainArgs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · simp [dvPtrsDeep] at hq
  · simp only [dvPtrsDeep, List.mem_singleton] at hq
    subst hq; simp

/-- `@main`'s bound arguments are among `mainArgs`. -/
theorem combine_mainArgs_mem {A : Type} (l : List A) (P : Vellvm.Semantics.Interfaces.Pointer.ptr)
    {bs : List (A × (dtyp × dvalue))} {vs : List (dtyp × dvalue)}
    (h : Vellvm.Semantics.Denotation.combine_lists_varargs l (Equiv.Sim.VInstr.mainArgs P) =
      raise_ret (bs, vs)) :
    ∀ b ∈ bs, b.2 ∈ Equiv.Sim.VInstr.mainArgs P := by
  match l with
  | [] => cases h; simp
  | [_] => cases h; simp [Equiv.Sim.VInstr.mainArgs]
  | [_, _] => cases h; simp [Equiv.Sim.VInstr.mainArgs]
  | _ :: _ :: _ :: _ => cases h

/-- **The entry arm**: `NoWildProv6` at `VMainEntry`'s initial position of an F6a program. -/
theorem noWildProv6_entry_proof : noWildProv6_entry_stmt := by
  intro p ws m F fv a s0 x0 hc hp he _ _ _ h4
  obtain ⟨hV, -, -, rfl⟩ := h4
  obtain ⟨hG0, hM0⟩ := entryNW_s0 hp.1 (Equiv.Whole.EntryF6PtrInit.globInitPtr6_of_corrWith hp.1 hc) hV
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, -, -, -, -, hcomb, hA, hS, rfl⟩ := he
  refine ⟨?_, ?_, ?_⟩
  · -- locals: `@main`'s arguments
    intro fs hfs y v hv q hq
    simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, List.map_nil, List.mem_singleton] at hfs
    subst hfs
    have hm := lookup_foldr_mem _ y v hv
    simp only [List.map_map, List.mem_map, Function.comp_def] at hm
    obtain ⟨b, hb, rfl⟩ := hm
    exact mainArgs_nw _ (combine_mainArgs_mem _ _ hcomb b hb) q hq
  · -- memory: `s0`'s, the fresh varargs block's poison, the arguments' store
    intro z mb o hz
    have hnv : dtyp_eqb (DTYPE_Struct true (List.map Prod.fst vs)) (DTYPE_Base DTYPE_Void) = false := by
      cases vs <;> rfl
    obtain ⟨a', w, hv, hrd⟩ := Equiv.Whole.MemPtrsEntryF6.alloca_read _ 1 none hnv
      (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA)
    have hM1 : MemNWB (Equiv.Ops.memV σ1) := by
      intro z' b hb
      rcases hrd z' b hb with h0 | rfl
      · exact hM0 z' b h0
      · intro q hq; rw [mbPtrs_poison] at hq; cases hq
    have hvs : ∀ q ∈ dvPtrsDeep (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst vs))
        (List.map Prod.snd vs)), q.2 ≠ none := by
      intro q hq
      obtain ⟨u, hu, hq⟩ := ptrs_canon hq
      obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hu
      have hw'' : w' ∈ Equiv.Sim.VInstr.mainArgs (Z.ofInt 8, some [N.ofNat 1]) := by
        rcases Equiv.Whole.F6MemTyping.varargs_mainArgs _ _ hcomb with rfl | rfl | rfl
        · exact hw'
        · exact List.mem_of_mem_tail hw'
        · cases hw'
      exact mainArgs_nw w' hw'' q hq
    exact memNWB_store (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS) hvs hM1 z _ hz
  · -- globals: `s0`'s
    intro g v hv
    exact hG0 g v hv

/-! ## The assembled results -/

/-- **`NoWildProv6` along every F6a run** (`noWildProv6_reach6_stmt`): `noWildProv6_reach6_of_entry`
at the entry arm. -/
theorem noWildProv6_reach6_proof : noWildProv6_reach6_stmt :=
  noWildProv6_reach6_of_entry noWildProv6_entry_proof

/-- **`NoInboundsWild` for every F6a program** (`noInboundsWild_of_F6a_stmt`, G10's F6a discharge):
`noInboundsWild_of_F6a_of_entry` at the entry arm. -/
theorem noInboundsWild_of_F6a_proof : noInboundsWild_of_F6a_stmt :=
  noInboundsWild_of_F6a_of_entry noWildProv6_entry_proof

/-! ## Rule 6 -/

section Examples

/-- **Instance** (`MemNWB`, the memory clause's form before `@main`'s frame): it holds at
`build_main_args`' memory, whose pointer bytes are `argv`'s `(16, some [2])`. -/
theorem memNWB_inst : MemNWB (Equiv.Ops.memV Equiv.Ops.MemInvVOnlyExamples.a4) := memNWB_a4

/-- **Mutation** (`ser_nw`'s premise dropped): a wildcard pointer `(5, none)` serialises to bytes
carrying it, so a store of it would break `MemNWB`; `mainArgs_nw`'s `(8, some [1])` is the
instance. -/
theorem ser_nw_mut :
    ∃ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes DTYPE_Pointer
        (DVALUE_Base (DVALUE_Pointer (Z.ofInt 5, none))) none = .raise_ret bs ∧
      ∃ mb ∈ bs, ∃ q ∈ mbPtrs mb, q.2 = none := by
  obtain ⟨bs, hb, mb, hmb, hq⟩ := ser_ptr_some (Z.ofInt 5, none)
  exact ⟨bs, hb, mb, hmb, _, hq, rfl⟩

end Examples

end Equiv.Whole.F6FullNoInbF6a
