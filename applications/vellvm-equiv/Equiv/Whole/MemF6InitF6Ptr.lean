import Equiv.Whole.MemF6InitF6
import Equiv.Whole.EntryF6PtrLow

/-!
# the entry lock at pointer-typed globals

`MemF6InitF6`'s entry locks take `hini : ∀ g ∈ q.m_globals, LeafP PtrOk (GInitF4.iniOf g).1`, which
holds under `ModF4` (no pointer leaf). An F6 program may have pointer-typed globals (`@p = global
ptr @g`, `@q = global ptr null`). Their initialisers' pointer leaves are `EntryF6Ptr.InitPtr6`: a
global's address, or `null` (`(0, some [])`). `PtrOk` excludes `null`'s empty provenance, so
the `PtrOk` form of `hini` is false at a `null` initialiser (`MemF6InitF6PtrExamples`). This file
leaves `PtrOk`, `ptrBytesFrag_of_P` and `PtrBytesFrag` unchanged and adds:

* `PtrOkN`: `PtrOk` or `null`;
* `ptrOkN_of_initPtr6`: an `InitPtr6` leaf is `PtrOkN` (a global's pointer is `genv`'s
  `vptr (a, some [aid])`, `VSplitG6.glob`);
* `hini6`: Vellvm's run to `@main` for an `InF6` program under `GlobInitPtr6` (`vpre_split6'`) stores
  values whose pointer leaves are `PtrOkN` (`EntryF6PtrLeaves.atomLeaf6`, at `iniOf6`);
* `ptrBytesP_F6`: every Vellvm pointer byte at `s0` is `PtrOkN`, so `PtrBytesOk` (`ptrBytesOk_of_PN`);
* `NullBytesFrag`: `PtrBytesFrag` restricted to Vellvm's `null` bytes, and `ptrBytesFrag_of_PN`:
  `PtrBytesFrag` from `PtrBytesP PtrOkN` and `NullBytesFrag`. `NullBytesFrag` does not follow from
  `MemRel`: `PtrRel.noprovNil` relates `(0, some [])` to LLVM2Lean's `.bits`, and `PtrBytesFrag`
  quantifies over the byte's owner (the pointer global's own mapped block), not its pointee. It is
  the LLVM2Lean fact that `initGlobal` at `.ptr (.val Ptr.null)` writes `Ptr.null`'s fragments
  (`encodeInit_ptr_val`), discharged where the entry memory is assembled.
-/

namespace Equiv.Whole.MemF6InitF6Ptr

open Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.MemoryBytes Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Handlers.Stack
open Equiv.Bridge Equiv.Ops
open Equiv.Whole.PtrBytesInitF6 Equiv.Whole.MemF6InitF6
open Equiv.Whole.EntryF6Defs Equiv.Whole.EntryF6Ptr
open Equiv.Corr (lower)
open Equiv.Fragment (InF6)
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open LLVM2Lean.IR (Mem Byte)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option autoImplicit false

/-- **The pointers an F6 entry memory holds**: `PtrOk`, or `null` (`(0, some [])`, a `null` or
`zeroinitializer` pointer initialiser). -/
def PtrOkN (p : VPtr) : Prop := PtrOk p ∨ p = (Z.ofInt 0, some [])

theorem ptrOkN_range {p : VPtr} (h : PtrOkN p) : InRange64 p ∧ p.2 ≠ none := by
  rcases h with ⟨h1, h2, -⟩ | rfl
  · exact ⟨h1, h2⟩
  · exact ⟨⟨by decide, by decide⟩, by simp⟩

/-- **An initialiser's pointer leaf is `PtrOkN`**: `null`, or the pointer `genv` binds to a global,
which is `vptr (a, some [aid])` (`VSplitG6.glob`), so its provenance is not empty. -/
theorem ptrOkN_of_initPtr6 {q : mcfg dtyp} {σs : VState} {s0 : FusedS} {sD sA : VState}
    {ysD ysG : List AllocE} {ws : List (dtyp × (Z × N) × dvalue)}
    (hS : EntryF6PtrA.VSplitG6 q σs s0 sD sA ysD ysG ws) {a : VPtr}
    (h : InitPtr6 q s0.2.2 a) : PtrOkN a := by
  obtain ⟨hr, hn, rfl | ⟨g, hg, hl⟩⟩ := h
  · exact .inr rfl
  · refine .inl ⟨hr, hn, ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨y, -, hy, -, -⟩ := hS.glob j hj
    rw [hy] at hl
    cases MemInvInitF4.vptr_inj hl
    simp

/-- **`hini` at F6** (per program): Vellvm's run to `@main` is `VSplit6`'s, and every stored
initialiser's pointer leaves are `PtrOkN`. -/
theorem hini6 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p))
    {s0 : FusedS} (hV : MemInvInitF4.VPre (lower p) s0) :
    ∃ sD sA ysD ysG ws, EntryF6PtrA.VSplit6 (lower p) s0 sD sA ysD ysG ws ∧
      ∀ w ∈ ws, LeafP PtrOkN w.2.2 := by
  have hok := EntryF6PtrLow.globalOkD6 p hp
  have hal := EntryF6PtrLeaves.alias_of_F6 hp
  have hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => EntryF6PtrA.dtyp_eqb_void_of_memTyD6 (hok g hg).2
  have hba := Equiv.Whole.BaFX.mcfg_ba_F6 p hp
  obtain ⟨sD, sA, ysD, ysG, ws, hS⟩ := EntryF6PtrA.vpre_split6'
    (Equiv.Whole.EntryF6.nodup_of_F6 hp) hal hv hgi hba hV
  refine ⟨sD, sA, ysD, ysG, ws, hS, ?_⟩
  have hlo : MemInvInitF4.GlobalsLow (lower p) s0.2.2 := by
    by_cases hne : (lower p).m_globals = []
    · intro g hg; rw [hne] at hg; cases hg
    · exact EntryF6PtrLow.globalsLow_of_small6 (Equiv.Whole.EntryF6.nodup_of_F6 hp) hal hv hgi hba hV
        (EntryF6PtrLow.globalsSmall_of_F6 hp hne)
  have hglob : ∀ h, ((lower p).m_globals.map (·.g_ident)).contains h = true → ∀ v,
      Maps.lookup h s0.2.2 = some v → LeafP (InitPtr6 (lower p) s0.2.2) v := by
    intro h hc v hv'
    obtain ⟨g, hg, rfl⟩ : ∃ g ∈ (lower p).m_globals, g.g_ident = h := by
      simpa using hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨y, -, hy, -, hpos⟩ := hS.glob j hj
    rw [hy] at hv'
    cases hv'
    have hb := hlo _ (List.getElem_mem hj) _ _ hy
    simp only [LeafP, BaseP]
    refine ⟨⟨Int.le_of_lt hpos, ?_⟩, by simp, .inr ⟨_, List.getElem_mem hj, hy⟩⟩
    show y.2.1.toInt < 2 ^ 64
    omega
  intro w hw
  have hw' := hw
  rw [hS.ws_eq] at hw'
  obtain ⟨gy, hgy, rfl⟩ := List.mem_map.1 hw'
  have hg := (List.of_mem_zip hgy).1
  obtain ⟨e, he, hr, -, -⟩ := hS.ginit gy.1 hg
  let s : FusedS := (s0.1, ((Build_stack_frame Maps.empty none none, []), s0.2.2))
  have hl := (EntryF6PtrLeaves.atomLeaf6 (EntryF6PtrLeaves.initPtr6_null _ _) hglob gy.1.g_typ e
    ((hok _ hg).1 e he) s s _ (fun x => EntryF6PtrLeaves.lookup_empty_none x) rfl (hr s rfl)).2
  exact leafP_mono (fun a ha => ptrOkN_of_initPtr6 hS.toVSplitG6 ha) _ hl

/-- `argv`'s string pointer is `PtrOkN`. -/
theorem ptrOkN_argv : PtrOkN (Z.ofInt 16, some [N.ofNat 2]) := .inl ptrOk_argv

/-- **Every Vellvm pointer byte at an F6 `@main` entry is `PtrOkN`** (`hini6` along `VSplit6`). -/
theorem ptrBytesP_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p))
    {s0 : FusedS} (hV : MemInvInitF4.VPre (lower p) s0) : PtrBytesP PtrOkN (memV s0.1) := by
  obtain ⟨sD, sA, ysD, ysG, ws, hS, hini⟩ := hini6 hp hgi hV
  exact ptrBytesP_stores hS.stores hini
    (ptrBytesP_vallocs hS.allocsG (ptrBytesP_vallocs hS.allocsD (ptrBytesP_a4 ptrOkN_argv)))

/-- **`PtrBytesOk` from `PtrBytesP PtrOkN`**: `null` is in range with a provenance. -/
theorem ptrBytesOk_of_PN (μ : MemMap) {s : VState} (h : PtrBytesP PtrOkN (memV s)) :
    PtrBytesOk μ s :=
  ptrBytesOk_of_P (fun _ hp => ptrOkN_range hp) μ h

/-- **`PtrBytesFrag` at Vellvm's `null` bytes**: a `null` pointer byte owned by a mapped allocation at
an alive block faces an LLVM2Lean fragment. -/
def NullBytesFrag (μ : MemMap) (s : VState) (m : Mem) : Prop :=
  ∀ x i aid b base k,
    read_byte_raw_mem (memV s) x = some (.BYTE_Pointer (Z.ofInt 0, some []) i, some aid) →
    μ.ι.blockOf aid = some (b, base) → m.meta? b = some k → k.live = .alive →
    ∃ q j as, m.byteAt b (x.toInt - base.toInt).toNat = .frag q j as

/-- `PtrBytesFrag` gives `NullBytesFrag` (its restriction). -/
theorem NullBytesFrag.of_ptrBytesFrag {μ : MemMap} {s : VState} {m : Mem} (h : PtrBytesFrag μ s m) :
    NullBytesFrag μ s m :=
  fun x i aid b base k hr hb hk hal => h x _ i aid b base k hr hb hk hal

/-- **`PtrBytesFrag` from `PtrBytesP PtrOkN`**: `ptrBytesFrag_of_P` at the `PtrOk` bytes, and
`NullBytesFrag` at the `null` ones. -/
theorem ptrBytesFrag_of_PN {μ : MemMap} {s : VState} {m : Mem} (hmem : MemRel μ s m)
    (hP : PtrBytesP PtrOkN (memV s))
    (hnf : ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → m.meta? b = some k → k.kind ≠ .func)
    (hnull : NullBytesFrag μ s m) :
    PtrBytesFrag μ s m := by
  intro x p i aid b base k hr hb hk hal
  rcases hP x p i _ hr with hok | rfl
  · obtain ⟨aid0, b0, base0, k0, e0, hb0, hk0, -, -, hcell, -, -⟩ :=
      hmem.bytesV' _ _ _ hr (VOnly.not_mapped hb)
    cases e0
    rw [hb] at hb0; cases hb0
    rw [hk] at hk0; cases hk0
    have hcell := hcell hal
    split at hcell
    · generalize m.byteAt b (x.toInt - base.toInt).toNat = y at hcell ⊢
      rcases hcell with h | ⟨-, -, h, -⟩
      · cases h with
        | frag _ q _ _ _ => exact ⟨_, _, _, rfl⟩
        | noprov _ a res sole _ _ hp =>
          obtain ⟨-, h1, h2⟩ := hok
          cases hp
          · exact absurd rfl h2
          · exact absurd rfl h1
      · generalize hy : (Byte.poison : Byte) = y' at h
        cases h with
        | noprov _ a res sole _ _ _ =>
          simp only [Byte.poison, Byte.bits.injEq] at hy
          exact absurd hy.2 (by decide)
        | _ => cases hy
    · exact absurd hcell (hnf _ _ _ _ hb hk)
  · exact hnull x i aid b base k hr hb hk hal

end Equiv.Whole.MemF6InitF6Ptr
