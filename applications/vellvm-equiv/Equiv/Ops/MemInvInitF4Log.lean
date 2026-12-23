import Equiv.Ops.MemInvInitF4Low
import Equiv.Sim.InstrF3
import Equiv.Whole.RunHypF3

/-!
# The globals' entries of the Bad log at `@main`'s entry

`RunF3On4`'s Bad log is overlaid with the globals: each
global's Vellvm allocation `aid` is logged with its address, `Store_size g_typ` and
`declAlign g_typ []` (Vellvm's `allocate_global` is `alloca (g_typ g) 1 none`, so the alignment is
the preferred one even with an `align` annotation). The log matches LLVM2Lean's memory at the entry
when, for each global, the pointer bound in Vellvm's global environment names an allocation that
`μ` maps to a block of that size, whose alignment is a multiple of every divisor of `declAlign`.

* **`GlobalsLog μ q genv mem`**: that statement, keyed by the global's pointer in `genv`
  (`pv.1` is the block's base in `μ`).
* **`globalsLog_of_blk`**: `GlobalsBlk` (what `post_init` exposes: block `i + 1`, `μ.size` the store
  size, alignment `Global.blockAlign`) gives `GlobalsLog`, when no global has an `align` annotation
  (`hna`; F4 excludes `align` on globals by `FragX.globalOk`'s clause
  `g_annotations.all globalAnnOk`, `FragmentX.lean:769`, D-0002). The alignment step: under
  `GlobalRel` (an initialiser, not `odr`), `blockAlign = t.globalAlign`, which is `t.prefAlign` or
  16 when `t.prefAlign < 16`; Vellvm's preferred alignment is `t.abiAlign` (`LayoutMemTy.LayEq`), a
  power of two dividing both (`InstrF3.abiAlign_dvd_prefAlign`, `abiAlign_pow2`).
* **`memInv_init_F4_main0_log`**, **`memInv_init_F4_argc_log`**: `memInv_init_F4_main0'`/`_argc'`
  (premise `globalsSmall q`) with `GlobalsLog μ0 q s0.2.2 sL.mem` and `GlobalsAidInj q s0.2.2` as
  extra conjuncts, at the same `μ0`.
* **`globalsAidInj_of_blk`**: `GlobalsBlk` gives `GlobalsAidInj`: two globals whose `genv` pointers
  carry the same aid have the same index (the aid's block is `i + 1` for global `i`). So `GlobalsLog`
  holds for every global aid of the Bad log, not only the first `findSome?` hit.

With an `align a` annotation, LLVM2Lean's block is `max a abiAlign`-aligned, a multiple of
`abiAlign` only if `a` is a power of two; `ModF4` does not record that, so `hna` is a premise.
Rule 6 is in `MemInvInitF4LogExamples`.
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

/-- **The globals' Bad-log entries match LLVM2Lean's memory** (module docstring). -/
def GlobalsLog (μ : MemMap) (q : mcfg dtyp) (genv : rmap dvalue) (mem : Mem) : Prop :=
  ∀ g ∈ q.m_globals, ∀ pv, RM.find g.g_ident genv = some (DVALUE_Base (DVALUE_Pointer pv)) →
    ∃ aid b k, VPtr.aid? pv = some aid ∧ μ.ι.blockOf aid = some (b, pv.1) ∧ mem.meta? b = some k ∧
      (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ).toNat = μ.size aid ∧
      (∀ al : Nat, al ∣ (Equiv.Whole.RunHypF3.declAlign g.g_typ []).toNat → al ∣ k.align) ∧
      k.size = μ.size aid

/-- **Vellvm's object of each global is exactly its store size, with no tail padding**:
`alloc_size_dtyp g_typ = Store_size_dtyp g_typ`. LLVM2Lean's block of
a global is `ty.allocSize` bytes (`MemInvInitF4.meta_glob`), Vellvm's allocation `Store_size`
bytes (`GlobalsBlk`); `LayoutMemTy.alloc_eq` makes Vellvm's `alloc_size_dtyp` LLVM2Lean's
`allocSize`, so this premise is what makes the two object sizes agree. It fails only for a
top-level vector whose byte size is not a power of two (`<3 x i32>`: store size 12, alloc size
16), which `FragX.padFree` excludes on the `Prog` side. -/
def GlobalsNoTail (q : mcfg dtyp) : Prop :=
  ∀ g ∈ q.m_globals,
    @Vellvm.Semantics.Interfaces.Sizeof.alloc_size_dtyp
      Vellvm.Semantics.Implementations.Sizeof.SizeofV g.g_typ =
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp g.g_typ

theorem abiAlign_le_prefAlign : (t : Ty) → t.abiAlign ≤ t.prefAlign
  | .arr n e => by
    have := abiAlign_le_prefAlign e
    simpa [Ty.prefAlign] using this
  | .struct p fs => by simp only [Ty.prefAlign]; exact Nat.le_max_right _ _
  | .void | .int _ | .byte _ | .fp _ | .ptr _ | .vec _ _ => by simp only [Ty.prefAlign]; exact Nat.le_refl _

/-- LLVM2Lean's alignment of a global with an initialiser and no `align` is a multiple of its
type's ABI alignment. -/
theorem abiAlign_dvd_globalAlign (t : Ty) : t.abiAlign ∣ t.globalAlign := by
  unfold Ty.globalAlign
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact Equiv.Sim.InstrF3.dvd_of_pow2_le (Equiv.Sim.InstrF3.abiAlign_pow2 t) ⟨4, rfl⟩
      (by have := abiAlign_le_prefAlign t; omega)
  · exact Equiv.Sim.InstrF3.abiAlign_dvd_prefAlign t

/-- **`GlobalsBlk` gives `GlobalsLog`** without `align` annotations (module docstring). -/
theorem globalsLog_of_blk {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    {μ : MemMap} {genv : rmap dvalue} {mem : Mem} (h : GlobalsBlk μ q m genv mem) :
    GlobalsLog μ q genv mem := by
  intro g hg pv hpv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
  have hgi : q.m_globals[i]? = some q.m_globals[i] := List.getElem?_eq_getElem hi
  obtain ⟨aid, base, k, gl, e, hb, hs, hgl, hk, ha, hks⟩ := h i _ hgi
  rw [e] at hpv; cases hpv
  have hr := forall2_getElem? hM.globals hgi hgl
  obtain ⟨-, -, -, -, -, ⟨-, c, -, hc, -⟩, -, hal, -, -, -, -, hodr⟩ := hr
  rw [hna _ hg] at hal
  obtain ⟨-, -, -, -, -, hgood, -⟩ := global_init hM μ.ι hgi hgl
  have hpref := hgood.2.1.2
  refine ⟨aid, i + 1, k, rfl, hb, hk, hs.symm, fun al hd => ?_,
    by rw [hks, hs, ← LayoutMemTy.alloc_eq hgood.2.1, hnt _ hg]⟩
  have hd' : al ∣ gl.ty.abiAlign := by
    rw [← hpref]; simpa [Equiv.Whole.RunHypF3.declAlign,
      Vellvm.Semantics.Attributes.explicit_alignment, Vellvm.Utils.ListUtil.find_option,
      Vellvm.Numeric.Rocqlib.option_map] using hd
  rw [ha]
  have hba : gl.blockAlign = gl.ty.globalAlign := by
    simp [Global.blockAlign, hal, hc, hodr]
  rw [hba]
  exact Nat.dvd_trans hd' (abiAlign_dvd_globalAlign _)

/-- **Distinct globals have distinct aids** at entry: two globals of `q` whose `genv` pointers carry
the same aid are the same global (same index). Read off `GlobalsBlk`: the aid's block is
`i + 1` for global `i`. With `GlobalsLog`, this gives the Bad-log entries for every global aid,
not only for the first `findSome?` hit. -/
def GlobalsAidInj (q : mcfg dtyp) (genv : rmap dvalue) : Prop :=
  ∀ (i j : Nat) (gi gj : global dtyp) (pi pj : VPtr) (aid : N),
    q.m_globals[i]? = some gi → q.m_globals[j]? = some gj →
    RM.find gi.g_ident genv = some (DVALUE_Base (DVALUE_Pointer pi)) →
    RM.find gj.g_ident genv = some (DVALUE_Base (DVALUE_Pointer pj)) →
    VPtr.aid? pi = some aid → VPtr.aid? pj = some aid → i = j

theorem globalsAidInj_of_blk {μ : MemMap} {q : mcfg dtyp} {m : Module} {genv : rmap dvalue}
    {mem : Mem} (h : GlobalsBlk μ q m genv mem) : GlobalsAidInj q genv := by
  intro i j gi gj pi pj aid hi hj ei ej ai aj
  obtain ⟨ai', bi, -, -, e1, b1, -⟩ := h i gi hi
  obtain ⟨aj', bj, -, -, e2, b2, -⟩ := h j gj hj
  rw [e1] at ei; cases ei
  rw [e2] at ej; cases ej
  simp [VPtr.aid?] at ai aj
  subst ai aj
  rw [b1] at b2
  cases b2
  rfl

/-- **`memInv_init_F4_main0'` with the globals' Bad-log entries** (module docstring). -/
theorem memInv_init_F4_main0_log {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hs : globalsSmall q = true)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLog μ0 q s0.2.2 sL.mem ∧
      GlobalsAidInj q s0.2.2 := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, hB⟩ :=
    memInv_init_F4_main0_blk hM hba hV (globalsLow_of_small hM hba hV hs) o sL hrun
  exact ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, globalsLog_of_blk hM hna hnt hB, globalsAidInj_of_blk hB⟩

/-- **`memInv_init_F4_argc'` with the globals' Bad-log entries** (module docstring). -/
theorem memInv_init_F4_argc_log {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hs : globalsSmall q = true)
    (hna : ∀ g ∈ q.m_globals,
      Vellvm.Utils.ListUtil.find_option Vellvm.Syntax.LLVMAst.ann_align g.g_annotations = none)
    (hnt : GlobalsNoTail q)
    (f : FnId) (file : String) (hfile : file = "todo") (o : Orc) (pl : Ptr) (sL : St)
    (hrun : (Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, sL)) :
    ∃ μ0, MemInv μ0 s0.1 sL.mem ∧ SizeBound μ0 sL.mem ∧ NoCopy sL.mem ∧
      PtrRel μ0.ι (Z.ofInt 8, some [N.ofNat 1]) (.val pl) ∧
      PtrFragCanon μ0 s0.1 sL.mem ∧ VAddrBound μ0 s0.1 sL.mem ∧ NoStack sL.mem ∧
      PadG μ0 sL.mem ∧ GlobalsRel μ0 q s0.2.2 sL ∧ GlobalsLog μ0 q s0.2.2 sL.mem ∧
      GlobalsAidInj q s0.2.2 := by
  obtain ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9, hB⟩ :=
    memInv_init_F4_argc_blk hM hba hV (globalsLow_of_small hM hba hV hs) f file hfile o pl sL hrun
  exact ⟨μ, h1, h2, h3, h4, h5, h6, h7, h8, h9, globalsLog_of_blk hM hna hnt hB, globalsAidInj_of_blk hB⟩

end Equiv.Ops.MemInvInitF4
