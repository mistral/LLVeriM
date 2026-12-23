import Equiv.Ops.MemInvInitF4Log
import Equiv.Corr.AlignF3

/-!
# Vellvm's globals are placed at their `declAlign`

`excused4_global` (`VAlignFails` at `@g`) needs the
base of each global's Vellvm allocation to be a multiple of the alignment the Bad log records,
`declAlign g_typ []`. Vellvm's `allocate_global` is `alloca (g_typ g) 1 none`, which places the block
at `next_key_with_alignment` of the type's preferred alignment, and `declAlign t []` is that
preferred alignment (no `explicit_alignment` in `[]`).

* **`GlobalsAligned q genv`**: for each global `g` of `q` whose name `genv` binds to a pointer `pv`,
  `declAlign g.g_typ []` is positive and divides `pv.1`. It mentions neither `μ` nor a memory. It is
  proved here only at the entry. To use it at a later position, the consumer needs the lemma that
  `genv` is constant along `VSteps4` (not proved here).
* **`globalsAligned_of_vpre`**: `VPre q s0` gives `GlobalsAligned q s0.2.2`. The proof reads the
  `Aligned` clause of `MainEntryF4.Tab` from `build_env_split`'s `AInv` at the end of
  `build_global_environment` (identified with `s0` by `TopRet_det`); positivity is
  `Corr.preferred_alignment_pos`. Premises are those of `vpre_split` (`ModF4`, `hba`); no `align`
  premise is needed, since Vellvm ignores a global's `align` here.

Rule 6 is in `MemInvInitF4AlignExamples`.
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

/-- **Vellvm's globals are `declAlign`-aligned** (module docstring). -/
def GlobalsAligned (q : mcfg dtyp) (genv : rmap dvalue) : Prop :=
  ∀ g ∈ q.m_globals, ∀ pv, RM.find g.g_ident genv = some (DVALUE_Base (DVALUE_Pointer pv)) →
    0 < (Equiv.Whole.RunHypF3.declAlign g.g_typ []).toNat ∧
    ((Equiv.Whole.RunHypF3.declAlign g.g_typ []).toNat : Int) ∣ pv.1.toInt

/-- `declAlign t []` is `t`'s preferred alignment. -/
theorem declAlign_nil (t : dtyp) : Equiv.Whole.RunHypF3.declAlign t [] =
    (Vellvm.Semantics.Interfaces.Sizeof.preferred_alignment
      (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment t)) := by
  simp [Equiv.Whole.RunHypF3.declAlign, Vellvm.Semantics.Attributes.explicit_alignment,
    Vellvm.Utils.ListUtil.find_option, Vellvm.Numeric.Rocqlib.option_map]

/-- `Tab`'s `Aligned` at a positive address is divisibility by `declAlign`. -/
theorem dvd_of_aligned {a : Z} {t : dtyp} (hp : 0 < a.toInt) (h : Aligned a t) :
    ((Equiv.Whole.RunHypF3.declAlign t []).toNat : Int) ∣ a.toInt := by
  unfold Aligned at h
  rw [declAlign_nil]
  have hpos := Equiv.Corr.preferred_alignment_pos t
  have hd := LLVM2Lean.IR.alignTo_dvd a.toInt.toNat _ hpos
  have h' : alignTo a.toInt.toNat
      (Vellvm.Semantics.Implementations.Sizeof.Dtyp_alignment t).preferred_alignment.toNat =
      a.toInt.toNat := h
  rw [h'] at hd
  have : (a.toInt.toNat : Int) = a.toInt := Int.toNat_of_nonneg (by omega)
  rw [← this]; exact Int.natCast_dvd_natCast.mpr hd

/-- **`VPre` gives `GlobalsAligned`** (module docstring). -/
theorem globalsAligned_of_vpre {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) :
    GlobalsAligned q s0.2.2 := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, -⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1' h1
  have hal : ∀ g ∈ q.m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => dtyp_eqb_void_of_ok (hM.ok g hg)
  obtain ⟨-, -, -, s', hr, -, -, -, -, -, -, hAI, -⟩ :=
    build_env_split q hba s1' hM.nodup hal hv GInitF4.iniOf (GInitF4.ginit_iniOf hM.globals hM.ok) hA
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  intro g hg pv hpv
  have hmem : (g.g_ident, g.g_typ) ∈
      declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals :=
    List.mem_append_right _ (List.mem_map_of_mem hg)
  obtain ⟨addr, aid, hl, hp, hali, -⟩ := hAI.2.2.1 _ hmem
  have e : pv = (addr, some [aid]) := vptr_inj (hpv.symm.trans hl)
  subst e
  exact ⟨by rw [declAlign_nil]; exact Equiv.Corr.preferred_alignment_pos _, dvd_of_aligned hp hali⟩

end Equiv.Ops.MemInvInitF4
