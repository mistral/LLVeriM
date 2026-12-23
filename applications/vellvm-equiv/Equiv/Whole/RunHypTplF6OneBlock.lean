import Equiv.Whole.RunHypTplF6AA
import Equiv.Whole.RunHypG7wLateF6
import Equiv.Whole.AAWitnessRetTplSteps
import Equiv.Whole.UBFreeF4Converse4
import Equiv.Whole.GlueF4
import Equiv.Ops.MemInvInitF4V
import Equiv.Ops.MemInvInitF4Pin
import Equiv.Ops.GInitF4

/-!
# The one-block template pieces

The per-program pieces that `AAIcmpNullTplF6` (`inw_*`), `AAHeapGapRunHyp` (`hg_*`) and
`AALinksF0FreeRelocRun` (`zr_*`) each proved line for line are stated once for any program `p`
whose lowered module has one definition `@main`, no global and no block address, and whose layout
is one block ending in `ret`:

* `intrUnbound_of_static`: `IntrUnbound` at every `VPre` state, from Vellvm's real entry
  (`interpreter_main_entry_F4_pre`, as `PrefixLockLegEntry.intrUnbound_of_vpre`, from `ModF4` rather
  than `InF4`);
* `unbound_of_decl_names`: every listed intrinsic declaration is unbound at every reached position
  (`RunHypTplF6AA.unbound_of_reach6`);
* `keysBelow_entry`: at `@main`'s entry (no argument), Vellvm's keys are below `lowBound + 13`
  (`keysBelow_of_vpre`, then `F6Mutations.keysBelow_va`);
* `tplJump_of_ret`: a one-block layout ending in `ret` never jumps, so `TplJump` holds for any table;
* the two-`malloc(8)` table `NJ2` (keys below `lowBound + 13 + 16 k` at `k ≤ 1`) when the block starts
  with `malloc(8)`: `tplInstrN_malloc8` and `tplLib_malloc8`.

The per-program theorems keep their names and statements and become one-line instances.
No `sorry`, no `native_decide`. Standard axioms only.
-/

namespace Equiv.Whole.RunHypTplF6OneBlock
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations Equiv.Whole.RunHypTplF6
open Equiv.Whole.RunHypG7wLateF6 (TplInstrN)
open Equiv.Whole.AAWitnessRetTplSteps (keysBelow_malloc8)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

variable {p : Equiv.Fragment.Prog}

/-! ## The intrinsics stay unbound -/

/-- **`IntrUnbound` at every `VPre` state** of a program with one definition `@main`, no global and
no block address (as `PrefixLockLegEntry.intrUnbound_of_vpre`, from `ModF4` rather than `InF4`). -/
theorem intrUnbound_of_static {m : LLVM2Lean.IR.Module} {df : definition dtyp (cfg dtyp)}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m)
    (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hglob : (lower p).m_globals = []) (hdefs : (lower p).m_definitions = [df])
    (hmain : dc_name (df_prototype df) = Name (string.ofString "main"))
    {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (lower p) s0) :
    Equiv.Whole.UBFreeF4Converse4.IntrUnbound (lower p) s0.2.2 := by
  obtain ⟨F', fv', s0', -, -, -, -, -, hV', -, -, -, hIU, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] [])
      (lower p) df rfl hba hM.nodup hni
      (by rw [hglob]; decide) (by rw [hglob]; decide) Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok)
      (by rw [hdefs]; exact List.mem_singleton_self _) hmain
  rw [← GlueF4.vpre_det hV' hV]
  exact hIU

/-- **Every listed declaration is unbound** at every reached position, when all declarations are
intrinsics and `IntrUnbound` holds at every `VPre` state. -/
theorem unbound_of_decl_names {ns : List raw_id}
    (hIU : ∀ s0, Equiv.Ops.MemInvInitF4.VPre (lower p) s0 →
      Equiv.Whole.UBFreeF4Converse4.IntrUnbound (lower p) s0.2.2)
    (hdecls : ∀ d ∈ (lower p).m_declarations,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true)
    (hnames : (lower p).m_declarations.map dc_name = ns)
    {F : FTab} {x : VPos} (hR : Reach6 p F x) {n : raw_id} (hn : n ∈ ns) :
    Maps.lookup n (globals x.st) = none := by
  rw [← hnames, List.mem_map] at hn
  obtain ⟨d, hd, rfl⟩ := hn
  exact RunHypTplF6AA.unbound_of_reach6 hIU hR hd (hdecls d hd)

/-! ## The entry -/

/-- **At `@main`'s entry**, for a `@main` with no argument and one definition, Vellvm's keys are
below `lowBound + 13`. -/
theorem keysBelow_entry {m : LLVM2Lean.IR.Module} {df : definition dtyp (cfg dtyp)}
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hdefs : (lower p).m_definitions = [df]) (hargs : df_args df = [])
    {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (he : VMainEntry (lower p) F fv a s0 x0) (hP : GlueF4.PinF4 (lower p) F s0 a) :
    Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x0.st.1)
      (Equiv.Ops.MemInvInitF4.lowBound (lower p) + 13) := by
  obtain ⟨df', b0, bs, vs, σ1, σ2, va, hdm, -, -, -, hcomb, hA, hS, rfl⟩ := he
  rw [hdefs] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm
  have ha' := hP.2.2.2
  subst ha'
  have e : combine_lists_varargs (df_args df') (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hK := Equiv.Ops.MemInvInitF4.keysBelow_of_vpre hM hba hP.1
  show Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV σ2) (Equiv.Ops.MemInvInitF4.lowBound (lower p) + 13)
  exact keysBelow_va (by
    show 1 ≤ Equiv.Ops.MemInvInitF4.lowBound (lower p)
    unfold Equiv.Ops.MemInvInitF4.lowBound; omega) _ hK hA hS

/-! ## The jump -/

/-- **A one-block layout ending in `ret` never jumps**: `TplJump` holds for any table. -/
theorem tplJump_of_ret (L : Layout p) (I : block dtyp → Nat → VPos → Prop) {b0 : block dtyp}
    (hbs : L.bs = [b0]) (hterm : ∃ iid t op md, b0.blk_term = ((iid, TERM_Ret (t, op)), md)) :
    TplJump L I := by
  intro F b k x tgt b' s' s'' hb _ _ _ _ _ _ ht _ _ _
  rw [hbs, List.mem_singleton] at hb; subst hb
  obtain ⟨iid, t, op, md, hret⟩ := hterm
  rw [hret] at ht
  exact (Equiv.Whole.RunHypF3Reach.ret_term_not_jump iid t op md _ _ tgt ht).elim

/-! ## The two-`malloc(8)` table -/

/-- **The table** of a block starting with two `malloc(8)`s: at `k ≤ 1`, Vellvm's keys are below
`lowBound q + 13 + 16 k`. -/
def NJ2 (q : mcfg dtyp) (_ : block dtyp) (k : Nat) (x : VPos) : Prop :=
  k ≤ 1 → Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV x.st.1) (Equiv.Ops.MemInvInitF4.lowBound q + 13 + 16 * k)

/-- The entry of `NJ2`: `keysBelow_entry` at `k = 0`. -/
theorem tplEntry_nj2 {m : LLVM2Lean.IR.Module} (L : Layout p)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hargs : df_args L.df = []) : TplEntry L (NJ2 (lower p)) := by
  intro F fv a s0 x0 he _ hP _
  show Equiv.Ops.MemInvInitF4.KeysBelow _ (Equiv.Ops.MemInvInitF4.lowBound (lower p) + 13 + 16 * 0)
  rw [Nat.mul_zero, Nat.add_zero]
  exact keysBelow_entry hM hba L.defs hargs he hP

/-- `NJ2`'s instruction step: at `k ≤ 1` only index 0 is asked, and there the block's `malloc(8)` is
a call. -/
theorem tplInstrN_malloc8 (L : Layout p) {b0 : block dtyp} (hbs : L.bs = [b0])
    (hcode : ∃ y m rest, b0.blk_code = mallocI8 y m :: rest) : TplInstrN L (NJ2 (lower p)) := by
  intro F b k x i c s' log' hb _ _ hd hnc _ _ _ _ hk1
  rw [hbs, List.mem_singleton] at hb; subst hb
  obtain ⟨y, m, rest, hcode⟩ := hcode
  rw [hcode] at hd
  obtain rfl : k = 0 := by omega
  simp only [List.drop_zero, List.cons.injEq] at hd
  obtain ⟨rfl, -⟩ := hd
  simp [isCall] at hnc

set_option maxRecDepth 10000 in
/-- `NJ2`'s library step: the first `malloc(8)` runs to `malloc8St` and adds 16 to the key bound. -/
theorem tplLib_malloc8 (L : Layout p) {b0 : block dtyp} (hbs : L.bs = [b0])
    (hcode : ∃ y m rest, b0.blk_code = mallocI8 y m :: rest ∧ metadata_range m = none) :
    TplLib L (NJ2 (lower p)) := by
  intro F b k x i c n s' log' hb _ _ hd hI _ hr _ _ hk1
  rw [hbs, List.mem_singleton] at hb; subst hb
  obtain ⟨y, m, rest, hcode, hm⟩ := hcode
  rw [hcode] at hd
  obtain rfl : k = 0 := by omega
  simp only [List.drop_zero, List.cons.injEq] at hd
  obtain ⟨rfl, -⟩ := hd
  have hs := (Equiv.Whole.RunHypF3Reach.RunsTo.det hr (malloc8_step F y m hm x.top.va x.st)).2
  subst hs
  have e : Equiv.Ops.MemInvInitF4.lowBound (lower p) + 13 + 16 * (0 + 1) =
      (Equiv.Ops.MemInvInitF4.lowBound (lower p) + 13 + 16 * 0) + 16 := by omega
  show Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV (malloc8St x.st y).1)
    (Equiv.Ops.MemInvInitF4.lowBound (lower p) + 13 + 16 * (0 + 1))
  rw [e]
  exact keysBelow_malloc8 (by omega) (hI (Nat.zero_le _)) y

end Equiv.Whole.RunHypTplF6OneBlock
