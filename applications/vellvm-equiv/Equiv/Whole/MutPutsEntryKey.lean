import Equiv.Whole.AARelocSinkF6LoadPuts
import Equiv.Ops.MemInvInitF4Examples
import Equiv.Whole.HeapGapEntryKey

/-!
# `mut_puts.ll`'s entry key

The exact Vellvm memory at `@main`'s entry of `mut_puts.ll`, as far as the next key goes:
`mut_puts_entry_nk8` says that at every `Entry6` of `mut_puts.ll`, the next 8-aligned key
(`F6Mutations.nk8`, where `%p = malloc(8)` is placed) is `72`.

Vellvm's keys at the entry are `build_main_args`' (`a4`, in `(0, 21)`), then
`build_global_environment`'s (`genv_gen`): `@malloc` is an intrinsic (no slot), `@puts` is not one
(only `llvm.*`, `malloc` and `free` are), so declarations `@puts`, `@main` get pointer slots
`[24, 32)` and `[32, 40)`, and `@buf` (`[16 x i8]`, alignment 1) gets `[40, 56)`. Its initialiser's
stores keep the keys (`VStores.pres`). Then `@main`'s 12-byte varargs block is at `[56, 68)`
(`HeapGapEntryKey.va_present`), so the greatest key is `67` and `nextKey_of_top` gives
`alignTo 68 8 = 72`, which is `8 mod 16`.

The generic part (`envG`, `genv_gen`, `vpre_gen`, `entry_nk8_gen`) is for any program whose
declarations are an intrinsic, `@puts` and `@main` (one definition, no arguments) and whose only
global is `g`: from the greatest key `t` of `S0G g` (`build_main_args` and the environment's
allocations), the entry key is `alignTo (t + 13) 8`. `MutPuts16` uses it for `mut_puts16.ll`
(entry key `64`).

Consumer: `AARelocSink.LinkPutsExamples.relocLinkPuts_mut_puts_inst` (the instance branch of rule 6
on `mut_puts.ll`). Falsification check: Vellvm's interpreter prints `H` (byte `72`) on
`mut_puts.ll` (`mut_puts.vellvm-i.json`), the low byte of `%p`.

Generic lemmas reused are `HeapGapEntryKey`'s (`va_present`) and `F6Mutations.nextKey_of_top`.
-/
namespace Equiv.Whole.MutPutsEntryKey
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Mutations
open Equiv.Whole.AARelocWitnessF6 Equiv.Whole.AARelocWitnessF6Adm
open Equiv.Ops.MainEntryF4 (TopRet allocBind AInv VStores globals_init_run allocate_global_step globTab)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

abbrev ptrT : dtyp := Equiv.Whole.HeapGapEntryKey.ptrT
def xPuts : raw_id := Name (string.ofString "puts")
def xMain : raw_id := Name (string.ofString "main")
def mpD0 : declaration dtyp := mut_putsV.m_declarations[0]!
def mpD1 : declaration dtyp := mut_putsV.m_declarations[1]!
def mpD2 : declaration dtyp := mut_putsDf.df_prototype
abbrev bufG := Equiv.Whole.AARelocSinkF6LoadPuts.bufG

set_option maxRecDepth 100000 in
theorem mp_eD : (lower mut_putsP).m_declarations ++ (lower mut_putsP).m_definitions.map df_prototype =
    [mpD0, mpD1, mpD2] := by
  rw [lower_mut_puts, mut_puts_facts.1]
  have h1 : mut_putsV.m_declarations.length = 2 := by decide +kernel
  unfold mpD0 mpD1 mpD2
  match e1 : mut_putsV.m_declarations, h1 with
  | [d0, d1], _ => rfl

set_option maxRecDepth 100000 in
theorem mp_globs : (lower mut_putsP).m_globals = [bufG] := by
  rw [lower_mut_puts]
  have h1 : mut_putsV.m_globals.length = 1 := by decide +kernel
  show _ = [mut_putsV.m_globals[0]!]
  match e1 : mut_putsV.m_globals, h1 with
  | [g], _ => rfl

set_option maxRecDepth 100000 in
theorem mp_ba : mcfg_block_addresses (lower mut_putsP) = [] := by
  rw [lower_mut_puts]; decide +kernel

theorem mpD0_intr : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name mpD0) = true := by
  unfold mpD0; decide +kernel
theorem mpD1_name : dc_name mpD1 = xPuts := by
  unfold mpD1 xPuts; decide +kernel
theorem mpD2_name : dc_name mpD2 = xMain := by
  unfold xMain; rw [Equiv.Sim.VMainF1.main_str]; unfold mpD2 mut_putsDf mut_putsV; rfl

/-! ## Generic: three declarations (an intrinsic, `@puts`, `@main`) and one global -/

/-- Vellvm's global environment of a program whose declarations are an intrinsic, `@puts` and
`@main` and whose only global is `g`, before `g`'s initialiser: `@puts`'s and `@main`'s slots, then
`g`. -/
def envG (g : global dtyp) (s1 : FusedS) : FusedS :=
  allocBind (allocBind (allocBind s1 xPuts ptrT) xMain ptrT) g.g_ident g.g_typ

set_option maxRecDepth 100000 in
/-- `build_global_environment` on such a program: the declarations' slots and `g` (`envG`), then
`g`'s initialiser's stores. -/
theorem genv_gen (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (d0 d1 d2 : declaration dtyp)
    (g : global dtyp)
    (heD : (lower p).m_declarations ++ (lower p).m_definitions.map df_prototype = [d0, d1, d2])
    (hgs : (lower p).m_globals = [g]) (hba : mcfg_block_addresses (lower p) = [])
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m)
    (hd0 : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d0) = true)
    (hd1 : dc_name d1 = xPuts) (hd2 : dc_name d2 = xMain)
    (hgP : g.g_ident ≠ xPuts) (hgM : g.g_ident ≠ xMain) (hal : g.g_alias = false)
    (hv : dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (s1 : FusedS) (h : AInv [] s1) :
    ∃ s3 ws, TopRet (build_global_environment (lower p)) s1 s3 () ∧ VStores (envG g s1).1 ws s3.1 := by
  have h2 := h.allocBind xPuts ptrT (by simp)
  have h3 := h2.allocBind xMain ptrT (by decide +kernel)
  have h4 := h3.allocBind g.g_ident g.g_typ (by simp [hgP, hgM])
  have hgi := Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok
  rw [hgs] at hgi
  obtain ⟨s3, r3, -, -, -, ws, -, hws⟩ := globals_init_run [g] _ _ h4 (by simp [globTab])
    (by simp [hal]) (by simp) Equiv.Ops.GInitF4.iniOf hgi
  refine ⟨s3, ws, ?_, hws⟩
  unfold build_global_environment
  rw [hba, heD, hgs]
  show TopRet (ITree.bind _ fun _ => ITree.bind _ fun _ => ITree.bind _ fun _ => _) _ _ _
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec []))
      (allocBind (allocBind s1 xPuts ptrT) xMain ptrT) (allocBind (allocBind s1 xPuts ptrT) xMain ptrT) () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () _
  have rG : TopRet (allocate_globals [g]) (allocBind (allocBind s1 xPuts ptrT) xMain ptrT) (envG g s1) () := by
    unfold allocate_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.seq (allocate_global_step g _ h3.1 hal hv).1 (TopRet.ret () _)
  have rD : TopRet (allocate_declarations [d0, d1, d2]) s1 (allocBind (allocBind s1 xPuts ptrT) xMain ptrT) () := by
    unfold allocate_declarations; simp only [Vellvm.Utils.ListUtil.loop_monad]
    have e0 := Equiv.Ops.MemInvInitF4Examples.decl_skip d0 s1 hd0
    have e1 := Equiv.Ops.MemInvInitF4Examples.decl_step d1 s1 (by rw [hd1]; decide +kernel)
    have e2 := Equiv.Ops.MemInvInitF4Examples.decl_step d2 (allocBind s1 xPuts ptrT) (by rw [hd2]; decide +kernel)
    rw [hd1] at e1
    rw [hd2] at e2
    exact TopRet.seq e0 (TopRet.seq e1 (TopRet.seq e2 (TopRet.ret () _)))
  exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))

def s4 : FusedS := (Equiv.Ops.MemInvVOnlyExamples.a4, ((Vellvm.Semantics.Handlers.Stack.Build_stack_frame Maps.empty none none, []), Maps.empty))
/-- Vellvm's memory after `build_main_args` and the allocations of `envG g`. -/
def S0G (g : global dtyp) : Equiv.Bridge.VState := (envG g s4).1

/-- Every `VPre` state of such a program has `S0G g`'s keys (the initialiser's stores keep them). -/
theorem vpre_gen (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (d0 d1 d2 : declaration dtyp)
    (g : global dtyp)
    (heD : (lower p).m_declarations ++ (lower p).m_definitions.map df_prototype = [d0, d1, d2])
    (hgs : (lower p).m_globals = [g]) (hba : mcfg_block_addresses (lower p) = [])
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m)
    (hd0 : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d0) = true)
    (hd1 : dc_name d1 = xPuts) (hd2 : dc_name d2 = xMain)
    (hgP : g.g_ident ≠ xPuts) (hgM : g.g_ident ≠ xMain) (hal : g.g_alias = false)
    (hv : dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre (lower p) s0) (z : Z) :
    read_byte_raw_mem (Equiv.Ops.memV s0.1) z ≠ none ↔ read_byte_raw_mem (Equiv.Ops.memV (S0G g)) z ≠ none := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := Equiv.Ops.MemInvInitF4.main_args_a4
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h1 h1'
  obtain ⟨s3, ws, r3, hws⟩ := genv_gen p m d0 d1 d2 g heD hgs hba hM hd0 hd1 hd2 hgP hgM hal hv s1 hA
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h2 r3
  have hp := Equiv.Ops.MemInvInitF4.VStores.pres hws z
  have e : (envG g s1).1 = S0G g := by
    obtain ⟨m, r⟩ := s1
    simp only at h4
    subst h4
    rfl
  rw [e] at hp
  have := congrArg Option.isSome hp.1
  rw [← Option.isSome_iff_ne_none, ← Option.isSome_iff_ne_none]
  simpa [Option.isSome_map] using this

open Vellvm.Semantics.Handlers.Memory (next_key_with_alignment) in
/-- **The entry key of such a program** (the exact Vellvm entry memory): if `S0G g`'s greatest key
is `t`, then at every `Entry6` the varargs block is at `[t + 1, t + 13)` and the next 8-aligned key
is `alignTo (t + 13) 8`. -/
theorem entry_nk8_gen (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (d0 d1 d2 : declaration dtyp)
    (g : global dtyp) (df : definition dtyp (cfg dtyp))
    (heD : (lower p).m_declarations ++ (lower p).m_definitions.map df_prototype = [d0, d1, d2])
    (hgs : (lower p).m_globals = [g]) (hba : mcfg_block_addresses (lower p) = [])
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m)
    (hd0 : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d0) = true)
    (hd1 : dc_name d1 = xPuts) (hd2 : dc_name d2 = xMain)
    (hgP : g.g_ident ≠ xPuts) (hgM : g.g_ident ≠ xMain) (hal : g.g_alias = false)
    (hv : dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hdf : (lower p).m_definitions = [df]) (hargs : df_args df = [])
    (t : Int) (ht0 : 0 ≤ t) (htop : read_byte_raw_mem (Equiv.Ops.memV (S0G g)) (Z.ofInt t) ≠ none)
    (hle : ∀ z, read_byte_raw_mem (Equiv.Ops.memV (S0G g)) z ≠ none → z.toInt ≤ t)
    {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (he : Entry6 p (F, fv, a, s0, x0)) :
    (nk8 x0.st).toInt = ((LLVM2Lean.IR.alignTo (t.toNat + 13) 8 : Nat) : Int) := by
  have hvp := @vpre_gen p m d0 d1 d2 g heD hgs hba hM hd0 hd1 hd2 hgP hgM hal hv
  obtain ⟨-, hVE, -, -, -, hP4⟩ := he
  simp only at hVE hP4
  obtain ⟨hV, -, -, ha⟩ := hP4
  obtain ⟨df', b0, bs, vs, σ1, σ2, va, hdm, -, -, -, hcomb, hA, hS, rfl⟩ := hVE
  rw [hdf] at hdm
  simp only [List.mem_singleton] at hdm
  subst hdm ha
  have e : combine_lists_varargs (df_args df') (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  rw [e] at hcomb; cases hcomb
  have hva := HeapGapEntryKey.va_present (σ := s0.1) _ hA hS
  have hnk1 : (next_key_with_alignment (Equiv.Ops.memV s0.1) 1).toInt = t + 1 := by
    rw [nextKey_of_top _ 1 (Z.ofInt t) ((hvp hV _).2 htop) (by rw [Z.toInt_ofInt]; omega)]
    · rw [Z.toInt_ofInt]
      show ((LLVM2Lean.IR.alignTo (t.toNat + 1) 1 : Nat) : Int) = _
      rw [LLVM2Lean.IR.alignTo_one]; omega
    · intro k hk
      have := hle k ((hvp hV k).1 hk)
      rw [Z.toInt_ofInt]; omega
  rw [hnk1] at hva
  show (next_key_with_alignment (Equiv.Ops.memV σ2) 8).toInt = _
  have hfind : read_byte_raw_mem (Equiv.Ops.memV σ2) (Z.ofInt (t + 12)) ≠ none :=
    (hva _).2 (.inl (by rw [Z.toInt_ofInt]; omega))
  rw [nextKey_of_top _ 8 (Z.ofInt (t + 12)) hfind (by rw [Z.toInt_ofInt]; omega)]
  · rw [Z.toInt_ofInt, show (t + 12).toNat + 1 = t.toNat + 13 by omega]; rfl
  · intro k hk
    rw [Z.toInt_ofInt]
    rcases (hva k).1 hk with h | h
    · omega
    · have := hle k ((hvp hV k).1 h); omega

/-! ## `mut_puts.ll` -/

/-- Vellvm's memory after `build_main_args` and the allocations of `mut_puts.ll`'s environment. -/
abbrev S0 : Equiv.Bridge.VState := S0G bufG

set_option maxRecDepth 100000 in
/-- `S0`'s keys are in `(0, 56)` (computed). -/
theorem S0_all : (Vellvm.Utils.IntMaps.IM.elements (Equiv.Ops.memV S0)).all
    (fun x => decide (0 < x.1.toInt ∧ x.1.toInt < 56)) = true := by
  unfold S0 S0G envG allocBind s4; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem S0_keys : Equiv.Ops.MemInvInitF4.KeysBelow (Equiv.Ops.memV S0) 56 := by
  intro z b hz
  have := List.all_eq_true.1 S0_all _ (Equiv.Bridge.IM_mem_elements hz)
  simpa using this

set_option maxRecDepth 100000 in
/-- `@buf`'s last byte `55` is present in `S0`. -/
theorem S0_find55 : read_byte_raw_mem (Equiv.Ops.memV S0) (Z.ofInt 55) ≠ none := by
  unfold S0 S0G envG allocBind s4; simp only [← Equiv.Bridge.MemExamples.nextKey_eq]; decide +kernel

theorem S0_le {z : Z} (h : read_byte_raw_mem (Equiv.Ops.memV S0) z ≠ none) : 0 < z.toInt ∧ z.toInt < 56 := by
  obtain ⟨b, hb⟩ : ∃ b, read_byte_raw_mem (Equiv.Ops.memV S0) z = some b := by
    cases h' : read_byte_raw_mem (Equiv.Ops.memV S0) z with
    | none => exact absurd h' h
    | some b => exact ⟨b, rfl⟩
  have := S0_keys z b hb
  omega

/-- **`mut_puts.ll`'s entry key** (the exact Vellvm entry memory): at every `Entry6` of
`mut_puts.ll`, the next 8-aligned key is `72` (keys of `S0` below `56`, the varargs block at
`[56, 68)`). So `%p = malloc(8)` is at `72 ≡ 8 mod 16`, and `%q` at `80`. -/
theorem mut_puts_entry_nk8 {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (he : Entry6 mut_putsP (F, fv, a, s0, x0)) : (nk8 x0.st).toInt = 72 := by
  obtain ⟨hdf, -, hargs, -⟩ := mut_puts_facts
  rw [entry_nk8_gen mut_putsP mut_putsM mpD0 mpD1 mpD2 bufG mut_putsDf mp_eD mp_globs mp_ba
    modF4_mut_puts mpD0_intr mpD1_name mpD2_name (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by rw [lower_mut_puts, hdf]) hargs 55 (by omega)
    S0_find55 (fun z h => by have := S0_le h; omega) he]
  decide

end Equiv.Whole.MutPutsEntryKey
