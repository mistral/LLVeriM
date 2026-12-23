import Equiv.Whole.PutsF4Examples
import Equiv.Ops.GInitF4
import Equiv.Ops.MainEntryF4Main
import Equiv.Ops.MemInvInitF4V
import Equiv.Sim.Call
import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.RunHypF3Ctl
import Equiv.Whole.LibIOPuts
import Equiv.Ops.MemRead
import Equiv.Ops.MemLoad
import Equiv.Ops.MemInvInitMain
/-!
# `PutsDefined` on `putsglobal.ll` / `putspoison.ll`

Rule-6 pair for `GlueF4.PutsDefined` (statements' programs in `PutsF4Examples.lean`):
* `not_putsDefined_poison`: the mutation. Vellvm's own run of `putspoison.ll` reaches `@main`'s
  entry through `interpreter_main_entry_F4_pre` and `GlueF4.reach4_entry` (pin `.inr EntryPin4`,
  `GenvPin` by `genvPin_F4`), and there the head instruction `puts(@s)` reads byte `0` of `@s`, the
  initialiser's `poison_memory_byte`, carried over the main push, the varargs alloca and its store
  (`byte_keep_va`), which loads as `poison` (`load_i8_byte`).
* `putsDefined_global`: the instance, in `PutsF4Global.lean` (unconditional).
-/
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory
set_option autoImplicit false
namespace Equiv.Whole.PutsF4Examples
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.MemoryBytes
attribute [local instance] Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

def poisonDf : definition dtyp (cfg dtyp) := poisonV.m_definitions[0]!
def poisonB0 : block dtyp := (blks (df_instrs poisonDf))[0]!
def poisonG : global dtyp := poisonV.m_globals[0]!
set_option maxRecDepth 10000 in
theorem poison_defs : poisonV.m_definitions = [poisonDf] := by unfold poisonDf poisonV; rfl
set_option maxRecDepth 10000 in
theorem poison_globs : poisonV.m_globals = [poisonG] := by unfold poisonG poisonV; rfl
set_option maxRecDepth 10000 in
theorem poison_facts : RM.find (init (df_instrs poisonDf)) (ocfg_map (blks (df_instrs poisonDf))) = some poisonB0 ∧
    (df_args poisonDf).length = 0 := ⟨rfl, rfl⟩

theorem hba_poison : mcfg_block_addresses (lower poisonP) = [] := by rw [lower_poison]; decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_poison : Equiv.Ops.MemInvInitF4.ModF4 (lower poisonP) poisonM where
  globals := lower_poison ▸ Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_poison]; decide +kernel
  nodup := by rw [lower_poison]; decide +kernel
  noKernel := by decide +kernel


/-- Byte `0` read through a pointer `(a, some [aid])` whose byte is `(mb, some aid)`. -/
theorem load_i8_byte (σ : state) (a : Z) (aid : N) (mb : memory_byte) (d : dvalue)
    (hb : read_byte_raw_mem (Equiv.Ops.memV σ) (Z.ofInt (a.toInt + (0 : Nat))) = some (mb, some aid))
    (hd : memory_bytes_to_dvalue [mb] (DTYPE_Base (DTYPE_I 8)) = .raise_ret d) :
    memM_interp (E := MCFGEbot) (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8)) (Equiv.Ops.vptr (a, some [aid])))) σ =
      Ret (σ, d) := by
  rw [Equiv.Ops.memM_interp_eq_runMemE, Equiv.Ops.load_run]
  have hs : Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 8)) = N.ofNat 1 := by with_unfolding_all rfl
  rw [hs]
  have h1 : (N.ofNat 1).toNat = 1 := rfl
  obtain ⟨vbs, hl, hv, hr⟩ := Equiv.Ops.runMemE_read_bytes σ a aid (N.ofNat 1)
    (fun i hi => by
      have : i = 0 := by rw [h1] at hi; omega
      subst this; exact ⟨_, hb⟩)
  rw [hr]
  have h0 := hv 0 (by rw [h1]; omega)
  rw [hb] at h0
  have : vbs = [mb] := by
    rw [h1] at hl
    match vbs, hl with
    | [x], _ => simp at h0; rw [h0]
  subst this
  show EOU_to_itree ((fun v => (σ, v)) <$> memory_bytes_to_dvalue [mb] _) = _
  rw [hd]; rfl


/-- `strByteLoad` at offset `j` is the `i8` load at `a + j`. -/
theorem strByteLoad_run (F : FTab) (a : Z) (pr : Option (List N)) (j : Z) (s : FusedS) (d : dvalue)
    (hL : memM_interp (E := MCFGEbot) (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
        (Equiv.Ops.vptr (Z.ofInt (a.toInt + j.toInt), pr)))) s.1 = Ret (s.1, d)) :
    RunsTo F (GlueF4.strByteLoad (a, pr) j) s d s := by
  intro T O r _ K
  have hp : ptr_byte_offset (a, pr) j = Vellvm.Semantics.EOU.raise_ret (Z.ofInt (a.toInt + j.toInt), pr) := by
    simp only [ptr_byte_offset, Equiv.Bridge.byte_alloc_size]
    show Vellvm.Semantics.EOU.raise_ret _ = _
    congr 2
    apply Z.toInt_inj
    simp [Z.toInt_ofInt, Z.toInt_of_N, Vellvm.Semantics.Interfaces.IPtr.to_Z]
    rfl
  unfold GlueF4.strByteLoad
  have hz : (Vellvm.Semantics.Interfaces.IPtr.from_Z j : Vellvm.Semantics.EOU.EOU Z) = Vellvm.Semantics.EOU.raise_ret j := rfl
  rw [hz]
  simp only [EOU_to_itree, pure_bind]
  rw [hp]
  simp only [pure_bind]
  show TauTo (r.run (ITree.bind (Vis (memE (Load (DTYPE_Base (DTYPE_I 8))
    (Equiv.Ops.vptr (Z.ofInt (a.toInt + j.toInt), pr)))) Ret) K) s) _
  exact (Run_vis_mem r _ _ s s.1 _ hL).trans (.of_eq rfl)


/-- **`@main`'s varargs block keeps the entry's bytes**: a byte of `s0`'s memory owned by an
allocation `aid ≤ prov` is still there after `@main`'s push, the varargs `alloca` (fresh keys, a
fresh id) and its store (into the fresh id only). -/
theorem byte_keep_va (s0 : FusedS) (dt : dtyp) (v : dvalue) {σ1 σ2 : state} {va : Vellvm.Semantics.Interfaces.Pointer.ptr}
    (hv : dtyp_eqb dt (DTYPE_Base DTYPE_Void) = false)
    (hal : memM_interp (E := MCFGEbot) (handle_memoryM (Alloca dt 1 none))
      (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) = Ret (σ1, DVALUE_Base (DVALUE_Pointer va)))
    (hst : memM_interp (E := MCFGEbot) (handle_memoryM (Store dt (DVALUE_Base (DVALUE_Pointer va)) v)) σ1 = Ret (σ2, ()))
    (z : Z) (mb : memory_byte) (aid : N)
    (hz : read_byte_raw_mem (Equiv.Ops.memV s0.1) z = some (mb, some aid))
    (haid : aid.toNat ≤ s0.1.state_provenance.toNat) :
    read_byte_raw_mem (Equiv.Ops.memV σ2) z = some (mb, some aid) := by
  have h1 := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ hv] at h1
  have h2 := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst
  cases h1
  have hgt : (Vellvm.Semantics.Interfaces.Provenance.next_provenance s0.1.state_provenance).toNat =
      s0.1.state_provenance.toNat + 1 := Equiv.Bridge.Num.N_succ_toNat _
  have hfr := Equiv.Ops.AllocaAux.next_key_fresh (pushMS s0.1.state_memory_stack).Memory_stack_memory
    (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment
  revert h2 hfr
  generalize Vellvm.Semantics.Handlers.Memory.next_key_with_alignment _ _ = addr
  generalize Vellvm.Utils.ListUtil.concat_acc _ = bytes
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s0.1.state_provenance = w at hgt
  intro h2 hfr
  have hz1 : read_byte_raw_mem (Equiv.Ops.memV (Equiv.Bridge.VState.allocStack
      { state_memory_stack := pushMS s0.1.state_memory_stack, state_provenance := w } w addr bytes)) z =
      some (mb, some aid) := by
    rw [Equiv.Ops.memV, Equiv.Bridge.read_allocStack_out]
    · exact hz
    · intro j _ he
      have := hfr j
      rw [← he] at this
      change read_byte_raw_mem s0.1.state_memory_stack.Memory_stack_memory z = none at this
      rw [Equiv.Ops.memV, this] at hz; cases hz
  have hp := Equiv.Ops.MemInvInitF4.store_pres _ dt _ _ v h2 z
  rw [(hp.2 aid (by rw [hz1]; rfl) (by intro e; subst e; omega)), hz1]


abbrev i8 : dtyp := DTYPE_Base (DTYPE_I 8)
def vP : dvalue := DVALUE_Array false [DVALUE_Base DVALUE_Poison, DVALUE_Base (DVALUE_I 8 (Integers.repr 8 0))]
set_option maxRecDepth 10000 in
theorem poisonG_val : Equiv.Sim.InstrF2.atomVal2 Maps.empty (some poisonG.g_typ) (poisonG.g_exp.get!) = some vP := by
  with_unfolding_all rfl
set_option maxRecDepth 10000 in
theorem poisonG_bytes : ∃ b, dvalue_to_memory_bytes poisonG.g_typ vP none = .raise_ret [poison_memory_byte, b] :=
  ⟨_, by with_unfolding_all rfl⟩
set_option maxRecDepth 10000 in
theorem poison_byte0 : memory_bytes_to_dvalue [poison_memory_byte] i8 = .raise_ret (DVALUE_Base DVALUE_Poison) := by
  simp [memory_bytes_to_dvalue, memory_bytes_to_dvalue_base, absorb_pois, Vellvm.Semantics.EOU.catch_pois,
    memory_bytes_to_int, poison_memory_byte,
    Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base]
  with_unfolding_all rfl

abbrev putsId : raw_id := Name (string% "puts")
abbrev sId : raw_id := Name (string% "s")
set_option maxRecDepth 10000 in
theorem poison_code : ∃ md c, poisonB0.blk_code =
    ((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global putsId))
      [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sId)), [])] [] []), md) :: c := ⟨_, _, rfl⟩
set_option maxRecDepth 10000 in
theorem poisonG_id : poisonG.g_ident = sId := rfl

theorem poison_hgi : ∀ g ∈ poisonV.m_globals,
    Equiv.Ops.MainEntryF4.GInit g (Equiv.Ops.GInitF4.iniOf g).1 (Equiv.Ops.GInitF4.iniOf g).2 := by
  have h := modF4_poison
  rw [lower_poison] at h
  exact Equiv.Ops.GInitF4.ginit_iniOf h.globals h.ok

theorem poison_ini (s0 : FusedS) : ∃ b, Equiv.Ops.GInitF4.iniOf poisonG = (vP, [poison_memory_byte, b]) := by
  have h := modF4_poison
  rw [lower_poison] at h
  obtain ⟨b, hb⟩ := poisonG_bytes
  have hgs := h.globals
  rw [poison_globs] at hgs
  cases hgs with
  | cons hr _ =>
    obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hc⟩, -⟩ := hr
    have ha : ∀ e, poisonG.g_exp = some e → Equiv.Corr.atomD2 e = true := by
      intro e' he'
      have h2 : (match poisonG.g_exp with
        | some e => Equiv.Corr.atomD2 e
        | none => true) = true := by decide +kernel
      rw [he'] at h2; exact h2
    have hv : Equiv.Sim.InstrF2.atomVal2 Maps.empty (some poisonG.g_typ) e = some vP := by
      have := poisonG_val; rw [he] at this; exact this
    have hG : Equiv.Ops.MainEntryF4.GInit poisonG vP [poison_memory_byte, b] :=
      ⟨e, he, fun s => Equiv.Ops.GInitF4.topRet_const hc (ha e he) vP hv s, hb, by
        rw [show poisonG.g_typ = DTYPE_Array false 2 i8 from rfl]; with_unfolding_all rfl⟩
    have hI := poison_hgi poisonG (by rw [poison_globs]; exact List.mem_singleton_self _)
    obtain ⟨e1, e2⟩ := Equiv.Ops.GInitF4.GInit.unique s0 hI hG
    exact ⟨b, Prod.ext e1 e2⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **`putspoison.ll`'s real entry is `BadPutsByte`**: Vellvm's own run of `poisonP` reaches
`@main`'s entry `x0` (a `Reach4` position, `reach4_entry`), whose head is `puts(@s)` and where byte
`0` of `@s` (`iniOf`'s bytes, `poison_memory_byte` first) loads as poison. -/
theorem poison_entry_bad : ∃ F x, GlueF4.Reach4 poisonP F x ∧ GlueF4.BadPutsByte F x := by
  have hrv : Equiv.Whole.runV poisonP = interpreter [string.ofString "todo"] (link_all [poisonP] []) :=
    congrArg (fun a => interpreter [a] (link_all [poisonP] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib, -, -, -, hAI, hgl⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [poisonP] []) poisonV poisonDf lower_poison
      (by rw [← lower_poison]; exact hba_poison) (by decide +kernel)
      (by rw [poison_defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by rw [poison_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (by rw [poison_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (fun g => Equiv.Ops.GInitF4.iniOf g) poison_hgi
      (by rw [poison_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  obtain ⟨hfind, hlen⟩ := poison_facts
  -- `@s`'s binding and its first byte
  obtain ⟨addr, aid, hsl, hbytes⟩ := hgl poisonG (by rw [poison_globs]; exact List.mem_singleton_self _)
  obtain ⟨b1, hini⟩ := poison_ini s0
  have hb0 : read_byte_raw_mem (Equiv.Ops.memV s0.1) (Z.ofInt (addr.toInt + (0 : Nat))) =
      some (poison_memory_byte, some aid) := by
    have := hbytes 0 (by rw [hini]; simp)
    simpa [hini] using this
  have haid : aid.toNat ≤ s0.1.state_provenance.toNat := hAI.2.1 _ _ _ hb0
  -- `puts`' binding
  obtain ⟨pv, hpl, hpd⟩ := hlib _
    (List.mem_filter.2 ⟨List.mem_cons_self .., by decide +kernel⟩)
  -- `@main`'s entry
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨σ1, va, hal, σ2, hst, -, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hcomb : combine_lists_varargs (df_args poisonDf) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    generalize df_args poisonDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  let x0 : VPos := ⟨entryFrm poisonDf poisonB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower poisonP) F fv (mainArgs pa) s0 x0 := by
    rw [lower_poison]
    exact ⟨poisonDf, poisonB0, [], mainArgs pa, σ1, σ2, va, by rw [poison_defs]; simp,
      by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, hfind, hcomb, hal, hst, rfl⟩
  have hR : GlueF4.Reach4 poisonP F x0 :=
    GlueF4.reach4_entry modF4_poison hba_poison (hrv ▸ h1) he (lower_poison ▸ hV) (lower_poison ▸ ⟨hnull_, htab_⟩) (lower_poison ▸ hlib) rfl
  have hb0' : read_byte_raw_mem (Equiv.Ops.memV σ2) (Z.ofInt (addr.toInt + (0 : Nat))) =
      some (poison_memory_byte, some aid) :=
    byte_keep_va s0 _ _ (by decide +kernel) hal hst _ _ _ hb0 haid
  obtain ⟨md, c, hcode⟩ := poison_code
  refine ⟨F, x0, hR, Name (string% "r") |> IId, DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global putsId),
    DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sId), [], [], [], md, c, pv, (addr, some [aid]), 0,
    DVALUE_Base DVALUE_Poison, hcode, ?_, hpd, ?_, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, rfl⟩
  · intro T O r _ k
    rw [Equiv.Sim.Call.denote_exp'_global, ITree.bind_vis]
    exact (r.gread putsId _ x0.st pv hpl).trans (.of_eq (by simp only [ITree.bind_ret_l]))
  · intro T O r _ k
    rw [Equiv.Sim.Call.denote_exp'_global, ITree.bind_vis]
    exact (r.gread sId _ x0.st _ (poisonG_id ▸ hsl)).trans (.of_eq (by simp only [ITree.bind_ret_l]))
  · refine strByteLoad_run F addr _ _ _ _ ?_
    have e : addr.toInt + (Z.of_nat 0).toInt = addr.toInt + ((0 : Nat) : Int) := by
      first | rfl | simp [Z.of_nat, Z.toInt]
    rw [e, show Z.ofInt (addr.toInt + ((0 : Nat) : Int)) = addr by
      simp [Equiv.Bridge.Num.Z_ofInt_toInt]]
    exact load_i8_byte σ2 addr aid poison_memory_byte _ hb0' poison_byte0

/-- **Mutation** (rule 6): `putspoison.ll` violates `PutsDefined`. Its `puts` is `main`'s first
instruction, reachable at `VSteps4.refl` from the real entry (`poison_entry_bad`), and byte `0` of
`@s` loads as poison, not an `i8` (`BadPutsByte` with `k = 0`). -/
theorem not_putsDefined_poison : ¬ GlueF4.PutsDefined poisonP := fun h =>
  let ⟨F, x, hR, hB⟩ := poison_entry_bad
  h F x hR hB

end Equiv.Whole.PutsF4Examples
