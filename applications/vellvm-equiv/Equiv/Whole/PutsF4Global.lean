import Equiv.Whole.PutsF4Run
/-!
# `PutsDefined` on `putsglobal.ll`: the instance

`putsDefined_global`: Vellvm's run of `putsglobal.ll` (`@s = c"hi\00"`, `@main` calls
`puts(@s)` and returns) has no `BadPutsByte` position. `Reach4`'s `EntryPinF4` gives the entry's
`VPre` (so `@s`'s bytes), and `NoLibHead` makes every step from the `puts` head a `LibCallStep`.
The mutation is `not_putsDefined_poison`
(`PutsF4Run.lean`).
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

def globalDf : definition dtyp (cfg dtyp) := globalV.m_definitions[0]!
def globalB0 : block dtyp := (blks (df_instrs globalDf))[0]!
def globalG : global dtyp := globalV.m_globals[0]!
set_option maxRecDepth 10000 in
theorem global_defs : globalV.m_definitions = [globalDf] := by unfold globalDf globalV; rfl
set_option maxRecDepth 10000 in
theorem global_globs : globalV.m_globals = [globalG] := by unfold globalG globalV; rfl
set_option maxRecDepth 10000 in
theorem global_find : RM.find (init (df_instrs globalDf)) (ocfg_map (blks (df_instrs globalDf))) = some globalB0 := rfl
set_option maxRecDepth 10000 in
theorem global_code : ∃ md, globalB0.blk_code =
    [((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global putsId))
      [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sId)), [])] [] []), md)] := ⟨_, rfl⟩
set_option maxRecDepth 10000 in
theorem global_term : ∃ iid dt op md, globalB0.blk_term = ((iid, TERM_Ret (dt, op)), md) := ⟨_, _, _, _, rfl⟩
theorem globalG_id : globalG.g_ident = sId := rfl
def vS : dvalue := DVALUE_Array false [DVALUE_Base (DVALUE_I 8 (Integers.repr 8 104)),
  DVALUE_Base (DVALUE_I 8 (Integers.repr 8 105)), DVALUE_Base (DVALUE_I 8 (Integers.repr 8 0))]
set_option maxRecDepth 10000 in
theorem globalG_val : Equiv.Sim.InstrF2.atomVal2 Maps.empty (some globalG.g_typ) (globalG.g_exp.get!) = some vS := by
  with_unfolding_all rfl
def bsS : List memory_byte :=
  match dvalue_to_memory_bytes globalG.g_typ vS none with | .raise_ret l => l | _ => []
set_option maxRecDepth 10000 in
theorem globalG_bytes : dvalue_to_memory_bytes globalG.g_typ vS none = .raise_ret bsS := by
  with_unfolding_all rfl
set_option maxRecDepth 10000 in
theorem bsS_len : bsS.length = 3 := by with_unfolding_all rfl
def byteI8 (mb : memory_byte) (z : Bool) : Bool :=
  match memory_bytes_to_dvalue [mb] (DTYPE_Base (DTYPE_I 8)) with
  | .raise_ret (DVALUE_Base (DVALUE_I (xO (xO (xO xH))) b)) =>
      Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) == z
  | _ => false
theorem byteI8_sound {mb : memory_byte} {z : Bool} (h : byteI8 mb z = true) :
    ∃ b : Vellvm.Numeric.Integers.bit_int 8, memory_bytes_to_dvalue [mb] (DTYPE_Base (DTYPE_I 8)) =
      .raise_ret (DVALUE_Base (DVALUE_I 8 b)) ∧ Vellvm.Numeric.Integers.eq 8 b (Vellvm.Numeric.Integers.zero 8) = z := by
  unfold byteI8 at h
  split at h
  · rename_i b hb; exact ⟨b, hb, by simpa using h⟩
  · simp at h
set_option maxRecDepth 100000 in
theorem bsS_eq : ∃ b0 b1 b2 : Integers.bit_int 8, bsS = [BYTE_I b0, BYTE_I b1, BYTE_I b2] :=
  ⟨_, _, _, by with_unfolding_all rfl⟩
set_option maxRecDepth 100000 in
theorem bsS_eq' : bsS = [BYTE_I (Integers.repr 8 (extract_byte_vint (Integers.repr 8 104 : Integers.bit_int 8) 0)),
    BYTE_I (Integers.repr 8 (extract_byte_vint (Integers.repr 8 105 : Integers.bit_int 8) 0)),
    BYTE_I (Integers.repr 8 (extract_byte_vint (Integers.repr 8 0 : Integers.bit_int 8) 0))] := by
  with_unfolding_all rfl
abbrev cb (n : Z) : memory_byte := BYTE_I (Integers.repr 8 (extract_byte_vint (Integers.repr 8 n : Integers.bit_int 8) 0))
theorem byteI_load (x : Integers.bit_int 8) : memory_bytes_to_dvalue [BYTE_I x] (DTYPE_Base (DTYPE_I 8)) =
      .raise_ret (DVALUE_Base (DVALUE_I 8 (Vellvm.Semantics.VellvmIntegers.repr (concat_bytes_Z [Vellvm.Semantics.VellvmIntegers.unsigned x])))) := by
  have h1 : ((Npos 8).modulo 8).eqb 0 = true := by decide +kernel
  have h2 : (Vellvm.Semantics.Implementations.Sizeof.round_up_to_eight (Npos 8)).div 8 = 1 := by decide +kernel
  simp [memory_bytes_to_dvalue, memory_bytes_to_dvalue_base, absorb_pois, Vellvm.Semantics.EOU.catch_pois,
    memory_bytes_to_int, h1, h2,
    Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp,
    Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp, Vellvm.Semantics.Implementations.Sizeof.Sizeof_dtyp_base]
  with_unfolding_all rfl
def cbv (n : Z) : Integers.bit_int 8 :=
  Vellvm.Semantics.VellvmIntegers.repr (concat_bytes_Z [Vellvm.Semantics.VellvmIntegers.unsigned
    (Integers.repr 8 (extract_byte_vint (Integers.repr 8 n : Integers.bit_int 8) 0) : Integers.bit_int 8)])
theorem nz104 : Integers.eq 8 (cbv 104) (Integers.zero 8) = false := by decide +kernel
theorem nz105 : Integers.eq 8 (cbv 105) (Integers.zero 8) = false := by decide +kernel
theorem z0 : Integers.eq 8 (cbv 0) (Integers.zero 8) = true := by decide +kernel
theorem dt_nv (l : List dtyp) : dtyp_eqb (DTYPE_Struct true l) (DTYPE_Base DTYPE_Void) = false := by
  cases l <;> rfl
set_option maxRecDepth 10000 in
theorem puts_noIntr (md : List (metadata dtyp)) :
    GlueF4.libIntr? ((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global putsId))
      [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sId)), [])] [] []), md) = none := by
  with_unfolding_all rfl

/-! ## The entry facts of `globalP` -/

theorem hba_global : mcfg_block_addresses (lower globalP) = [] := by rw [lower_global]; decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_global : Equiv.Ops.MemInvInitF4.ModF4 (lower globalP) globalM where
  globals := lower_global ▸ Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_global]; decide +kernel
  nodup := by rw [lower_global]; decide +kernel
  noKernel := by decide +kernel

/-- **Every `VPre` state holds the globals' initialiser bytes**, and `AInv` (for `AidBound`):
`build_env_split` from `build_main_args`' end state, which `VPre`'s runs fix (`TopRet_det`). -/
theorem holds_of_vpre {q : mcfg dtyp} {m : LLVM2Lean.IR.Module} (hM : Equiv.Ops.MemInvInitF4.ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : Equiv.Ops.MemInvInitF4.VPre q s0) :
    (∀ g ∈ q.m_globals, Equiv.Ops.MainEntryF4.Holds s0 g (Equiv.Ops.GInitF4.iniOf g).2) ∧
      Equiv.Ops.MainEntryF4.AidBound s0.1 := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, -⟩ := Equiv.Ops.MemInvInitF4.main_args_a4
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det h1' h1
  have hal : ∀ g ∈ q.m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := Equiv.Ops.MemInvInitF4.forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => Equiv.Ops.MemInvInitF4.dtyp_eqb_void_of_ok (hM.ok g hg)
  obtain ⟨sA, ys, ws, s', hr, -, -, -, -, -, -, hAI, hH⟩ :=
    Equiv.Ops.MainEntryF4.build_env_split q hba s1' hM.nodup hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hA
  obtain ⟨rfl, -⟩ := Equiv.Ops.MemInvInitF4.TopRet_det hr h2
  exact ⟨hH, hAI.2.1⟩

theorem global_ini (s0 : FusedS) : Equiv.Ops.GInitF4.iniOf globalG = (vS, bsS) := by
  have h := modF4_global
  rw [lower_global] at h
  have hgs := h.globals
  rw [global_globs] at hgs
  cases hgs with
  | cons hr _ =>
    obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hc⟩, -⟩ := hr
    have ha : ∀ e, globalG.g_exp = some e → Equiv.Corr.atomD2 e = true := by
      intro e' he'
      have h2 : (match globalG.g_exp with
        | some e => Equiv.Corr.atomD2 e
        | none => true) = true := by decide +kernel
      rw [he'] at h2; exact h2
    have hv : Equiv.Sim.InstrF2.atomVal2 Maps.empty (some globalG.g_typ) e = some vS := by
      have := globalG_val; rw [he] at this; exact this
    have hG : Equiv.Ops.MainEntryF4.GInit globalG vS bsS :=
      ⟨e, he, fun s => Equiv.Ops.GInitF4.topRet_const hc (ha e he) vS hv s, globalG_bytes, by
        rw [bsS_len]; with_unfolding_all rfl⟩
    have hI := Equiv.Ops.GInitF4.ginit_iniOf h.globals h.ok globalG
      (by rw [global_globs]; exact List.mem_singleton_self _)
    obtain ⟨e1, e2⟩ := Equiv.Ops.GInitF4.GInit.unique s0 hI hG
    exact Prod.ext e1 e2

/-- Byte `j` of a string at `(addr, some [aid])` whose byte is `cb n` loads as the `i8` `cbv n`. -/
theorem load_cb (F : FTab) (st : FusedS) (addr : Z) (aid : N) (j : Nat) (n : Z)
    (hb : read_byte_raw_mem (Equiv.Ops.memV st.1) (Z.ofInt (addr.toInt + j)) = some (cb n, some aid)) :
    RunsTo F (GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j)) st
      (DVALUE_Base (DVALUE_I 8 (cbv n))) st := by
  refine strByteLoad_run F addr _ _ _ _ ?_
  rw [Equiv.Bridge.Num.Z_of_nat_toInt]
  refine load_i8_byte st.1 _ aid (cb n) _ ?_ (byteI_load _)
  simpa [Z.toInt_ofInt] using hb

/-- The reachable positions of `globalP`'s run from an entry `x0` whose code is `puts(@s)` alone:
`x0` itself, or the end of `@main`'s block (code `[]`, no caller, `ret`). -/
def GPos (x0 x : VPos) : Prop :=
  x = x0 ∨ (x.top.code = [] ∧ x.callers = [] ∧ x.top.term = globalB0.blk_term)

/-- `putsglobal.ll`'s `puts(@s)` head is a library-output call (`GlueF4.libIO?`): `@puts` is among
the module's declarations. -/
theorem puts_io (md : List (metadata dtyp)) :
    GlueF4.libIO? (lower globalP) ((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global putsId))
      [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sId)), [])] [] []), md) = true := by
  rw [lower_global]; with_unfolding_all rfl

/-- **Rule 6 for `NoLibHead` on a real program**: at `putsglobal.ll`'s `puts(@s)`
head, F4's machine has no `VStep` alternative (the ghost call into a defined function is excluded), so every
`VStep4` from it is a `LibCallStep`. -/
theorem vstep4_puts_lib {F : FTab} {x y : VPos} {md : List (metadata dtyp)} {c : code dtyp}
    (hc : x.top.code = ((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32),
      EXP_Ident (ID_Global putsId)) [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sId)), [])] [] []), md) :: c)
    (h : GlueF4.VStep4 (lower globalP) F x y) : GlueF4.LibCallStep F x y :=
  GlueF4.VStep4.lib_of_io hc (puts_io md) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **Rule 6 for `EntryPinF4` on a real program with globals and a library call**
Vellvm's own run of `putsglobal.ll` (a global `@s`, and
`@main` calling `puts(@s)`) reaches `@main`'s entry through `interpreter_main_entry_F4_pre`, and that
entry is a `Reach4` position under the restricted pin (`reach4_entry`: `.inr` with `EntryPin4 ∧ VPre`),
with head `puts(@s)`. From there every `VStep4` is a `LibCallStep` (`vstep4_puts_lib`), so the ghost
`VStep.call` into a defined function is excluded. -/
theorem reach4_global_entry : ∃ F x0 md, GlueF4.Reach4 globalP F x0 ∧
    x0.top.code = [((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32), EXP_Ident (ID_Global putsId))
      [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sId)), [])] [] []), md)] ∧
    (∀ y, GlueF4.VStep4 (lower globalP) F x0 y → GlueF4.LibCallStep F x0 y) := by
  have hrv : Equiv.Whole.runV globalP = interpreter [string.ofString "todo"] (link_all [globalP] []) :=
    congrArg (fun a => interpreter [a] (link_all [globalP] [])) (by decide +kernel)
  have hgi : ∀ g ∈ globalV.m_globals,
      Equiv.Ops.MainEntryF4.GInit g (Equiv.Ops.GInitF4.iniOf g).1 (Equiv.Ops.GInitF4.iniOf g).2 := by
    have h := modF4_global
    rw [lower_global] at h
    exact Equiv.Ops.GInitF4.ginit_iniOf h.globals h.ok
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [globalP] []) globalV globalDf lower_global
      (by rw [← lower_global]; exact hba_global) (by decide +kernel)
      (by rw [global_defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by rw [global_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (by rw [global_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (fun g => Equiv.Ops.GInitF4.iniOf g) hgi
      (by rw [global_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨σ1, va, hal, σ2, hst, -, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hlen : (df_args globalDf).length = 0 := rfl
  have hcomb : combine_lists_varargs (df_args globalDf) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    generalize df_args globalDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  let x0 : VPos := ⟨entryFrm globalDf globalB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower globalP) F fv (mainArgs pa) s0 x0 := by
    rw [lower_global]
    exact ⟨globalDf, globalB0, [], mainArgs pa, σ1, σ2, va, by rw [global_defs]; simp,
      by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, global_find, hcomb, hal, hst, rfl⟩
  have hR : GlueF4.Reach4 globalP F x0 :=
    GlueF4.reach4_entry modF4_global hba_global (hrv ▸ h1) he (lower_global ▸ hV) (lower_global ▸ ⟨hnull_, htab_⟩) (lower_global ▸ hlib_) rfl
  obtain ⟨md, hcode⟩ := global_code
  have hc : x0.top.code = [((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32),
      EXP_Ident (ID_Global putsId)) [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global sId)), [])] [] []), md)] := by
    simp only [x0, entryFrm]; exact hcode
  exact ⟨F, x0, md, hR, hc, fun y h => vstep4_puts_lib hc h⟩

theorem gpos_step {F : FTab} {x0 x y : VPos} (hc0 : x0.top.code = globalB0.blk_code) (hk0 : x0.callers = [])
    (ht0 : x0.top.term = globalB0.blk_term)
    (hx : GPos x0 x) (h : GlueF4.VStep4 (lower globalP) F x y) : GPos x0 y := by
  obtain ⟨md, hcode⟩ := global_code
  obtain ⟨iid, dt, op, mdt, hterm⟩ := global_term
  rcases hx with rfl | ⟨hc, hk, ht⟩
  · rw [hcode] at hc0
    cases vstep4_puts_lib hc0 h with
    | intr fr i c cs s s' log log' n hc' hn =>
      simp only at hc0; rw [hc0] at hc'; cases hc'; rw [puts_noIntr] at hn; cases hn
    | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc' =>
      simp only at hc0 hk0 ht0; rw [hc0] at hc'; cases hc'; subst hk0
      exact .inr ⟨rfl, rfl, ht0⟩
  · obtain ⟨fr, cs, s, log⟩ := x
    simp only at hc hk ht; subst hk
    rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
    · rw [hterm] at ht
      exact absurd hv (RunHypF3Ctl.vstep_ret_nil hc _ _ _ _ ht)
    · cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'


theorem gpos_steps {F : FTab} {x0 x y : VPos} (hc0 : x0.top.code = globalB0.blk_code) (hk0 : x0.callers = [])
    (ht0 : x0.top.term = globalB0.blk_term)
    (hx : GPos x0 x) (h : GlueF4.VSteps4 (lower globalP) F x y) : GPos x0 y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (gpos_step hc0 hk0 ht0 hx h1)

/-- `isI8` of an `i8` value. -/
theorem isI8_i8 (b : Integers.bit_int 8) : GlueF4.isI8 (DVALUE_Base (DVALUE_I 8 b)) = true := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **Instance** (rule 6) of `PutsDefined`: on Vellvm's run of
`putsglobal.ll` no reachable position is a `BadPutsByte`. `Reach4`'s pin `EntryPinF4` is `VPre` on
a module with globals (`EntryPinF4.vpre`), which fixes `@s`'s bytes (`holds_of_vpre`), and at the
`puts(@s)` head every `VStep4` is a `LibCallStep` (`vstep4_puts_lib`, `NoLibHead`). So the reachable
positions are `@main`'s entry (code `puts(@s)`) and the end of its block (`gpos_steps`), and at the
entry `@s`'s bytes `h`, `i`, `\0` load as `i8`s (`load_cb`), so no `k` makes `BadPutsByte`. -/
theorem putsDefined_global : GlueF4.PutsDefined globalP := by
  intro F x hR hB
  obtain ⟨fv, a, s0, x0, ht, he, hs, hp, hg, ha, -⟩ := hR
  have hV : Equiv.Ops.MemInvInitF4.VPre (lower globalP) s0 :=
    hp.vpre (by rw [lower_global, global_globs]; exact List.cons_ne_nil _ _)
  obtain ⟨hH, hAB⟩ := holds_of_vpre modF4_global hba_global hV
  have he' := he
  rw [lower_global] at he'
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hfind, -, hal, hst, rfl⟩ := he'
  rw [global_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst hdf
  rw [global_find] at hfind
  cases hfind
  have hG := hH globalG (by rw [lower_global, global_globs]; exact List.mem_singleton_self _)
  rw [global_ini s0] at hG
  obtain ⟨addr, aid, hsl, hbytes⟩ := hG
  have hpos := gpos_steps (x0 := ⟨entryFrm globalDf globalB0 (some va), [], callStV s0 σ2 bs, fun _ => none⟩)
    rfl rfl rfl (.inl rfl) hs
  obtain ⟨iid, dt, f, t, e, pa, anns, obs, md, c, fv', sp, k, d, hc, -, -, he2, hk, hd, hi8⟩ := hB
  rcases hpos with rfl | ⟨hc', -, -⟩
  · obtain ⟨md', hcode⟩ := global_code
    simp only [entryFrm] at hc
    rw [hcode] at hc
    simp only [List.cons.injEq] at hc
    obtain ⟨h1, -⟩ := hc
    cases h1
    have hev : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Global sId))
        (callStV s0 σ2 bs) (Equiv.Ops.vptr (addr, some [aid])) := by
      intro T O r _ k
      rw [Equiv.Sim.Call.denote_exp'_global, ITree.bind_vis]
      exact (r.gread sId _ _ _ (globalG_id ▸ hsl)).trans (.of_eq (by simp only [ITree.bind_ret_l]))
    have hsp := RunHypF3Reach.EvalTo.det he2 hev
    cases hsp
    have hload : ∀ j n (hj : j < 3), bsS[j]'(by rw [bsS_len]; exact hj) = cb n →
        RunsTo F (GlueF4.strByteLoad (addr, some [aid]) (Z.of_nat j)) (callStV s0 σ2 bs)
          (DVALUE_Base (DVALUE_I 8 (cbv n))) (callStV s0 σ2 bs) := by
      intro j n hj hn
      have hb := hbytes j (by rw [bsS_len]; exact hj)
      have hb' := byte_keep_va s0 _ _ (dt_nv _) hal hst _ _ _ hb (hAB _ _ _ hb)
      simp only at hb'
      rw [hn] at hb'
      intro T O r hr K; exact load_cb F (callStV s0 σ2 bs) addr aid j n hb' r hr K
    have hn : ∀ j (hj : j < 3), ∃ n, bsS[j]'(by rw [bsS_len]; exact hj) = cb n := by
      intro j hj
      have e3 := bsS_eq'
      match j, hj with
      | 0, _ => exact ⟨104, by simp only [e3]; rfl⟩
      | 1, _ => exact ⟨105, by simp only [e3]; rfl⟩
      | 2, _ => exact ⟨0, by simp only [e3]; rfl⟩
    by_cases hk3 : k < 3
    · obtain ⟨n, hn⟩ := hn k hk3
      have := (RunHypF3Reach.RunsTo.det hd (hload k n hk3 hn)).1
      subst this
      rw [isI8_i8] at hi8; cases hi8
    · obtain ⟨b, hb, hnz⟩ := hk 2 (by omega)
      have h2 : bsS[2]'(by rw [bsS_len]; omega) = cb 0 := by simp only [bsS_eq']; rfl
      have := (RunHypF3Reach.RunsTo.det hb (hload 2 0 (by omega) h2)).1
      cases this
      rw [z0] at hnz; cases hnz
  · rw [hc'] at hc; cases hc

end Equiv.Whole.PutsF4Examples

