import Equiv.Whole.CallUbLawExamples
import Equiv.Whole.LibEndsF4Reached

/-!
# The library-call law: instance, mutation, and route C's `declFix`

`VInstr.LibCallLaw r` (VLibCall.lean) says that a call event whose handler emits `IO_stdout bs`
and returns (`CallOutSpec`) is that event in `r.run`, then the caller's continuation. It is a
`Prop` over `Runner`: `GlueF4.LibStep` quantifies over runners with it. Rule 6 for it, on
`data/p3d-programs/F4/puts.ll` (`@msg = c"hi\00"`, `@main` calls `puts(@msg)`, returns 0):

* **(a) Instance** `puts_callOutSpec`: Vellvm's own run of `puts.ll` reaches a `Reach4` position
  `x0` (`@main`'s entry, `GlueF4.reach4_entry`) whose head is `%r = call i32 @puts(ptr @msg)`, and
  there the call of `@puts`'s address on `@msg`'s pointer is a `CallOutSpec (mcfg_ctx F)` emitting
  `h`, `i`, `\n` (`RelF4.puts_spec`, which is `callOutSpec_of_reach` for `puts`, with
  `LibIOF4.Puts.puts_reach` on `@msg`'s bytes at `x0`'s memory). The setup copies
  `CallUbLawExamples.unterm_setup` for this program. So `LibCallLaw`'s premise holds at a reached
  call, and the runners the glue instantiates (`examples`) turn it into the event.
* **(b) Mutation** `not_libCallLaw_out` / `not_libCallLaw_out_puts`: `outRunner ctx` is `VRun ctx`
  with `IO_stdout` renamed to `IO_stderr` (`translate ren`). It keeps every law of `Runner`
  (each transported through `TauTo_translate`) and has call handler `ctx` (`rfl`), but violates
  `LibCallLaw` on any call with a `CallOutSpec`, in particular on (a)'s call. So `LibCallLaw` is not
  implied by `Runner`'s fields nor by `ctx = mcfg_ctx F`.
* **(c) Route C's `declFix` is needed** `declFix_needed`: from `puts.ll`'s real post-`initModule`
  state at `Orc.zero`, `@main`'s entry segment run raw (`GlueF1.entryL`) at the bottom approximant
  `X := fun _ => SemM.bot` diverges at the `@puts` call (kernel), while the real `Module.call` of
  `@main` from that state returns with events a prefix of `[out 1 "hi\n"]`, and the whole run writes
  `hi\n` (`exec_puts`, kernel). A run clause on the raw `cl.run X` over approximants `X` is false at
  `X := bot` here; `GlueF4.entryL4` runs under `declFix m X`, which answers declarations by
  `Module.call`.

No existing statement changes. All standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr

set_option autoImplicit false

namespace Equiv.Whole.LibCallLawExamples
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## Mutation: a runner that sends `stdout` to `stderr` -/

/-- The renaming: `IO_stdout bs` becomes `IO_stderr bs`; every other event is unchanged. -/
def ren : {X : Type} → MCFGEbot X → MCFGEbot X
  | _, .inl1 (IO_stdout bs) => .inl1 (IO_stderr bs)
  | _, e => e

/-- `translate` keeps `TauTo`. -/
theorem TauTo_translate {E F : Type → Type} {R : Type} (h : {X : Type} → E X → F X) {t u : itree E R}
    (hT : TauTo t u) : TauTo (translate h t) (translate h u) := by
  induction hT with
  | refl => exact .refl _
  | tau _ ih => rw [translate_tau]; exact .tau ih

theorem ren_raiseUB {T : Type} (m : string) :
    translate ren (raiseUB m : MCFGbot T) = raiseUB m := by
  simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, translate_vis]
  congr 1; funext x; exact nomatch x

/-- The mutant runner: `VRun ctx`, then `stdout` renamed to `stderr`. -/
def outRunner (ctx : CallE ~> CFGtop) (R : Type) : Runner R (FusedS × R) where
  run t s := translate ren (VRun ctx t s)
  tau t s := by simp only [VRun_tau, translate_tau]
  read x k s v h := TauTo_translate ren ((VRunner ctx R).read x k s v h)
  write x v k s := TauTo_translate ren ((VRunner ctx R).write x v k s)
  gread x k s v h := TauTo_translate ren ((VRunner ctx R).gread x k s v h)
  ub m s := by rw [VRun_raiseUB]; exact ren_raiseUB m
  ctx := ctx
  call c k s y s' h := TauTo_translate ren ((VRunner ctx R).call c k s y s' h)
  mem e k s σ' x h := TauTo_translate ren ((VRunner ctx R).mem e k s σ' x h)
  intr t f args va fam hf hfam k s σ' x h :=
    TauTo_translate ren ((VRunner ctx R).intr t f args va fam hf hfam k s σ' x h)
  stack e k s ls' x h := TauTo_translate ren ((VRunner ctx R).stack e k s ls' x h)

/-- `outRunner`'s call handler is `ctx`. -/
theorem outRunner_ctx (ctx : CallE ~> CFGtop) (R : Type) :
    @Eq (CallE ~> CFGtop) (outRunner ctx R).ctx ctx := rfl

/-- **Mutation**, general form: if some call has a library-call specification under `ctx`, then
`outRunner ctx` (every law of `Runner`, call handler `ctx`) does not have the library-call law. The
call shows `IO_stderr bs` where `LibCallLaw` asks for `IO_stdout bs`. -/
theorem not_libCallLaw_out (ctx : CallE ~> CFGtop) (R : Type) (c : CallE (exc ⊕ dvalue)) (s : FusedS)
    (bs : List Vellvm.Semantics.VellvmIntegers.int8) (y : exc ⊕ dvalue) (s' : FusedS)
    (hc : CallOutSpec ctx c s bs y s') : ¬ LibCallLaw (outRunner ctx R) := by
  intro hL
  obtain ⟨k', h1, -⟩ := hL c (fun _ => ITree.spin) s bs y s' hc
  obtain ⟨k1, h2, -⟩ := hc (T := R) (fun _ => ITree.spin)
  change TauTo (translate ren (VRun ctx (Vis (.inl1 c) _) s)) _ at h1
  rw [VRun_call_event, translate_tau] at h1
  have h3 := TauTo_translate ren h2
  rw [translate_vis] at h3
  have := Equiv.Whole.GlueExamples.TauTo_det (.tau h3) h1
    (fun w => Equiv.Whole.GlueExamples.vis_ne_tau _ _ w) (fun w => Equiv.Whole.GlueExamples.vis_ne_tau _ _ w)
  have := congrArg observe this
  simp [ren] at this

/-! ## Instance: `puts.ll`'s real `@puts(@msg)` call at its reached state -/

section Puts
open Equiv Equiv.Corr Equiv.Whole Equiv.Sim Vellvm.Syntax.RawIdMaps Vellvm.Semantics.Implementations.Memory
  Vellvm.Semantics.Interfaces.Memory Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole.ExamplesRunF4
set_option linter.unusedSimpArgs false

def putsDf : definition dtyp (cfg dtyp) := F4_putsV.m_definitions[0]!
def putsB0 : block dtyp := (blks (df_instrs putsDf))[0]!
def putsG : global dtyp := F4_putsV.m_globals[0]!
/-- `@msg`. -/
def msgId : raw_id := Name (string% "msg")
set_option maxRecDepth 10000 in
theorem puts_defs : F4_putsV.m_definitions = [putsDf] := by unfold putsDf F4_putsV; rfl
set_option maxRecDepth 10000 in
theorem puts_globs : F4_putsV.m_globals = [putsG] := by unfold putsG F4_putsV; rfl
set_option maxRecDepth 10000 in
theorem puts_find : RM.find (init (df_instrs putsDf)) (ocfg_map (blks (df_instrs putsDf))) = some putsB0 := rfl
set_option maxRecDepth 10000 in
theorem puts_code : ∃ md, putsB0.blk_code =
    [((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32),
      EXP_Ident (ID_Global PutsF4Examples.putsId))
      [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global msgId)), [])] [] []), md)] := ⟨_, rfl⟩
theorem putsG_id : putsG.g_ident = msgId := rfl
set_option maxRecDepth 10000 in
theorem putsG_val : Equiv.Sim.InstrF2.atomVal2 Maps.empty (some putsG.g_typ) (putsG.g_exp.get!) =
    some PutsF4Examples.vS := by
  with_unfolding_all rfl
def bsM : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  match Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes putsG.g_typ PutsF4Examples.vS none with
  | .raise_ret l => l | _ => []
set_option maxRecDepth 10000 in
theorem putsG_bytes : Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes putsG.g_typ PutsF4Examples.vS none =
    .raise_ret bsM := by
  with_unfolding_all rfl
set_option maxRecDepth 10000 in
theorem bsM_len : bsM.length = 3 := by with_unfolding_all rfl
set_option maxRecDepth 100000 in
theorem bsM_eq : bsM = [PutsF4Examples.cb 104, PutsF4Examples.cb 105, PutsF4Examples.cb 0] := by
  with_unfolding_all rfl
/-- The terminating byte loads as `zero`. -/
theorem cbv0 : PutsF4Examples.cbv 0 = Integers.zero 8 := by decide +kernel

theorem hba_puts : mcfg_block_addresses (lower F4_putsP) = [] := by rw [lower_F4_puts]; decide +kernel
theorem modF4_puts : Equiv.Ops.MemInvInitF4.ModF4 (lower F4_putsP) F4_putsM :=
  Equiv.Ops.MemInvInitF4.modF4_of_inF4 inF4_F4_puts corrP_F4_puts

theorem puts_ini (s0 : FusedS) : Equiv.Ops.GInitF4.iniOf putsG = (PutsF4Examples.vS, bsM) := by
  have h := modF4_puts
  rw [lower_F4_puts] at h
  have hgs := h.globals
  rw [puts_globs] at hgs
  cases hgs with
  | cons hr _ =>
    obtain ⟨-, -, -, -, -, ⟨e, c, he, -, hc⟩, -⟩ := hr
    have ha : ∀ e, putsG.g_exp = some e → Equiv.Corr.atomD2 e = true := by
      intro e' he'
      have h2 : (match putsG.g_exp with
        | some e => Equiv.Corr.atomD2 e
        | none => true) = true := by decide +kernel
      rw [he'] at h2; exact h2
    have hv : Equiv.Sim.InstrF2.atomVal2 Maps.empty (some putsG.g_typ) e = some PutsF4Examples.vS := by
      have := putsG_val; rw [he] at this; exact this
    have hG : Equiv.Ops.MainEntryF4.GInit putsG PutsF4Examples.vS bsM :=
      ⟨e, he, fun s => Equiv.Ops.GInitF4.topRet_const hc (ha e he) PutsF4Examples.vS hv s, putsG_bytes, by
        rw [bsM_len]; with_unfolding_all rfl⟩
    have hI := Equiv.Ops.GInitF4.ginit_iniOf h.globals h.ok putsG
      (by rw [puts_globs]; exact List.mem_singleton_self _)
    obtain ⟨e1, e2⟩ := Equiv.Ops.GInitF4.GInit.unique s0 hI hG
    exact Prod.ext e1 e2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- **`puts.ll`'s `@puts(@msg)` call at its reached state**: Vellvm's own run of `puts.ll` reaches a
`Reach4` position `x0` (`@main`'s entry) whose head is `%r = call i32 @puts(ptr @msg)`, with
`@puts ↦ fv` (`puts_denotation` in `F`) and `@msg ↦ (addr, some [aid])`; and the call of `fv` on
that pointer has the library-call specification under `mcfg_ctx F` (`CallOutSpec`): it emits
`IO_stdout [h, i, \n]` and returns `i8 0` in the same state (`RelF4.puts_spec`, with
`LibIOF4.Puts.puts_reach` on `@msg`'s bytes `h`, `i`, `\0` at `x0`'s memory). -/
theorem puts_callOutSpec : ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (x0 : RunHypF3.VPos)
    (md : List (metadata dtyp)) (fv : dvalue) (addr : Z) (aid : N),
    GlueF4.Reach4 F4_putsP F x0 ∧
    x0.top.code = [((IId (Name (string% "r")), INSTR_Call (DTYPE_Base (DTYPE_I 32),
      EXP_Ident (ID_Global PutsF4Examples.putsId))
      [((DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global msgId)), [])] [] []), md)] ∧
    Maps.lookup PutsF4Examples.putsId (globals x0.st) = some fv ∧
    lookup_defn fv F = some Vellvm.Semantics.Libraries.puts_denotation ∧
    Maps.lookup msgId (globals x0.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
    ∀ (dt dt0 : dtyp) (cc : cconv),
      CallOutSpec (mcfg_ctx F) (Call dt cc fv [(dt0, DVALUE_Base (DVALUE_Pointer (addr, some [aid])))]) x0.st
        [PutsF4Examples.cbv 104, PutsF4Examples.cbv 105, Integers.repr 8 10]
        (.inr (DVALUE_Base (DVALUE_I 8 (Integers.zero 8)))) x0.st := by
  have hrv : Equiv.Whole.runV F4_putsP = interpreter [string.ofString "todo"] (link_all [F4_putsP] []) :=
    congrArg (fun a => interpreter [a] (link_all [F4_putsP] [])) (by decide +kernel)
  have hM : Equiv.Ops.MemInvInitF4.ModF4 F4_putsV F4_putsM := lower_F4_puts ▸ modF4_puts
  have hgi : ∀ g ∈ F4_putsV.m_globals,
      Equiv.Ops.MainEntryF4.GInit g (Equiv.Ops.GInitF4.iniOf g).1 (Equiv.Ops.GInitF4.iniOf g).2 :=
    Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok
  have hbaV : mcfg_block_addresses F4_putsV = [] := by rw [← lower_F4_puts]; exact hba_puts
  obtain ⟨F, fvm, s0, h1, hfv, -, -, -, hV, hnull, hdefs, hLib, -, -, -, hAI, hH⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [F4_putsP] []) F4_putsV putsDf lower_F4_puts
      hbaV (by decide +kernel)
      (by rw [puts_defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by rw [puts_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (by rw [puts_globs]; intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg; rfl)
      (fun g => Equiv.Ops.GInitF4.iniOf g) hgi
      (by rw [puts_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨σ1, va, hal, σ2, hst, -, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hlen : (df_args putsDf).length = 0 := rfl
  have hcomb : combine_lists_varargs (df_args putsDf) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    generalize df_args putsDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  let x0 : RunHypF3.VPos := ⟨RunHypF3.entryFrm putsDf putsB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : RunHypF3.VMainEntry (lower F4_putsP) F fvm (mainArgs pa) s0 x0 := by
    rw [lower_F4_puts]
    exact ⟨putsDf, putsB0, [], mainArgs pa, σ1, σ2, va, by rw [puts_defs]; simp,
      by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, puts_find, hcomb, hal, hst, rfl⟩
  have hR : GlueF4.Reach4 F4_putsP F x0 :=
    GlueF4.reach4_entry modF4_puts hba_puts (hrv ▸ h1) he (lower_F4_puts ▸ hV)
      (lower_F4_puts ▸ ⟨hnull, hdefs⟩) (lower_F4_puts ▸ hLib) rfl
  obtain ⟨md, hcode⟩ := puts_code
  have hmemL : (Name (string.ofString "puts"), Vellvm.Semantics.Libraries.puts_denotation) ∈
      Vellvm.Semantics.Libraries.library_functions F4_putsV.m_declarations := by
    unfold Vellvm.Semantics.Libraries.library_functions
    refine List.mem_filter.2 ⟨List.mem_cons.2 (.inl (Prod.ext (by decide +kernel) rfl)), ?_⟩
    decide +kernel
  obtain ⟨fv, hfvg, hlk⟩ := hLib _ hmemL
  have hG := hH putsG (by rw [puts_globs]; exact List.mem_singleton_self _)
  rw [puts_ini s0] at hG
  obtain ⟨addr, aid, hsl, hbytes⟩ := hG
  have hAB : Equiv.Ops.MainEntryF4.AidBound s0.1 := hAI.2.1
  have hld : ∀ (j : Nat) (n : Z) (hj : j < 3), bsM[j]'(by rw [bsM_len]; exact hj) = PutsF4Examples.cb n →
      Vellvm.Semantics.Handlers.Memory.memM_interp (E := MCFGEbot)
        (handle_memoryM (Load (DTYPE_Base (DTYPE_I 8))
          (Equiv.Ops.vptr (Z.ofInt (addr.toInt + (j : Int)), some [aid])))) σ2 =
        Ret (σ2, DVALUE_Base (DVALUE_I 8 (PutsF4Examples.cbv n))) := by
    intro j n hj hn
    have hb := hbytes j (by rw [bsM_len]; exact hj)
    have hb' := PutsF4Examples.byte_keep_va s0 _ _ (PutsF4Examples.dt_nv _) hal hst _ _ _ hb (hAB _ _ _ hb)
    simp only at hb'
    rw [hn] at hb'
    refine PutsF4Examples.load_i8_byte σ2 _ aid _ _ ?_ (PutsF4Examples.byteI_load _)
    simpa [Z.toInt_ofInt] using hb'
  have hloads : Equiv.Whole.LibIOF4.Puts.Loads σ2 addr (some [aid]) 0
      ([PutsF4Examples.cbv 104, PutsF4Examples.cbv 105] ++ [Integers.zero 8]) := by
    rw [← cbv0]
    refine Equiv.Whole.LibIOF4.Puts.loads_of σ2 addr _ _ 0 fun i hi => ?_
    rw [show (0 : Z).toInt = 0 from rfl, Int.zero_add]
    have e3 := bsM_eq
    match i, hi with
    | 0, _ => exact hld 0 104 (by omega) (by simp only [e3]; rfl)
    | 1, _ => exact hld 1 105 (by omega) (by simp only [e3]; rfl)
    | 2, _ => exact hld 2 0 (by omega) (by simp only [e3]; rfl)
  refine ⟨F, x0, md, fv, addr, aid, hR, by simp only [x0, RunHypF3.entryFrm]; exact hcode,
    (by show Maps.lookup _ s0.2.2 = _; rw [show PutsF4Examples.putsId = Name (string.ofString "puts") by
      decide +kernel]; exact hfvg), hlk, hsl, fun dt dt0 cc => ?_⟩
  exact RelF4.puts_spec F fv hlk hnull dt dt0 cc addr aid _ x0.st (fun r K =>
    Equiv.Whole.LibIOF4.Puts.puts_reach r cc dt dt0 addr _ K x0.st _ (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact PutsF4Examples.nz104
      · exact PutsF4Examples.nz105) hloads)

/-- **Mutation on `puts.ll`** (closed): at the table `F` of `puts.ll`'s reached `@puts(@msg)`
call (`puts_callOutSpec`), `outRunner (mcfg_ctx F)` has call handler `mcfg_ctx F` and every law
of `Runner`, but not `LibCallLaw`: that call's `IO_stdout "hi\n"` comes out as `IO_stderr`. -/
theorem not_libCallLaw_out_puts (R : Type) : ∃ (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (x0 : RunHypF3.VPos), GlueF4.Reach4 F4_putsP F x0 ∧
    @Eq (CallE ~> CFGtop) (outRunner (mcfg_ctx F) R).ctx (mcfg_ctx F) ∧
    ¬ LibCallLaw (outRunner (mcfg_ctx F) R) := by
  obtain ⟨F, x0, -, fv, addr, aid, hR, -, -, -, -, hc⟩ := puts_callOutSpec
  exact ⟨F, x0, hR, rfl, not_libCallLaw_out _ R _ _ _ _ _ (hc (DTYPE_Base (DTYPE_I 32))
    (DTYPE_Base DTYPE_Pointer) .CC_Ccc)⟩

/-- Contrast: `VRunner (mcfg_ctx F)` has the law (`libCallLaw_VRunner`). -/
example (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (R : Type) :
    LibCallLaw (VRunner (mcfg_ctx F) R) := libCallLaw_VRunner _ R

/-- The glue's callee runner (`GlueF1.rK`) has the law. -/
example (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (K : exc ⊕ dvalue → CFGtop T) : LibCallLaw (Equiv.Whole.GlueF1.rK F K) :=
  Equiv.Whole.GlueF4.libCallLaw_rK F K

/-- `@main`'s runner (`bindRunner` with `mainK`, under `run_exc`) has the law. -/
example (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {A : Type}
    (K : exc ⊕ A → CFGtop (exc ⊕ dvalue)) :
    LibCallLaw (excRunner (bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK) K) :=
  Equiv.Whole.GlueF4.libCallLaw_main F K

end Puts

/-! ## Route C's `declFix` is needed: `puts.ll` at `X := bot` -/

section RouteC
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole.ExamplesRunF4 Equiv.Whole.GlueF4

/-- `initModule F4_putsM` finishes at the zero oracle (kernel evaluation). -/
theorem init_puts_o0 : ∃ s1 : St, (haveI : Who := Who.main;
    (initModule F4_putsM : M Unit).run Orc.zero { mem := Mem.empty } = .ret [] (.ok (), s1)) := by
  letI : Who := Who.main
  have h : (match (initModule F4_putsM : M Unit).run Orc.zero { mem := Mem.empty } with
      | .ret [] (.ok (), _) => true | _ => false) = true := by decide +kernel
  split at h
  · rename_i s1 heq; exact ⟨s1, heq⟩
  · cases h

/-- **The raw run at the bottom approximant diverges**: from `puts.ll`'s post-`initModule` state,
`@main`'s entry segment run with every call answered by `SemM.bot` (`GlueF1.entryL`, without
`declFix`) is `.div` (kernel evaluation). The block's only instruction before `ret` is the call of
the declaration `@puts`, which `bot` never answers. The fuel `n` only sets `SegL.fuel`, not
`.run`, so the `∀ n` is uniform: the kernel check at `n = 0` covers every `n`. -/
theorem entryL_bot_div {s1 : St}
    (hi : (haveI : Who := Who.main;
      (initModule F4_putsM : M Unit).run Orc.zero { mem := Mem.empty } = .ret [] (.ok (), s1)))
    (n : Nat) :
    ∃ l, (Equiv.Whole.GlueF1.entryL F4_putsM Orc.zero 0 F4_putsM.funcs[0] [] s1 n).run
      (fun _ => SemM.bot) = .div l := by
  have h : (haveI : Who := Who.main;
      match (initModule F4_putsM : M Unit).run Orc.zero { mem := Mem.empty } with
      | .ret [] (.ok (), s1) =>
        (match (Equiv.Whole.GlueF1.entryL F4_putsM Orc.zero 0 F4_putsM.funcs[0] [] s1 0).run
          (fun _ => SemM.bot) with
         | .div _ => true | _ => false)
      | _ => false) = true := by decide +kernel
  rw [hi] at h
  simp only at h
  split at h
  · rename_i l heq; exact ⟨l, heq⟩
  · cases h

set_option maxRecDepth 100000 in
/-- LLVM2Lean's whole run of `puts.ll` at the zero oracle writes `hi\n` (kernel evaluation of the
driver). -/
theorem exec_puts :
    ∃ y o', Exec.run {} F4_putsM (Exec.callSetup F4_putsM 0 []) Orc.zero
      (fun _ _ _ => ()) 1000 () = (.done #[Event.out 1 [104, 105, 10]] y, o') := by
  have h : (match Exec.run {} F4_putsM (Exec.callSetup F4_putsM 0 []) Orc.zero
      (fun _ _ _ => ()) 1000 () with
    | (.done out _, _) => decide (out = #[Event.out 1 [104, 105, 10]])
    | _ => false) = true := by decide +kernel
  split at h
  · rename_i out y o' heq
    simp only [decide_eq_true_eq] at h
    subst h
    exact ⟨y, o', heq⟩
  · cases h

/-- **`Module.call` of `@main` returns**, from the same post-`initModule` state, and its events
are a prefix of the whole run's `[out 1 "hi\n"]`: the call of `@puts` is answered by its real
meaning. (`exec_puts`, through `runAt_of_done`, as `LibEndsF4Reached.call_orcW_prefix`.) -/
theorem call_puts_ret {s1 : St}
    (hi : (haveI : Who := Who.main;
      (initModule F4_putsM : M Unit).run Orc.zero { mem := Mem.empty } = .ret [] (.ok (), s1))) :
    ∃ l r, (haveI : Who := Who.main; (Module.call {} F4_putsM ⟨.fn 0, [], [], {}⟩ : M Ret)).run
      Orc.zero s1 = .ret l r ∧ ∃ l', l ++ l' = [Event.out 1 [104, 105, 10]] := by
  letI : Who := Who.main
  obtain ⟨y, o', he⟩ := exec_puts
  have h1 := Exec.runAt_of_done {} F4_putsM 0 [] _ _ _ _ _ _ _ he
  rw [← Equiv.Whole.Glue.runL_nil] at h1
  unfold Equiv.Whole.runL runSetup Equiv.Whole.mainSetupG at h1
  rw [bind_assoc, SemM.run_bind, show St.init = ({ mem := Mem.empty } : St) from rfl, hi] at h1
  simp only [T.ret_bind, T.prepend_nil, pure_bind] at h1
  rw [runM_call_rootStack, SemM.run_bind] at h1
  revert h1
  cases hc : (Module.call {} F4_putsM ⟨.fn 0, [], [], {}⟩ : M Ret).run Orc.zero s1 with
  | div _ =>
    intro h1
    simp only [Functor.map, T.bind, T.div_bind] at h1
    cases h1
  | ret l r =>
    intro h1
    refine ⟨l, r, rfl, ?_⟩
    obtain ⟨r1, s'⟩ := r
    cases r1 with
    | error e =>
      simp only [T.ret_bind, Functor.map, T.bind, T.prepend] at h1
      injection h1 with h1
      exact ⟨[], by simpa using h1⟩
    | ok a =>
      simp only [T.ret_bind] at h1
      revert h1
      cases (SemM.run (runM (sem {} F4_putsM) (MState.ret a rootStack)) Orc.zero s') with
      | ret l2 _ =>
        intro h1
        simp only [T.prepend, Functor.map, T.bind] at h1
        injection h1 with h1
        exact ⟨l2, by simpa using h1⟩
      | div _ =>
        intro h1
        simp only [T.prepend, Functor.map, T.bind] at h1
        cases h1

/-- **Route C's `declFix` is needed** (rule 6, the necessity half): on
`puts.ll`'s real post-`initModule` state at the zero oracle, `@main`'s entry segment run raw at the
bottom approximant `X := bot` diverges at the `@puts` call (`entryL_bot_div`), while the real
`Module.call` of `@main` from the same state returns (`call_puts_ret`) and the program writes
`hi\n` (`exec_puts`). A run clause on the raw `cl.run X`, quantified over approximants `X` of
`Module.call`, is false at `X := bot` on this segment; `entryL4` runs the block under
`declFix m X`, which answers declarations by `Module.call` at every `X`. -/
theorem declFix_needed : ∃ s1 : St, (haveI : Who := Who.main;
    (initModule F4_putsM : M Unit).run Orc.zero { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
    (∀ n, ∃ l, (Equiv.Whole.GlueF1.entryL F4_putsM Orc.zero 0 F4_putsM.funcs[0] [] s1 n).run
      (fun _ => SemM.bot) = .div l) ∧
    (∃ l r, (haveI : Who := Who.main; (Module.call {} F4_putsM ⟨.fn 0, [], [], {}⟩ : M Ret)).run
      Orc.zero s1 = .ret l r ∧ ∃ l', l ++ l' = [Event.out 1 [104, 105, 10]]) := by
  obtain ⟨s1, hi⟩ := init_puts_o0
  exact ⟨s1, hi, entryL_bot_div hi, call_puts_ret hi⟩

end RouteC

end Equiv.Whole.LibCallLawExamples
