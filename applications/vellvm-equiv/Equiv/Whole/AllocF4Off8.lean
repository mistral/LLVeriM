import Equiv.Whole.AllocF4Off4

/-!
# The D-0009 heap control in Lean (`mallocoff8.ll`)

The control half of the D-0009 heap pair (rule 6); the
mutation is `AllocF4Off4.not_alignedOn4_off4` on `mallocoff4.ll`, which differs only in the
offsets (`4`/`8` in place of `8`/`12`) and in the final `trunc` (absent there).

`mallocoff8.ll`: `p = malloc(16); q = gep i8 p, 8; store i32 7, q, align 4; r = gep i8 p, 12;
store i32 0, r, align 4; v = load i64, q, align 8; w = trunc v; ret w`. Vellvm returns `7`
(`mallocoff8.vellvm-i.json`), and so does LLVM2Lean at `Orc.zero` (`off8_ret`).

* `opos_steps`: from `@main`'s entry, every `VSteps4`-reachable position has the entry's code with
  its first `k ≤ 7` instructions run. The `malloc` head steps only by `LibCallStep.intr`
  (`VStep4.lib_of_intr`), which `RunsTo.det` fixes to `malloc_step`'s state and whose log entry
  for `p`'s allocation id is `⟨nk, _, mallocAlign⟩`. The `gep`/`store` heads step only to the state
  `gep0_step`/`store_step` give (`step_det`: a `VStep` by `RunsTo.det`; `LibCallStep.intr` has no
  intrinsic there; `LibCallStep.io` would make the instruction's run reach an `IO_stdout` event).
  Up to the `load`, the locals hold `p = nk`, `q = nk + 8`, `r = nk + 12`, all of `p`'s id.
* `alignedOn4_off8`: hence no reached position is `BadAlign` under `GlueF4.withLogG`: the stores
  (`align 4`) are at offsets `8` and `12` of the `8`-aligned allocation, the `load` (`align 8`) at
  offset `8`; every other head has no access (`headAccess = none`).

Unconditional; standard axioms only. No F4 definition is changed.
-/

namespace Equiv.Whole.AllocF4Off8
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Ctl
open Equiv.Whole.RunHypF3Reach (store_step store_base)
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
attribute [local simp] ExamplesRunCommon.t2d_Function ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array
set_option linter.unusedSimpArgs false
open Equiv.Whole.AllocF4Off4

@[local simp] theorem typ_to_dtyp_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem typ_to_dtyp_Pointer (env) (t) :
    typ_to_dtyp env (TYPE_Pointer t) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def off8P : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/f4-examples/mallocoff8.v.ast"
def off8M : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/f4-examples/mallocoff8.ll"
def off8V : VProg := vellvm_prog% "docs/hypotheses/f4-examples/mallocoff8.v.ast"

set_option maxRecDepth 100000 in
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit in
/-- LLVM2Lean at `Orc.zero`: the aligned `load i64, align 8` at `malloc(16) + 8` runs, and `main`
returns `i32 7`. -/
theorem off8_ret : retOf (Exec.run {} off8M (Exec.callSetup off8M 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 7)) := by decide +kernel

theorem inF4_off8 : Equiv.Fragment.InF4 off8P := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_off8 : lower off8P = off8V := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs off8P) = some ([], []) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "malloc")) (callee_attrs off8P) = some ([], [[]]) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs off8P = C at h0 h1 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1
  simp [h0, h1, off8P, off8V, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem hba_off8 : mcfg_block_addresses (lower off8P) = [] := by rw [lower_off8]; decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_off8 : Equiv.Ops.MemInvInitF4.ModF4 (lower off8P) off8M where
  globals := lower_off8 ▸ Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_off8]; decide +kernel
  nodup := by rw [lower_off8]; decide +kernel
  noKernel := by decide +kernel

def off8Df : definition dtyp (cfg dtyp) := off8V.m_definitions[0]!
def off8B0 : block dtyp := (blks (df_instrs off8Df))[0]!
set_option maxRecDepth 10000 in
theorem off8_defs : off8V.m_definitions = [off8Df] := by unfold off8Df off8V; rfl
set_option maxRecDepth 10000 in
theorem off8_globs : off8V.m_globals = [] := by unfold off8V; rfl
set_option maxRecDepth 10000 in
theorem off8_facts : RM.find (init (df_instrs off8Df)) (ocfg_map (blks (df_instrs off8Df))) = some off8B0 ∧
    (df_args off8Df).length = 0 := ⟨rfl, rfl⟩


open Equiv.Whole.FreeF4Examples (mallocI c16 mallocE nk np mallocSt ptrv malloc_step)

abbrev wI : raw_id := Name (string% "w")
abbrev c12 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D1 (Decimal.D2 Decimal.Nil))))
abbrev truncI : instr dtyp :=
  INSTR_Op (OP_Conversion (CONV_Pure (Trunc false false)) i64 (EXP_Ident (ID_Local vI)) i32)

/-- `@main`'s code in `mallocoff8.ll`. -/
abbrev code8 (m1 m2 m3 m4 m5 m6 m7 : List (metadata dtyp)) : code dtyp :=
  [mallocI pI m1, ((IId qI, gepI c8), m2),
    ((IVoid 0, INSTR_Store (i32, c7) (ptrT, EXP_Ident (ID_Local qI)) [al4]), m3),
    ((IId rI, gepI c12), m4),
    ((IVoid 1, INSTR_Store (i32, c0) (ptrT, EXP_Ident (ID_Local rI)) [al4]), m5),
    ((IId vI, INSTR_Load i64 (ptrT, EXP_Ident (ID_Local qI)) [al8]), m6),
    ((IId wI, truncI), m7)]

set_option maxRecDepth 10000 in
theorem off8_code : ∃ m1 m2 m3 m4 m5 m6 m7, off8B0.blk_code = code8 m1 m2 m3 m4 m5 m6 m7 ∧
    metadata_range m1 = none := by
  refine ⟨_, _, _, _, _, _, _, rfl, ?_⟩; with_unfolding_all rfl

set_option maxRecDepth 10000 in
theorem off8_term : ∃ iid dt op md, off8B0.blk_term = ((iid, TERM_Ret (dt, op)), md) := ⟨_, _, _, _, rfl⟩

def dv12 : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos (Decimal.D1 (Decimal.D2 Decimal.Nil)))))))
theorem atom_c12 (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some i64) c12 = some dv12 := rfl

/-! ## One step from a known head -/

/-- At a non-call, non-intrinsic head whose instruction runs from `s` to `s1`, every `VStep4` goes to
`s1` with the code's tail and the log kept. -/
theorem step_det {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s s1 : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false) (hli : GlueF4.libIntr? i = none)
    (hla : ∀ s s' (l l' : N → Option LogE), logAfter F i s s' l l' → l' = l)
    (hr : RunsTo F (denote_instr i fr.va) s () s1) (h : GlueF4.VStep4 q F ⟨fr, cs, s, log⟩ y) :
    y = ⟨{ fr with code := c }, cs, s1, log⟩ := by
  rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
  · obtain ⟨s', log', rfl, hr', hl'⟩ := RunHypF3Ctl.vstep_instr_inv hc hnc hv
    rw [(RunHypF3Reach.RunsTo.det hr' hr).2, hla _ _ _ _ hl']
  · cases hl with
    | intr _ _ _ _ _ _ _ _ _ hc' hn =>
      rw [hc] at hc'; cases hc'; rw [hli] at hn; cases hn
    | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' hrun =>
      rw [hc] at hc'; cases hc'
      obtain ⟨h1, k', h2, -⟩ := hrun (VRunner (mcfg_ctx F) Unit) rfl (libCallLaw_VRunner _ _)
        (fun _ => Ret ())
      have h3 := hr (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
      simp only [VRunner, VRun_ret] at h3
      exact (GlueExamples.TauTo_ret_vis h3 (h1.trans h2)).elim

/-- At a non-call, non-intrinsic head, every `VStep4` drops the head and keeps the frame's other
fields and the callers. -/
theorem step_shape {q : mcfg dtyp} {F : FTab} {fr : VFrm} {i : VInstrT} {c : code dtyp}
    {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos}
    (hc : fr.code = i :: c) (hnc : isCall i = false) (hli : GlueF4.libIntr? i = none)
    (h : GlueF4.VStep4 q F ⟨fr, cs, s, log⟩ y) : y.callers = cs ∧ y.top = { fr with code := c } := by
  rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
  · obtain ⟨s', log', rfl, -⟩ := RunHypF3Ctl.vstep_instr_inv hc hnc hv
    exact ⟨rfl, rfl⟩
  · cases hl with
    | intr _ _ _ _ _ _ _ _ _ hc' hn =>
      rw [hc] at hc'; cases hc'; rw [hli] at hn; cases hn
    | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' =>
      rw [hc] at hc'; cases hc'; exact ⟨rfl, rfl⟩

/-! ## The reachable positions -/

/-- `p`'s 16 bytes at `nk st0` are owned by `np st0`. -/
def Own (st0 s : FusedS) : Prop :=
  ∀ j < 16, ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s.1)
    (Z.ofInt ((nk st0).toInt + (j : Nat))) = some (mb, some (np st0))

/-- The state after the first `k` instructions: the entry's state at `k = 0`; up to the `load`
(`k ≤ 5`) the `malloc` log entry, `p`, ownership of `p`'s bytes, and `q`/`r` once defined. -/
def OSt (st0 : FusedS) (k : Nat) (s : FusedS) (l : N → Option LogE) : Prop :=
  (k = 0 → s = st0 ∧ l = fun _ => none) ∧
  (1 ≤ k → k ≤ 5 → (∃ sz, l (np st0) = some ⟨nk st0, sz, GlueF4.mallocAlign⟩) ∧
    Maps.lookup pI (locals s) = some (ptrv (nk st0) (np st0)) ∧ Own st0 s ∧
    (2 ≤ k → ∃ aq : Z, aq.toInt = (nk st0).toInt + 8 ∧ Maps.lookup qI (locals s) = some (ptrv aq (np st0))) ∧
    (4 ≤ k → ∃ ar : Z, ar.toInt = (nk st0).toInt + 12 ∧ Maps.lookup rI (locals s) = some (ptrv ar (np st0))))

def OPos (fr0 : VFrm) (st0 : FusedS) (x : VPos) : Prop :=
  x.callers = [] ∧ x.top.va = fr0.va ∧ x.top.term = fr0.term ∧
    ∃ k ≤ 7, x.top.code = fr0.code.drop k ∧ OSt st0 k x.st x.log

theorem ss32 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp (DTYPE_Base (DTYPE_I 32))).toNat = 4 := by
  decide +kernel

/-- The `store i32 _, ptr %y, align 4` at `nk + off` (`off + 4 ≤ 16`, `4 ∣ off`) runs. -/
theorem store_ok (F : FTab) (n : int_ast) (ve : exp dtyp) (y : raw_id) (md : List (metadata dtyp))
    (va : Option _) (st0 s : FusedS) (dv : dvalue_base) (hv : atomVal (locals s) (some i32) ve = some (DVALUE_Base dv))
    (a : Z) (off : Nat) (ha : a.toInt = (nk st0).toInt + off) (h16 : off + 4 ≤ 16) (h4 : (4:Int) ∣ off)
    (hy : Maps.lookup y (locals s) = some (ptrv a (np st0))) (hown : Own st0 s) :
    ∃ σ', memM_interp (E := MCFGEbot) (handle_memoryM (Store i32 (ptrv a (np st0)) (DVALUE_Base dv))) s.1 = Ret (σ', ()) ∧
      RunsTo F (denote_instr ((IVoid n, INSTR_Store (i32, ve) (ptrT, EXP_Ident (ID_Local y)) [al4]), md) va)
        s () (σ', s.2) := by
  have hdvd : (8:Int) ∣ (nk st0).toInt := RunHypF3frExamples.nk_dvd8 _
  obtain ⟨σ', hst⟩ := store_base (DTYPE_I 32) dv s.1 a (np st0) (fun i hi => by
    have hi' : i < 4 := by rw [ss32] at hi; exact hi
    have := hown (off + i) (by omega)
    rwa [show (nk st0).toInt + ((off + i : Nat) : Int) = a.toInt + (i : Int) by push_cast; omega] at this)
  exact ⟨σ', hst, store_step F n i32 ptrT ve (EXP_Ident (ID_Local y)) [al4] md va s _ (a, some [np st0]) σ' hv hy
    (fun msg => RunHypF3Pairs.halK a _ _ 4 rfl (by show (4:Int) ∣ _; omega) msg) hst⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem opos_step {q : mcfg dtyp} {F : FTab} {fr0 : VFrm} {st0 : FusedS}
    {m1 m2 m3 m4 m5 m6 m7 : List (metadata dtyp)}
    (hc0 : fr0.code = code8 m1 m2 m3 m4 m5 m6 m7) (hm1 : metadata_range m1 = none)
    {iid : instr_id} {dt : dtyp} {op : exp dtyp} {md : List (metadata dtyp)}
    (ht0 : fr0.term = ((iid, TERM_Ret (dt, op)), md))
    {x y : VPos} (hx : OPos fr0 st0 x) (h : GlueF4.VStep4 q F x y) : OPos fr0 st0 y := by
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hk, hva, ht, k, hk7, hc, hS0, hS⟩ := hx
  simp only at hk hva ht hc hS0 hS
  subst hk
  rw [hc0] at hc
  have fin : ∀ k' ≤ 7, ∀ (z : VPos), z.callers = [] →
      z.top = { fr with code := (code8 m1 m2 m3 m4 m5 m6 m7).drop k' } → OSt st0 k' z.st z.log →
      OPos fr0 st0 z := fun k' hk' z h1 h2 h3 =>
    ⟨h1, by rw [h2]; exact hva, by rw [h2]; exact ht, k', hk', by rw [h2, hc0], h3⟩
  have hdvd : (8:Int) ∣ (nk st0).toInt := RunHypF3frExamples.nk_dvd8 _
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  · -- `%p = malloc(16)`
    obtain ⟨hs0, hl0⟩ := hS0 rfl
    subst hl0
    rw [hs0] at h
    simp only [List.drop] at hc
    have hl := GlueF4.VStep4.lib_of_intr (x := ⟨fr, [], st0, fun _ => none⟩) hc rfl h
    cases hl with
    | intr _ _ _ _ _ s' _ log' _ hc' _ hr hla' =>
      rw [hc] at hc'; cases hc'
      obtain ⟨-, rfl⟩ := RunHypF3Reach.RunsTo.det hr (malloc_step F pI m1 hm1 fr.va st0)
      have hp1 : Maps.lookup pI (locals (mallocSt st0 pI)) = some (ptrv (nk st0) (np st0)) :=
        RMLaw.lookup_add_eq _ _ _
      have hM : GlueF4.isMallocExp mallocE = true := by decide +kernel
      unfold GlueF4.logAfterLib at hla'
      simp only [hM, ↓reduceIte] at hla'
      obtain ⟨v, vb, w, base, aid, -, -, hw, hp, rfl⟩ := hla'
      rw [hp1] at hw; cases hw
      simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine fin 1 (by omega) _ rfl rfl ⟨fun h => absurd h (by omega), fun _ _ => ⟨⟨(dvalue_base_int_unsigned vb).to_N, by simp⟩, hp1,
        fun j hj => ⟨_, Equiv.Bridge.read_allocHeap_in _ _ _ _ j (by rw [bytes16_len]; exact hj)⟩,
        fun h => absurd h (by omega), fun h => absurd h (by omega)⟩⟩
    | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' _ hn' =>
      rw [hc] at hc'; cases hc'; cases hn'
  · -- `%q = gep i8, ptr %p, i64 8`
    obtain ⟨⟨sz, hlog⟩, hp, hown, -, -⟩ := hS (by omega) (by omega)
    simp only [List.drop] at hc
    obtain ⟨k8, sz8, hst8, hk8, hsz8⟩ := RunHypF3Pairs.steps1_of 8 _ (by decide +kernel : RunHypF3Pairs.isSteps1 8
      (Vellvm.Semantics.Operations.Gep.gep_steps AllocF4Off4.i8 [dv8]) = true)
    obtain ⟨aq, haq, rq⟩ := gep0_step F qI c8 m2 fr.va s dv8 atom_c8 k8 sz8 hst8 (by decide +kernel) hsz8
      (nk st0) _ hp
    obtain rfl := step_det hc rfl rfl (fun _ _ _ _ hl => hl) rq h
    refine fin 2 (by omega) _ rfl rfl ⟨fun h => absurd h (by omega), fun _ _ => ⟨⟨sz, hlog⟩, ?_, hown,
      fun _ => ⟨aq, by omega, RMLaw.lookup_add_eq _ _ _⟩, fun h => absurd h (by omega)⟩⟩
    rw [locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hp
  · -- `store i32 7, ptr %q, align 4`
    obtain ⟨⟨sz, hlog⟩, hp, hown, hq, -⟩ := hS (by omega) (by omega)
    obtain ⟨aq, haq, hq⟩ := hq (by omega)
    simp only [List.drop] at hc
    obtain ⟨σ3, hst3, r3⟩ := store_ok F 0 c7 qI m3 fr.va st0 s _ rfl aq 8 haq (by omega) (by omega) hq hown
    obtain rfl := step_det hc rfl rfl (fun _ _ _ _ hl => hl) r3 h
    exact fin 3 (by omega) _ rfl rfl ⟨fun h => absurd h (by omega), fun _ _ => ⟨⟨sz, hlog⟩, hp,
      fun j hj => RunHypF3Pairs.owned_store hst3 _ _ (hown j hj), fun _ => ⟨aq, haq, hq⟩,
      fun h => absurd h (by omega)⟩⟩
  · -- `%r = gep i8, ptr %p, i64 12`
    obtain ⟨⟨sz, hlog⟩, hp, hown, hq, -⟩ := hS (by omega) (by omega)
    obtain ⟨aq, haq, hq⟩ := hq (by omega)
    simp only [List.drop] at hc
    obtain ⟨k12, sz12, hst12, hk12, hsz12⟩ := RunHypF3Pairs.steps1_of 12 _ (by decide +kernel :
      RunHypF3Pairs.isSteps1 12 (Vellvm.Semantics.Operations.Gep.gep_steps AllocF4Off4.i8 [dv12]) = true)
    obtain ⟨ar, har, rr⟩ := gep0_step F rI c12 m4 fr.va s dv12 atom_c12 k12 sz12 hst12 (by decide +kernel)
      hsz12 (nk st0) _ hp
    obtain rfl := step_det hc rfl rfl (fun _ _ _ _ hl => hl) rr h
    refine fin 4 (by omega) _ rfl rfl ⟨fun h => absurd h (by omega), fun _ _ => ⟨⟨sz, hlog⟩, ?_, hown,
      fun _ => ⟨aq, haq, ?_⟩, fun _ => ⟨ar, by omega, RMLaw.lookup_add_eq _ _ _⟩⟩⟩
    · rw [locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hp
    · rw [locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hq
  · -- `store i32 0, ptr %r, align 4`
    obtain ⟨⟨sz, hlog⟩, hp, hown, hq, hr⟩ := hS (by omega) (by omega)
    obtain ⟨aq, haq, hq⟩ := hq (by omega)
    obtain ⟨ar, har, hr⟩ := hr (by omega)
    simp only [List.drop] at hc
    obtain ⟨σ5, hst5, r5⟩ := store_ok F 1 c0 rI m5 fr.va st0 s _ rfl ar 12 har (by omega) (by omega) hr hown
    obtain rfl := step_det hc rfl rfl (fun _ _ _ _ hl => hl) r5 h
    exact fin 5 (by omega) _ rfl rfl ⟨fun h => absurd h (by omega), fun _ _ => ⟨⟨sz, hlog⟩, hp,
      fun j hj => RunHypF3Pairs.owned_store hst5 _ _ (hown j hj), fun _ => ⟨aq, haq, hq⟩,
      fun _ => ⟨ar, har, hr⟩⟩⟩
  · -- `%v = load i64, ptr %q, align 8`
    simp only [List.drop] at hc
    obtain ⟨h1, h2⟩ := step_shape hc rfl rfl h
    exact fin 6 (by omega) y h1 h2 ⟨fun h => absurd h (by omega), fun _ h => absurd h (by omega)⟩
  · -- `%w = trunc i64 %v to i32`
    simp only [List.drop] at hc
    obtain ⟨h1, h2⟩ := step_shape hc rfl rfl h
    exact fin 7 (by omega) y h1 h2 ⟨fun h => absurd h (by omega), fun _ h => absurd h (by omega)⟩
  · -- `ret`: nothing steps
    simp only [List.drop] at hc
    rcases h with ⟨⟨hv, -⟩ | ⟨hl, -⟩, -⟩
    · exact absurd hv (RunHypF3Ctl.vstep_ret_nil hc _ _ _ _ (ht.trans ht0))
    · cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

theorem opos_steps {q : mcfg dtyp} {F : FTab} {fr0 : VFrm} {st0 : FusedS}
    {m1 m2 m3 m4 m5 m6 m7 : List (metadata dtyp)}
    (hc0 : fr0.code = code8 m1 m2 m3 m4 m5 m6 m7) (hm1 : metadata_range m1 = none)
    {iid : instr_id} {dt : dtyp} {op : exp dtyp} {md : List (metadata dtyp)}
    (ht0 : fr0.term = ((iid, TERM_Ret (dt, op)), md))
    {x y : VPos} (hx : OPos fr0 st0 x) (h : GlueF4.VSteps4 q F x y) : OPos fr0 st0 y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (opos_step hc0 hm1 ht0 hx h1)

/-! ## No reached position is misaligned -/

/-- An access through the local `y` that holds `ptrv a aid`, with `aid` logged at `le`, is aligned
when the access alignment divides `le`'s alignment and `a`'s offset from `le`'s base. -/
theorem not_bad_local {F : FTab} {x : VPos} {t : dtyp} {kk : N} {du : dtyp} {y : raw_id} {a : Z}
    {aid : N} {le : LogE} (hh : headAccess x = some (t, kk, du, EXP_Ident (ID_Local y)))
    (hy : Maps.lookup y (locals x.st) = some (ptrv a aid)) (hl : x.log aid = some le)
    (hok : kk.toNat ∣ le.align.toNat ∧ (kk.toNat : Int) ∣ a.toInt - le.base.toInt) :
    ¬ RunHypF3.BadAlign F x := by
  rintro ⟨t', k', du', e', v, addr, aid', le', hh', hev, hp, hle, hn⟩
  rw [hh] at hh'
  cases hh'
  have hev' : EvalTo F (some du) (EXP_Ident (ID_Local y)) x.st (ptrv a aid) := by
    intro _ _ r _ k
    exact VRun_atom r _ _ k _ _ (by simp only [atomVal, hy])
  cases RunHypF3Reach.EvalTo.det hev hev'
  simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  rw [hl] at hle
  cases hle
  exact hn hok

theorem headAccess_withLogG (q : mcfg dtyp) (x : VPos) :
    headAccess (GlueF4.withLogG q x) = headAccess x := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **Control** (rule 6, D-0009 heap): no position of Vellvm's run of `mallocoff8.ll` is
`BadAlign` under `GlueF4.withLogG`. Unconditional: every premise is a conjunct of `Reach4`. The
mutation is `AllocF4Off4.not_alignedOn4_off4` (`mallocoff4.ll`). -/
theorem alignedOn4_off8 : ∀ F x, GlueF4.Reach4 off8P F x →
    ¬ RunHypF3.BadAlign F (GlueF4.withLogG (lower off8P) x) := by
  intro F x hR
  obtain ⟨fv, a, s0, x0, -, he, hs, -, -, -, -⟩ := hR
  rw [lower_off8] at he
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hfind, -, -, -, rfl⟩ := he
  rw [off8_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst hdf
  rw [off8_facts.1] at hfind
  cases hfind
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, hc0, hm1⟩ := off8_code
  obtain ⟨iid, dt, op, md, ht0⟩ := off8_term
  have hpos := opos_steps (fr0 := entryFrm off8Df off8B0 (some va)) (st0 := callStV s0 σ2 bs)
    hc0 hm1 ht0 ⟨rfl, rfl, rfl, 0, by omega, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega)⟩ hs
  obtain ⟨-, -, -, k, hk7, hc, hS0, hS⟩ := hpos
  have hc' : x.top.code = (code8 m1 m2 m3 m4 m5 m6 m7).drop k := by rw [hc]; exact congrArg _ hc0
  have hnone : headAccess x = none → ¬ RunHypF3.BadAlign F (GlueF4.withLogG (lower off8P) x) :=
    fun h => RunHypF3Ctl.not_badAlign_of_none (by rw [headAccess_withLogG]; exact h)
  have h8 : GlueF4.mallocAlign.toNat = 8 := rfl
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  · exact hnone (by unfold headAccess; rw [hc']; rfl)
  · exact hnone (by unfold headAccess; rw [hc']; rfl)
  · obtain ⟨⟨sz, hlog⟩, -, -, hq, -⟩ := hS (by omega) (by omega)
    obtain ⟨aq, haq, hq⟩ := hq (by omega)
    refine not_bad_local (t := i32) (kk := accAlign i32 [al4]) (du := ptrT) (y := qI) (a := aq) ?_ hq
      (show (x.log _).or _ = _ by rw [hlog]; rfl) ?_
    · rw [headAccess_withLogG]; unfold headAccess; rw [hc']; rfl
    · rw [show (accAlign i32 [al4]).toNat = 4 by decide +kernel, h8]
      exact ⟨by decide, by dsimp only; rw [haq]; omega⟩
  · exact hnone (by unfold headAccess; rw [hc']; rfl)
  · obtain ⟨⟨sz, hlog⟩, -, -, -, hr⟩ := hS (by omega) (by omega)
    obtain ⟨ar, har, hr⟩ := hr (by omega)
    refine not_bad_local (t := i32) (kk := accAlign i32 [al4]) (du := ptrT) (y := rI) (a := ar) ?_ hr
      (show (x.log _).or _ = _ by rw [hlog]; rfl) ?_
    · rw [headAccess_withLogG]; unfold headAccess; rw [hc']; rfl
    · rw [show (accAlign i32 [al4]).toNat = 4 by decide +kernel, h8]
      exact ⟨by decide, by dsimp only; rw [har]; omega⟩
  · obtain ⟨⟨sz, hlog⟩, -, -, hq, -⟩ := hS (by omega) (by omega)
    obtain ⟨aq, haq, hq⟩ := hq (by omega)
    refine not_bad_local (t := i64) (kk := accAlign i64 [al8]) (du := ptrT) (y := qI) (a := aq) ?_ hq
      (show (x.log _).or _ = _ by rw [hlog]; rfl) ?_
    · rw [headAccess_withLogG]; unfold headAccess; rw [hc']; rfl
    · rw [show (accAlign i64 [al8]).toNat = 8 by decide +kernel, h8]
      exact ⟨by decide, by dsimp only; rw [haq]; omega⟩
  · exact hnone (by unfold headAccess; rw [hc']; rfl)
  · exact hnone (by unfold headAccess; rw [hc']; rfl)

open Equiv.Whole.FreeF4Examples (logAfter_malloc) in
set_option maxHeartbeats 1000000 in
/-- From a reached position at `code8`'s head, one library step and four instruction steps reach
the `load i64, ptr %q, align 8`, with `%q = nk + 8` of `malloc`'s allocation. -/
theorem off8_body_load {p : Equiv.Fragment.Prog} {F : FTab} (fr0 : VFrm) (st0 : FusedS)
    (log0 : N → Option LogE) (hR : GlueF4.Reach4 p F ⟨fr0, [], st0, log0⟩)
    {m1 m2 m3 m4 m5 m6 m7 : List (metadata dtyp)}
    (hc0 : fr0.code = code8 m1 m2 m3 m4 m5 m6 m7) (hm1 : metadata_range m1 = none) :
    ∃ x, GlueF4.Reach4 p F x ∧
      x.top.code = [((IId vI, INSTR_Load i64 (ptrT, EXP_Ident (ID_Local qI)) [al8]), m6), ((IId wI, truncI), m7)] ∧
      ∃ aq : Z, aq.toInt = (nk st0).toInt + 8 ∧ Maps.lookup qI (locals x.st) = some (ptrv aq (np st0)) := by
  have r1 : RunsTo F _ st0 () (mallocSt st0 pI) := malloc_step F pI m1 hm1 fr0.va st0
  have hR1 := hR.lib (.intr fr0 _ _ [] st0 _ log0 _ (string% "malloc") hc0 rfl r1
    (logAfter_malloc F pI m1 st0 _ log0 (nk st0) (np st0) (RMLaw.lookup_add_eq _ _ _)))
    (GlueF4.LibHeadOK.of_intr (n := string% "malloc") hc0 rfl) rfl
  have hp1 : Maps.lookup pI (locals (mallocSt st0 pI)) = some (ptrv (nk st0) (np st0)) :=
    RMLaw.lookup_add_eq _ _ _
  have hown1 : Own st0 (mallocSt st0 pI) := fun j hj =>
    ⟨_, Equiv.Bridge.read_allocHeap_in _ _ _ _ j (by rw [bytes16_len]; exact hj)⟩
  -- `%q = gep i8, ptr %p, i64 8`
  obtain ⟨k8, sz8, hst8, hk8, hsz8⟩ := RunHypF3Pairs.steps1_of 8 _ (by decide +kernel : RunHypF3Pairs.isSteps1 8
    (Vellvm.Semantics.Operations.Gep.gep_steps AllocF4Off4.i8 [dv8]) = true)
  obtain ⟨aq, haq, rq⟩ := gep0_step F qI c8 m2 fr0.va (mallocSt st0 pI) dv8 atom_c8 k8 sz8 hst8
    (by decide +kernel) hsz8 (nk st0) _ hp1
  have hR2 := reach_instr hR1 rfl rfl rfl rfl rq rfl rfl
  generalize hs2 : withLocals (mallocSt st0 pI) _ = s2 at hR2
  have hq2 : Maps.lookup qI (locals s2) = some (ptrv aq (np st0)) := by
    rw [← hs2]; exact RMLaw.lookup_add_eq _ _ _
  have hp2 : Maps.lookup pI (locals s2) = some (ptrv (nk st0) (np st0)) := by
    rw [← hs2, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hp1
  have hown2 : Own st0 s2 := by rw [← hs2]; exact hown1
  -- `store i32 7, ptr %q, align 4`
  obtain ⟨σ3, hst3, r3⟩ := store_ok F 0 c7 qI m3 fr0.va st0 s2 _ rfl aq 8 (by omega) (by omega)
    (by omega) hq2 hown2
  have hR3 := reach_instr hR2 rfl rfl rfl rfl r3 rfl rfl
  have hown3 : Own st0 (σ3, s2.2) := fun j hj => RunHypF3Pairs.owned_store hst3 _ _ (hown2 j hj)
  -- `%r = gep i8, ptr %p, i64 12`
  obtain ⟨k12, sz12, hst12, hk12, hsz12⟩ := RunHypF3Pairs.steps1_of 12 _ (by decide +kernel :
    RunHypF3Pairs.isSteps1 12 (Vellvm.Semantics.Operations.Gep.gep_steps AllocF4Off4.i8 [dv12]) = true)
  obtain ⟨ar, har, r4⟩ := gep0_step F rI c12 m4 fr0.va (σ3, s2.2) dv12 atom_c12 k12 sz12 hst12
    (by decide +kernel) hsz12 (nk st0) _ hp2
  have hR4 := reach_instr hR3 rfl rfl rfl rfl r4 rfl rfl
  generalize hs4 : withLocals (σ3, s2.2) _ = s4 at hR4
  have hr4 : Maps.lookup rI (locals s4) = some (ptrv ar (np st0)) := by
    rw [← hs4]; exact RMLaw.lookup_add_eq _ _ _
  have hq4 : Maps.lookup qI (locals s4) = some (ptrv aq (np st0)) := by
    rw [← hs4, locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact hq2
  have hown4 : Own st0 s4 := by rw [← hs4]; exact hown3
  -- `store i32 0, ptr %r, align 4`
  obtain ⟨σ5, hst5, r5⟩ := store_ok F 1 c0 rI m5 fr0.va st0 s4 _ rfl ar 12 (by omega) (by omega)
    (by omega) hr4 hown4
  have hR5 := reach_instr hR4 rfl rfl rfl rfl r5 rfl rfl
  exact ⟨_, hR5, rfl, aq, by omega, hq4⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **The control is not vacuous**: Vellvm's own run of `mallocoff8.ll`
reaches `@main`'s entry (`reach4_entry`, as in `AllocF4Off4.off4_entry_bad`), and `off8_body_load`
steps to the `load i64, ptr %q, align 8`, with `%q` at `malloc`'s base `+ 8` (`8 ∣` base). So the
`load` that `alignedOn4_off8` declares aligned is reached. -/
theorem reach4_off8_load : ∃ F x, GlueF4.Reach4 off8P F x ∧ ∃ (m6 m7 : List (metadata dtyp)) (st0 : FusedS) (aq : Z),
    x.top.code = [((IId vI, INSTR_Load i64 (ptrT, EXP_Ident (ID_Local qI)) [al8]), m6), ((IId wI, truncI), m7)] ∧
    aq.toInt = (nk st0).toInt + 8 ∧ (8:Int) ∣ (nk st0).toInt ∧
    Maps.lookup qI (locals x.st) = some (ptrv aq (np st0)) := by
  have hrv : Equiv.Whole.runV off8P = interpreter [string.ofString "todo"] (link_all [off8P] []) :=
    congrArg (fun a => interpreter [a] (link_all [off8P] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -, -, -, -, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [off8P] []) off8V off8Df lower_off8
      (by rw [← lower_off8]; exact hba_off8) (by decide +kernel)
      (by rw [off8_defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by rw [off8_globs]; intro g hg; cases hg)
      (by rw [off8_globs]; intro g hg; cases hg)
      (fun _ => (DVALUE_Base DVALUE_None, [])) (by rw [off8_globs]; intro g hg; cases hg)
      (by rw [off8_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  obtain ⟨hfind, hlen⟩ := off8_facts
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨σ1, va, hal, σ2, hst, -, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hcomb : combine_lists_varargs (df_args off8Df) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    generalize df_args off8Df = l at hlen
    match l, hlen with
    | [], _ => rfl
  let x0 : VPos := ⟨entryFrm off8Df off8B0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower off8P) F fv (mainArgs pa) s0 x0 := by
    rw [lower_off8]
    exact ⟨off8Df, off8B0, [], mainArgs pa, σ1, σ2, va, by rw [off8_defs]; simp,
      by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, hfind, hcomb, hal, hst, rfl⟩
  have hR : GlueF4.Reach4 off8P F x0 :=
    GlueF4.reach4_entry modF4_off8 hba_off8 (hrv ▸ h1) he (lower_off8 ▸ hV) (lower_off8 ▸ ⟨hnull_, htab_⟩) (lower_off8 ▸ hlib_) rfl
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, hc, hm1⟩ := off8_code
  obtain ⟨x, hRx, hcx, aq, haq, hq⟩ := off8_body_load x0.top x0.st x0.log hR hc hm1
  exact ⟨F, x, hRx, m6, m7, x0.st, aq, hcx, haq, RunHypF3frExamples.nk_dvd8 _, hq⟩

end Equiv.Whole.AllocF4Off8
