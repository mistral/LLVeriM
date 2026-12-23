import Equiv.Whole.UBFreeF4AlignLUBFree

/-!
# `align_bigglobal.ll`: UB-free in LLVM2Lean, not `AlignedRunL`

`align_bigglobal.ll` (D-0009, global over 128 bits; a D-0053 instance) is
`@g = global [32 x i8] c"\01..\20"` and `@main` is `%v = load i32, ptr @g, align 4; ret i32 %v`.
This module proves `UBFreeF4Examples.big_ubfree_not_alignedL_stmt` (`big_ubfree_not_alignedL`):

* `ubfreeL_big`: at every oracle (`LibOk` is not used), LLVM2Lean's run is not `.ub`.
  `initModule` returns (`InitModuleNoOomF4.initModule_ret_F4`), `@g` is block 1 of size 32 at
  alignment `Ty.globalAlign [32 x i8] = 16` (`big_blk1`), so the `load i32, align 4` passes its
  read check, and `loadU` refuses only with `.unsupported` (`big_call`). The `ret` returns
  (`big_tail`). The pattern is `UBFreeF4AlignLUBFree.ubfreeL_sg`.
* `not_alignedRunL_big`: at Vellvm's entry position (`entry_big`), `logG` holds `@g`'s own entry,
  with `declAlign [32 x i8] = 1`; `4 ∤ 1`, while `AlignLCand`'s global case is
  `Ty.globalAlign = 16`, which `4` divides. The pattern is
  `UBFreeF4AlignLExamples.not_alignedRunL_sg`.

Standard axioms only.
-/

namespace Equiv.Whole.UBFreeF4AlignBig

section Vellvm

open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.GlueF4 (logG withLogG globalLogE Reach4 GenvPin)
open Equiv.Whole.UBFreeF4 (BadAlignL AlignedRunL AlignLCand)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Arr (env) (n t) :
    typ_to_dtyp env (TYPE_Array n t) = DTYPE_Array false n (typ_to_dtyp env t) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

abbrev bigP := UBFreeF4Examples.bigP
def bigV : VProg := vellvm_prog% "docs/hypotheses/ubfree/align_bigglobal.v.ast"

set_option maxRecDepth 10000 in
theorem lower_big : lower bigP = bigV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [UBFreeF4Examples.bigP, bigV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, ft_exp.ftexp]

set_option maxRecDepth 100000 in
theorem modF4_big : Equiv.Ops.MemInvInitF4.ModF4 (lower bigP) UBFreeF4Examples.bigM where
  globals := by rw [lower_big]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_big]; decide +kernel
  nodup := by rw [lower_big]; decide +kernel
  noKernel := by decide +kernel

abbrev gName : raw_id := Name (string% "g")
abbrev vId : raw_id := Name (string% "v")
abbrev al4 : annotation dtyp := .ANN_align (Number.IntDecimal (Decimal.Pos (Decimal.D4 Decimal.Nil)))
abbrev i32 : dtyp := DTYPE_Base (DTYPE_I 32)
/-- `%v = load i32, ptr @g, align 4`. -/
abbrev ldG : instr_id × instr dtyp :=
  (IId vId, INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global gName)) [al4])

def bigG : global dtyp := bigV.m_globals[0]!
set_option maxRecDepth 10000 in
theorem big_defs : bigV.m_definitions = [bigV.m_definitions[0]!] := by unfold bigV; rfl
set_option maxRecDepth 10000 in
theorem bigV_globals : bigV.m_globals = [bigG] := by unfold bigG bigV; rfl
theorem bigG_ident : bigG.g_ident = gName := rfl
theorem bigG_typ : bigG.g_typ = DTYPE_Array false 32 (DTYPE_Base (DTYPE_I 8)) := rfl
theorem bigG_exp : bigG.g_exp.isSome = true := rfl
theorem big_da : declAlign bigG.g_typ [] = 1 := by decide +kernel
theorem big_acc : accAlign i32 [al4] = 4 := by decide +kernel
theorem big_toTy : Equiv.Bridge.toTy? bigG.g_typ = some (.arr 32 (.int 8)) := by decide +kernel
theorem big_ga : (LLVM2Lean.IR.Ty.arr 32 (.int 8)).globalAlign = 16 := by decide +kernel
set_option maxRecDepth 10000 in
theorem big_head : ∃ md c, (blks (df_instrs bigV.m_definitions[0]!))[0]!.blk_code = (ldG, md) :: c :=
  ⟨_, _, rfl⟩

set_option maxRecDepth 100000 in
/-- `align_bigglobal.ll`'s entry: a `Reach4` position at `%v = load i32, ptr @g, align 4`. -/
theorem entry_big : ∃ F x md c, Reach4 bigP F x ∧ x.top.code = (ldG, md) :: c ∧
    GenvPin (lower bigP) x.st ∧ ∀ aid, x.log aid = none := by
  obtain ⟨md, c, hc⟩ := big_head
  obtain ⟨F, x, hR, hx, hG, hl⟩ := BadLogGlobalsReach.reach4_main0_entry bigP UBFreeF4Examples.bigM
    bigV.m_definitions[0]! (blks (df_instrs bigV.m_definitions[0]!))[0]! modF4_big
    (by rw [lower_big]; decide +kernel) (by rw [lower_big]; decide +kernel)
    (by rw [lower_big]; decide +kernel) (by rw [lower_big]; decide +kernel)
    (by rw [lower_big, big_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold bigV; rfl) (by unfold bigV; rfl) (by unfold bigV; rfl)
  exact ⟨F, x, md, c, hR, hx.trans hc, hG, hl⟩

/-- **`¬ AlignedRunL` on `align_bigglobal.ll`** (D-0009, D-0053 instance): the entry
`load i32, ptr @g, align 4` is a `BadAlignL` position. Vellvm's log for `@g` (`logG`) has alignment
`declAlign [32 x i8] = 1`, and `4 ∤ 1`; LLVM2Lean's block alignment (`AlignLCand`,
`Ty.globalAlign`) is 16, and `4 ∣ 16`. -/
theorem not_alignedRunL_big : ¬ AlignedRunL bigP := by
  intro hA
  obtain ⟨F, x, md, c, hR, hc, hG, hl⟩ := entry_big
  have hg : bigG ∈ (lower bigP).m_globals := by rw [lower_big, bigV_globals]; simp
  obtain ⟨addr, aid, hb, -, -⟩ := hG bigG hg
  have hle : logG (lower bigP) x aid = some ⟨addr,
      Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp bigG.g_typ, declAlign bigG.g_typ []⟩ := by
    simp only [logG, hl aid, Option.none_or, globalLogE]
    rw [lower_big, bigV_globals]
    have hb' : Maps.lookup bigG.g_ident (globals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) := hb
    simp [hb', ptrOf, Equiv.Bridge.VPtr.aid?]
  refine hA F x hR ⟨i32, 4, DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Global bigG.g_ident), _, addr, aid,
    _, 16, ?_, BadLogGlobalsExamples.evalTo_global hb, rfl, hle, ?_, ?_, ?_, ?_⟩
  · rw [headAccess, hc]; show some (i32, accAlign i32 [al4], _, _) = _; rw [big_acc, bigG_ident]
  · show ¬ ((4 : N).toNat ∣ (declAlign bigG.g_typ []).toNat); rw [big_da]; decide
  · simp
  · exact .inl ⟨bigG, _, addr, _, hg, hb, rfl, big_toTy, by simp only [bigG_exp, ite_true, big_ga]⟩
  · decide

end Vellvm

/-! ## LLVM2Lean: `UBFreeL` at every oracle -/

section L

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L
open Equiv.Whole.UBFreeF4Examples (bigM)
open Equiv.Ops.MemInvInitF4 (initModule_run_inv heval_of)
open Equiv.Sim.InstrF4Mem (blockStep_load4 blockStep_load4_err run_eval_global EvalsTo)

/-- `align_bigglobal.ll`'s `ret i32 %v` after the `load`: the block returns. -/
theorem big_tail [Who] (o : Orc) (s : St) (x : PVal 32) (m' : Mem) (hp : s.mem.popFrame = .ok m') :
    ∃ v, (blockStep (instsB {} bigM (Module.call {} bigM) 0 bigM.funcs[0] 0 (.ret (some (.loc 0)))
      #[.int 32 x] [])).run o s =
      .ret [] (.ok (.inr (.ret v)), ((s.setMem m').setActive (s.setMem m').active.tail).setActs
        (s.setMem m').acts.tail) := by
  simp only [instsB]
  simp
  refine ⟨.int 32 x, run_blockStep_ret ?_ (run_leaveU_ret rfl rfl rfl rfl rfl hp)⟩
  have : bigM.funcs[0].retAttrs = {} := by decide +kernel
  simp only [this]
  simp [Equiv.Sim.Term.checkAttrs_empty_int]

/-- **`@main` of `align_bigglobal.ll` at any oracle**: it returns with no `atexit` handler, or
stops with an outcome that is not `.ub` (the `load i32, align 4`'s check passes on `@g`'s 32-byte,
16-aligned block; `loadU` refuses only `.unsupported`). -/
theorem big_call (o : Orc) (s₁ : St) (hrun : (letI : Who := Who.main; (IR.initModule bigM : M Unit)).run o St.init = .ret [] (.ok (), s₁))
    (hgl : s₁.addrs.globals[0]? = some ⟨1, 0, []⟩) (k : BlockMeta) (hk : s₁.mem.meta? 1 = some k)
    (hsz : k.size = 32) (hal : k.align = 16) (hlive : k.live = .alive) (hhid : k.hidden = false) :
    (∃ l v s₂, (haveI : Who := Who.main; (Module.call {} bigM ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.ok (.ret v), s₂) ∧ s₂.atexit.handlers = []) ∨
    (∃ l e s₂, (haveI : Who := Who.main; (Module.call {} bigM ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_of modF4_big) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval_of modF4_big) hrun
  rw [run_call_fn (fn := bigM.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 bigM.funcs[0] s₁ (by decide +kernel) hA
  generalize hs : enterSt {} 0 (bigM.funcs[0].attrs.meet {}) s₁ = s at hAs
  have hgs : s.addrs.globals[0]? = some ⟨1, 0, []⟩ := by rw [← hs]; exact hgl
  have hks : s.mem.meta? 1 = some k := by rw [← hs]; exact hk
  have hhs : s.atexit.handlers = [] := by rw [← hs]; exact hQ.2.1
  obtain ⟨m', hpop⟩ : ∃ m', s.mem.popFrame = .ok m' := by
    rw [← hs]; exact ⟨_, rfl⟩
  have hc : s.mem.check ⟨1, 0, []⟩ (Ty.int 32).storeSize (alignOr (.int 32) 4) .read = .ok k := by
    rw [Mem.check_eq_ok_iff]
    refine ⟨by decide, hks, (by rw [hlive]; decide), hhid, (by intro h; cases h), ?_, ?_, ?_,
      fun _ => Mem.reused_of_live_ne (by rw [hlive]; decide)⟩
    · rw [hsz]; decide
    · rw [hal]; decide
    · decide
  have hb : (blockStep (fnBody {} bigM (Module.call {} bigM) 0 bigM.funcs[0] (0, #[]))).run o s =
      (blockStep (instsB {} bigM (Module.call {} bigM) 0 bigM.funcs[0] 0 (.ret (some (.loc 0))) #[]
        [.load (.int 32) (.const (.global 0 0)) 4 false {} none {}])).run o s := by
    rw [fnBody_insts (b := bigM.funcs[0].blocks[0]) rfl]; rfl
  have hp : EvalsTo (#[] : Env) (.const (.global 0 0)) o s (.ptr (.val ⟨1, 0, []⟩)) := @run_eval_global _ #[] 0 ⟨1, 0, []⟩ o s hgs
  rcases Mem.loadU_cases s.mem (.int 32) (.val ⟨1, 0, []⟩) (alignOr (.int 32) 4) with hl | ⟨hl, -⟩
  · rw [Mem.load_eq (by decide) hc] at hl
    rcases Equiv.Sim.InstrF4Mem.intReadOK_or_barred s (.int 32) (.val ⟨1, 0, []⟩) (alignOr (.int 32) 4) with hR | hR
    · rw [blockStep_load4 _ _ _ _ _ _ _ _ _ _ _ _ _ o s hAs hp _ hR hl
        (Equiv.Sim.InstrF3.apply_empty _ trivial)] at hb
      obtain ⟨v, hv⟩ := big_tail o s _ m' hpop
      left
      exact ⟨_, _, _, run_runBM_ret (hb.trans hv), hhs⟩
    · right
      rw [Equiv.Sim.InstrF4Mem.blockStep_load4_barred _ _ _ _ _ _ _ _ _ _ _ _ _ o s hAs hp _ rfl hR] at hb
      refine ⟨[], Mem.addrBarredRead, s, runBM_error (b := bigM.funcs[0].blocks[0]) rfl ?_, fun w h => by simp [Mem.addrBarredRead, capBreachOut] at h⟩
      rw [← hb, fnBody_insts (b := bigM.funcs[0].blocks[0]) rfl]; rfl
  · right
    have herr : ∀ e, (e = Mem.unspecRead ∨ e = Mem.addrRead) →
        s.mem.loadU (.int 32) (.val ⟨1, 0, []⟩) (alignOr (.int 32) 4) = .error e →
        ∃ l e s₂, (runBM (fnBody {} bigM (Module.call {} bigM) 0 bigM.funcs[0]) (0, #[])).run o s =
          .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w := by
      intro e he hl
      rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s hAs hp _ hl] at hb
      refine ⟨[], e, s, runBM_error (b := bigM.funcs[0].blocks[0]) rfl ?_, ?_⟩
      · rw [← hb, fnBody_insts (b := bigM.funcs[0].blocks[0]) rfl]; rfl
      · intro w h; subst h; rcases he with he | he <;> simp [Mem.unspecRead, Mem.addrRead] at he
    rcases hl with hl | hl
    · exact herr _ (.inl rfl) hl
    · exact herr _ (.inr rfl) hl

/-- After `initModule`, `@g` is block 1 at offset 0, alive, unhidden, of size 32 and alignment 16
(`Ty.globalAlign [32 x i8]`). -/
theorem big_blk1 (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule bigM : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    sL.addrs.globals[0]? = some ⟨1, 0, []⟩ ∧ ∃ k, sL.mem.meta? 1 = some k ∧ k.size = 32 ∧ k.align = 16 ∧
      k.live = .alive ∧ k.hidden = false := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ := initModule_run_inv (heval_of modF4_big) hrun
  have hlen : 0 < bigM.globals.toList.length := by decide +kernel
  obtain ⟨-, hsz, -, hi⟩ := hG.blocks
  obtain ⟨hp, x, e, hm⟩ := hi 0 hlen
  refine ⟨?_, ?_⟩
  · rw [← Array.getElem?_toList, hps, List.getElem?_eq_getElem hp, e]; rfl
  · have h1 : sL.mem.meta? 1 = mG.meta? 1 := by
      letI : Who := Who.main
      rw [hI.meta?]; exact (hF.meta?_old).2 1 (by rw [hsz]; simp [St.init, Mem.empty]; decide +kernel)
    rw [h1]
    refine ⟨_, hm, ?_, ?_, rfl, rfl⟩
    · exact (by decide +kernel : ∀ h : 0 < bigM.globals.toList.length, (bigM.globals.toList[0]'h).ty.allocSize = 32) hlen
    · exact (by decide +kernel : ∀ h : 0 < bigM.globals.toList.length, (bigM.globals.toList[0]'h).blockAlign = 16) hlen

theorem start_big : Equiv.Whole.startL bigM "align_bigglobal.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := bigM.funcs[0]) (by decide +kernel) rfl rfl

/-- **`align_bigglobal.ll` is UB-free at every oracle** (`UBFreeL`). -/
theorem ubfreeL_big : Equiv.Whole.UBFreeF4.UBFreeL bigM "align_bigglobal.ll" := by
  intro f args hst o _ evs why s hrun
  rw [start_big] at hst
  cases hst
  rw [Equiv.Whole.Glue.runL_nil] at hrun
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4 modF4_big
    (by rw [lower_big]; decide +kernel) (by rw [lower_big]; decide +kernel) o
  obtain ⟨hgl, k, hk, hsz, hal, hlive, hhid⟩ := big_blk1 o s₁ hi
  rcases big_call o s₁ hi hgl k hk hsz hal hlive hhid with ⟨l, v, s₂, hc, hh⟩ | ⟨l, e, s₂, hc, he⟩
  · rw [← Equiv.Whole.Glue.runL_nil, Equiv.Whole.ExamplesRun.runL_of_call hi hc hh] at hrun
    cases hrun
  · rw [Equiv.Whole.Glue.runAt_of_call_err hi hc] at hrun
    cases hrun
    exact he why rfl

/-- **`align_bigglobal.ll`** (D-0009, a D-0053 instance): UB-free in LLVM2Lean at every `LibOk`
oracle, yet not `AlignedRunL` (`not_alignedRunL_big`). -/
theorem big_ubfree_not_alignedL : Equiv.Whole.UBFreeF4Examples.big_ubfree_not_alignedL_stmt :=
  ⟨ubfreeL_big, not_alignedRunL_big⟩

end L

end Equiv.Whole.UBFreeF4AlignBig
