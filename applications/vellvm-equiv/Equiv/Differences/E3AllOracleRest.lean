import Equiv.Whole.UBFreeF4AllocEndV3UBFree
import Equiv.Whole.AccessRangeReach
import Equiv.Differences.Vellvm.D0045

/-! # E3 at every oracle for D-0045 (DIFFERENCES.md)
-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Ops.MemInvInitF4 (initModule_run_inv heval_of)
open Equiv.Sim.InstrF4Mem (blockStep_load4 blockStep_load4_err EvalsTo)
open Equiv.Whole.UBFreeF4AlignLUBFree (alloca_err_ne_ub blockStep_alloca1_err)
open Equiv.Bridge (PtrMap)

namespace Equiv.Differences.E3AllOracleRest

/-- A finished LLVM2Lean run whose outcome is not UB is not observed as UB. -/
theorem obsL_ne_ub {l : List Event} {r : Except Outcome Ret} {s : St}
    (hr : ∀ w, r ≠ .error (.ub w)) (out : Out) : ObsL (.ret l (r, s)) ≠ .fin out .ub := by
  intro h
  simp only [ObsL] at h
  rcases hev : L.events l with ⟨o, _ | sc⟩ <;> rw [hev] at h <;> simp only [Obs.fin.injEq] at h
  · obtain ⟨-, h⟩ := h
    rcases r with e | x
    · cases e <;> simp [L.finish] at h; exact hr _ rfl
    · rcases x <;> simp [L.finish] at h
  · exact absurd h.2 (by simp)

/-- If Vellvm's run is UB and no LLVM2Lean run of `m` is UB, E3 fails. -/
theorem not_E3_of_noUB {ι : PtrMap} {p : Equiv.Fragment.Prog} {m : Module} {file : String}
    (hs : startL m file = some (0, pure [])) (hV : ObsV (runV p) (.fin {} .ub))
    (hL : ∀ o, ∃ l r s, runL m 0 (pure []) o = .ret l (r, s) ∧ ∀ w, r ≠ .error (.ub w)) :
    ¬ E3 ι p m file := by
  rintro ⟨f, args, hs', oV, hV', o, hA⟩
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs').symm
  rw [ObsV.unique hV' hV] at hA
  obtain ⟨l, r, s, hr, hne⟩ := hL o
  rw [hr] at hA
  revert hA
  generalize hob : ObsL (.ret l (r, s)) = ob
  cases ob with
  | div c => simp [Agree]
  | fin out e =>
    cases e <;> simp [Agree, End.Agree]
    intro h; subst h; exact obsL_ne_ub hne _ hob

/-! ## D-0045 -/

namespace D0045
open Equiv.Differences.D0045 (d45M d45P obs_d45 start_d45)

/-- `getelementptr i8, ptr %p, i64 -2^63` (no flags): the offset moves by `-2^63`, modulo `2^64`. -/
theorem gepM [Who] (o : Orc) (s : St) (q : Ptr) :
    Equiv.Ops.runMG o (gep { inbounds := false, nusw := false, nuw := false } (.int 8) (.val q)
      [⟨64, .val 0x8000000000000000#64⟩] 0) s =
      .ok (.val { q with off := BitVec.ofInt 64 ((q.off.toNat : Int) + -9223372036854775808) }) := by
  have := Equiv.Ops.gep_noflags (.int 8) (.val q) [⟨64, .val 0x8000000000000000#64⟩] o s
  rw [this]
  have hb : Equiv.Ops.idxBits [⟨64, PVal.val 0x8000000000000000#64⟩] =
      some [(-9223372036854775808, true, true)] := by decide
  have ht : Equiv.Ops.termsE (Ty.int 8) [-9223372036854775808] = .ok [-9223372036854775808] := by decide
  have hu : Equiv.Ops.termsE (Ty.int 8) [-9223372036854775808 % 2 ^ 64] = .ok [9223372036854775808] := by
    decide
  simp only [hb, List.map_cons, List.map_nil, ht, hu]
  rfl

/-- `D-0045.ll`'s `ret i32 %v` after the `load`: the block returns. -/
theorem tail [Who] (o : Orc) (s : St) (q q1 q2 : Val) (x : PVal 32) (m' : Mem) (hp : s.mem.popFrame = .ok m') :
    ∃ v, (blockStep (instsB {} d45M (Module.call {} d45M) 0 d45M.funcs[0] 0 (.ret (some (.loc 4)))
      #[q, .unit, q1, q2, .int 32 x] [])).run o s =
      .ret [] (.ok (.inr (.ret v)), ((s.setMem m').setActive (s.setMem m').active.tail).setActs
        (s.setMem m').acts.tail) := by
  simp only [instsB]
  refine ⟨.int 32 x, run_blockStep_ret ?_ (run_leaveU_ret rfl rfl rfl rfl rfl hp)⟩
  have : d45M.funcs[0].retAttrs = {} := by decide +kernel
  simp only [this]
  simp [Equiv.Sim.Term.checkAttrs_empty_int]

theorem blocks (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule d45M : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    0 < s₁.mem.blocks.size := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ :=
    initModule_run_inv (heval_of Equiv.Whole.AccessRangeReach.modF4_d45) hrun
  obtain ⟨-, hsz, -, -⟩ := hG.blocks
  have h1 := hF.meta?_old.1
  letI : Who := Who.main
  rw [hI.blocks_eq]
  have : St.init.mem.blocks.size = 1 := rfl
  omega

/-- **`@main` of `D-0045.ll` at any oracle**: it returns, or stops with an outcome that is not
`.ub`. `alloca`'s errors are `illFormed`/`oom`; the two geps wrap the offset back to `0`
(`gepM`), so the `store`'s and `load`'s checks pass on the fresh block; `loadU` refuses only
`.unsupported`. -/
theorem call (o : Orc) (s₁ : St) (hrun : (letI : Who := Who.main; (IR.initModule d45M : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    (∃ l v s₂, (haveI : Who := Who.main; (Module.call {} d45M ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.ok (.ret v), s₂) ∧ s₂.atexit.handlers = []) ∨
    (∃ l e s₂, (haveI : Who := Who.main; (Module.call {} d45M ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_of Equiv.Whole.AccessRangeReach.modF4_d45) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval_of Equiv.Whole.AccessRangeReach.modF4_d45) hrun
  have hsz0 := blocks o s₁ hrun
  rw [run_call_fn (fn := d45M.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 d45M.funcs[0] s₁ (by decide +kernel) hA
  generalize hs : enterSt {} 0 (d45M.funcs[0].attrs.meet {}) s₁ = s at hAs
  have hhs : s.atexit.handlers = [] := by rw [← hs]; exact hQ.2.1
  have hbs : 0 < s.mem.blocks.size := by rw [← hs]; exact hsz0
  have hfin : ∀ l e s', (blockStep (fnBody {} d45M (Module.call {} d45M) 0 d45M.funcs[0] (0, #[]))).run o s =
      .ret l (.error e, s') → (runBM (fnBody {} d45M (Module.call {} d45M) 0 d45M.funcs[0]) (0, #[])).run o s =
      .ret l (.error e, s') := by
    intro l e s' h
    refine runBM_error (b := d45M.funcs[0].blocks[0]) rfl ?_
    rw [← h, fnBody_insts (b := d45M.funcs[0].blocks[0]) rfl]; rfl
  have hb' : (blockStep (fnBody {} d45M (Module.call {} d45M) 0 d45M.funcs[0] (0, #[]))).run o s =
      (blockStep (instsB {} d45M (Module.call {} d45M) 0 d45M.funcs[0] 0 (.ret (some (.loc 4))) #[]
        [.alloca (.int 32) 32 (.const (.int 32 1)) 4 false,
         .store (.int 32) (.const (.int 32 42#32)) (.loc 0) 4 false none {},
         .gep { inbounds := false, nusw := false, nuw := false } (.int 8) (.loc 0)
           [(64, .const (.int 64 0x8000000000000000#64))] 0,
         .gep { inbounds := false, nusw := false, nuw := false } (.int 8) (.loc 2)
           [(64, .const (.int 64 0x8000000000000000#64))] 0,
         .load (.int 32) (.loc 3) 4 false {} none {}])).run o s := by
    rw [fnBody_insts (b := d45M.funcs[0].blocks[0]) rfl]; rfl
  cases hal : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).alloca (Ty.int 32).allocSize
      (alignOr (.int 32) 4) false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) with
  | error e =>
    obtain ⟨s', h⟩ := blockStep_alloca1_err {} d45M (Module.call {} d45M) 0 d45M.funcs[0] 0 _ #[] _ o s _ 4
      rfl (by decide +kernel) e hal
    right; exact ⟨_, _, _, hfin _ _ _ (hb'.trans h), alloca_err_ne_ub hal (by decide +kernel)⟩
  | ok r =>
    obtain ⟨q, m2⟩ := r
    rw [Equiv.Sim.InstrF3.blockStep_alloca1 {} d45M (Module.call {} d45M) 0 d45M.funcs[0] 0 _ #[] _ o s _ 4
      rfl (by decide +kernel) q m2 hal] at hb'
    obtain ⟨fr, frs, x, -, -, -, hq, hm2⟩ := Mem.alloca_eq_ok hal
    have hmcb : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).blocks = s.mem.blocks := rfl
    rw [hmcb] at hq hm2
    generalize hs2 : ((FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem
      (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.int 32).allocSize))).setMem m2 = s2 at hb'
    have hm2' : s2.mem = m2 := by rw [← hs2]; rfl
    have hA2 : s2.accessFree = true := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hAs
    have hh2 : s2.atexit.handlers = [] := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hhs
    obtain ⟨k, hk, hks, hka, hkl, hkh, hkk⟩ : ∃ k, s2.mem.meta? q.blk = some k ∧ k.size = 4 ∧ k.align = 4 ∧
        k.live = .alive ∧ k.hidden = false ∧ k.kind = .stack := by
      rw [hm2', hm2, hq]; simp [Mem.meta?]; decide +kernel
    have hq0 : q.blk ≠ 0 := by rw [hq]; exact Nat.pos_iff_ne_zero.mp hbs
    have hqo : q.off = 0 := by rw [hq]
    -- the `store i32 42, ptr %x`
    have hcw : s2.mem.check q (Ty.int 32).storeSize (alignOr (.int 32) 4) .write = .ok k := by
      rw [Mem.check_eq_ok_iff]
      refine ⟨hq0, hk, by rw [hkl]; decide, hkh, fun _ => ⟨hkl, by simp [BlockMeta.readOnly, hkk]⟩, ?_, ?_, ?_,
        fun h => by cases h⟩
      · rw [hqo, hks]; decide
      · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
      · rw [hqo]; exact .inl (by decide)
    have hst : s2.mem.store (.int 32) (.val q) (.int 32 (.val 42#32)) (alignOr (.int 32) 4) =
        .ok (s2.mem.writeBytes q.blk q.off.toNat (encode (.int 32) (.int 32 (.val 42#32)))) := by
      have hcw' : s2.mem.check q 4 (alignOr (.int 32) 4) .write = .ok k := hcw
      have h1 : (Ty.int 32).storable = true := by decide
      have h2 : (Ty.int 32).admits (Val.int 32 (PVal.val 42#32)) = true := by decide
      simp [Mem.store, Mem.deref, bind, Except.bind, pure, Except.pure, h1, h2, hcw']
    rw [Equiv.Sim.InstrF3.blockStep_store {} d45M (Module.call {} d45M) 0 d45M.funcs[0] 0 _ _ _ (.int 32) _ _ 4
      (.val q) (.int 32 (.val 42#32)) o s2 hA2 (by simp) (by simp) (.inr (.inl ⟨q, rfl⟩)) _ hst] at hb'
    generalize hs3 : s2.setMem (s2.mem.writeBytes q.blk q.off.toNat (encode (.int 32) (.int 32 (.val 42#32)))) = s3 at hb'
    have hA3 : s3.accessFree = true := by rw [← hs3]; simpa using hA2
    have hh3 : s3.atexit.handlers = [] := by rw [← hs3]; exact hh2
    have hk3 : s3.mem.meta? q.blk = some k := by rw [← hs3]; exact hk
    -- the two `getelementptr i8 … -2^63`: the offset wraps back to `0`, whatever `%x`'s address
    rw [Equiv.Sim.InstrF4Mem.blockStep_gep4 {} d45M (Module.call {} d45M) 0 d45M.funcs[0] 0 _ _ _ _ _ _ _
      (.val q) [⟨64, .val 0x8000000000000000#64⟩] o s3 (EvalsTo.of_pure (by simp)) (by simp), gepM] at hb'
    dsimp only at hb'
    rw [Equiv.Sim.InstrF4Mem.blockStep_gep4 {} d45M (Module.call {} d45M) 0 d45M.funcs[0] 0 _ _ _ _ _ _ _
      _ [⟨64, .val 0x8000000000000000#64⟩] o s3 (EvalsTo.of_pure rfl) (by simp), gepM] at hb'
    dsimp only at hb'
    have hw : { ({ q with off := BitVec.ofInt 64 ((q.off.toNat : Int) + -9223372036854775808) } : Ptr) with
        off := BitVec.ofInt 64 (((BitVec.ofInt 64 ((q.off.toNat : Int) + -9223372036854775808)).toNat : Int) +
          -9223372036854775808) } = q := by
      obtain ⟨b, off, t⟩ := q
      simp only at hqo; subst hqo
      simp only [Ptr.mk.injEq, and_true, true_and]; decide
    rw [hw] at hb'
    obtain ⟨m', hpop⟩ : ∃ m', s3.mem.popFrame = .ok m' := by
      have hfr3 : s3.mem.frames ≠ [] := by rw [← hs3]; simp [hm2', hm2]
      unfold Mem.popFrame
      split
      · contradiction
      · exact ⟨_, rfl⟩
    have hcr : s3.mem.check q (Ty.int 32).storeSize (alignOr (.int 32) 4) .read = .ok k := by
      rw [Mem.check_eq_ok_iff]
      refine ⟨hq0, hk3, (by rw [hkl]; decide), hkh, (fun h => by cases h), ?_, ?_, ?_,
        fun _ => Mem.reused_of_live_ne (by rw [hkl]; decide)⟩
      · rw [hqo, hks]; decide
      · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
      · rw [hqo]; exact .inl (by decide)
    have hp : EvalsTo (((((#[] : Env).push (.ptr (.val q))).push .unit).push
        (.ptr (.val { q with off := BitVec.ofInt 64 ((q.off.toNat : Int) + -9223372036854775808) }))).push
        (.ptr (.val q))) (.loc 3) o s3 (.ptr (.val q)) := EvalsTo.of_pure (by simp)
    rcases Mem.loadU_cases s3.mem (.int 32) (.val q) (alignOr (.int 32) 4) with hl | ⟨hl, -⟩
    · rw [Mem.load_eq (by decide) hcr] at hl
      rcases Equiv.Sim.InstrF4Mem.intReadOK_or_barred s3 (.int 32) (.val q) (alignOr (.int 32) 4) with hR | hR
      · rw [blockStep_load4 _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ hR hl
          (Equiv.Sim.InstrF3.apply_empty _ trivial)] at hb'
        obtain ⟨v, hv⟩ := tail o s3 (.ptr (.val q)) _ _ _ m' hpop
        left
        exact ⟨_, _, _, run_runBM_ret (hb'.trans hv), hh3⟩
      · right
        rw [Equiv.Sim.InstrF4Mem.blockStep_load4_barred _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ rfl hR] at hb'
        exact ⟨_, _, _, hfin _ _ _ hb', fun w h => by simp [Mem.addrBarredRead, capBreachOut] at h⟩
    · right
      have herr : ∀ e, (e = Mem.unspecRead ∨ e = Mem.addrRead) →
          s3.mem.loadU (.int 32) (.val q) (alignOr (.int 32) 4) = .error e →
          ∃ l e s₂, (runBM (fnBody {} d45M (Module.call {} d45M) 0 d45M.funcs[0]) (0, #[])).run o s =
            .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w := by
        intro e he hl
        rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ hl] at hb'
        refine ⟨_, e, _, hfin _ _ _ hb', ?_⟩
        intro w h; subst h; rcases he with he | he <;> simp [Mem.unspecRead, Mem.addrRead] at he
      rcases hl with hl | hl
      · exact herr _ (.inl rfl) hl
      · exact herr _ (.inr rfl) hl

/-- **D-0045, LLVM2Lean, every oracle**: the run is never UB. -/
theorem D0045_llvm2lean_noUB (o : Orc) :
    ∃ l r s, runL d45M 0 (pure []) o = .ret l (r, s) ∧ ∀ w, r ≠ .error (.ub w) := by
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4
    Equiv.Whole.AccessRangeReach.modF4_d45
    (by rw [Equiv.Whole.RunHypF3Reach.lower_d45]; decide +kernel)
    (by rw [Equiv.Whole.RunHypF3Reach.lower_d45]; decide +kernel) o
  rcases call o s₁ hi with ⟨l, v, s₂, hc, hh⟩ | ⟨l, e, s₂, hc, he⟩
  · exact ⟨_, _, _, Equiv.Whole.ExamplesRun.runL_of_call hi hc hh, fun w h => by cases h⟩
  · refine ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc), ?_⟩
    intro w h; cases h; exact he w rfl

/-- **E3 fails on D-0045.ll**: Vellvm is UB, and no oracle makes LLVM2Lean's run UB. -/
theorem not_E3 (ι : PtrMap) : ¬ E3 ι d45P d45M "D-0045.ll" :=
  not_E3_of_noUB start_d45 obs_d45 D0045_llvm2lean_noUB

/-! ### The control (rule 6): `back.ll`, the pointer comes back before the load -/

section Ctl
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Corr Equiv.Sim
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option linter.unusedSimpArgs false
@[local simp] theorem t2d_I (env) (sz) : typ_to_dtyp env (TYPE_I sz) = DTYPE_Base (DTYPE_I sz) := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Function (env) (r ps va) :
    typ_to_dtyp env (TYPE_Function r ps va) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]
@[local simp] theorem t2d_Pointer (env) (a) :
    typ_to_dtyp env (TYPE_Pointer a) = DTYPE_Base DTYPE_Pointer := by
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

/-- The control `back.ll` (`fixtures/d0045`), Vellvm's parse: `-2^63`, `+2^63-1`,
`+1`, so the pointer is back at `%x` before the `load`. -/
def backP : Equiv.Fragment.Prog := vellvm_ast% "fixtures/d0045/back.v.ast"
def backV : VProg := vellvm_prog% "fixtures/d0045/back.v.ast"
set_option maxRecDepth 10000 in
theorem lower_back : lower backP = backV := by
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  simp [backP, backV, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- **The control, Vellvm side**: the load reads `%x`; `@main` returns `i32 42`. -/
theorem obs_back : ObsV (runV backP) (.fin {} (.ret (DVALUE_I 32 (Integers.repr 32 42)))) := by
  unfold runV
  vstep [show convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (link_all [backP] []))) = backV from lower_back, backV]
  all_goals simp only [ObsV_Tau, ObsV_Ret, ObsV_Vis_UB, and_self]
end Ctl

/-- The control `back.ll`, LLVM2Lean's front end. -/
def backM : LLVM2Lean.IR.Module := ll_file% "fixtures/d0045/back.ll"

theorem back_run0 : Equiv.Differences.D0045.quietRet (Exec.run {} backM (Exec.callSetup backM 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) = some (.int 32 (.val 42)) := by decide +kernel

theorem start_back : startL backM "back.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := backM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- **Rule 6**: on the control, E3 holds (both `i32 42` at `Orc.zero`), so `not_E3` turns on the
wrapped address of the load and not on the shape of the statement. -/
theorem E3_ctl (ι : PtrMap) : E3 ι backP backM "back.ll" := by
  refine ⟨0, pure [], start_back, _, obs_back, Orc.zero, ?_⟩
  obtain ⟨s, hr⟩ := Equiv.Differences.D0045.quietRet_some back_run0
  rw [Equiv.Whole.Glue.runL_nil, Exec.runAt_of_done {} backM 0 [] Orc.zero _ 1000 () () #[] _ hr]
  exact ⟨rfl, Equiv.Bridge.ValRel.int (ι := ι) 32 (Vellvm.Numeric.Integers.repr 32 42)⟩

end D0045

end Equiv.Differences.E3AllOracleRest
