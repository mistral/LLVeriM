import Equiv.Whole.ArgvStrStepCallBegin
import Equiv.Whole.ArgvStrStepCallExamples
import Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples
import Equiv.Whole.F6Corpus

/-!
# Reached instances of the `.call` arms

`CallArmsStmt` (ArgvStrStepCall) has three arms: `beginCall` (`BeginCallG`, `callArm_beginCall`),
an acting environment frame's `envStep` (`EnvActG`, `callArm_envAct`) and `fnResume` (`FnResumeG`,
`callArm_fnResume_of`). This file gives each arm's `SS` conclusion at **reached** configurations of
the `"todo"` run of an F6 program, decided by kernel evaluation.

**Program** `docs/hypotheses/argc-drop-call/puts_callee.ll`: `@main(argc, argv)` calls the defined
`@f`, which calls the declared `puts` on the string global `@s` and returns. `inF6_PP` and `corrP_PP`
hold. The oracle `oT 6` has `oracleOf6`'s shape (as `ArgvStrSimExamples.oM` does for mainargs.ll):
`initModule`'s six ticks answer `0`, then the argv array's two addresses `argvLow`, `argvLow + 2^33`.
The string block is `sb = 7`, `initModule`'s block count (`sb_PP`, the `sb` of `CallArmStmt`), and
`@main` is function `1` (`mainIdx_PP`).

**The bundle at every reached configuration** (`allReach_PP`, `strHyp_PP`): the run stops within 14
configurations, and each satisfies `StrHypCall mP 7` and, at a result into a function frame, `FrameF4`.

**The arms at reached configurations** (`arm_*_at` replay `callArm_*`'s bodies at an explicit `sb`,
oracle and configuration, with the premises `StrHypCall` and `FrameF4` supply; in `arm_fnResume_at`
the resumed frame's shape is the premise `FrameF4`, decided here by `allReach_PP`, where the
assembly's `callArm_fnResume_of` gets it from `CallResumeShapeStmt`):
* `beginCall_reached_def` (step 1, `@main`'s `call @f`) and `beginCall_reached_decl` (step 3,
  `@f`'s `call @puts`);
* `envAct_reached` (step 5, `puts`'s environment frame acting on `@s`, block 1, alive);
* `fnResume_reached_env` (step 6, `puts`'s result into `@f`) and `fnResume_reached_fn` (step 8, `@f`'s
  result into `@main`).

**Mutations** (rule 6), each at the premise its arm reads:
* `envAct_mutation`: on `puts_argv.ll` (outside F6: passing `argv[0]` to `puts` is what F6's
  `PutsArgStr` excludes) at `oT 3` (`sb = 4`), `@main` passes `argv[0]` to `puts`; the
  reached acting frame's argument is in `sb`, so `PutsArgStr` and `CStrOff` (`SS.readCStr`'s premise)
  fail there.
* `fnResume_mutation`: on `call_noundef.ll` at `oT 4`, `@f`'s result returns into `@main`'s frame, whose
  call site has `noundef`; that frame is not `FrameF4` (F6 excludes it by `callSite_F6`'s
  `c.retAttrs = {}`).
* `beginCall_mutation`: a memory whose frame owns `sb` fails `FramesStr`, the `beginCall` arm's premise
  (ArgvStrStepCallExamples' `not_framesStr_owner`). It is synthetic: in F6 no reached frame owns `sb`
  (`FramesStr` is the lock's F7 `StrStack` projection; frames own only `alloca` blocks, allocated after
  the set-up's string block), so no reached configuration fails it.

The instances are at `oT`, not at `oracleOf6 p m "todo"` itself (which is `Classical.choose`-defined), as
in ArgvStrStepCallExamples. The mutation programs are outside F6, so they have no `.v.ast`.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false

namespace Equiv.Whole.ArgvStrStepCallExamplesReached

section Prog
open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
  Vellvm.Syntax.Traversal Vellvm.Semantics.TopLevel Vellvm.Syntax.ModuleRefs
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
attribute [local simp] ExamplesRunCommon.t2d_I ExamplesRunCommon.t2d_Pointer ExamplesRunCommon.t2d_Function
  ExamplesRunCommon.t2d_Void ExamplesRunCommon.t2d_Array ExamplesRunCommon.t2d_Struct
set_option linter.unusedSimpArgs false

def PP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/argc-drop-call/puts_callee.ll.v.ast"
def VP : VProg := vellvm_prog% "docs/hypotheses/argc-drop-call/puts_callee.ll.v.ast"
def mP : Module := ll_file% "docs/hypotheses/argc-drop-call/puts_callee.ll"

theorem inF6_PP : Equiv.Fragment.InF6 PP := by decide +kernel

set_option maxRecDepth 10000 in
theorem lower_PP : lower PP = VP := by
  have h0 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "puts")) (callee_attrs PP) = some ([], [[]]) := rfl
  have h1 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "main")) (callee_attrs PP) = some ([], [[], []]) := rfl
  have h2 : Vellvm.Syntax.RawIdMaps.rid_lookup (Name (string% "f")) (callee_attrs PP) = some ([], []) := rfl
  simp only [lower, link_all, List.foldl_cons, List.foldl_nil, resolve_module_refs]
  generalize callee_attrs PP = C at h0 h1 h2 ⊢
  simp only [Vellvm.Syntax.RawIdMaps.rid_lookup, Vellvm.Syntax.RawIdMaps.RM.find] at h0 h1 h2
  simp [h0, h1, h2, PP, VP, convert_types, mcfg_of_tle, link, PREDEFINED_FUNCTIONS,
    defines_decl, flip, decl_defined_in, mcfg_of_modul, modul_of_toplevel_entities, convert_typ,
    tfmap, cfg_of_definition, init_of_definition, annotate_indirectbr,
    Vellvm.Utils.ListUtil.find_option, endo, filename_of, target_of, datalayout_of, definitions_of,
    declarations_of, globals_of, type_defs_of, ft_exp, metadata_defs, attribute_groups, callee_attrs,
    resolve_definition, expand_declaration, resolve_block, expand_fn_attrs, resolve_metadata_list,
    resolve_instr, resolve_terminator, resolve_metadata, ft_metadata, merge_callee_attrs,
    expand_annotations, merge_arg_attrs, Function.comp, Vellvm.Syntax.RawIdMaps.rid_lookup,
    Vellvm.Syntax.RawIdMaps.RM.find, List.foldl_cons, List.foldl_nil, ft_exp.ftexp, userdecl_defined_in, List.any_nil, List.filter_cons]

theorem corrP_PP : CorrP PP mP :=
  ⟨lower_PP ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

end Prog


open Equiv.Whole.ArgvStrEq
open Equiv.Whole (ReachL)
open Equiv.Whole.UBFreeOracleIndepB (FrameF4)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples (stepsL reachL_stepsL)
open Equiv.Whole.LibOkExact (startCfg stepL From)

/-! ## The arms at one configuration -/

theorem arm_beginCall_at {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (sb : BlockId) (o : Orc) (x : MCfg) (hF : FramesStr sb x.2.mem)
    (hG : BeginCallG m x.1) :
    SS sb o (· = x.2) Eq
      (haveI : Who := Who.main; (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main; (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  obtain ⟨x1, x2⟩ := x
  match x1, hG with
  | .exec (.fn fr) st, hG =>
    obtain ⟨fn', b, c, hf', hb, hi', hk⟩ := hG
    have hcal : (∃ f, c.callee = .defined f) ∨ ∃ d, c.callee = .external d := by
      simp only [strInstKind] at hk
      split at hk <;> simp_all
    obtain ⟨hsa, hsr, harg⟩ := callSite_F6 hp hc hf' hb hi'
    have hdecl := declAttrsNil_F6 hp hc
    have hfun : ∀ (g : FnId) (fn : Func), m.funcs[g]? = some fn →
        (∀ x ∈ fn.paramAttrs, x = {}) ∧ fn.retAttrs = {} ∧ fn.ty.varargs = false :=
      fun _ _ hg => modFacts_F6 hp hc hg
    have hbv : fn'.paramAttrs.all (·.byval.isNone) = true :=
      List.all_eq_true.mpr fun a ha => by rw [(modFacts_F6 hp hc hf').1 a ha]; rfl
    letI : Who := Who.main
    have hSK := sk_beginCall (sb := sb) (o := o) {} m hdecl hfun fn' fr.env c hsa hsr harg hcal
    show SS _ _ _ Eq (mstep (sem {} m) (.exec (.fn fr) st) : M _)
      (mstep (sem {} m) (.exec (.fn fr) st))
    rw [mstep_exec]
    refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
    show SS _ _ _ Eq (fnStep {} m fr : M StepRes) (fnStep {} m fr)
    simp only [fnStep, Module.func?, hf', pure_bind, Func.block?, hb, hi']
    refine SS.bind_eq (Q := fun _ t => t = x2) (hSK.1 _)
      (fun s _ _ t h0 h => (hSK.2.post h).trans h0) fun r => ?_
    cases r with
    | inr v => exact SS.pure rfl
    | inl tgt =>
      have hra : MemFree (tgt.retAttrs m : M ParamAttrs) := by
        unfold CallTarget.retAttrs Code.retAttrs
        split
        · exact (memFree_func? _ _).bind fun _ => MemFree.pure _
        · exact (memFree_decl? _ _).bind fun _ => MemFree.pure _
        · exact MemFree.pure _
      simp only
      split
      · exact SS.bind' (SS.hideFrame_true (fun _ h => h ▸ hF) hbv _) fun _ _ _ =>
          SS.bindS' (SS.of_memFree hra) fun _ => SS.pure rfl
      · exact SS.bindS' (SS.of_memFree hra) fun _ => SS.pure rfl
  | .exec (.env _) _, hG => exact hG.elim
  | .call _ _, hG => exact hG.elim
  | .ret _ _, hG => exact hG.elim

theorem arm_envAct_at {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (sb : BlockId) (o : Orc) (x : MCfg) (hP : PutsArgStr m sb x)
    (hD : EnvDeclStr m x) (hG : EnvActG m x.1)
    (hE : ∀ q, x.2.addrs.errno = some q → q.blk ≠ sb) :
    SS sb o (· = x.2) Eq
      (haveI : Who := Who.main; (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main; (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  obtain ⟨x1, x2⟩ := x
  match x1, hG with
  | .exec (.env e) st, hG =>
    obtain ⟨hx, -⟩ := hG
    obtain ⟨dc, hd, hn⟩ := hD e st rfl hx
    letI : Who := Who.main
    rw [mstep_exec]
    refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
    show SS _ _ _ Eq (envStep {} m e : M StepRes) (envStep {} m e)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with hn | hn
    · obtain ⟨hb, hpa⟩ := builtinDecl_of_inF6 hp hc hd (rfl : Libc.Fn.ofName? "puts" = some .puts) hn
      exact ss_envStep_puts m e dc x2 hx hd hb hpa (fun q hq => hP e st dc q rfl hx hd hn hq) hE
    · obtain ⟨hb, hpa⟩ :=
        builtinDecl_of_inF6 hp hc hd (rfl : Libc.Fn.ofName? "putchar" = some .putchar) hn
      exact ss_envStep_putchar m e dc x2 hx hd hb hpa hE
  | .exec (.fn _) _, hG => exact hG.elim
  | .call _ _, hG => exact hG.elim
  | .ret _ _, hG => exact hG.elim

theorem arm_fnResume_at {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (sb : BlockId) (o : Orc) (x : MCfg) (hF : FramesStr sb x.2.mem)
    (hU : NoUnwindStr x)
    (h4 : ∀ r fr st, x.1 = .ret r (.fn fr :: st) → FrameF4 fr) (hG : FnResumeG m x.1) :
    SS sb o (· = x.2) Eq
      (haveI : Who := Who.main; (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main; (mstep (sem {} m) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  obtain ⟨x1, x2⟩ := x
  cases x1 with
  | call _ _ => cases hG
  | exec _ _ => cases hG
  | ret r st =>
    cases st with
    | nil => cases hG
    | cons susp st =>
      cases susp with
      | env e => cases hG
      | fn fr =>
        have hf4 := h4 r fr st rfl
        obtain ⟨v, rfl⟩ := hU _ _ _ rfl
        have hbv : ∀ g, m.funcs[fr.fn]? = some g → g.paramAttrs.all (·.byval.isNone) = true :=
          fun g hg => List.all_eq_true.mpr fun a ha => by
            rw [(modFacts_F6 hp hc hg).1 a ha]; rfl
        letI : Who := Who.main
        show SS _ _ _ Eq (mstep (sem {} m) (.ret (.ret v) (.fn fr :: st)) : M _)
          (mstep (sem {} m) (.ret (.ret v) (.fn fr :: st)))
        rw [mstep_ret_cons]
        refine SS.map (Rv := Eq) _ _ ?_ fun a b (h : a = b) => h ▸ rfl
        exact SS.fnResume_ret x2 hF hf4 hbv v


/-! ## Bool checks and their soundness -/

/-- `FramesStr`, as a Boolean. -/
def framesB (sb : BlockId) (mem : Mem) : Bool := mem.frames.all fun fr => fr.blks.all (· != sb)

theorem framesB_sound {sb : BlockId} {mem : Mem} (h : framesB sb mem = true) : FramesStr sb mem := by
  intro fr hfr b hb
  have := List.all_eq_true.1 (List.all_eq_true.1 h fr hfr) b hb
  simpa using this

/-- `PutsArgStr`'s conclusion for any acting environment frame's pointer argument (a stronger check:
the block is not `sb` and not dead). -/
def putsArgB (sb : BlockId) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.env e) _ =>
    match e.args.head? with
    | some (.ptr (.val q)) =>
      q.blk != sb && match x.2.mem.meta? q.blk with
        | some k => decide (k.live ≠ .dead)
        | none => true
    | _ => true
  | _ => true

theorem putsArgB_sound {m : Module} {sb : BlockId} {x : MCfg} (h : putsArgB sb x = true) :
    PutsArgStr m sb x := by
  intro e st dc q hx _ _ _ hq
  simp only [putsArgB, hx, hq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun k ks hk _ hd => ?_⟩
  have h2 := h.2
  rw [hk] at h2
  simp [hd] at h2

/-- `RetValStr`, as a Boolean. -/
def retValB (sb : BlockId) (x : MCfg) : Bool :=
  match x.1 with
  | .ret (.ret v) (.env e :: _) => e.exit.isSome || !(v.ptrBlocks.contains sb)
  | _ => true

theorem retValB_sound {sb : BlockId} {x : MCfg} (h : retValB sb x = true) : RetValStr sb x := by
  intro v e st hx he
  simp [retValB, hx, he] at h
  exact h

/-- `EnvDeclStr`, as a Boolean. -/
def envDeclB (m : Module) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.env e) _ =>
    e.exit.isSome || match m.decls[e.decl]? with
      | some dc => dc.name == "puts" || dc.name == "putchar"
      | none => false
  | _ => true

theorem envDeclB_sound {m : Module} {x : MCfg} (h : envDeclB m x = true) : EnvDeclStr m x := by
  intro e st hx he
  simp only [envDeclB, hx, he, Option.isSome_none, Bool.false_or] at h
  split at h
  · rename_i dc hd
    refine ⟨dc, hd, ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h <;> simp [h]
  · cases h

/-- `NoUnwindStr`, as a Boolean. -/
def noUnwindB (x : MCfg) : Bool :=
  match x.1 with
  | .ret (.unwind _) (_ :: _) => false
  | _ => true

theorem noUnwindB_sound {x : MCfg} (h : noUnwindB x = true) : NoUnwindStr x := by
  intro r fr st hx
  cases r with
  | ret v => exact ⟨v, rfl⟩
  | unwind v => simp [noUnwindB, hx] at h

/-- `FrameF4`, as a Boolean. -/
def frameF4B (fr : FnFrame) : Bool :=
  (match fr.k with | .inst => true | _ => false) && decide (fr.site.attrs = {}) &&
    decide (fr.site.retAttrs = {}) && decide (fr.site.md = {}) &&
    fr.site.args.all (fun a => decide (a.attrs = {})) && decide (fr.copyCharge = 0) &&
    decide (fr.calleeRet = {}) && decide (fr.calleeLate = {})

theorem frameF4B_sound {fr : FnFrame} (h : frameF4B fr = true) : FrameF4 fr := by
  simp only [frameF4B, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hk, ha⟩, hr⟩, hmd⟩, hargs⟩, hcc⟩, hcr⟩, hcl⟩ := h
  refine ⟨fun n u he => ?_, ha, hr, hmd, hargs, hcc, hcr, hcl⟩
  rw [he] at hk
  cases hk

/-- The suspended function frame a result returns into has the F4 shape. -/
def resumeF4B (x : MCfg) : Bool :=
  match x.1 with
  | .ret _ (.fn fr :: _) => frameF4B fr
  | _ => true

theorem resumeF4B_sound {x : MCfg} (h : resumeF4B x = true) :
    ∀ r fr st, x.1 = .ret r (.fn fr :: st) → FrameF4 fr := by
  intro r fr st hx
  simp only [resumeF4B, hx] at h
  exact frameF4B_sound h

/-- `StrHypCall` and the resumed frame's F4 shape, as a Boolean. -/
def strHypB (m : Module) (sb : BlockId) (x : MCfg) : Bool :=
  framesB sb x.2.mem && putsArgB sb x && retValB sb x && envDeclB m x && noUnwindB x && resumeF4B x

theorem strHypB_sound {m : Module} {sb : BlockId} {x : MCfg} (h : strHypB m sb x = true) :
    StrHypCall m sb x ∧ ∀ r fr st, x.1 = .ret r (.fn fr :: st) → FrameF4 fr := by
  simp only [strHypB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨⟨framesB_sound h1, putsArgB_sound h2, retValB_sound h3, envDeclB_sound h4,
    noUnwindB_sound h5⟩, resumeF4B_sound h6⟩

/-- `P` along the run from `x`, for at most `k` configurations; `true` only if the run stops
continuing within them (`LibOkExact.checkRun`'s pattern). -/
def allRunB (m : Module) (o : Orc) (P : MCfg → Bool) : Nat → MCfg → Bool
  | 0, _ => false
  | k + 1, x => P x && match stepL m o x with
    | some x' => allRunB m o P k x'
    | none => true

theorem allRunB_sound {m : Module} {o : Orc} {P : MCfg → Bool} :
    ∀ k x, allRunB m o P k x = true → ∀ y, From m o x y → P y = true := by
  intro k
  induction k with
  | zero => intro x h; simp [allRunB] at h
  | succ k ih =>
    intro x h y hy
    simp only [allRunB, Bool.and_eq_true] at h
    rcases hy.cases_head with rfl | ⟨x', hs, hy'⟩
    · exact h.1
    · rw [hs] at h
      exact ih x' h.2 y hy'

/-- `P` at every `ReachL` configuration, from a decided `allRunB` from the start. -/
def allReachB (m : Module) (f : FnId) (o : Orc) (P : MCfg → Bool) (k : Nat) : Bool :=
  match startCfg m f (argcArgsL "todo") o with
  | some x0 => allRunB m o P k x0
  | none => false

theorem allReachB_sound {m : Module} {f : FnId} {o : Orc} {P : MCfg → Bool} {k : Nat}
    (h : allReachB m f o P k = true) {x : MCfg} (hx : ReachL m f (argcArgsL "todo") o x) :
    P x = true := by
  unfold allReachB at h
  split at h
  · rename_i x0 h0
    exact allRunB_sound k x0 h x (LibOkExact.from_of_reachL h0 hx)
  · cases h

/-- The configuration `n` steps after the set-up of the `"todo"` run. -/
def cfgAt (m : Module) (f : FnId) (o : Orc) (n : Nat) : Option MCfg :=
  (startCfg m f (argcArgsL "todo") o).bind (stepsL m o n)

theorem reachL_cfgAt {m : Module} {f : FnId} {o : Orc} {n : Nat} {x : MCfg}
    (h : cfgAt m f o n = some x) : ReachL m f (argcArgsL "todo") o x := by
  unfold cfgAt at h
  cases h0 : startCfg m f (argcArgsL "todo") o with
  | none => rw [h0] at h; cases h
  | some x0 =>
    rw [h0] at h
    exact reachL_stepsL n (LibOkExact.reachL_start h0) h

/-- `P` at the configuration `n` steps in. -/
def atB (m : Module) (f : FnId) (o : Orc) (n : Nat) (P : MCfg → Bool) : Bool :=
  match cfgAt m f o n with
  | some x => P x
  | none => false

theorem of_atB {m : Module} {f : FnId} {o : Orc} {n : Nat} {P : MCfg → Bool}
    (h : atB m f o n P = true) : ∃ x, ReachL m f (argcArgsL "todo") o x ∧ P x = true := by
  unfold atB at h
  split at h
  · rename_i x hx
    exact ⟨x, reachL_cfgAt hx, h⟩
  · cases h

/-- `BeginCallG`, as a Boolean; `defined` asks for a defined callee, else a declared one. -/
def beginCallB (m : Module) (defined : Bool) (ms : MState CallTarget CallFrame Ret) : Bool :=
  match ms with
  | .exec (.fn fr) _ =>
    match m.funcs[fr.fn]? with
    | some fn =>
      match fn.blocks[fr.blk]? with
      | some b =>
        match b.insts[fr.pc]? with
        | some (.call c) =>
          match c.callee with
          | .defined _ => defined
          | .external _ => !defined
          | _ => false
        | _ => false
      | none => false
    | none => false
  | _ => false

theorem beginCallB_sound {m : Module} {d : Bool} {ms : MState CallTarget CallFrame Ret}
    (h : beginCallB m d ms = true) : BeginCallG m ms := by
  unfold beginCallB at h
  split at h
  · rename_i fr st
    split at h
    · rename_i fn hfn
      split at h
      · rename_i b hb
        split at h
        · rename_i c hi
          refine ⟨fn, b, c, hfn, hb, hi, ?_⟩
          simp only [strInstKind]
          split at h <;> simp_all
        · cases h
      · cases h
    · cases h
  · cases h

/-- `EnvActG`, as a Boolean. -/
def envActB (m : Module) (ms : MState CallTarget CallFrame Ret) : Bool :=
  match ms with
  | .exec (.env e) st => e.exit.isNone && decide (strKind m (.exec (.env e) st) = .call)
  | _ => false

theorem envActB_sound {m : Module} {ms : MState CallTarget CallFrame Ret}
    (h : envActB m ms = true) : EnvActG m ms := by
  unfold envActB at h
  split at h
  · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
    exact h
  · cases h

/-- `FnResumeG`, as a Boolean. -/
def fnResumeB (ms : MState CallTarget CallFrame Ret) : Bool :=
  match ms with
  | .ret _ (.fn _ :: _) => true
  | _ => false

theorem fnResumeB_sound {m : Module} {ms : MState CallTarget CallFrame Ret}
    (h : fnResumeB ms = true) : FnResumeG m ms := by
  unfold fnResumeB at h
  split at h
  · trivial
  · cases h

/-- `initModule`'s run ends with `sb` blocks allocated, as a Boolean. -/
def initSbB (m : Module) (o : Orc) (sb : BlockId) : Bool :=
  match (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init with
  | .ret _ (.ok (), s1) => s1.mem.blocks.size == sb
  | _ => false

theorem of_initSbB {m : Module} {o : Orc} {sb : BlockId} (h : initSbB m o sb = true) :
    ∃ l s1, (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init = .ret l (.ok (), s1) ∧
      s1.mem.blocks.size = sb := by
  unfold initSbB at h
  split at h
  · rename_i l s1 he
    exact ⟨l, s1, he, by simpa using h⟩
  · cases h

/-! ## The reached instances on `puts_callee.ll` -/

/-- The oracle with `oracleOf6`'s shape: the argv array's two addresses at ticks `T` and `T + 1`
(after `initModule`'s `T` ticks), every other tick `0`. -/
def oT (T : Nat) : Orc :=
  ⟨fun n => if n = T then Equiv.Whole.F6.argvLow else if n = T + 1 then Equiv.Whole.F6.argvLow + 2 ^ 33
    else 0, fun _ => 0⟩

theorem initSb_PP : initSbB mP (oT 6) 7 = true := by decide +kernel

/-- `sb = 7` is `initModule`'s block count, as `CallArmStmt` takes it. -/
theorem sb_PP : ∃ l s1, (letI : Who := Who.main; (IR.initModule mP : M Unit)).run (oT 6) St.init =
    .ret l (.ok (), s1) ∧ s1.mem.blocks.size = 7 :=
  of_initSbB initSb_PP

theorem mainIdx_PP : Equiv.Whole.mainIdx mP = some 1 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The hypothesis bundle (`StrHypCall` and `FrameF4` at a resumed frame) at every configuration of
the run, which stops within 14 configurations. -/
theorem allReach_PP : allReachB mP 1 (oT 6) (strHypB mP 7) 14 = true := by decide +kernel

theorem strHyp_PP {x : MCfg} (hx : ReachL mP 1 (argcArgsL "todo") (oT 6) x) :
    StrHypCall mP 7 x ∧ ∀ r fr st, x.1 = .ret r (.fn fr :: st) → FrameF4 fr :=
  strHypB_sound (allReachB_sound allReach_PP hx)

set_option maxRecDepth 100000 in
/-- Step 1: `@main` calls the defined `@f`. -/
theorem at1_PP : atB mP 1 (oT 6) 1 (fun x => beginCallB mP true x.1) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Step 3: `@f` calls the declared `puts`. -/
theorem at3_PP : atB mP 1 (oT 6) 3 (fun x => beginCallB mP false x.1) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Step 5: `puts`'s environment frame acts on `@s`. -/
theorem at5_PP : atB mP 1 (oT 6) 5 (fun x => envActB mP x.1) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Step 6: `puts`'s result returns into `@f`'s frame. -/
theorem at6_PP : atB mP 1 (oT 6) 6 (fun x => fnResumeB x.1) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Step 8: `@f`'s result returns into `@main`'s frame. -/
theorem at8_PP : atB mP 1 (oT 6) 8 (fun x => fnResumeB x.1) = true := by decide +kernel

/-- **`beginCall`, reached** (a defined callee): at step 1, the `.call` arm's `SS`. -/
theorem beginCall_reached_def : ∃ x, ReachL mP 1 (argcArgsL "todo") (oT 6) x ∧ BeginCallG mP x.1 ∧
    SS 7 (oT 6) (· = x.2) Eq
      (haveI : Who := Who.main; (mstep (sem {} mP) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main; (mstep (sem {} mP) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  obtain ⟨x, hx, hb⟩ := of_atB at1_PP
  have hG := beginCallB_sound hb
  exact ⟨x, hx, hG, arm_beginCall_at inF6_PP corrP_PP 7 (oT 6) x (strHyp_PP hx).1.frames hG⟩

/-- **`beginCall`, reached** (a declared callee, `puts`): at step 3. -/
theorem beginCall_reached_decl : ∃ x, ReachL mP 1 (argcArgsL "todo") (oT 6) x ∧ BeginCallG mP x.1 ∧
    SS 7 (oT 6) (· = x.2) Eq
      (haveI : Who := Who.main; (mstep (sem {} mP) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main; (mstep (sem {} mP) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  obtain ⟨x, hx, hb⟩ := of_atB at3_PP
  have hG := beginCallB_sound hb
  exact ⟨x, hx, hG, arm_beginCall_at inF6_PP corrP_PP 7 (oT 6) x (strHyp_PP hx).1.frames hG⟩

/-- **`envAct`, reached**: at step 5, `puts(@s)`'s environment frame. -/
theorem envAct_reached : ∃ x, ReachL mP 1 (argcArgsL "todo") (oT 6) x ∧ EnvActG mP x.1 ∧
    SS 7 (oT 6) (· = x.2) Eq
      (haveI : Who := Who.main; (mstep (sem {} mP) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main; (mstep (sem {} mP) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  obtain ⟨x, hx, hb⟩ := of_atB at5_PP
  have hG := envActB_sound hb
  have hS := (strHyp_PP hx).1
  obtain ⟨_, s1, hi, h7⟩ := sb_PP
  have hE := h7 ▸ errno_offSb_reach inF6_PP corrP_PP hi hx
  exact ⟨x, hx, hG, arm_envAct_at inF6_PP corrP_PP 7 (oT 6) x hS.putsArg hS.envDecl hG hE⟩

/-- **`fnResume`, reached**: at step 6, `puts`'s result into `@f`. -/
theorem fnResume_reached_env : ∃ x, ReachL mP 1 (argcArgsL "todo") (oT 6) x ∧ FnResumeG mP x.1 ∧
    SS 7 (oT 6) (· = x.2) Eq
      (haveI : Who := Who.main; (mstep (sem {} mP) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main; (mstep (sem {} mP) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  obtain ⟨x, hx, hb⟩ := of_atB at6_PP
  have hG : FnResumeG mP x.1 := fnResumeB_sound hb
  have hS := strHyp_PP hx
  exact ⟨x, hx, hG, arm_fnResume_at inF6_PP corrP_PP 7 (oT 6) x hS.1.frames hS.1.noUnwind hS.2 hG⟩

/-- **`fnResume`, reached**: at step 8, `@f`'s result into `@main`. -/
theorem fnResume_reached_fn : ∃ x, ReachL mP 1 (argcArgsL "todo") (oT 6) x ∧ FnResumeG mP x.1 ∧
    SS 7 (oT 6) (· = x.2) Eq
      (haveI : Who := Who.main; (mstep (sem {} mP) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main; (mstep (sem {} mP) x.1 : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  obtain ⟨x, hx, hb⟩ := of_atB at8_PP
  have hG : FnResumeG mP x.1 := fnResumeB_sound hb
  have hS := strHyp_PP hx
  exact ⟨x, hx, hG, arm_fnResume_at inF6_PP corrP_PP 7 (oT 6) x hS.1.frames hS.1.noUnwind hS.2 hG⟩

/-! ## Rule 6: mutations at reached configurations -/

/-- `puts_argv.ll`: `@main` passes `argv[0]`, a pointer into the argv string block, to `puts`. -/
def mA : Module := ll_file% "docs/hypotheses/argc-drop-call/puts_argv.ll"

/-- `call_noundef.ll`: `@main` calls `noundef i32 @f()`, a return attribute F6's call sites lack. -/
def mN : Module := ll_file% "docs/hypotheses/argc-drop-call/call_noundef.ll"

/-- An acting `puts` frame whose pointer argument is in `sb`, as a Boolean. -/
def putsInSbB (m : Module) (sb : BlockId) (x : MCfg) : Bool :=
  match x.1 with
  | .exec (.env e) _ =>
    e.exit.isNone && (match m.decls[e.decl]? with | some dc => dc.name == "puts" | none => false) &&
      match e.args.head? with
      | some (.ptr (.val q)) => q.blk == sb
      | _ => false
  | _ => false

theorem of_putsInSbB {m : Module} {sb : BlockId} {x : MCfg} (h : putsInSbB m sb x = true) :
    ∃ q, (match x.1 with | .exec (.env e) _ => e.args.head? | _ => none) = some (.ptr (.val q)) ∧
      q.blk = sb ∧ ¬ PutsArgStr m sb x := by
  unfold putsInSbB at h
  split at h
  · rename_i e st hx
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨hex, hd⟩, hq⟩ := h
    split at hd
    · rename_i dc hdc
      split at hq
      · rename_i q hh
        simp only [beq_iff_eq] at hd hq
        refine ⟨q, hh, hq, fun hP => ?_⟩
        exact (hP e st dc q hx hex hdc hd hh).1 hq
      · cases hq
    · cases hd
  · cases h

theorem initSb_mA : initSbB mA (oT 3) 4 = true := by decide +kernel

theorem mainIdx_mA : Equiv.Whole.mainIdx mA = some 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem at4_mA : atB mA 0 (oT 3) 4 (fun x => envActB mA x.1 && putsInSbB mA 4 x) = true := by
  decide +kernel

/-- **The `envAct` arm's premise fails at a reached configuration**: on `puts_argv.ll` at `oT 3`
(`sb = 4`, `initModule`'s block count), the run reaches `puts`'s acting environment frame with
`argv[0]` as its argument, a pointer into `sb`; `PutsArgStr` fails there, and so does `CStrOff`
(`SS.readCStr`'s premise) at that pointer. -/
theorem envAct_mutation : ∃ x, ReachL mA 0 (argcArgsL "todo") (oT 3) x ∧ EnvActG mA x.1 ∧
    ¬ PutsArgStr mA 4 x ∧ ∃ q : Ptr, q.blk = 4 ∧ ¬ CStrOff 4 (.val q) x.2.mem := by
  obtain ⟨x, hx, hb⟩ := of_atB at4_mA
  simp only [Bool.and_eq_true] at hb
  obtain ⟨q, _, hq, hP⟩ := of_putsInSbB hb.2
  exact ⟨x, hx, envActB_sound hb.1, hP, q, hq, fun h => (h q rfl).1 hq⟩

/-- A result into a suspended function frame whose call site has return attributes, as a Boolean. -/
def resumeRetAttrsB (x : MCfg) : Bool :=
  match x.1 with
  | .ret _ (.fn fr :: _) => !decide (fr.site.retAttrs = {})
  | _ => false

theorem of_resumeRetAttrsB {x : MCfg} (h : resumeRetAttrsB x = true) :
    ∃ r fr st, x.1 = .ret r (.fn fr :: st) ∧ ¬ FrameF4 fr := by
  unfold resumeRetAttrsB at h
  split at h
  · rename_i r fr st hx
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact ⟨r, fr, st, hx, fun h4 => h h4.2.2.1⟩
  · cases h

theorem initSb_mN : initSbB mN (oT 4) 5 = true := by decide +kernel

theorem mainIdx_mN : Equiv.Whole.mainIdx mN = some 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem at4_mN : atB mN 1 (oT 4) 4 (fun x => fnResumeB x.1 && resumeRetAttrsB x) = true := by
  decide +kernel

/-- **The `fnResume` arm's premise fails at a reached configuration**: on `call_noundef.ll` at `oT 4`,
`@f`'s result returns into `@main`'s frame, whose call site carries `noundef`, so the frame is not
`FrameF4` (`arm_fnResume_at`'s `h4`; in F6, `callSite_F6`'s `c.retAttrs = {}` excludes it). -/
theorem fnResume_mutation : ∃ x, ReachL mN 1 (argcArgsL "todo") (oT 4) x ∧ FnResumeG mN x.1 ∧
    ∃ r fr st, x.1 = .ret r (.fn fr :: st) ∧ ¬ FrameF4 fr := by
  obtain ⟨x, hx, hb⟩ := of_atB at4_mN
  simp only [Bool.and_eq_true] at hb
  exact ⟨x, hx, fnResumeB_sound hb.1, of_resumeRetAttrsB hb.2⟩

/-- **The `beginCall` arm's premise** (`FramesStr`) fails at a memory whose frame owns `sb`
(ArgvStrStepCallExamples' mutation, restated here for the arm). -/
theorem beginCall_mutation :
    ¬ FramesStr 3 { Mem.empty with frames := [{ blks := [3], usedAt := 0 }] } :=
  Equiv.Whole.ArgvStrStepCallExamples.not_framesStr_owner

end Equiv.Whole.ArgvStrStepCallExamplesReached
