import Equiv.Whole.UBFreeOracleIndepAFnStep
import Equiv.Whole.UBFreeOracleIndepAMemJPop
import Equiv.Whole.UBFreeOracleIndepAStart
import Equiv.Whole.RelF4
import LLVM2Lean.IR.Sound.Value

/-!
# `UBFreeOracleIndepAFnStep`'s `RetOwnCase`

`RetOwnCase` (`UBFreeOracleIndepAFnStep`) asks that a function frame's `ret (some op)` at a
`ReachL`-reached state returns a value `VOwned` at the caller's depth `fnCount st`. Here it is
proved without `InvOwn4`: in F4 the returned value holds no pointer at all.

- `intV_ret`: in a checked (`m.wf`) `InF4L` module, the value of `ret (some op)` at a placed frame
  (`FnFrame.Placed`, vendored `Sound/Invariant.lean`) is `IntV`. The return type is `tyL2`
  (`RelF4.inF4L_ret`), the operand is typed at it (`term_opds_typed`), a local is read from the
  typed environment and a constant is evaluated by `constEval` at a `tyL2` type.
- `retOwnCase_of (hP : PlacedReachStmt) : RetOwnCase`, then
  `fnStep_case_of_placed : FnStepCase` modulo `auxReach_stmt`, `BeginCallOwnCase` and
  `PlacedReachStmt`.

**Open (named hypothesis):** `PlacedReachStmt`, i.e. every function frame on top at a reached
state is placed in its function. It is the frame part of the vendored `FrameOk`
(`Sound/Frame.lean`) and is kept by the vendored `frameSteps` (`Sound/Main.lean`). Its discharge
is a `ReachL` induction mirroring `frameSteps`, where the env-step part needs `LibcExecOk`/`EnvActOk`.

Rule 6: `retOwn_mainargs` (instance, `mainargs.ll`'s `ret i32 %argc`) and `not_retOwn_exM`
(mutation: a pointer into the returning frame's block is live, not owned at depth 0 and not
`IntV`; F4 excludes it because `ptr` is not `tyL2`).
-/

namespace Equiv.Whole.UBFreeOracleIndepAFnStepRet
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAFrame Equiv.Whole.UBFreeOracleIndepAReach
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM
open Equiv.Whole.UBFreeOracleIndepAFnStep

set_option autoImplicit false

/-- Every function frame on top of a `ReachL`-reached state is placed in its function
(vendored `FnFrame.Placed`: a valid block and `pc`, and an environment typed at the context
at `pc`). This is a named hypothesis of the proof. -/
def PlacedReachStmt : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) →
      ∃ fn, m.funcs[fr.fn]? = some fn ∧ fr.Placed fn

theorem tyL2L_mem {cs : List Const} (h : Equiv.Corr.tyL2L (Const.tyList cs) = true) :
    ∀ c ∈ cs, Equiv.Corr.tyL2 c.ty = true := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [Const.tyList, Equiv.Corr.tyL2L, Bool.and_eq_true] at h
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact h.1
    · exact ih h.2 c' hc'

mutual
theorem intV_of_tyL2 : ∀ (t : Ty), Equiv.Corr.tyL2 t = true → ∀ v : Val, v.hasTy t = true → IntV v
  | .int w, _, v, hv => by
    obtain ⟨x, rfl⟩ := Sound.Typing.int_iff.1 hv; exact .int _ _
  | .vec n t, ht, v, hv => by
    cases t <;> simp [Equiv.Corr.tyL2] at ht
    obtain ⟨vs, rfl, -, hall⟩ := Sound.Typing.vec_iff.1 hv
    exact .vec _ fun x hx => by
      obtain ⟨y, rfl⟩ := Sound.Typing.int_iff.1 (hall x hx); exact .int _ _
  | .arr n t, ht, v, hv => by
    obtain ⟨vs, rfl, -, hall⟩ := Sound.Typing.arr_iff.1 hv
    exact .agg _ fun x hx => intV_of_tyL2 t ht x (hall x hx)
  | .struct p ts, ht, v, hv => by
    cases p
    · obtain ⟨vs, rfl, hvs⟩ := Sound.Typing.struct_iff.1 hv
      exact .agg _ (intV_of_tyL2L ts ht vs hvs)
    · simp [Equiv.Corr.tyL2] at ht
  | .void, ht, _, _ | .byte _, ht, _, _ | .fp _, ht, _, _ | .ptr _, ht, _, _ => by
    simp [Equiv.Corr.tyL2] at ht
theorem intV_of_tyL2L : ∀ (ts : List Ty), Equiv.Corr.tyL2L ts = true →
    ∀ vs : List Val, Val.haveTys vs ts = true → ∀ v ∈ vs, IntV v
  | [], _, [], _ => by simp
  | [], _, _ :: _, h => by simp [Val.haveTys] at h
  | _ :: _, _, [], h => by simp [Val.haveTys] at h
  | t :: ts, h, w :: ws, hv => by
    simp only [Equiv.Corr.tyL2L, Bool.and_eq_true] at h
    simp only [Val.haveTys, Bool.and_eq_true] at hv
    intro v hv'
    rcases List.mem_cons.1 hv' with rfl | hv'
    · exact intV_of_tyL2 t h.1 _ hv.1
    · exact intV_of_tyL2L ts h.2 ws hv.2 v hv'
end

theorem intV_fill (l : Leaves) {t : Ty} (ht : Equiv.Corr.tyL2 t = true) : IntV (Val.fill l t) :=
  intV_of_tyL2 t ht _ (Val.fill_hasTy l t)

theorem ctx_getElem?_le {b : Block} {Γ : Ctx} {j k : Nat} (hjk : j ≤ k) {lvl : Nat}
    (h : lvl < (b.ctx Γ j).size) : (b.ctx Γ k)[lvl]? = (b.ctx Γ j)[lvl]? := by
  have hp : (b.ctx Γ j).toList <+: (b.ctx Γ k).toList := by
    simp only [Block.ctx, Array.toList_append]
    exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2
      ((List.take_prefix_take_left hjk).map _))
  rw [← Array.getElem?_toList, ← Array.getElem?_toList]
  rw [Array.size_eq_length_toList] at h
  rw [List.prefix_iff_getElem?.1 hp lvl h, List.getElem?_eq_getElem h]

section
variable [Who] {a : Addrs} {mm : Mem}
set_option linter.unusedSectionVars false

mutual
theorem keeps_constEval_intV (m : Module) :
    ∀ c : Const, Equiv.Corr.constL4 c = true → c.wf m = true → Equiv.Corr.tyL2 c.ty = true →
      Keeps a mm IntV (c.eval : M Val)
  | .int w k, _, _, _ => by rw [Const.eval_int]; exact Keeps.pure' (.int _ _)
  | .poison t, _, _, ht => by rw [Const.eval_poison]; exact Keeps.pure' (intV_fill _ ht)
  | .undef t, _, _, ht => by rw [Const.eval_undef]; exact Keeps.pure' (intV_fill _ ht)
  | .zero t, _, _, ht => by rw [Const.eval_zero]; exact Keeps.pure' (intV_fill _ ht)
  | .null _, _, _, ht | .global _ _, _, _, ht => by simp [Const.ty, Equiv.Corr.tyL2] at ht
  | .vec t cs, h, hw, ht => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    simp only [Const.wf, Bool.and_eq_true, Sound.allOfTy_iff] at hw
    simp only [Const.ty] at ht
    have hti : Equiv.Corr.tyL2 t = true := by cases t <;> simp_all [Equiv.Corr.tyL2]
    rw [Const.eval]
    exact Keeps.bind' (keeps_constEvalList_intV m cs h.2 fun c hc =>
        ⟨(hw.2 c hc).1, by rw [(hw.2 c hc).2]; exact hti⟩)
      fun vs hvs => Keeps.pure' (.vec _ hvs)
  | .arr t cs, h, hw, ht => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    simp only [Const.wf, Bool.and_eq_true, Sound.allOfTy_iff] at hw
    simp only [Const.ty, Equiv.Corr.tyL2] at ht
    rw [Const.eval]
    exact Keeps.bind' (keeps_constEvalList_intV m cs h.2 fun c hc =>
        ⟨(hw.2 c hc).1, by rw [(hw.2 c hc).2]; exact ht⟩)
      fun vs hvs => Keeps.pure' (.agg _ hvs)
  | .struct p cs, h, hw, ht => by
    cases p
    · simp only [Equiv.Corr.constL4] at h
      simp only [Const.wf, Sound.allWf_iff] at hw
      simp only [Const.ty, Equiv.Corr.tyL2] at ht
      rw [Const.eval]
      exact Keeps.bind' (keeps_constEvalList_intV m cs h fun c hc =>
          ⟨hw c hc, tyL2L_mem ht c hc⟩)
        fun vs hvs => Keeps.pure' (.agg _ hvs)
    · simp [Equiv.Corr.constL4] at h
  | .func _, h, _, _ | .extern _, h, _, _ | .blockaddr _ _, h, _, _ => by
    simp [Equiv.Corr.constL4] at h
  | .bin .., h, _, _ | .cast .., h, _, _ | .gep .., h, _, _ => by simp [Equiv.Corr.constL4] at h
theorem keeps_constEvalList_intV (m : Module) :
    ∀ cs : List Const, Equiv.Corr.constL4L cs = true →
      (∀ c ∈ cs, c.wf m = true ∧ Equiv.Corr.tyL2 c.ty = true) →
      Keeps a mm (fun vs => ∀ v ∈ vs, IntV v) (Const.evalList cs : M (List Val))
  | [], _, _ => by rw [Const.evalList]; exact Keeps.pure' (by simp)
  | c :: cs, h, hc => by
    simp only [Equiv.Corr.constL4L, Bool.and_eq_true] at h
    rw [Const.evalList]
    exact Keeps.bind' (keeps_constEval_intV m c h.1 (hc c (List.mem_cons_self ..)).1
        (hc c (List.mem_cons_self ..)).2) fun v hv =>
      Keeps.bind' (keeps_constEvalList_intV m cs h.2 fun c' hc' => hc c' (List.mem_cons_of_mem _ hc'))
        fun vs hvs => Keeps.pure' fun w hw => by
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hv
          · exact hvs w hw
end

end

/-- The module of `invOwn4_stmt`'s setting passes LLVM2Lean's checker. -/
theorem wf_of_setting {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (hC : InSetting m f args o) : m.wf = .ok () := by
  obtain ⟨p, file, ⟨-, -, hcp, -, -⟩, -, -⟩ := hC
  obtain ⟨ws, hW⟩ := hcp.1
  exact (Module.check_iff m).1 hW.check

/-- **The returned value of a placed frame is integer-only** (`IntV`), for any checked F4 module:
the operand of `ret` has the function's return type (`term_opds_typed`), which is `tyL2`
(`RelF4.inF4L_ret`; `void` is unsized, so `ret (some op)` cannot have it). A local is read from the
environment, typed at `pc` (`FnFrame.Placed`), whose context is a prefix of the terminator's
(`ctx_getElem?_le`); a constant is `constL4` of a `tyL2` type (`keeps_constEval_intV`). -/
theorem intV_ret {m : Module} (hwf : m.wf = .ok ()) (hm4 : Equiv.Corr.InF4L m) {fr : FnFrame}
    {fn : Func} {b : Block} {op : Opd} (hfe : m.funcs[fr.fn]? = some fn) (hP : fr.Placed fn)
    (hb : fn.blocks[fr.blk]? = some b) (hterm : b.term = .ret (some op)) {o : Orc} {s s' : St}
    {l : List Event} {v : Val}
    (hrun : (haveI : Who := Who.main; (op.eval fr.env : M Val)).run o s = .ret l (.ok v, s')) :
    IntV v := by
  letI : Who := Who.main
  have ho : Opd.HasTy m (fn.endCtx fr.blk) op fn.ty.ret :=
    term_opds_typed hwf hfe hb (op, fn.ty.ret) (by rw [hterm]; simp [Term.opdTys])
  have ht : Equiv.Corr.tyL2 fn.ty.ret = true := by
    rcases Equiv.Whole.RelF4.inF4L_ret hm4 hfe with h | h
    · exact h
    · have := ho.1; rw [h] at this; simp [Ty.sized] at this
  have hop : Equiv.Corr.opdL4 op = true := by
    have := (blockL4_of hm4 (Array.mem_of_getElem? hfe) (Array.mem_of_getElem? hb)).2
    rwa [hterm] at this
  obtain ⟨-, ho⟩ := ho
  cases op with
  | loc lvl =>
    obtain ⟨b', hb', hpc, hty⟩ := hP
    rw [hb] at hb'; cases hb'
    cases hv : fr.env[lvl]? with
    | none =>
      simp only [Opd.eval, hv] at hrun
      unfold throwIllFormed at hrun; cases hrun
    | some w =>
      rw [Opd.eval_loc hv, run_pure] at hrun; cases hrun
      have hlt : lvl < (b.ctx (fn.inCtx fr.blk) fr.pc).size := by
        rw [← hty.size]; exact (Array.getElem?_eq_some_iff.1 hv).1
      have hΓ : (b.ctx (fn.inCtx fr.blk) fr.pc)[lvl]? = some fn.ty.ret := by
        rw [← ctx_getElem?_le hpc hlt, ← Func.endCtx_eq_ctx hb]; exact ho
      exact intV_of_tyL2 _ ht _ (hty.2 lvl _ _ hv hΓ)
  | const c =>
    obtain ⟨hw, hc⟩ := ho
    rw [Opd.eval_const] at hrun
    exact (keeps_constEval_intV (a := s.addrs) (mm := s.mem) m c hop hw (hc ▸ ht)
      o s l (.ok v) s' rfl rfl hrun).2.2 v rfl

/-- **`RetOwnCase` from `PlacedReachStmt`**: the value is `IntV`
(`intV_ret`), so it holds no pointer and is owned at every depth (`IntV.vOwned`), in particular
at `fnCount st`. `InvOwn4` is not used. -/
theorem retOwnCase_of (hP : PlacedReachStmt) : RetOwnCase := by
  intro m f args o hC fr st s hx _ fn b op hfe hb hterm l v s' hrun
  obtain ⟨fn', hfe', hpl⟩ := hP m f args o hC fr st s hx
  rw [hfe] at hfe'; cases hfe'
  exact (intV_ret (wf_of_setting hC) (UBFreeOracleIndepAReachInit.inF4L_of_setting hC) hfe hpl hb
    hterm hrun).vOwned

/-- **`FnStepCase` with `RetOwnCase` discharged**: `UBFreeOracleIndepAFnStep`'s `fnStep_case_of` with
`retOwnCase_of`. Open: `auxReach_stmt` (`UBFreeOracleIndepAAux`), `BeginCallOwnCase` and
`PlacedReachStmt`. -/
theorem fnStep_case_of_placed (hAux : UBFreeOracleIndepAAux.auxReach_stmt)
    (hBC : BeginCallOwnCase) (hP : PlacedReachStmt) : FnStepCase :=
  fnStep_case_of hAux hBC (retOwnCase_of hP)

/-! ## Rule 6 (proved)

Instance: `mainargs.ll` (`define i32 @main(i32 %argc, ptr %argv) { ret i32 %argc }`), at the
frame of `@main` with the arguments `run_mainargs`'s set-up passes (`argc = 1`, `argv` a pointer
`q`). The frame is placed, and `intV_ret` applies to its `ret`: the value is `argc`, integer-only.

Mutation: a `ret` of a pointer into the returning frame. In `exM`
(`UBFreeOracleIndepAMemJPop`), memory frame 0 owns block 1; a pointer to it is live but not owned at
depth 0, the depth that frame returns to, and it is not `IntV`. Such a `ret` needs a `ptr` return
type, which `sigL4?` excludes (`ptr` is not `tyL2`). -/

section Examples
open Equiv.Whole.RelF1ArgcExamples (mainargsM argcFn argcFn_get)
open Equiv.Whole.ExamplesRunF1 (mainargsP corrP_mainargs)
open Equiv.Whole.PrefixLockLkArgcExamples (inF4_mainargs scalarParams_mainargs)

/-- `@main`'s frame at entry, with `argc = 1` and `argv = q`. -/
def mainargsFr (q : Ptr) : FnFrame :=
  { fn := 0, blk := 0, pc := 0, env := #[.int 32 (.val 1), .ptr (.val q)] }

theorem mainargs_wf : mainargsM.wf = .ok () :=
  (Module.check_iff _).1 (Classical.choose_spec corrP_mainargs.1).check

theorem mainargs_inF4L : Equiv.Corr.InF4L mainargsM :=
  Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 _ inF4_mainargs) inF4_mainargs
    scalarParams_mainargs corrP_mainargs

theorem argcFn_block0 : ∃ b, argcFn.blocks[0]? = some b ∧ b.insts = [] ∧
    b.ctx (argcFn.inCtx 0) 0 = #[.int 32, .ptr 0] ∧ b.term = .ret (some (.loc 0)) :=
  ⟨_, Array.getElem?_eq_getElem (by decide +kernel), by decide +kernel, by decide +kernel,
    rfl⟩

theorem mainargsFr_placed (q : Ptr) : (mainargsFr q).Placed argcFn := by
  obtain ⟨b, hb, hi, hc, -⟩ := argcFn_block0
  refine ⟨b, hb, by simp [mainargsFr, hi], ?_⟩
  simp only [mainargsFr, hc]
  refine ⟨rfl, fun lvl v t hv ht => ?_⟩
  match lvl, hv, ht with
  | 0, hv, ht => simp at hv ht; subst hv; subst ht; rfl
  | 1, hv, ht => simp at hv ht; subst hv; subst ht; rfl
  | n+2, hv, _ => simp at hv

/-- **Instance**: `@main`'s `ret i32 %argc` in `mainargs.ll` returns `argc = 1`, and `intV_ret`
applies to it: an integer-only value, owned at every depth of every memory. -/
theorem retOwn_mainargs (q : Ptr) (o : Orc) (s : St) (d : Nat) :
    ∃ b, argcFn.blocks[0]? = some b ∧ b.term = .ret (some (.loc 0)) ∧
      (haveI : Who := Who.main; ((Opd.loc 0).eval (mainargsFr q).env : M Val)).run o s =
        .ret [] (.ok (.int 32 (.val 1)), s) ∧
      IntV (.int 32 (.val 1)) ∧ VOwned s.mem d (.int 32 (.val 1)) := by
  letI : Who := Who.main
  obtain ⟨b, hb, -, -, ht⟩ := argcFn_block0
  have hrun : ((Opd.loc 0).eval (mainargsFr q).env : M Val).run o s =
      .ret [] (.ok (.int 32 (.val 1)), s) := by
    rw [Opd.eval_loc (v := .int 32 (.val 1)) rfl, run_pure]
  have hI := intV_ret mainargs_wf mainargs_inF4L argcFn_get (mainargsFr_placed q) hb ht hrun
  exact ⟨b, hb, ht, hrun, hI, hI.vOwned⟩

/-- **Mutation**: a pointer into the block that memory frame 0 owns (`exM`'s block 1) is live but
not owned at depth 0, and not integer-only. A `ret` of it, back to the root (`fnCount [] = 0`),
would break `RetOwnCase`'s conclusion; F4 has no such `ret` (`ptr` is not `tyL2`). -/
theorem not_retOwn_exM :
    VLive UBFreeOracleIndepAMemJPop.exM (.ptr (.val ⟨1, 0, []⟩)) ∧
      ¬ VOwned UBFreeOracleIndepAMemJPop.exM 0 (.ptr (.val ⟨1, 0, []⟩)) ∧
      ¬ IntV (.ptr (.val ⟨1, 0, []⟩)) ∧ Equiv.Corr.tyL2 (.ptr 0) = false := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · exact .ptr _ ⟨_, rfl, by decide⟩
  · rintro ⟨-, h⟩
    exact absurd (h _ .ptr 0 _ rfl (by simp)) (Nat.lt_irrefl 0)
  · intro h; nomatch h

end Examples

end Equiv.Whole.UBFreeOracleIndepAFnStepRet
