import LLVM2Lean
import LLVM2Lean.IR.Sem.RunSimp
import LLVM2Lean.IR.Spec.Run
import Equiv.Obs
import Equiv.Sim.LRun

/-! # LLVM2Lean's CFG, call, divergence and `main` entry layer

The LLVM2Lean side of the control layer, built on the block-level run lemmas of
`Equiv.Sim.LRun`. Each lemma pairs one to one with a lemma of Vellvm's CFG/call layer
(`Equiv/Sim/VCfg.lean`, `Equiv/Sim/VCall.lean`):

| Vellvm | LLVM2Lean (here) |
|---|---|
| `block_step` | `L.block_step` |
| `Run_ocfg_jump` | `L.runBM_jump` |
| `Run_ocfg_ret` | `L.runBM_ret` |
| `Run_ocfg_none` | `L.runBM_none` |
| `VRun_term_unreachable` | `L.blockStep_unreachable`, `L.runBM_error` |
| `Run_function` (hbody, hfs, hls) | `L.run_call_ret` with `L.enterSt_frame`, `L.leaveU_ret_F1` |
| `VRun_call` / `CallSpec` | `L.blockStep_call_fn` (with `L.beginCall_F1`, `L.resumeI_F1`) |
| `VRun_call` on a `tail` call | `L.blockStep_call_fn_tail` (with `L.resumeI_F1_tail`, `St.hideMem_of_empty`) |
| (no failure at entry and exit) | `L.entryOK_F1`, `L.leaveU_ret_F1` |
| `ObsV_div_of_TauTo` | `L.run_iter_div_of_steps`, `L.ObsL_div` |
| `ObsV_div_of_blocks` | `L.runBM_div_of_blocks`, `L.ObsL_runAt_div_of_blocks` |
| `interpreter_gen` with `["todo"]` | `L.runAt_of_call_div`, `L.mainSetupL_argc1`, `L.runMainL_of_call` |
| `obs_main` (`VMain.lean`) | `L.obsL_main` (`ObsL (runMainL ..) = .fin {} (.ret v)`, argc = 1) |

**No jump `Tau`.** LLVM2Lean has none: a jump is `T.prepend l` of the next iteration, `l = []` for
a quiet block. **Phis.** LLVM2Lean binds the target's phis at the jump (`jumpB`, `Env.jump`), so
"terminator then jump" here is "terminator; next block's phis" on Vellvm.

**Entry and exit at F1 signatures.** `initFn`'s failure points (`Sem/Frame.lean:1152-1165`) are
`m.func?`, the arity, `checkAttrs`, `enterActive` (UB only under `norecurse`), `pushAct`
(`unsupported` only under `speculatable`, `FnAttrs.unchecked`), `bindRoots` (`pure` on integers,
`needsRoot`) and the frame push (`charge`, which cannot fail without a stack budget,
`FrameRoom`); `entryOK` decides all of them and `L.entryOK_F1` proves it at F1 signatures (integer
arguments, no parameter attribute, no `norecurse` or `speculatable`: none of them is an inert
attribute of `Equiv.Fragment.inertFnAttr`). At exit, `leaveU` fails only under `noreturn`,
`dead_on_*`/`initializes`, a variadic `va_end` check, `returned`/`noalias` claims and `popFrame`
with no frame; `L.leaveU_ret_F1` proves it quiet at F1 (and the frame there is the callee's,
`L.enterSt_frame`).

**`main`'s arguments.** `runAt` takes the arguments as values. `argvSetupL` and `mainSetupL` keep
the set-up of `main` of type `(i32, ptr) -> i32` with `argc = 1` and an interpreter-built `argv`
(cf. `Interp.lean:504-520` (`argvSetup`, `mainArgs`) and `:817` (`mainSetup`)); `runMainL` is
the run `Exec.run_done` makes the executable's. `prepare` (`Interp.lean:976-1000`) runs
`Start.startFn` of `Start.link` (`IR/Sem/Libc/Start.lean:399`, `:417`), which builds `argv` itself.
`mainSetupL` is
`Interp`'s `mainSetup` (`Interp.lean:961`) applied to `argc = 1` and `argvSetupL`;
`Equiv/Whole/StartLink.lean` relates this set-up to the start link's.
-/

open LLVM2Lean FVM LLVM2Lean.IR Lean.Order

namespace Equiv.Sim.L

/-! ## Blocks and the CFG loop -/

section Blocks
variable [Who] {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}
  {o : Orc}

/-- **One block** (`block_step`): the block at label `l` is its instructions then its terminator;
its step is the step of `instsB` on the block's instructions. -/
theorem block_step {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) (ρ : Env) {s s' : St}
    {lv : List Event} {r : Except Outcome ((Label × Env) ⊕ Ret)}
    (h : (blockStep (instsB cfg m call f fn l b.term ρ b.insts)).run o s = .ret lv (r, s')) :
    (blockStep (fnBody cfg m call f fn (l, ρ))).run o s = .ret lv (r, s') := by
  rw [fnBody_insts hb]; exact h

/-- **A jump** (`Run_ocfg_jump`): a block of the function that jumps to `j'` with events `lv`;
the loop goes on from `j'`, the events first. -/
theorem runBM_jump {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) {ρ : Env}
    {j' : Label × Env} {s s' : St} {lv : List Event}
    (h : (blockStep (blockB cfg m call f fn l b ρ)).run o s = .ret lv (.ok (.inl j'), s')) :
    (runBM (fnBody cfg m call f fn) (l, ρ)).run o s =
      T.prepend lv ((runBM (fnBody cfg m call f fn) j').run o s') :=
  run_runBM_jump (by rw [fnBody_of hb]; exact h)

/-- **A return** (`Run_ocfg_ret`): a block of the function that ends the loop with `r`. -/
theorem runBM_ret {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) {ρ : Env} {r : Ret}
    {s s' : St} {lv : List Event}
    (h : (blockStep (blockB cfg m call f fn l b ρ)).run o s = .ret lv (.ok (.inr r), s')) :
    (runBM (fnBody cfg m call f fn) (l, ρ)).run o s = .ret lv (.ok r, s') :=
  run_runBM_ret (by rw [fnBody_of hb]; exact h)

/-- **No block at the label** (`Run_ocfg_none`): `illFormed`, a no-claim outcome, as Vellvm's
`FailureE` there. -/
theorem runBM_none {l : Label} (hb : fn.blocks[l]? = none) (ρ : Env) (s : St) :
    (runBM (fnBody cfg m call f fn) (l, ρ)).run o s =
      .ret [] (.error (.illFormed "jump: no such block"), s) := by
  rw [runBM_unfold, SemM.run_bind_error]
  simp only [fnBody, blockStep_lift_bind, Func.block?, hb]
  rw [SemM.run_bind_error]
  rfl

/-- **`unreachable`** (`VRun_term_unreachable`): UB. -/
theorem blockStep_unreachable (ρ : Env) (s : St) :
    (blockStep (termB cfg m call f fn ρ .unreachable)).run o s =
      .ret [] (.error (.ub "unreachable"), s) := by
  simp [termB]
  rfl

/-- **A block that raises** ends the loop with its outcome, its events kept. -/
theorem runBM_error {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) {ρ : Env} {e : Outcome}
    {s s' : St} {lv : List Event}
    (h : (blockStep (blockB cfg m call f fn l b ρ)).run o s = .ret lv (.error e, s')) :
    (runBM (fnBody cfg m call f fn) (l, ρ)).run o s = .ret lv (.error e, s') := by
  rw [runBM_unfold, SemM.run_bind_error]; rw [fnBody_of hb]; exact h

end Blocks

/-! ## Entering and leaving a function at F1 signatures -/

section Frames
variable [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {o : Orc}

omit [Who] in
/-- **Entry cannot fail at an F1 signature**: no `norecurse` in the module or at the call site,
no `speculatable`, the arity right, integer arguments (poison allowed), no parameter attribute,
not variadic. -/
theorem entryOK_F1 {args : List Val} {site : FnAttrs}
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true) (hsn : site.norecurse = false)
    (hsp : (fn.attrs.meet site).speculatable = false) (hlen : args.length = fn.ty.params.length)
    (hint : ∀ v ∈ args, ∃ w x, v = Val.int w x) (hpa : fn.paramAttrs.all (· == {}) = true)
    (hva : fn.ty.varargs = false) :
    entryOK m fn args site = true := by
  have hz : ∀ p ∈ args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs)),
      argOK p.1 p.2 = true := by
    rintro ⟨v, a⟩ hp
    obtain ⟨hv, ha⟩ := List.of_mem_zip hp
    obtain ⟨w, x, rfl⟩ := hint v hv
    have : a = {} := by
      rcases List.mem_append.1 ha with ha | ha
      · simpa using List.all_eq_true.1 hpa a ha
      · exact List.eq_of_mem_replicate ha
    subst this
    rfl
  have hz' := List.all_eq_true.2 hz
  simp only [entryOK, hsn, hnr, FnAttrs.unchecked, hsp, hz', hva]
  simp [hlen]

omit [Who] in
/-- **The entered frame** (the frame and activation `Run_function`'s `hfs`/`hls` describe on
Vellvm): entering pushes one memory frame, `f` on the active functions and one activation. -/
theorem enterSt_frame (a : FnAttrs) (s : St) :
    (∃ fr, (enterSt cfg f a s).mem.frames = fr :: s.mem.frames) ∧
      (enterSt cfg f a s).active = f :: s.active ∧
      (enterSt cfg f a s).acts = a.act s.mem.blocks.size :: s.acts ∧
      (enterSt cfg f a s).atexit = s.atexit :=
  ⟨⟨_, rfl⟩, rfl, rfl, rfl⟩

theorem exitParams_plain {arg : Nat → Option Val} :
    ∀ (ps : List ParamAttrs) (i : Nat), ps.all (· == {}) = true →
      exitParams true false arg ps i = (pure () : M Unit)
  | [], _, _ => rfl
  | a :: as, i, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [exitParams, exitParams_plain as (i + 1) h]
    rfl

omit [Who] in
theorem retViol_plain {t : FnTy} {ρ : Env} {v : Val} :
    ∀ (ps : List ParamAttrs) (i : Nat), ps.all (· == {}) = true → retViol t ρ v ps i = false
  | [], _, _ => rfl
  | a :: as, i, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [retViol, retViol_plain as (i + 1) h]
    rfl

omit [Who] in
/-- No parameter's `captures` keeps the address private at plain attributes (the default
`captures` is `all`, `Syntax/Ast.lean:492`), so `leaveU`'s `retCaptured` check (`capRestr`) is off. -/
theorem capRestr_plain : ∀ (ps : List ParamAttrs), ps.all (· == {}) = true → capRestr ps = false
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [capRestr_cons, capRestr_plain as h]
    rfl

/-- **Exit cannot fail at an F1 signature**: not variadic, not `noreturn`, no parameter or return
attribute. From a state whose innermost memory frame, active function and activation are the
callee's, `leaveU` pops exactly them, quietly: the memory after is `Mem.popFrame`'s, the frame's
blocks ended (`Mem.endAll`) and its stack use given back (`used := fr.usedAt`). -/
theorem leaveU_ret_F1 {ρ : Env} {v : Val} (hva : fn.ty.varargs = false)
    (hnr : fn.attrs.noreturn = false) (hpa : fn.paramAttrs.all (· == {}) = true)
    (hra : fn.retAttrs = {}) {s : St} {fr : Frame} {frs : List Frame} {g : FnId} {gs : List FnId}
    {x : Act} {xs : List Act} (hfr : s.mem.frames = fr :: frs) (hac : s.active = g :: gs)
    (hxs : s.acts = x :: xs) :
    ∃ s', (leaveU fn ρ (.ret v)).run o s = .ret [] (.ok (), s') ∧
      s'.mem = { s.mem.endAll fr.blks with frames := frs, used := fr.usedAt } ∧
      s'.mem.frames = frs ∧ s'.active = gs ∧ s'.acts = xs ∧ s'.atexit = s.atexit := by
  have hp : s.mem.popFrame = .ok { s.mem.endAll fr.blks with frames := frs, used := fr.usedAt } := by
    simp only [Mem.popFrame, hfr]
  have hw : (fn.outerWhy? ρ v).isSome = false := by
    rw [Func.outerWhy?_isSome, retViol_plain _ _ hpa, hra]; rfl
  refine ⟨_, run_leaveU_ret hva hnr (exitParams_plain _ _ hpa) hw
    (by rw [capRestr_plain _ hpa]; rfl) hp, rfl, rfl, ?_, ?_, rfl⟩
  · show s.active.tail = gs; rw [hac]; rfl
  · show s.acts.tail = xs; rw [hxs]; rfl

/-- **Entering a defined function, at any depth**: as `L.run_enterFn` (sim-L) but under
LLVM2Lean's own condition on recursion, `NorecOK m f s` (every function of the cycle `f` closes on
the active stack is not `norecurse`), instead of "`f` not active". At F1 it follows from
`NorecOK.of_module` (no function of the module is `norecurse`, `Equiv.Fragment.inertFnAttr`) and
`activeOK`; so recursion, `factrect`'s `@factorial` calling itself, is covered. -/
theorem run_enterFn_norec {args : List Val}
    {site : FnAttrs} (hf : m.funcs[f]? = some fn) (hok : entryOK m fn args site = true)
    {s : St} (ha : NorecOK m f s) (hr : FrameRoom cfg f s.mem) :
    (enterFn cfg m f args site).run o s =
      .ret [] (.ok args.toArray, enterSt cfg f (fn.attrs.meet site) s) := by
  have hun : (fn.attrs.meet site).unchecked = none := by
    simp only [entryOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok; exact hok.1.1.1.2
  rw [enterFn_eq hf hok]
  unfold enterActive pushAct
  simp only [hun, bind_assoc]
  rw [run_bind_ret (run_get o s)]
  simp only [forIn_norecOK _ ha, pure_bind]
  rw [run_bind_ret (run_modify _ o s), run_bind_ret (run_access_actMark _ o _),
    run_bind_ret (run_modify _ o _)]
  have hr' : FrameRoom cfg f (((s.setActive (f :: s.active)).setActs
      ((fn.attrs.meet site).act (s.setActive (f :: s.active)).mem.blocks.size ::
        (s.setActive (f :: s.active)).acts)).mem) := hr
  rw [run_pushFrameB_pure hr']
  rfl

/-- **A call of a defined function that returns** (`Run_function`): entered quietly
(`entryOK`, `L.entryOK_F1` at F1; recursion allowed, `NorecOK`), its blocks run from the entry
block to a return `v` with events `l`; the call returns `v` with those events. Stated from any
caller state `s`, so at any call depth. With `L.enterSt_frame` and `L.leaveU_ret_F1` at the
returning block, the caller's frame, active functions and activations in `s₂` are those of `s`.

**Where the frame pop is.** On LLVM2Lean the callee's `leaveU` (its frame pop) runs inside its
blocks' run, so inside `hbody`'s `runBM`, and `s₂` is the state after the pop. On Vellvm the pop
(`free_frame`) is outside the CFG's run, in `Run_function`'s `hfs`/`hls`. -/
theorem run_call_ret {args : List Val} {tys : List Ty} (hf : m.funcs[f]? = some fn)
    (hok : entryOK m fn args {} = true) {s s₂ : St}
    (ha : NorecOK m f s) (hr : FrameRoom cfg f s.mem) {l : List Event}
    {v : Val}
    (hbody : (runBM (fnBody cfg m (Module.call cfg m) f fn) (0, args.toArray)).run o
      (enterSt cfg f (fn.attrs.meet {}) s) = .ret l (.ok (.ret v), s₂)) :
    (Module.call cfg m ⟨.fn f, args, tys, {}⟩).run o s = .ret l (.ok (.ret v), s₂) := by
  rw [Module.call_fn cfg m hf, run_bind_ret (run_enterFn_norec hf hok ha hr)]; exact hbody

theorem beginCall_defined_eq (fn : Func) (ρ : Env)
    (g : FnId) (fty : FnTy) (args : List Arg) (attrs : FnAttrs) (ra : ParamAttrs) (tk : TailKind)
    (md : ValMd) (cc : Option CallConv) (h : directOK m g fty args ra = true) :
    (beginCall cfg m fn ρ ⟨.defined g, fty, args, attrs, ra, tk, md, cc⟩ : M _) =
      (do
          let vs ← evalCallArgs cfg
            (Call.copyCharge ⟨.defined g, fty, args, attrs, ra, tk, md, cc⟩ cfg) ρ
            ((m.funcs[g]?.map (·.paramAttrs.map ParamAttrs.valueChecks)).getD []) 0 args
          pure (Sum.inl ⟨.fn g, vs, args.map (·.ty), attrs⟩) : M (CallTarget ⊕ Val)) := by
  simp only [directOK, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hra, hty⟩, hini⟩, hva⟩, habi⟩ := h
  have hany : args.any (fun a => !a.attrs.initializes.isEmpty) = false :=
    List.any_eq_false.mpr fun a ha => by simp [List.all_eq_true.mp hini a ha]
  cases hg : m.funcs[g]? with
  | none => simp [hg] at hty
  | some fn =>
    simp only [hg, beq_iff_eq] at hty
    simp only [hg, Bool.and_eq_true, Option.isNone_iff_eq_none] at habi
    obtain ⟨⟨⟨habi, hargs⟩, hsite⟩, hdead⟩ := habi
    simp only [beginCall, hra, hany, Callee.resolve, codeTy, Code.paramAttrs, Code.retAttrs,
      func?_of hg, pure_bind, hty, beq_self_eq_true, ↓reduceIte, Option.map_some,
      Option.getD_some, Bool.false_eq_true, hva, habi, abiMismatchReads_none habi, hargs, hsite,
      Code.envDecl, Code.declParams, hg, Bool.not_false, hdead, Option.orElse_none,
      Option.isSome_none, vaNoteCall, Bool.true_or, Code.returnsTwice, Call.targetRefusal?,
      Call.refusal?, bne_self_eq_false, Bool.false_and, Code.siteAttrs]

theorem checkArg_int_plain (what : String) {w : Nat} (x : PVal w) :
    (checkArg what [{}, {}] (.int w x) : M ArgPre) = pure (.val (.int w x)) := by
  unfold checkArg
  rw [checkAttrsAll_int_eq what (by rfl) x]
  simp only [List.any_cons, List.any_nil]
  rfl

theorem run_checkCallArgs_F1 {ρ : Env} {ps : List ParamAttrs} {s : St}
    (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg) (vs : List Val), args.length = vs.length →
      args.all (fun a => a.attrs == {}) = true →
      (∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
        ∃ w x, p.2 = Val.int w x) →
      (checkCallArgs ρ ps i args : M _).run o s = .ret [] (.ok (vs.map .val), s)
  | _, [], [], _, _, _ => rfl
  | i, a :: as, v :: vs, hl, ha, hev => by
    obtain ⟨t, op, at'⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at ha
    obtain ⟨rfl, ha⟩ := ha
    obtain ⟨he, w, x, rfl⟩ := hev _ List.mem_cons_self
    have ih := run_checkCallArgs_F1 hps (i + 1) as vs (by simpa using hl) ha
      fun p hp => hev p (List.mem_cons_of_mem _ hp)
    simp only [checkCallArgs, hps i]
    rw [run_bind_ret he, checkArg_int_plain, pure_bind, run_bind_ret ih]
    rfl
  | _, [], _ :: _, hl, _, _ => by simp at hl
  | _, _ :: _, [], hl, _, _ => by simp at hl

omit [Who] in
theorem checkStoreBacks_vals : ∀ vs : List Val, (checkStoreBacks (vs.map .val) : M Unit) = pure ()
  | [] => rfl
  | _ :: vs => by simp only [List.map_cons, checkStoreBacks]; exact checkStoreBacks_vals vs

omit [Who] in
theorem raiseRefused_vals : ∀ vs : List Val, (raiseRefused none (vs.map .val) : M Unit) = pure ()
  | [] => rfl
  | _ :: vs => by simp only [List.map_cons, raiseRefused]; exact raiseRefused_vals vs

theorem makeCopies_vals (pre : List ArgPre) :
    ∀ vs : List Val, (makeCopies pre (vs.map .val) : M (List Val)) = pure vs
  | [] => rfl
  | _ :: vs => by simp only [List.map_cons, makeCopies, makeCopies_vals pre vs, pure_bind]

omit [Who] in
theorem byvalBytes_plain (c : FrameCost) :
    ∀ (ps : List ParamAttrs) (k : Nat), ps.all (· == {}) = true →
      ps.foldl (fun n a => n + (a.byval.map fun t => c.alloca true t.allocSize).getD 0) k = k
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [List.foldl_cons]
    exact byvalBytes_plain c as _ h

/-- **The F1 call site** (`Equiv.Fragment.callOk`): a direct call of a defined `g` at its type,
no attribute at the site or on `g`'s parameters and result, no metadata, integer arguments that evaluate quietly (each in the state `s`) to `vs`. `beginCall`
gives the call target, the state unchanged. -/
theorem beginCall_F1 {caller : Func} {ρ : Env} {g : FnId} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {s : St}
    (hdir : directOK m g fty args {} = true)
    (hat : args.all (fun a => a.attrs == {}) = true)
    (hpa : (m.funcs[g]?.map (·.paramAttrs.all (· == {}))) = some true)
    (hlen : args.length = vs.length)
    (hev : ∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      ∃ w x, p.2 = Val.int w x) :
    (beginCall cfg m caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ : M _).run o s =
      .ret [] (.ok (.inl ⟨.fn g, vs, args.map (·.ty), {}⟩), s) := by
  rw [beginCall_defined_eq caller ρ g fty args {} {} tk {} cc hdir]
  have hps : ∀ i, ((m.funcs[g]?.map (·.paramAttrs.map ParamAttrs.valueChecks)).getD []).getD i {}
      = {} := by
    intro i
    cases hg : m.funcs[g]? with
    | none => simp
    | some fn =>
      rw [hg] at hpa
      simp only [Option.map_some, Option.some.injEq] at hpa
      simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_map]
      cases hi : fn.paramAttrs[i]? with
      | none => rfl
      | some a =>
        have := List.all_eq_true.1 hpa a (List.mem_of_getElem? hi)
        simp only [beq_iff_eq] at this
        subst this; rfl
  have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  simp only [evalCallArgs, hch, chargeCopies_zero, bind_assoc]
  rw [run_bind_ret (run_checkCallArgs_F1 hps 0 args vs hlen hat hev)]
  simp only [checkStoreBacks_vals, raiseRefused_vals, makeCopies_vals, pure_bind]
  rfl

theorem checkReturnedArgs_plain {ret : Ty} {v : Val} :
    ∀ (args : List Arg) (vs : List Val), args.all (fun a => a.attrs == {}) = true →
      (checkReturnedArgs ret v args vs : M Unit) = pure ()
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | ⟨t, op, a⟩ :: as, x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [checkReturnedArgs, checkReturnedArgs_plain as xs h]
    rfl

omit [Who] in
theorem returnedArgsBad_plain {ret : Ty} {v : Val} :
    ∀ (args : List Arg) (vs : List Val), args.all (fun a => a.attrs == {}) = true →
      returnedArgsBad ret v args vs = false
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | ⟨t, op, a⟩ :: as, x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [returnedArgsBad, returnedArgsBad_plain as xs h]
    rfl

/-- **The callee's result back at an F1 call site**: an integer result under no attribute is
bound as it is, the state unchanged (no `byval` charge, not `tail`). -/
theorem resumeI_F1 {caller : Func} {ρ : Env} {g : FnId} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {w : Nat} {x : PVal w} {s : St}
    (hat : args.all (fun a => a.attrs == {}) = true)
    (hla : (CalleeLate.of m vs false (.fn g)).why? (.int w x) = none)
    (hlb : (CalleeLate.of m vs false (.fn g)).retdBad (.int w x) = false) :
    (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ {} vs (CalleeLate.of m vs false (.fn g))
      false (Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg)
      (.ret (.int w x))).run o s = .ret [] (.ok (.inl (.int w x)), s) := by
  have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  simp only [resumeI, callResult, hch, releaseCopies_zero, checkReturnedArgs_plain _ _ hat,
    returnedArgsBad_plain _ _ hat, hla, hlb, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [checkAttrsAll_int_eq _ (by rfl) x]
  simp

/-- **A call instruction, at any depth** (`VRun_call`): the call site resolves quietly to `g`
(`hb`, `L.beginCall_F1`), `g`'s run returns `v` (`hc`, `L.run_call_ret`), its result is bound
quietly in the state the callee left (`hr`, `L.resumeI_F1`), then the rest of the block `k v`.
-/
theorem blockStep_call_fn {caller : Func} {lb : Label} {ρ : Env} {k : Val → BMl Ret} {c : Call}
    {g : FnId} {vs : List Val} {tys : List Ty} {v : Val} {s s₂ s₃ : St} {l : List Event}
    (htl : (c.tail == .tail || c.tail == .musttail) = false)
    (hb : (beginCall cfg m caller ρ c : M _).run o s = .ret [] (.ok (.inl ⟨.fn g, vs, tys, {}⟩), s))
    (hra : (m.funcs[g]?.map (·.retAttrs)) = some {})
    (hc : (Module.call cfg m ⟨.fn g, vs, tys, {}⟩).run o s = .ret l (.ok (.ret v), s₂))
    (hr : (resumeI caller ρ c {} vs (CalleeLate.of m vs c.retAttrs.noalias (.fn g)) false (c.copyCharge cfg)
      (.ret v)).run o s₂ = .ret [] (.ok (.inl v), s₃)) :
    (blockStep (stepI cfg m (Module.call cfg m) f caller lb ρ k (.call c))).run o s =
      T.prepend l ((blockStep (k v)).run o s₃) := by
  obtain ⟨fn, hg, hfr⟩ : ∃ fn, m.funcs[g]? = some fn ∧ fn.retAttrs = {} := by
    cases hg : m.funcs[g]? with
    | none => rw [hg] at hra; cases hra
    | some fn => rw [hg] at hra; exact ⟨fn, rfl, Option.some.inj hra⟩
  refine run_blockStep_call hb htl ?_ hc hr
  simp only [CallTarget.retAttrs, Code.retAttrs, func?_of hg, hfr, pure_bind]
  rfl

/-! ### `tail` calls

A `tail` or `musttail` call (`stepI`, `Block.lean`) hides the caller's frame for the call
(`hideFrame fn ρ true`) and reveals it after (`resumeI` with `tl = true`, `hideFrame fn ρ false`).
LLVM2Lean marks the hidden frame's `alloca`s; Vellvm's `call` ignores `tail`. For a caller without
`byval` parameter (all of F1) the hide only changes the memory to `St.hideMem`; for a frame that
owns no block (no `alloca` yet, `TopFrameEmpty`) `St.hideMem_of_empty` makes it the identity, so
the tail call is then the plain call. -/

/-- **Hiding or revealing the frame** of a function without `byval` parameter: the memory becomes
`St.hideMem`, nothing else, quietly. -/
theorem run_hideFrame {ρ : Env} {h : Bool} (hb : fn.paramAttrs.all (·.byval.isNone) = true) (s : St) :
    (hideFrame fn ρ h : M Unit).run o s = .ret [] (.ok (), s.setMem (s.hideMem h)) := by
  unfold hideFrame; rw [hideByval_of_none hb, pure_bind]; rfl

/-- **A `tail` call instruction** (`htl`): as `run_blockStep_call` (sim-L) with the caller's frame
hidden (`St.hideMem true`) for the call's return attributes and the callee's run, and `resumeI`
at `tl = true`. -/
theorem run_blockStep_call_tail {call : CallTarget → M Ret}
    {lb : Label} {ρ : Env} {k : Val → BMl Ret} {c : Call} {tgt : CallTarget}
    {cra : ParamAttrs} {r : Ret} {v : Val} {s s₁ s₂ : St} {l : List Event}
    (hb : (beginCall cfg m fn ρ c : M _).run o s = .ret [] (.ok (.inl tgt), s))
    (htl : (c.tail == .tail || c.tail == .musttail) = true)
    (hbv : fn.paramAttrs.all (·.byval.isNone) = true)
    (hra : (CallTarget.retAttrs m tgt : M _).run o (s.setMem (s.hideMem true)) =
      .ret [] (.ok cra, s.setMem (s.hideMem true)))
    (hc : (call tgt).run o (s.setMem (s.hideMem true)) = .ret l (.ok r, s₁))
    (hr : (resumeI fn ρ c cra tgt.args (CalleeLate.of m tgt.args c.retAttrs.noalias tgt.code) true
      (c.copyCharge cfg) r).run o s₁ = .ret [] (.ok (.inl v), s₂)) :
    (blockStep (stepI cfg m call f fn lb ρ k (.call c))).run o s =
      T.prepend l ((blockStep (k v)).run o s₂) := by
  obtain ⟨callee, fty, args, attrs, ra, tk, md, cc⟩ := c
  obtain ⟨code, vs, tys, site⟩ := tgt
  simp only at htl
  simp only [stepI, blockStep_lift_bind, htl, ↓reduceIte]
  rw [run_bind_ret hb]
  simp only [blockStep_lift_bind]
  rw [run_bind_ret (run_hideFrame hbv s)]
  rw [run_bind_ret hra, SemM.run_bind, hc]
  simp only [T.ret_bind]
  rw [SemM.run_bind, hr]
  simp only [T.ret_bind, T.prepend_nil]

/-- **A tail call's result back at an F1 call site**: as `L.resumeI_F1`, the frame revealed
(`St.hideMem false`). -/
theorem resumeI_F1_tail {caller : Func} {ρ : Env} {g : FnId} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {w : Nat} {x : PVal w} {s : St}
    (hbv : caller.paramAttrs.all (·.byval.isNone) = true)
    (hat : args.all (fun a => a.attrs == {}) = true)
    (hla : (CalleeLate.of m vs false (.fn g)).why? (.int w x) = none)
    (hlb : (CalleeLate.of m vs false (.fn g)).retdBad (.int w x) = false) :
    (resumeI caller ρ ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ {} vs (CalleeLate.of m vs false (.fn g))
      true (Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg)
      (.ret (.int w x))).run o s = .ret [] (.ok (.inl (.int w x)), s.setMem (s.hideMem false)) := by
  have hch : Call.copyCharge ⟨.defined g, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  simp only [resumeI, hch, releaseCopies_zero, ↓reduceIte, pure_bind]
  rw [run_bind_ret (run_hideFrame hbv s)]
  simp only [callResult, checkReturnedArgs_plain _ _ hat,
    returnedArgsBad_plain _ _ hat, hla, hlb, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rw [checkAttrsAll_int_eq _ (by rfl) x]
  simp

/-- **A `tail` call instruction, at any depth** (`VRun_call` with `tail`): as
`L.blockStep_call_fn`, the callee run from the hidden state `s.setMem (s.hideMem true)`
(`L.run_call_ret` from there) and its result bound by `L.resumeI_F1_tail`. When the caller's frame
owns no block, `St.hideMem_of_empty` makes both states `s`. -/
theorem blockStep_call_fn_tail {caller : Func} {lb : Label} {ρ : Env} {k : Val → BMl Ret}
    {c : Call} {g : FnId} {vs : List Val} {tys : List Ty} {v : Val} {s s₂ s₃ : St}
    {l : List Event}
    (htl : (c.tail == .tail || c.tail == .musttail) = true)
    (hbv : caller.paramAttrs.all (·.byval.isNone) = true)
    (hb : (beginCall cfg m caller ρ c : M _).run o s = .ret [] (.ok (.inl ⟨.fn g, vs, tys, {}⟩), s))
    (hra : (m.funcs[g]?.map (·.retAttrs)) = some {})
    (hc : (Module.call cfg m ⟨.fn g, vs, tys, {}⟩).run o (s.setMem (s.hideMem true)) =
      .ret l (.ok (.ret v), s₂))
    (hr : (resumeI caller ρ c {} vs (CalleeLate.of m vs c.retAttrs.noalias (.fn g)) true (c.copyCharge cfg)
      (.ret v)).run o s₂ = .ret [] (.ok (.inl v), s₃)) :
    (blockStep (stepI cfg m (Module.call cfg m) f caller lb ρ k (.call c))).run o s =
      T.prepend l ((blockStep (k v)).run o s₃) := by
  obtain ⟨fn, hg, hfr⟩ : ∃ fn, m.funcs[g]? = some fn ∧ fn.retAttrs = {} := by
    cases hg : m.funcs[g]? with
    | none => rw [hg] at hra; cases hra
    | some fn => rw [hg] at hra; exact ⟨fn, rfl, Option.some.inj hra⟩
  refine run_blockStep_call_tail hb htl hbv ?_ hc hr
  simp only [CallTarget.retAttrs, Code.retAttrs, func?_of hg, hfr, pure_bind]
  rfl

end Frames

/-! ## Divergence -/

section Div
variable [Who] {o : Orc}

omit [Who] in
/-- **A loop whose every step goes on quietly diverges silently** (`ObsV_div_of_TauTo`): if the
step at `j i` from `st i` continues at `j (i + 1)` in `st (i + 1)`, with no event, the loop from
`j 0` is the bottom `div Str.empty`. -/
theorem run_iter_div_of_steps {S R : Type} (step : S → M (S ⊕ R)) (j : Nat → S) (st : Nat → St)
    (h : ∀ i, (step (j i)).run o (st i) = .ret [] (.ok (.inl (j (i + 1))), st (i + 1))) :
    (iter step (j 0)).run o (st 0) = .div Str.empty := by
  rw [SemM.run_iter]
  refine PartialOrder.rel_antisymm ?_ (T.bot_le _)
  have key : ∀ p, (∃ i, p = (j i, st i)) → iter (SemM.cstep step o) p ⊑ .div Str.empty := by
    refine iter.fixpoint_induct (SemM.cstep step o)
      (fun X => ∀ p, (∃ i, p = (j i, st i)) → X p ⊑ .div Str.empty)
      (admissible_pi _ fun p =>
        adm_at p (P := fun x : T Event _ => (∃ i, p = (j i, st i)) → x ⊑ .div Str.empty)
          fun c hc h hs => csup_le hc fun y hy => h y hy hs) ?_
    rintro X ih _ ⟨i, rfl⟩
    show (SemM.cstep step o (j i, st i) >>= kont X) ⊑ _
    simp only [SemM.cstep, h i, T.map_ret, T.ret_bind, T.prepend_nil]
    exact ih _ ⟨i + 1, rfl⟩
  exact key _ ⟨0, rfl⟩

/-- **An infinite run of quietly jumping blocks diverges** (`ObsV_div_of_blocks`, the sequences
`s`, `b`, `st` there): the block at `lb i` is `b i`; from `st i` in scope `ρ i` it jumps to
`(lb (i + 1), ρ (i + 1))` in state `st (i + 1)`, with no event. -/
theorem runBM_div_of_blocks {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId}
    {fn : Func} (lb : Nat → Label) (ρ : Nat → Env) (b : Nat → Block) (st : Nat → St)
    (hb : ∀ i, fn.blocks[lb i]? = some (b i))
    (hblk : ∀ i, (blockStep (blockB cfg m call f fn (lb i) (b i) (ρ i))).run o (st i) =
      .ret [] (.ok (.inl (lb (i + 1), ρ (i + 1))), st (i + 1))) :
    (runBM (fnBody cfg m call f fn) (lb 0, ρ 0)).run o (st 0) = .div Str.empty :=
  run_iter_div_of_steps (fun j => blockStep (fnBody cfg m call f fn j)) (fun i => (lb i, ρ i)) st
    fun i => by rw [fnBody_of (hb i)]; exact hblk i

omit [Who] in
/-- The observation of the silent divergence: `div` with no output at any depth. -/
theorem ObsL_div {r : FVM.T Event (Except Outcome Ret × St)} (h : r = .div Str.empty) :
    Equiv.ObsL r = .div fun _ => .ok {} := by
  subst h; simp only [Equiv.ObsL]; congr 1; funext k; exact L.streamOut_empty k

end Div

/-! ## The entry point -/

/-- **`runAt` of a call that diverges silently**, after a quiet initialisation, diverges
silently. -/
theorem runAt_of_call_div {cfg : SemCfg} {m : Module} {f : FnId} {args : List Val} {o : Orc}
    {s₁ : St}
    (hi : haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s₁))
    (hc : haveI : Who := Who.main
      (Module.call cfg m ⟨.fn f, args, [], {}⟩).run o s₁ = .div Str.empty) :
    runAt cfg m f args o = .div Str.empty := by
  haveI : Who := Who.main
  unfold runAt IR.run
  rw [SemM.run_bind, hi]
  simp only [T.ret_bind]
  rw [runM_call_rootStack, bind_assoc, SemM.run_bind_div hc]
  rfl

/-- **`main` whose blocks jump forever** (`ObsV_div_of_blocks` at the top level): after a quiet
initialisation to `s₁`, `f` is entered quietly with `args` and its blocks from the entry block jump
forever quietly; `ObsL` of `runAt` is the silent divergence. -/
theorem ObsL_runAt_div_of_blocks {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func}
    {args : List Val} {o : Orc} {s₁ : St}
    (hi : haveI : Who := Who.main
      (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s₁))
    (hf : m.funcs[f]? = some fn) (hok : entryOK m fn args {} = true)
    (ha : s₁.active = []) (hr : FrameRoom cfg f s₁.mem)
    (lb : Nat → Label) (ρ : Nat → Env) (b : Nat → Block) (st : Nat → St)
    (h0 : lb 0 = 0 ∧ ρ 0 = args.toArray ∧ st 0 = enterSt cfg f (fn.attrs.meet {}) s₁)
    (hb : ∀ i, fn.blocks[lb i]? = some (b i))
    (hblk : ∀ i, haveI : Who := Who.main
      (blockStep (blockB cfg m (Module.call cfg m) f fn (lb i) (b i) (ρ i))).run o (st i) =
        .ret [] (.ok (.inl (lb (i + 1), ρ (i + 1))), st (i + 1))) :
    Equiv.ObsL (runAt cfg m f args o) = .div fun _ => .ok {} := by
  letI : Who := Who.main
  refine ObsL_div (runAt_of_call_div hi ?_)
  obtain ⟨h0l, h0ρ, h0s⟩ := h0
  rw [run_call_fn hf hok (by simp [ha]) hr, ← h0l, ← h0ρ, ← h0s]
  exact runBM_div_of_blocks lb ρ b st hb hblk

/-! ## `main` with `argc = 1` -/

section Main
variable {H : Type}

/-- llubi's `argv` as llvm2lean 0.3.1, an earlier release, built it (`Interp.lean:504` there, `argvSetup`, copied
literally; replaced by the start link before llvm2lean 0.4.1): `argv = {file, NULL}`, two writable blocks
aligned to 8. -/
def argvSetupL [HeapView H] [HeapMem H] (file : String) : MG H Val := do
  let bytes := file.toUTF8.toList
  let c ← chooseInt
  let str ← liftMem (·.allocGlobal (bytes.length + 1) 8 false c)
  memWrite fun mm => .ok (mm.writeBytes str.blk 0
    ((bytes ++ [0]).map fun (b : UInt8) => Byte.ofBits (BitVec.ofNat 8 b.toNat)))
  let c ← chooseInt
  let arr ← liftMem (·.allocGlobal 16 8 false c)
  memWrite fun mm => .ok (mm.writeBytes arr.blk 0
    (encode .ptr (.ptr (.val str)) ++ List.replicate 8 (Byte.ofBits 0)))
  return .ptr (.val arr)

/-- The set-up of `llvm2lean-run` for `main` (`f`) of type `(i32, ptr) -> i32` at
llvm2lean 0.3.1 (`Interp.lean:517` there, `mainArgs`, first branch, and `:817`, `mainSetup`;
`mainSetup` is `Interp.lean:973` at llvm2lean 0.4.1): initialise the module, then `argc = 1` and
`argvSetupL file`, as the main thread. -/
def mainSetupL [LHeap H] [HeapMem H] (m : Module) (f : FnId) (file : String) : MG H CallTarget :=
  haveI : Who := Who.main
  do
    initModule m
    return { code := .fn f, args := ← (do return [.int 32 (.val 1), ← argvSetupL file]) }

end Main

/-- The run of `main` that `llvm2lean-run` makes (`Exec.run_done`: a finished run of the
executable is this one), from the empty state, through `finish`. -/
def runMainL (cfg : SemCfg) (m : Module) (f : FnId) (file : String) (o : Orc) :
    FVM.T Event (Except Outcome Ret × St) :=
  Exec.finish <$> (runSetup cfg m (mainSetupL m f file)).run o St.init

section Setup
variable [Who] {α : Type} {P : St → Prop}

omit [Who] in
theorem occupied_push (m : Mem) (k : BlockMeta) (mk : Nat) :
    ({ m with blocks := m.blocks.push k, mark := mk } : Mem).occupied =
      m.occupied ++ (if k.live = .alive then [k.range] else []) := by
  simp only [Mem.occupied, Array.toList_push, List.filter_append, List.map_append]
  congr 1
  by_cases h : k.live = .alive <;> simp [h, List.filter]

def InitInv (s : St) : Prop :=
  s.active = [] ∧ s.atexit.handlers = [] ∧ ∀ r ∈ s.mem.occupied, r.size = 0

omit [Who] in
theorem QT.memWrite_ok {g : Mem → Mem} {Q : Unit → St → Prop}
    (h : ∀ s, P s → Q () (s.setMem (g s.mem))) :
    QT P (memWrite fun mm => .ok (g mm) : M Unit) Q :=
  fun o s hs => ⟨(), _, by rw [run_memWrite], h s hs⟩

theorem QT.initModule_of_globals' {m : Module} (hg : m.globals = #[]) (hk : m.kernels = [])
    {I : St → Prop}
    (hb : ∀ s k, I s → I (HasTicks.bump s k))
    (hm : ∀ s c u l p mm, I s → s.mem.allocFunc c u l = .ok (p, mm) → I (s.setMem mm))
    (ha : ∀ s a, I s → I (s.setAddrs a)) : QT I (IR.initModule m) (fun _ => I) := by
  unfold IR.initModule
  rw [ite_eq_right (by simp [Module.launchOnly, hk, hg])]
  dsimp only
  rw [hg]
  simp only [List.zip_nil_left, List.forIn_nil, pure_bind]
  rw [← Array.forIn_toList, Array.toList_empty, List.forIn_nil, pure_bind]
  have hc : ∀ s c u p mm, I s → s.mem.allocFunc c u = .ok (p, mm) → I (s.setMem mm) :=
    fun s c u p mm h e => hm s c u Bool.false p mm h e
  refine (QT.allocCode hb (fun s c _ p mm => hc s c _ p mm) _).bind fun funcs =>
    QT.pure_pre fun _ => ?_
  refine (QT.allocCode hb (fun s c _ p mm => hc s c _ p mm) _).bind fun decls =>
    QT.pure_pre fun _ => ?_
  refine QT.bind (R := fun _ => I) ?_ fun bl => ?_
  · refine QT.forIn_list (fun _ => I) fun x _ b => ?_
    refine (QT.forIn_list (fun _ => I) fun l _ b' => ?_).bind fun r => QT.pure _ fun s h => h
    refine QT.chooseInt.bind fun c => ?_
    refine (QT.liftMem (Q := fun _ => I) fun s hs => ?_).bind fun p => QT.pure _ fun s h => h
    obtain ⟨s₀, h₀, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c Bool.false Bool.true
    rw [h]
    exact hm _ _ _ _ _ _ (hb _ _ h₀) h
  exact (QT.modify (Q := fun _ => I) fun s hs => ha s _ hs).bind fun _ =>
    QT.pure (Q := fun _ => I) () fun _ h => h

omit [Who] in
theorem allocGlobal_first {m : Mem} (n c : Nat) (hn : n < 2 ^ 32)
    (hz : ∀ r ∈ m.occupied, r.size = 0) :
    ∃ p mm, m.allocGlobal (n + 1) 8 false c = .ok (p, mm) := by
  unfold Mem.allocGlobal
  refine Mem.alloc_ok_of_admissible c (x := 8) ⟨⟨by decide, by decide, ?_⟩, ?_⟩
  · show 8 + (n + 1) < 140737488355328; omega
  · intro r hr; exact Or.inr (Or.inl (hz r (by simpa [Mem.rivals] using hr)))

omit [Who] in
theorem allocGlobal_second {m : Mem} (c b n : Nat) (hn : n < 2 ^ 32)
    (hz : ∀ r ∈ m.occupied, r.size = 0 ∨ r = ⟨b, n + 1⟩) :
    ∃ p mm, m.allocGlobal 16 8 false c = .ok (p, mm) := by
  unfold Mem.allocGlobal
  by_cases hb : 24 ≤ b
  · refine Mem.alloc_ok_of_admissible c (x := 8) ⟨⟨by decide, by decide, by decide⟩, ?_⟩
    intro r hr
    rcases hz r (by simpa [Mem.rivals] using hr) with h | rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (by simp; omega)))
  · refine Mem.alloc_ok_of_admissible c (x := 2 ^ 33) ⟨⟨by decide, by decide, by decide⟩, ?_⟩
    intro r hr
    rcases hz r (by simpa [Mem.rivals] using hr) with h | rfl
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (by simp [Layout.Range.stop]; omega)))

theorem argvSetupL_QT (file : String) (hfile : file.toUTF8.toList.length < 2 ^ 32) :
    QT InitInv (argvSetupL file : M Val) (fun v s => ∃ p, v = .ptr (.val p) ∧
      s.active = [] ∧ s.atexit.handlers = [] ∧ (s.mem.meta? p.blk).isSome = true ∧ p.tags = []) := by
  unfold argvSetupL
  refine QT.chooseInt.bind fun c => ?_
  refine (QT.liftMem (Q := fun _ s => s.active = [] ∧ s.atexit.handlers = [] ∧
      ∃ b, ∀ r ∈ s.mem.occupied, r.size = 0 ∨ r = ⟨b, file.toUTF8.toList.length + 1⟩)
    fun s hs => ?_).bind fun str => ?_
  · obtain ⟨s₀, ⟨h1, h2, h3⟩, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := allocGlobal_first (m := (HasTicks.bump s₀ .int).mem)
      file.toUTF8.toList.length c hfile h3
    rw [h]
    refine ⟨h1, h2, ?_⟩
    unfold Mem.allocGlobal at h
    obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h
    refine ⟨(BitVec.ofNat 64 x).toNat, fun r hr => ?_⟩
    dsimp only [StG.setMem] at hr; rw [occupied_push] at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact Or.inl (h3 r hr)
    · simp at hr; subst hr; exact Or.inr rfl
  refine (QT.memWrite_ok (P := fun s => s.active = [] ∧ s.atexit.handlers = [] ∧
      ∃ b, ∀ r ∈ s.mem.occupied, r.size = 0 ∨ r = ⟨b, file.toUTF8.toList.length + 1⟩)
    (Q := fun _ s => s.active = [] ∧ s.atexit.handlers = [] ∧
      ∃ b, ∀ r ∈ s.mem.occupied, r.size = 0 ∨ r = ⟨b, file.toUTF8.toList.length + 1⟩)
    fun s hs => by exact hs).bind fun _ => ?_
  refine QT.chooseInt.bind fun c => ?_
  refine (QT.liftMem (Q := fun arr s => s.active = [] ∧ s.atexit.handlers = [] ∧
      (s.mem.meta? arr.blk).isSome = true ∧ arr.tags = []) fun s hs => ?_).bind fun arr => ?_
  · obtain ⟨s₀, ⟨h1, h2, b, h3⟩, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := allocGlobal_second (m := (HasTicks.bump s₀ .int).mem) c b
      file.toUTF8.toList.length hfile h3
    rw [h]
    refine ⟨h1, h2, ?_⟩
    unfold Mem.allocGlobal at h
    obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok h
    simp [Mem.meta?]
  refine (QT.memWrite_ok (P := fun s => s.active = [] ∧ s.atexit.handlers = [] ∧
      (s.mem.meta? arr.blk).isSome = true ∧ arr.tags = []) (Q := fun _ s => s.active = [] ∧
      s.atexit.handlers = [] ∧ (s.mem.meta? arr.blk).isSome = true ∧ arr.tags = [])
      fun s hs => by exact hs).bind fun _ => ?_
  exact QT.pure _ fun s ⟨h1, h2, h3, h4⟩ => ⟨arr, rfl, h1, h2, h3, h4⟩

end Setup

/-- **`main`'s set-up with `argc = 1` cannot fail** (no `oom`: an empty memory with code blocks
only has room for `argv`'s two blocks), and is quiet. The file name must be shorter than
`2 ^ 32` bytes: `argv[0]` is a block of its length plus one, and a name about as long as the
address space (`2 ^ 47`) would not fit, so `oom` is a real outcome for an absurd name. Otherwise: for a module without globals or kernels it
gives the call of `f` with `i32 1` and a pointer to a live block, in a state with no exit handler
and no active function. -/
theorem mainSetupL_argc1 {m : Module} (f : FnId) (file : String)
    (hfile : file.toUTF8.toList.length < 2 ^ 32) (hg : m.globals = #[]) (hk : m.kernels = [])
    (o : Orc) :
    ∃ p s₁, (mainSetupL m f file : M CallTarget).run o St.init =
        .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val p)], [], {}⟩, s₁) ∧
      s₁.atexit.handlers = [] ∧ s₁.active = [] ∧ (s₁.mem.meta? p.blk).isSome = true ∧
      p.tags = [] := by
  letI : Who := Who.main
  have hq : QT InitInv (mainSetupL m f file : M CallTarget) (fun c s => ∃ p,
      c = ⟨.fn f, [.int 32 (.val 1), .ptr (.val p)], [], {}⟩ ∧
      s.active = [] ∧ s.atexit.handlers = [] ∧ (s.mem.meta? p.blk).isSome = true ∧ p.tags = []) := by
    unfold mainSetupL
    refine (QT.initModule_of_globals' hg hk (fun s k h => h) (fun s c u l p mm h e => ?_)
      (fun s a h => h)).bind fun _ => ?_
    · refine ⟨h.1, h.2.1, ?_⟩
      obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok e
      intro r hr
      dsimp only [StG.setMem] at hr; rw [occupied_push] at hr
      rcases List.mem_append.1 hr with hr | hr
      · exact h.2.2 r hr
      · simp at hr; subst hr; rfl
    rw [bind_assoc]
    refine (argvSetupL_QT file hfile).bind fun v => ?_
    rw [pure_bind]
    exact QT.pure _ fun s ⟨p, hv, h1, h2, h3, h4⟩ => ⟨p, by subst hv; rfl, h1, h2, h3, h4⟩
  obtain ⟨c, s₁, hr, p, rfl, h1, h2, h3, h4⟩ :=
    hq o St.init ⟨rfl, rfl, fun r hr => by
      simp only [Mem.occupied, List.mem_map, List.mem_filter, Array.mem_toList_iff] at hr
      obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hr
      have : a = BlockMeta.null := by simpa [St.init, Mem.empty] using ha
      subst this; rfl⟩
  exact ⟨p, s₁, hr, h2, h1, h3, h4⟩

theorem argvSetupL_QT_af [Who] (file : String) (hfile : file.toUTF8.toList.length < 2 ^ 32) :
    QT (fun s => InitInv s ∧ s.accessFree = true) (argvSetupL file : M Val) (fun v s =>
      s.accessFree = true ∧ ∃ p, v = .ptr (.val p) ∧
        ∀ k, s.mem.meta? p.blk = some k → k.kind = .global) := by
  unfold argvSetupL
  refine QT.chooseInt.bind fun c => ?_
  refine (QT.liftMem (Q := fun _ s => s.accessFree = true ∧
      ∃ b, ∀ r ∈ s.mem.occupied, r.size = 0 ∨ r = ⟨b, file.toUTF8.toList.length + 1⟩)
    fun s hs => ?_).bind fun str => ?_
  · obtain ⟨s₀, ⟨⟨h1, h2, h3⟩, haf⟩, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := allocGlobal_first (m := (HasTicks.bump s₀ .int).mem)
      file.toUTF8.toList.length c hfile h3
    rw [h]
    refine ⟨haf, ?_⟩
    unfold Mem.allocGlobal at h
    obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h
    refine ⟨(BitVec.ofNat 64 x).toNat, fun r hr => ?_⟩
    dsimp only [StG.setMem] at hr; rw [occupied_push] at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact Or.inl (h3 r hr)
    · simp at hr; subst hr; exact Or.inr rfl
  refine (QT.memWrite_ok (P := fun s => s.accessFree = true ∧
      ∃ b, ∀ r ∈ s.mem.occupied, r.size = 0 ∨ r = ⟨b, file.toUTF8.toList.length + 1⟩)
    (Q := fun _ s => s.accessFree = true ∧
      ∃ b, ∀ r ∈ s.mem.occupied, r.size = 0 ∨ r = ⟨b, file.toUTF8.toList.length + 1⟩)
    fun s hs => by exact hs).bind fun _ => ?_
  refine QT.chooseInt.bind fun c => ?_
  refine (QT.liftMem (Q := fun arr s => s.accessFree = true ∧
      ∀ k, s.mem.meta? arr.blk = some k → k.kind = .global) fun s hs => ?_).bind fun arr => ?_
  · obtain ⟨s₀, ⟨haf, b, h3⟩, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := allocGlobal_second (m := (HasTicks.bump s₀ .int).mem) c b
      file.toUTF8.toList.length hfile h3
    rw [h]
    refine ⟨haf, ?_⟩
    unfold Mem.allocGlobal at h
    obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok h
    intro k hk
    simp [Mem.meta?] at hk
    subst hk; rfl
  refine (QT.memWrite_ok (P := fun s => s.accessFree = true ∧
      ∀ k, s.mem.meta? arr.blk = some k → k.kind = .global) (Q := fun _ s => s.accessFree = true ∧
      ∀ k, s.mem.meta? arr.blk = some k → k.kind = .global)
      fun s hs => by exact hs).bind fun _ => ?_
  exact QT.pure _ fun s ⟨h1, h2⟩ => ⟨h1, arr, rfl, h2⟩


/-- **`main`'s set-up with `argc = 1` keeps `accessFree`, and `argv` is a global block**
(for `RelF3.lock_main_argc_F3`'s `hAF` and `hkind`). -/
theorem mainSetupL_argc1_af {m : Module} (f : FnId) (file : String)
    (hfile : file.toUTF8.toList.length < 2 ^ 32) (hg : m.globals = #[]) (hk : m.kernels = [])
    (o : Orc) {p : Ptr} {s₁ : St}
    (hr : (haveI : Who := Who.main; (mainSetupL m f file : M CallTarget).run o St.init) =
        .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val p)], [], {}⟩, s₁)) :
    s₁.accessFree = true ∧ ∀ k, s₁.mem.meta? p.blk = some k → k.kind = .global := by
  letI : Who := Who.main
  have hq : QT (fun s => (InitInv s ∧ s.accessFree = true) ∧ s.acts = [])
      (mainSetupL m f file : M CallTarget)
      (fun c s => s.accessFree = true ∧ ∃ p, c = ⟨.fn f, [.int 32 (.val 1), .ptr (.val p)], [], {}⟩ ∧
        ∀ k, s.mem.meta? p.blk = some k → k.kind = .global) := by
    unfold mainSetupL
    -- `initModule` sets `errno` (llvm2lean IR/Sem/Run.lean:164-166), and `accessFree` reads it
    -- through each activation's `errnomem` (State.lean:1314-1316): there is none at start.
    refine (QT.initModule_of_globals' hg hk (fun s k h => h) (fun s c u l p mm h e => ?_)
      (fun s a h => ⟨⟨h.1.1, by
        have h2 := h.1.2
        simp only [StG.accessFree, HeapReg.quiet_mem, Bool.true_and, Bool.and_eq_true] at h2
        simp [h.2, h2.1.1]⟩, h.2⟩)).bind fun _ => QT.conseq ?_ (fun s h => h.1) (fun _ _ h => h)
    · refine ⟨⟨⟨h.1.1.1, h.1.1.2.1, ?_⟩, h.1.2⟩, h.2⟩
      obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok e
      intro r hr
      dsimp only [StG.setMem] at hr; rw [occupied_push] at hr
      rcases List.mem_append.1 hr with hr | hr
      · exact h.1.1.2.2 r hr
      · simp at hr; subst hr; rfl
    rw [bind_assoc]
    refine (argvSetupL_QT_af file hfile).bind fun v => ?_
    rw [pure_bind]
    exact QT.pure _ fun s ⟨h1, p, hv, h2⟩ => ⟨h1, p, by subst hv; rfl, h2⟩
  obtain ⟨c, s', hr', h1, p', hc, h2⟩ := hq o St.init ⟨⟨⟨rfl, rfl, fun r hr => by
      simp only [Mem.occupied, List.mem_map, List.mem_filter, Array.mem_toList_iff] at hr
      obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hr
      have : a = BlockMeta.null := by simpa [St.init, Mem.empty] using ha
      subst this; rfl⟩, rfl⟩, rfl⟩
  rw [hr] at hr'
  cases hr'
  simp only [CallTarget.mk.injEq, List.cons.injEq, Val.ptr.injEq, PPtr.val.injEq, and_true,
    true_and] at hc
  subst hc
  exact ⟨h1, h2⟩

open Std.WP FVM.SemM in
theorem run_of_wp' {α : Type} {x : M α} {o : Orc} {s s' : St} {a : α}
    (h : wp x (fun v _ s₁ h' => v = a ∧ s₁ = s' ∧ h' = []) ET o s []) :
    x.run o s = .ret [] (.ok a, s') := by
  rw [SemM.wp_eq] at h
  revert h
  cases x.run o s with
  | ret l p =>
    obtain ⟨r, s₁⟩ := p
    cases r with
    | ok v => rintro ⟨rfl, rfl, hl⟩; simp only [List.nil_append] at hl; subst hl; rfl
    | error e => exact fun h => h.elim
  | div t => exact fun h => h.elim

open Std.WP FVM.SemM in
/-- **Entering `main` with `argc` and `argv`**: `main : (i32, ptr) -> i32` without parameter
attributes, `norecurse` or `speculatable`, a `memory(...)` that does not tell `argmem` apart
(`MemEffects.argKinds`, llvm2lean IR/Syntax/Ast.lean:650-651, read by `entryOKp`,
IR/Spec/Call.lean:458; at v0.3.1 this was `argmem = other`); the `argv` block exists, so the pointer passes entry
(`PtrArgOK.of_meta`). The call is its blocks from the entry block. -/
theorem run_call_main_argv [Who] {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {p : Ptr}
    {o : Orc} {s : St} (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) (hpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (ha : s.active = []) (hr : FrameRoom cfg f s.mem) (hp : (s.mem.meta? p.blk).isSome = true) :
    (Module.call cfg m ⟨.fn f, [.int 32 (.val 1), .ptr (.val p)], [], {}⟩).run o s =
      (runBM (fnBody cfg m (Module.call cfg m) f fn)
        (0, #[.int 32 (.val 1), .ptr (.val p)])).run o (enterSt cfg f (fn.attrs.meet {}) s) := by
  have hna : fn.paramAttrs.all (!·.noalias) = true :=
    List.all_eq_true.2 fun a h => by
      have := List.all_eq_true.1 hpa a h; simp only [beq_iff_eq] at this; subst this; rfl
  have hun : (fn.attrs.meet {}).unchecked = none := by
    simp [FnAttrs.unchecked, hsp]
  have hok : entryOKp cfg m fn [.int 32 (.val 1), .ptr (.val p)] {} = true := by
    simp [entryOKp, hnr, hun, hty, hna, -MemEffects.argKinds_eq, hmem]
  have hargs : ArgsOK s.mem ([Val.int 32 (.val 1), .ptr (.val p)].zip
      (fn.paramAttrs ++ List.replicate 2 ({} : ParamAttrs))) := by
    intro x hx
    have ha : x.2 = {} := by
      rcases List.mem_append.1 (List.of_mem_zip hx).2 with h | h
      · simpa using List.all_eq_true.1 hpa _ h
      · exact List.eq_of_mem_replicate h
    obtain ⟨v, a⟩ := x
    simp only at ha; subst ha
    have hv : v = .int 32 (.val 1) ∨ v = .ptr (.val p) := by
      have := (List.of_mem_zip hx).1; simpa using this
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, p, rfl, PtrArgOK.of_meta hp rfl rfl rfl rfl⟩
  have he : (enterFn cfg m f [.int 32 (.val 1), .ptr (.val p)] {}).run o s =
      .ret [] (.ok #[.int 32 (.val 1), .ptr (.val p)], enterSt cfg f (fn.attrs.meet {}) s) := by
    apply run_of_wp'
    refine (Spec.enterFn_args hf hok _ ET).le_wp o s [] ⟨?_, hargs, hr, rfl, rfl, rfl⟩
    intro g hg; rw [ha] at hg; cases hg
  rw [Module.call_fn cfg m hf, run_bind_ret he]

/-- **The run of `main` with `argc = 1` that returns** (`runAt_of_call` for `runMainL`): after the
set-up (`L.mainSetupL_argc1`), `main`'s call returns `v` with no exit handler left. -/
theorem runMainL_of_call {cfg : SemCfg} {m : Module} {f : FnId} {file : String} {o : Orc}
    {c : CallTarget} {l : List Event} {s₁ s₂ : St} {v : Val}
    (hs : (mainSetupL m f file : M CallTarget).run o St.init = .ret [] (.ok c, s₁))
    (hc : haveI : Who := Who.main
      (Module.call cfg m c).run o s₁ = .ret l (.ok (.ret v), s₂))
    (hh : s₂.atexit.handlers = []) :
    runMainL cfg m f file o =
      .ret l (.ok (.ret v), s₂.setAtexit { s₂.atexit with exiting := true }) := by
  letI : Who := Who.main
  unfold runMainL runSetup
  rw [SemM.run_bind, hs]
  simp only [T.ret_bind, T.prepend_nil]
  rw [runM_call_rootStack, SemM.run_bind, hc]
  simp only [T.ret_bind]
  rw [runM_rootStack_ret cfg m v o hh]
  simp only [T.prepend_ret, List.append_nil, T.map_ret]
  rfl

/-- **The run of `main` with `argc = 1` whose call diverges silently** diverges silently. -/
theorem runMainL_of_call_div {cfg : SemCfg} {m : Module} {f : FnId} {file : String} {o : Orc}
    {c : CallTarget} {s₁ : St}
    (hs : (mainSetupL m f file : M CallTarget).run o St.init = .ret [] (.ok c, s₁))
    (hc : haveI : Who := Who.main
      (Module.call cfg m c).run o s₁ = .div Str.empty) :
    runMainL cfg m f file o = .div Str.empty := by
  letI : Who := Who.main
  unfold runMainL runSetup
  rw [SemM.run_bind, hs]
  simp only [T.ret_bind, T.prepend_nil]
  rw [runM_call_rootStack, SemM.run_bind_div hc]
  rfl

/-- **A whole program** (pairs with `obs_main`, `VMain.lean`): `main : (i32, ptr) -> i32`
of a module without globals or kernels, entered as `llvm2lean-run` does (`argc = 1`, `argv` of
`file`, `L.mainSetupL_argc1`), with no stack budget (`Opts.cfg` sets none, `Interp.lean:595-596`).
If `main`'s body returns `v` quietly from any entry state the set-up can give (no active function,
a live `argv` block) with no exit handler left, LLVM2Lean observes `.fin {} (.ret v)`. -/
theorem obsL_main {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {file : String} {o : Orc}
    (hb : cfg.budget = none) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) (hpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (hfile : file.toUTF8.toList.length < 2 ^ 32) (hg : m.globals = #[]) (hk : m.kernels = [])
    {v : Val}
    (hbody : ∀ (s : St) (p : Ptr), s.active = [] → (s.mem.meta? p.blk).isSome = true →
      ∃ s₂ : St, (haveI : Who := Who.main
        (runBM (fnBody cfg m (Module.call cfg m) f fn)
          (0, #[.int 32 (.val 1), .ptr (.val p)])).run o (enterSt cfg f (fn.attrs.meet {}) s)) =
          .ret [] (.ok (.ret v), s₂) ∧ s₂.atexit.handlers = []) :
    Equiv.ObsL (runMainL cfg m f file o) = .fin {} (.ret v) := by
  letI : Who := Who.main
  obtain ⟨p, s₁, hs, -, ha, hp, -⟩ := mainSetupL_argc1 f file hfile hg hk o
  obtain ⟨s₂, hr, hh⟩ := hbody s₁ p ha hp
  have hroom : FrameRoom cfg f s₁.mem := by simp [FrameRoom, hb]
  have hc := (run_call_main_argv (o := o) hf hty hpa hnr hsp hmem ha hroom hp).trans hr
  exact L.ObsL_of_ret (runMainL_of_call hs hc hh) rfl

end Equiv.Sim.L
