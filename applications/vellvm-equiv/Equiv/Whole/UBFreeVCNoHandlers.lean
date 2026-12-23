import Equiv.Whole.UBFreeVCProofs
import Equiv.Corr.FragmentF4Examples

/-!
# `Module.call_noHandlers` for F4's library declarations

`UBFreeVCProofs.vc_of_call` needs the call triple to end with no exit handler
(`atexit.handlers = []`), which LLVM2Lean proves only for modules without declarations
(`Module.call_noHandlers`, `IR/Spec/Run.lean`, premise `m.decls.size = 0`). F4 programs declare
`malloc`, `free`, `puts` and `putchar` (`FragmentF4.DeclsBuiltin`). This file proves the analogue
for them, with one extra `envStep` case per library head:

* `call_noHandlersLib`: a `Module.call` of a `DeclsBuiltin` module keeps `atexit.handlers = []`;
* `vc_of_call_libdecls`: `vc_of_call_nodecls` with `DeclsBuiltin m` for `m.decls.size = 0`.

* `putscall.ll` (`ExamplesF4.putsM`, a `puts` declaration) and `lib_double_free.ll`
  (`ExamplesHeap.dfreeM`, `malloc` and `free`) are `DeclsBuiltin`, so `call_noHandlersLib`
  applies to them (`noHandlers_puts`, `noHandlers_dfree`);
* `atexit_handler.ll` declares `__cxa_atexit` (not `DeclsBuiltin`, `ax_not_builtin`),
  and its `main` returns with one handler registered (`ax_end`, kernel evaluation), so the
  conclusion of `call_noHandlersLib` fails for it (`not_noHandlers_ax`).
-/

namespace Equiv.Whole.UBFreeVCNoHandlers

open LLVM2Lean FVM LLVM2Lean.IR Std.WP Lean.Order
open Equiv.Corr (DeclsBuiltin)

set_option autoImplicit false
set_option linter.unusedSectionVars false

section Lemmas

variable [Who]

/-! ## The library heads keep the exit state -/

theorem keeps_natArg (w : Nat) (v : Val) :
    Fixes StG.atexit (Libc.natArg w v : M _) := by
  unfold Libc.natArg; keeps
theorem keeps_allocSucceeds :
    Fixes StG.atexit (Libc.allocSucceeds : M _) := by
  unfold Libc.allocSucceeds; keeps
theorem keeps_heapFits (cfg : SemCfg) (n f : Nat) :
    Fixes StG.atexit (Libc.heapFits cfg n f : M _) := by
  unfold Libc.heapFits; keeps
attribute [local semwalk] keeps_natArg keeps_allocSucceeds keeps_heapFits
theorem keeps_allocOk (cfg : SemCfg) (n f : Nat) :
    Fixes StG.atexit (Libc.allocOk cfg n f : M _) := by
  unfold Libc.allocOk; keeps
theorem keeps_bulkGuard (cfg : SemCfg) (w : String) (n : Nat) :
    Fixes StG.atexit (Libc.bulkGuard cfg w n : M _) := by
  unfold Libc.bulkGuard; keeps
theorem keeps_emitTo (to : Libc.OutTo) (out : List UInt8) :
    Fixes StG.atexit (Libc.emitTo to out : M _) := by
  unfold Libc.emitTo; split <;> keeps
theorem keeps_outTarget (fd : Nat) :
    Fixes StG.atexit (Libc.outTarget fd : M _) := by
  unfold Libc.outTarget; keeps
attribute [local semwalk] keeps_emitTo keeps_outTarget
theorem keeps_write (a : Array Char) (to : Libc.OutTo) :
    Fixes StG.atexit (Libc.write a to : M _) := by
  unfold Libc.write; keeps
attribute [local semwalk] keeps_allocOk keeps_bulkGuard keeps_write
theorem keeps_writeOrFail (a : Array Char) (fd : Nat) :
    Fixes StG.atexit (Libc.writeOrFail a fd : M _) := by
  unfold Libc.writeOrFail; keeps
theorem keeps_checkForeign (s : St) (b : BlockId) (x : Nat) (cands : List (List Root)) (n : Nat)
    (w now : Bool) : Fixes StG.atexit (checkForeign s b x cands n w now : M _) := by
  rw [checkForeign_mem]; keeps
attribute [local semwalk] keeps_checkForeign
theorem keeps_errnoStore (code : Option Nat) :
    Fixes StG.atexit (Libc.errnoStore code : M _) := by
  unfold Libc.errnoStore; keeps
attribute [local semwalk] keeps_errnoStore
theorem keeps_errnoSet (e : EnvFrame) (dc : Decl) (b : Bool) (code : Option Nat) :
    Fixes StG.atexit (Libc.errnoSet e dc b code : M _) := by
  unfold Libc.errnoSet; keeps
theorem keeps_outEnd (e : EnvFrame) :
    Fixes StG.atexit (Libc.outEnd? e : M _) := by
  unfold Libc.outEnd?; keeps
theorem keeps_cStr (p : PPtr) (mx : Option Nat) (d : Bool) :
    Fixes StG.atexit (Libc.cStr p mx d : M _) := by
  unfold Libc.cStr; keeps
theorem keeps_checkArgs (w : String) (c : _) (pa : List ParamAttrs) (args : List Val) :
    Fixes StG.atexit (checkArgs w c pa args : M _) := by
  unfold checkArgs; keeps
attribute [local semwalk] keeps_writeOrFail keeps_errnoSet keeps_outEnd keeps_cStr keeps_checkArgs
theorem keeps_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam)
    (sz : Option Nat) (fr nr : Bool) :
    Fixes StG.atexit (Libc.freeGuard dc pa p fam sz fr nr : M _) := by
  unfold Libc.freeGuard; keeps
attribute [local semwalk] keeps_freeGuard
theorem keeps_freeChecked (dc : Decl) (fam : Fam) (p : PPtr) (nr : Bool) :
    Fixes StG.atexit (Libc.freeChecked dc fam p nr : M _) := by
  unfold Libc.freeChecked; keeps
theorem keeps_heapAlloc (cfg : SemCfg) (fam : Fam) (n : Nat) :
    Fixes StG.atexit (Libc.heapAlloc cfg fam n : M _) := by
  unfold Libc.heapAlloc; keeps
attribute [local semwalk] keeps_freeChecked keeps_heapAlloc
theorem keeps_exec_malloc (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes StG.atexit (Libc.exec cfg m .malloc e dc args : M _) := by
  show Fixes _ (Libc.execAlloc cfg .malloc e dc args)
  unfold Libc.execAlloc; split <;> first | (exfalso; simp_all; done) | keeps
theorem keeps_exec_free (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes StG.atexit (Libc.exec cfg m .free e dc args : M _) := by
  show Fixes _ (Libc.execAlloc cfg .free e dc args)
  unfold Libc.execAlloc; split <;> first | (exfalso; simp_all; done) | keeps
theorem keeps_exec_puts (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes StG.atexit (Libc.exec cfg m .puts e dc args : M _) := by
  show Fixes _ (Libc.execStdio cfg .puts e dc args)
  unfold Libc.execStdio; split <;> first | (exfalso; simp_all; done) | keeps
theorem keeps_exec_putchar (cfg : SemCfg) (m : Module) (e : EnvFrame) (dc : Decl) (args : List Val) :
    Fixes StG.atexit (Libc.exec cfg m .putchar e dc args : M _) := by
  show Fixes _ (Libc.execStdio cfg .putchar e dc args)
  unfold Libc.execStdio; split <;> first | (exfalso; simp_all; done) | keeps
theorem keeps_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    Fixes StG.atexit (Libc.prelude f e dc : M _) := by
  unfold Libc.prelude; keeps
theorem keeps_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val) :
    Fixes StG.atexit (builtinResult e dc args v : M _) := by
  unfold builtinResult; keeps
attribute [local semwalk] keeps_exec_malloc keeps_exec_free keeps_exec_puts keeps_exec_putchar
  keeps_prelude keeps_builtinResult
theorem keeps_withLimits {α : Type} (e : EnvFrame) (x : M α) (st : α → Bool) (hx :
    Fixes StG.atexit x) : Fixes StG.atexit (withLimits e x st) := by
  unfold withLimits exitLimits; keeps

theorem beginExit_noHandlers (e : EnvFrame) (how : EnvExit) :
    Preserves (fun s => s.atexit.handlers = []) (beginExit e how) := by
  refine ⟨fun o s hs => ?_⟩
  unfold beginExit
  rw [run_bind_ret (run_get o s)]
  refine (?_ : Preserves (fun s => s.atexit.handlers = []) _).run o s hs
  dsimp only
  have hm : Preserves (fun s => s.atexit.handlers = [])
      (modify fun t : St => t.setAtexit { s.atexit with exiting := true }) :=
    preserves_modify fun _ _ => by simpa using hs
  have hk : ∀ (x : M Unit), Preserves (fun s => s.atexit.handlers = []) x →
      Preserves (fun s => s.atexit.handlers = []) (x >>= fun _ =>
        (LHeap.access ‹Who› (CReq.actMark false) >>= fun mark =>
          (modify fun t : St => t.setActs (Act.pushExt t.acts (!e.started)
            { e.extLimits with mark })) >>= fun _ =>
          (pure (Sum.inl (CallFrame.env { e with exit := some how })) : M StepRes))) := by
    intro x hx
    exact preserves_bind hx fun _ =>
      preserves_of_fixes (π := StG.atexit) (by keeps) (fun a : ExitState => a.handlers = [])
  split <;> split <;> first
    | exact preserves_bind (preserves_throw _) fun _ => by first
        | exact preserves_bind (preserves_throw _) fun _ => hk _ hm
        | exact hk _ hm
    | exact hk _ hm
    | exact preserves_bind (preserves_throw _) fun _ => hk _ hm

theorem keeps_exitLimits (b : Bool) : Fixes StG.atexit (exitLimits b : M Unit) := by
  unfold exitLimits; keeps
attribute [local semwalk] keeps_withLimits keeps_exitLimits

local macro "nh_pwalk" : tactic => `(tactic| repeat' (first
  | exact preserves_pure _
  | exact preserves_throw _
  | exact beginExit_noHandlers _ _
  | (refine preserves_bind ?_ fun _ => ?_)
  | split
  | exact preserves_of_fixes (π := StG.atexit) (by keeps) (fun a : ExitState => a.handlers = [])))

set_option maxHeartbeats 1000000 in
/-- **An environment step of a module whose declarations are F4's library heads keeps
`atexit.handlers = []`**: the extra case of `envStep_noHandlers` (`IR/Spec/Run.lean`) is a call of
`malloc`/`free`/`puts`/`putchar`, whose `Libc.exec` and the `withLimits`/`prelude`/`builtinResult`
around it never touch the exit state, apart from `beginExit` (`exit` processing), which only sets
`exiting`. A declaration that names no built-in, such as `__cxa_atexit`, is excluded by `hm`. -/
theorem envStep_noHandlersLib (cfg : SemCfg) {m : Module} (hm : DeclsBuiltin m) (e : EnvFrame) :
    Preserves (fun s => s.atexit.handlers = []) (envStep cfg m e) := by
  refine ⟨fun o s hs => ?_⟩
  unfold envStep
  cases he : e.exit with
  | some how =>
    obtain ⟨r, hr⟩ := exitStep_noHandlers m e how o hs
    simp only [hr]
    cases r <;> exact hs
  | none =>
    simp only
    cases hd : m.decls[e.decl]? with
    | none =>
      have : m.decl? e.decl = throwIllFormed "call: no such declaration" := by
        unfold Module.decl?; rw [hd]
      simp only [this, SemM.run_bind]
      exact hs
    | some dc =>
      obtain ⟨f, hb, hf⟩ := hm _ _ hd
      have : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      simp only [this, hb, pure_bind]
      refine (?_ : Preserves (fun s => s.atexit.handlers = []) _).run o s hs
      rcases hf with rfl | rfl | rfl | rfl <;> nh_pwalk

/-- **The frame invariant "no exit handler"** for a module whose declarations are F4's library
heads: `noHandlersInv` (`IR/Spec/Run.lean:970`) with `envStep_noHandlersLib` for the
`envStep` case. -/
def noHandlersLibInv (cfg : SemCfg) {m : Module} (hm : DeclsBuiltin m) :
    FrameInv Sound.DivOK Unit (sem cfg m) anyE where
  pre _ _ _ s _ := s.atexit.handlers = []
  post _ _ _ _ s _ := s.atexit.handlers = []
  frame _ _ _ _ s _ := s.atexit.handlers = []
  susp _ _ _ _ := True
  callee _ _ _ _ := ()
  init _ c := (preserves_of_fixes (keeps_init cfg m c) (fun a => a.handlers = [])).triple
  fstep _ _ fr := by
    have h : Preserves (fun s => s.atexit.handlers = []) ((sem cfg m).fstep fr) := by
      match fr with
      | .fn fr => exact preserves_of_fixes (keeps_fnStep cfg m fr) (fun a => a.handlers = [])
      | .env e => exact envStep_noHandlersLib cfg hm e
    refine ⟨fun o s hh hs => Triple.entails_wp_of_post h.triple (fun x o s h hx => ?_) o s hh hs⟩
    match x with
    | .inl _ => exact hx
    | .inr (.inl _) => exact hx
    | .inr (.inr (_, _)) =>
      simp only [stepPost_call, meet_apply, meet_prop_eq_and, CompleteLattice.ofProp_apply,
        ofProp_prop_eq]
      exact ⟨trivial, hx⟩
  resume _ _ fr _ r _ := by
    have h : Preserves (fun s => s.atexit.handlers = []) ((sem cfg m).resume fr r) := by
      match fr with
      | .fn fr => exact preserves_of_fixes (keeps_fnResume m fr r) (fun a => a.handlers = [])
      | .env e => exact envResume_noHandlers e r
    exact ⟨fun o s hh hs => Triple.entails_wp_of_post h.triple
      (fun x _ _ _ hx => by cases x <;> exact hx) o s hh hs⟩
  divPre _ _ _ _ h _ := divOK_partial h
  divFrame _ _ _ _ _ h _ := divOK_partial h

/-- **A call in a module whose declarations are F4's library heads registers no exit handler**:
the analogue of `Module.call_noHandlers` (which needs `m.decls.size = 0`) for `DeclsBuiltin`. -/
theorem call_noHandlersLib (cfg : SemCfg) {m : Module} (hm : DeclsBuiltin m) (c : CallTarget) :
    Triple (Module.call cfg m c) (fun _ s _ => s.atexit.handlers = [])
      (fun _ _ s _ => s.atexit.handlers = []) anyE :=
  (noHandlersLibInv cfg hm).callBig () c

end Lemmas

/-- **`vc_of_call_nodecls` for F4's library declarations**: the handler conjunct comes from
`call_noHandlersLib` instead of `Module.call_noHandlers`. -/
theorem vc_of_call_libdecls (m : Module) (file : String) (f : FnId) (vs : List Val)
    (R : SemM.Assn St Event) (hm : DeclsBuiltin m) (hs : startL m file = some (f, pure vs))
    (hi : haveI : Who := Who.main
      Triple (initModule m : M Unit) (UBFreeVC.StartPre m file)
        (fun _ o s h => R o s h ∧ s.atexit.handlers = []) UBFreeVC.noUB)
    (hc : haveI : Who := Who.main
      Triple (Module.call {} m ⟨.fn f, vs, [], {}⟩ : M Ret) R (fun r _ _ _ => ∃ v, r = .ret v)
        UBFreeVC.noUB) :
    UBFreeVC.VC m file := by
  haveI : Who := Who.main
  refine UBFreeVC.vc_of_call m file f vs (fun o s h => R o s h ∧ s.atexit.handlers = []) hs
    ⟨fun o s hh hp => SemM.wp_mono_at (EU := fun e _ _ => UBFreeVC.NotUB e) (D := DivPost.partial)
      (fun _ _ _ hq => ⟨hq, hq.2⟩) (fun _ _ _ h => h) (hi.le_wp o s hh hp)⟩ ?_
  exact triple_and_anyE ⟨fun o s hh hp => hc.le_wp o s hh hp.1⟩
      ⟨fun o s hh hn => (@call_noHandlersLib Who.main ({} : SemCfg) m hm _).le_wp o s hh hn.2⟩

/-! ## Rule 6 -/

/-- A decidable check of `DeclsBuiltin`. -/
def declsBuiltinB (m : Module) : Bool :=
  m.decls.all fun dc => match dc.builtin? with
    | some .malloc | some .free | some .puts | some .putchar => true
    | _ => false

/-- `declsBuiltinB` decides `DeclsBuiltin`. -/
theorem declsBuiltin_of_B {m : Module} (h : declsBuiltinB m = true) : DeclsBuiltin m := by
  intro d dc hd
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.1 hd
  have := Array.all_eq_true.1 h d hlt
  split at this
  all_goals first | exact ⟨_, ‹_›, by simp⟩ | exact absurd this (by simp)

/-- **Rule 6, instance** (`puts`): `putscall.ll` is `DeclsBuiltin`, so its calls keep
`atexit.handlers = []`. -/
theorem noHandlers_puts (c : CallTarget) :
    haveI : Who := Who.main
    Triple (Module.call {} Equiv.Corr.ExamplesF4.putsM c) (fun _ s _ => s.atexit.handlers = [])
      (fun _ _ s _ => s.atexit.handlers = []) anyE := by
  haveI : Who := Who.main
  exact @call_noHandlersLib Who.main ({} : SemCfg) _
    Equiv.Corr.FragmentF4Examples.declsBuiltin_puts c

/-- `lib_double_free.ll`'s declarations are `malloc` and `free`. -/
theorem declsBuiltin_dfree : DeclsBuiltin Equiv.Corr.ExamplesHeap.dfreeM :=
  declsBuiltin_of_B (by decide +kernel)

/-- **Rule 6, instance** (`malloc`, `free`): `lib_double_free.ll`. -/
theorem noHandlers_dfree (c : CallTarget) :
    haveI : Who := Who.main
    Triple (Module.call {} Equiv.Corr.ExamplesHeap.dfreeM c)
      (fun _ s _ => s.atexit.handlers = [])
      (fun _ _ s _ => s.atexit.handlers = []) anyE := by
  haveI : Who := Who.main
  exact @call_noHandlersLib Who.main ({} : SemCfg) _ declsBuiltin_dfree c

/-- `atexit_handler.ll`: `main` registers `@h` with `__cxa_atexit`, then returns 0. -/
def axM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/atexit_handler.ll"

/-- LLVM2Lean's run of `axM`'s `main` (function 1) at `Orc.zero`, from an empty stack. -/
def axRun : FVM.Exec.Halt Event MCfg MEnd × Unit :=
  haveI : Who := Who.main
  FVM.Exec.runCall (sem {} axM) [] (Exec.callSetup axM 1 []) Orc.zero St.init id
    (fun _ _ _ => ()) 1000 ()

set_option maxRecDepth 100000 in
/-- The run returns, with one exit handler registered (kernel evaluation). -/
theorem ax_end :
    (match axRun with
      | (.done _ (.ok (.ret _), s), _) => s.atexit.handlers.length
      | _ => 0) = 1 := by
  decide +kernel

/-- `axM` is outside `DeclsBuiltin`: its first declaration, `__cxa_atexit`, is no built-in. -/
theorem ax_not_builtin : ¬ DeclsBuiltin axM := by
  intro h
  have : axM.decls[0]?.map (·.builtin?) = some none := by decide +kernel
  cases hd : axM.decls[0]? with
  | none => simp [hd] at this
  | some dc =>
    obtain ⟨f, hb, -⟩ := h 0 dc hd
    simp [hd, hb] at this

/-- `ax_end` read as the reference run: setup, then `Module.call` of `main`. -/
theorem ax_run : ∃ out s, s.atexit.handlers.length = 1 ∧ ∃ v,
    (haveI : Who := Who.main
     SemM.run (Exec.callSetup axM 1 [] >>= fun c => Module.call {} axM c) Orc.zero St.init) =
      .ret out (.ok (.ret v), s) := by
  have h := ax_end
  revert h
  cases hr : axRun with
  | mk hh u =>
    cases hh with
    | done out y =>
      obtain ⟨r, s⟩ := y
      intro h
      have := FVM.Exec.runCall_done (h := hr)
      simp only [FVM.runM_call_nil] at this
      rcases r with e | r
      · simp at h
      · cases r with
        | ret v => exact ⟨out.toList, s, h, v, this⟩
        | _ => simp at h
    | _ => intro h; simp at h

/-- Handlers after `callSetup` (2 when the setup does not return). -/
def setupH : Nat :=
  haveI : Who := Who.main
  match (Exec.callSetup axM 1 []).run Orc.zero St.init with
  | .ret _ (.ok _, s) => s.atexit.handlers.length
  | _ => 2

/-- The setup (`initModule`) registers no handler (kernel evaluation). -/
theorem setupH_eq : setupH = 0 := by decide +kernel

/-- **Rule 6, mutation**: without `DeclsBuiltin`, `call_noHandlersLib`'s conclusion fails. On
`atexit_handler.ll`, a call of `main` from the setup's state (no handler) ends with one. -/
theorem not_noHandlers_ax : ¬ (haveI : Who := Who.main
    ∀ c, Triple (Module.call {} axM c) (fun _ s _ => s.atexit.handlers = [])
      (fun _ _ s _ => s.atexit.handlers = []) anyE) := by
  intro hc
  haveI : Who := Who.main
  have hs := setupH_eq
  unfold setupH at hs
  obtain ⟨out, s, hl, v, hr⟩ := ax_run
  rw [SemM.run_bind] at hr
  revert hs hr
  cases h1 : (Exec.callSetup axM 1 []).run Orc.zero St.init with
  | div t => intro hs; simp at hs
  | ret l p =>
    obtain ⟨r1, s1⟩ := p
    cases r1 with
    | error e => intro hs; simp at hs
    | ok c =>
      intro hs hr
      have hw := (hc c).le_wp Orc.zero s1 l (List.length_eq_zero_iff.1 hs)
      rw [SemM.wp_eq] at hw
      simp only [T.ret_bind] at hr
      unfold T.prepend at hr
      split at hr
      · next l2 p2 heq =>
        rw [heq] at hw
        simp only [T.ret.injEq] at hr
        obtain ⟨-, rfl⟩ := hr
        have : s.atexit.handlers = [] := hw
        simp [this] at hl
      · simp at hr

end Equiv.Whole.UBFreeVCNoHandlers
