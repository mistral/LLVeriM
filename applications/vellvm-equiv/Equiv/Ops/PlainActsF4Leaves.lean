import Equiv.Ops.PlainActsF4
import Equiv.Whole.ArgvStrAccessFreeLeave

/-!
# The writer leaves of the plain-activations kit

`KeepsPF` (`PlainActsF4`: `accessFree` and every live activation plain, `plainB`) for the steps
that write the activations, besides the core's `pushAct`/`popFrame`/`bindRoots`. Each one is the
`KeepsFree` lemma of `AccessFreeF4` / `ArgvStrAccessFree{Enter,Leave,Env}` with the plain conjunct
added:
* `keepsPF_exitLimits` / `keepsPF_withLimits`: the builtin's activation, `FnAttrs.envAct` under a
  uniform `readwrite`, is plain (`FnAttrs.envAct_plain`); its pop drops the head.
* `PF_setCbLate`, `keepsPF_vaNoteCall`: `Act.setCbLate` / `Act.vaSetCall` rewrite only `cbLate` /
  `vaCall` of the head, which `plainB` does not read.
* `keepsPF_finalizeInit`: under `PF` the head activation has no parameter shadow, so `find?` is
  `none` and nothing is written (`checkFinalize` is not reached). Then `poisonRecorded`,
  `exitParams`, `leave`.
* `keepsPF_beginExit`, at limits that restrict nothing (`ExtLimits.restricts = false`), where
  `Act.pushExt` is the identity.
* `keepsPF_errnoStore` / `keepsPF_errnoSet`, `keepsPF_cStr`, F4's builtins (`keepsPF_exec_F4`).

No premise beyond the stated ones; std-3, no `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Ops
open Equiv.Whole.ArgvStrEq (vaSetCall_all accessFree_setCbLate keepsFree_vaNoteCall)

/-! ## Head rewrites that `plainB` does not read -/

theorem plainB_cbLate (a : Act) (l : CalleeLate) : plainB { a with cbLate := l } = plainB a := rfl

theorem plainB_vaCall (a : Act) (v : Option (List (Ty × Option (Nat × Nat)))) :
    plainB { a with vaCall := v } = plainB a := rfl

/-- **`Act.setCbLate` keeps `PF`** (it rewrites only the head's `cbLate`). -/
theorem PF_setCbLate {s : St} (l : CalleeLate) (h : PF s = true) :
    PF (s.setActs (Act.setCbLate l s.acts)) = true := by
  refine (PF_iff _).2 ⟨accessFree_setCbLate l (accessFree_of_PF h), fun a ha => ?_⟩
  have hp : ∀ b ∈ s.acts, plainB b = true := fun b hb => plainB_of_PF h hb
  simp only [StG.setActs] at ha
  generalize s.acts = acts at ha hp
  cases acts with
  | nil => simp [Act.setCbLate] at ha
  | cons b rest =>
    simp only [Act.setCbLate, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [plainB_cbLate]; exact hp b List.mem_cons_self
    · exact hp a (List.mem_cons_of_mem _ ha)

/-- **`vaNoteCall` keeps `PF`**: it writes only `vaCall` of the innermost activation. -/
theorem keepsPF_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    KeepsPF (vaNoteCall fty code args : M Unit) := by
  intro o s l r s' hv hr
  have hf := keepsFree_vaNoteCall fty code args o s l r s' (accessFree_of_PF hv) hr
  refine (PF_iff s').2 ⟨hf, ?_⟩
  have hp : ∀ b ∈ s.acts, plainB b = true := fun b hb => plainB_of_PF hv hb
  unfold vaNoteCall at hr
  split at hr
  · split at hr
    · simp only [SemM.run_modify, T.ret.injEq, Prod.mk.injEq] at hr
      rw [← hr.2.2]
      exact vaSetCall_all (fun a => plainB a = true) (fun a h => by rw [plainB_vaCall]; exact h) hp
    · cases hr; exact hp
  · cases hr; exact hp

/-! ## A builtin's own limits -/

section
variable [Who]

theorem keepsPF_exitLimits {stays : Bool} : KeepsPF (exitLimits stays : M Unit) := by
  unfold exitLimits
  split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.bind (KeepsPF.of_afProj (Fixes.afProj_of_nonHeap (LHeapFrame.access _ _)))
      fun _ => keepsPF_modify fun _ h => PF_setActs_tail h

/-- **A builtin run under its own limits keeps `PF`**, when its attributes' uniform `memory(...)`
is `readwrite` (`keepsFree_withLimits`' premise). -/
theorem keepsPF_withLimits {α : Type} (e : EnvFrame) {x : M α} {stays : α → Bool}
    (he : e.attrs.mem.uniform?.getD .readwrite = .readwrite) (hx : KeepsPF x) :
    KeepsPF (withLimits e x stays) := by
  unfold withLimits
  refine FixesFrom.bind (KeepsPF.of_afProj (Fixes.afProj_of_nonHeap
    (LHeapFrame.access _ _))) fun mark => ?_
  refine FixesFrom.bind (keepsPF_modify fun _ h =>
    PF_setActs_cons (FnAttrs.envAct_rw he _).1 (FnAttrs.envAct_rw he _).2
      (FnAttrs.envAct_plain he _) h) fun _ => ?_
  refine FixesFrom.bind hx fun r => ?_
  exact FixesFrom.bind keepsPF_exitLimits fun _ => FixesFrom.of_fixes (Fixes.pure' _)

end

/-! ## A defined function's exit -/

section
variable [Who]

/-- **`finalizeInit` keeps `PF`**: under `PF` the innermost activation has no parameter shadow, so
nothing is finalized. -/
theorem keepsPF_finalizeInit (i : Nat) (x : Option Val) :
    KeepsPF (finalizeInit i x : M Unit) := by
  unfold finalizeInit
  refine FixesFrom.get_bind fun s hs => ?_
  cases ha : s.acts.head? with
  | none => exact FixesFrom.of_fixes (Fixes.pure' _)
  | some a =>
    have hp := plainB_of_PF hs (List.mem_of_head? ha)
    simp only [plainB, Bool.and_eq_true, List.isEmpty_iff] at hp
    simp only [hp.1.1, List.find?_nil]
    exact FixesFrom.of_fixes (Fixes.pure' _)

theorem keepsPF_poisonRecorded (i : Nat) (a : ParamAttrs) (unwind : Bool) (x : Option Val) :
    KeepsPF (poisonRecorded i a unwind x : M Unit) := by
  unfold poisonRecorded poisonArg
  refine KeepsPF.of_afProj ?_
  refine Fixes.bind (Fixes.afProj_of_nonHeap Fixes.get') fun _ => ?_
  split
  · exact Fixes.afProj_of_nonHeap (fixes_unsupported _)
  · refine Fixes.bind (Fixes.forIn_list fun _ _ => ?_) fun _ => Fixes.pure' _
    dsimp only
    af_fixes

/-- `pf_steps` with this file's lemmas, through `do`'s join points. -/
local macro "pf_leave" : tactic => `(tactic| repeat' (first
    | exact keepsPF_poisonRecorded _ _ _ _
    | exact keepsPF_finalizeInit _ _
    | exact keepsPF_popFrame
    | with_reducible exact keepsPF_checkEffect
    | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
    | with_reducible refine KeepsPF.map ?_
    | (dsimp only; done)
    | (dsimp only)
    | split
    | (refine KeepsPF.of_afProj ?_; af_fixes; done)))

theorem keepsPF_exitParams (fin unwind : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), KeepsPF (exitParams fin unwind arg ps i : M Unit)
  | [], _ => FixesFrom.of_fixes (Fixes.pure' _)
  | a :: as, i => by
    have ih := keepsPF_exitParams fin unwind arg as (i + 1)
    unfold exitParams poisonParam
    pf_leave
    all_goals exact ih

omit [Who] in
theorem keepsPF_vaExit (fn : Func) : KeepsPF (vaExit fn : M Unit) := by
  unfold vaExit; pf_steps

/-- **`leave` keeps `PF`**, for any function, scope and result. -/
theorem keepsPF_leave (fn : Func) (ρ : Env) (r : Ret) :
    KeepsPF (leave fn ρ r : M StepRes) := by
  unfold leave
  pf_leave
  all_goals first | exact keepsPF_vaExit _ | exact keepsPF_exitParams _ _ _ _ _

end

/-! ## Exit processing -/

theorem pushExt_of_not_restricts (acts : List Act) (held : Bool) {L : ExtLimits}
    (h : L.restricts = false) : Act.pushExt acts held L = acts := by
  simp [Act.pushExt, h]

section
variable [Who]

/-- **`beginExit` keeps `PF`** at limits that restrict nothing, where `Act.pushExt` adds no
activation and changes none. -/
theorem keepsPF_beginExit (e : EnvFrame) (how : EnvExit) (hr : e.extLimits.restricts = false) :
    KeepsPF (beginExit e how : M StepRes) := by
  have hub : ∀ {β : Type} (msg : String), KeepsPF (ub msg : M β) := fun msg =>
    KeepsPF.of_afProj (Fixes.afProj_of_nonHeap (fixes_ub _))
  have tail : ∀ (s : St) (u : Unit), KeepsPF (do
      modify fun t : St => t.setAtexit { s.atexit with exiting := true }
      let mark ← LHeap.access ‹Who› (CReq.actMark false)
      modify fun t : St => t.setActs (Act.pushExt t.acts (!e.started) { e.extLimits with mark })
      pure (Sum.inl (CallFrame.env { e with exit := some how })) : M StepRes) := by
    intro s _
    refine FixesFrom.bind (KeepsPF.of_afProj (Fixes.modify' fun _ => rfl)) fun _ => ?_
    refine FixesFrom.bind (KeepsPF.of_afProj (Fixes.afProj_of_nonHeap
      (LHeapFrame.access _ _))) fun mark => ?_
    refine FixesFrom.bind (keepsPF_modify fun t ht => ?_) fun _ =>
      FixesFrom.of_fixes (Fixes.pure' _)
    have hr' : ({ e.extLimits with mark } : ExtLimits).restricts = false := hr
    rw [pushExt_of_not_restricts _ _ hr']
    exact ht
  unfold beginExit
  refine FixesFrom.bind (FixesFrom.of_fixes Fixes.get') fun s => ?_
  dsimp only
  split
  · refine FixesFrom.bind (hub _) fun _ => ?_
    split
    · exact FixesFrom.bind (hub _) (tail s)
    · exact tail s ()
  · split
    · exact FixesFrom.bind (hub _) (tail s)
    · exact tail s ()

end

/-! ## F4's builtins -/

section
variable [Who]

theorem keepsPF_cStr {p : PPtr} {max : Option Nat} {defer : Bool} :
    KeepsPF (Libc.cStr p max defer : M (List UInt8)) := by
  unfold Libc.cStr; pf_steps

/-- **The store into the `errno` object keeps `PF`**: on the fast path no pointer has a root, so
the store updates no `noalias` shadow, and the rest is a heap request. -/
theorem keepsPF_errnoStore (code : Option Nat) : KeepsPF (Libc.errnoStore code : M Unit) := by
  unfold Libc.errnoStore
  refine FixesFrom.get_bind fun s hs => ?_
  have ht : s.tagged = false := ((accessFree_iff s).1 (accessFree_of_PF hs)).1
  simp only [Libc.errnoUnaliased, ht, Bool.not_false, Bool.true_or, Bool.not_true,
    checkForeign_mem]
  split
  · refine KeepsPF.of_afProj ?_
    af_fixes
    all_goals exact absurd ‹false = true› Bool.false_ne_true
  · exact FixesFrom.of_fixes (Fixes.pure' _)

theorem keepsPF_errnoSet (e : EnvFrame) (dc : Decl) (failed : Bool) (code : Option Nat) :
    KeepsPF (Libc.errnoSet e dc failed code : M Unit) := by
  unfold Libc.errnoSet
  refine FixesFrom.get_bind fun s _ => ?_
  have hk : KeepsPF (if failed = true then Libc.errnoStore code else pure () : M Unit) := by
    split
    · exact keepsPF_errnoStore code
    · exact FixesFrom.of_fixes (Fixes.pure' _)
  dsimp only
  split
  · exact FixesFrom.bind (KeepsPF.of_afProj (Fixes.afProj_of_nonHeap (fixes_ub _))) fun _ => hk
  · exact hk

theorem keepsPF_malloc (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsPF (Libc.execAlloc cfg .malloc e dc args : M Libc.Res) := by
  unfold Libc.execAlloc
  split <;> (try simp_all) <;> (repeat' (first | exact keepsPF_errnoSet _ _ _ _ | pf_steps))

theorem keepsPF_free (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsPF (Libc.execAlloc cfg .free e dc args : M Libc.Res) := by
  unfold Libc.execAlloc
  split <;> (try simp_all) <;> (repeat' (first | exact keepsPF_errnoSet _ _ _ _ | pf_steps))

theorem keepsPF_puts (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsPF (Libc.execStdio cfg .puts e dc args : M Libc.Res) := by
  unfold Libc.execStdio
  split <;> (try simp_all) <;>
    (repeat' (first | exact keepsPF_errnoSet _ _ _ _ | exact keepsPF_cStr | pf_steps))

theorem keepsPF_putchar (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsPF (Libc.execStdio cfg .putchar e dc args : M Libc.Res) := by
  unfold Libc.execStdio
  split <;> (try simp_all) <;> (repeat' (first | exact keepsPF_errnoSet _ _ _ _ | pf_steps))

theorem keepsPF_exec_F4 (cfg : SemCfg) (m : Module) {f : Libc.Fn} (hf : F4Builtin f)
    (e : EnvFrame) (dc : Decl) (args : List Val) :
    KeepsPF (Libc.exec cfg m f e dc args : M Libc.Res) := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact keepsPF_malloc cfg e dc args
  · exact keepsPF_free cfg e dc args
  · exact keepsPF_puts cfg e dc args
  · exact keepsPF_putchar cfg e dc args

end

end Equiv.Ops
