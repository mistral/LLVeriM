import Equiv.Whole.ArgvStrAccessFree
import Equiv.Whole.UBFreeOracleIndepAEnvCase
import Equiv.Whole.UBFreeOracleIndepARootOff
import Equiv.Whole.UBFreeOracleIndepBEnv
import Equiv.Whole.F6Corpus

/-!
# `FreeArms.envStep` at F6

The `envStep` field of `ArgvStrAccessFree.FreeArms`: at an F6 module (`InF6`, `CorrP`), the step of
an environment frame with the default `memory(...)` keeps `accessFree` (`Equiv.Ops.KeepsFree`), and
what it returns keeps `FreeMS`'s frame facts (`StepResOk`). `freeArms_envStep_of_ctx` is the field,
for `freeArms_of_ctx`.

Route (`keepsFree_envStep`, `rets_envStep_ok`):

| part of `envStep` | `KeepsFree` | `StepResOk` |
|---|---|---|
| exit processing (`exitStep`) | `af_exitStep` (no activation touched) | `rets_exitStep_ok`: a return, or a callback `{code, args, argTys}` (site `{}`) above the same frame |
| missing declaration | ill-formed throw | throw |
| `started` (hang) | `pure` | the same frame |
| `Libc.prelude` | `nh_prelude` (`Fixes StG.nonHeap`) | — |
| `replaces?` branch | `af_fixes` (`checkFree`, `ub`, `unsupported`) | throws |
| `withLimits e (Libc.exec …)` | `keepsFree_withLimits` (`he_readwrite`: `{}`'s uniform part is `readwrite`) with `keepsFree_exec_F4` (`DeclsBuiltin`: malloc/free/puts/putchar) | — |
| `builtinResult` | `keepsFree_builtinResult` (no parameter attributes: `exitParams_nil'`) | a return |
| `Libc.pending` | `unsupported` / `pure` | — |
| `beginExit` | `keepsFree_beginExit` (`Act.pushExt` keeps every activation `readwrite`, `pushExt_readwrite`) | `rets_beginExit`: the frame with `exit := some how`, same attributes |
| trap | throw | throw |

The F6 facts are `declsBuiltin_of_inF6` (`declsBuiltin_of_corr5`) and `declParamAttrs_of_inF6`
(`HeapDeclF4.paramAttrs_empty`), through `WalkLibLocalsF6.declOkD_of_inF6`.

Axioms: propext, Classical.choice, Quot.sound.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Ops

/-- `fixes_steps`, with `af_fixes`'s extra unfoldings. -/
local syntax "nh_steps" : tactic
local macro_rules
  | `(tactic| nh_steps) => `(tactic| repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.map ?_
    | with_reducible refine Fixes.seq_right ?_ ?_
    | with_reducible refine Fixes.discard ?_
    | with_reducible refine Fixes.forIn_list fun _ _ => ?_
    | with_reducible refine Fixes.mapM_list fun _ => ?_
    | with_reducible refine Fixes.foldlM_list fun _ _ => ?_
    | ((with_reducible refine Fixes.modify' ?_); intro _; rfl)
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.tryCatch' ?_ fun _ => ?_
    | fixes_leaf
    | exact fixes_ub _
    | exact fixes_unsupported _
    | split
    | fixes_unfold
    | af_unfold))

section
variable [Who]

theorem nh_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes StG.nonHeap (checkDerefBytes what attr p n : M Unit) := by
  unfold checkDerefBytes; nh_steps

theorem nh_applyLeaf (md : ValMd) (v : Val) : Fixes StG.nonHeap (md.applyLeaf v : M Val) := by
  unfold ValMd.applyLeaf; nh_steps

theorem nh_applyPoison (md : ValMd) (v : Val) : Fixes StG.nonHeap (md.applyPoison v : M Val) := by
  unfold ValMd.applyPoison; nh_steps
  all_goals exact nh_applyLeaf _ _

theorem nh_resolveP (p : PPtr) (n : Nat) (call : Bool) :
    Fixes StG.nonHeap (p.resolveP n call : M PPtr) := by
  nh_steps

set_option maxHeartbeats 1000000 in
theorem nh_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes StG.nonHeap (checkAttrs what a v : M Val) := by
  unfold checkAttrs
  repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible exact Fixes.pure' _
    | with_reducible exact Fixes.get'
    | exact fixes_ub _ | exact fixes_unsupported _ | exact Fixes.throw' _
    | exact Fixes.throwThe' _
    | exact nh_applyPoison _ _ | exact nh_checkDerefBytes _ _ _ _ | exact nh_resolveP _ _ _
    | split)

theorem nh_prelude (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    Fixes StG.nonHeap (Libc.prelude f e dc : M (List Val)) := by
  unfold Libc.prelude checkArgs
  repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.mapM_list fun _ => ?_
    | with_reducible refine Fixes.forIn_list fun _ _ => ?_
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible exact Fixes.pure' _
    | with_reducible exact Fixes.get'
    | exact fixes_ub _ | exact fixes_unsupported _ | exact Fixes.throw' _
    | exact nh_checkAttrs _ _ _
    | split)

set_option maxHeartbeats 2000000 in
theorem af_exitStep (m : Module) (e : EnvFrame) (how : EnvExit) :
    Fixes afProj (exitStep m e how : M StepRes) := by
  unfold exitStep
  repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | ((with_reducible refine Fixes.modify' ?_); intro _; rfl)
    | with_reducible exact Fixes.pure' _
    | with_reducible exact Fixes.get'
    | exact Fixes.throw' _ | exact Fixes.throwThe' _
    | exact Fixes.afProj_of_nonHeap (fixes_ub _)
    | exact Fixes.afProj_of_nonHeap (fixes_unsupported _)
    | (refine Fixes.afProj_of_nonHeap ?_; unfold codeTy Module.func? Module.decl? throwIllFormed;
        nh_steps; done)
    | (refine Fixes.afProj_of_nonHeap ?_; unfold Module.func? throwIllFormed; nh_steps; done)
    | (refine Fixes.afProj_of_nonHeap ?_; unfold Val.asPtr; nh_steps; done)
    | split
    | (dsimp only; done)
    | dsimp only)

end
end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrEq
open Equiv.Ops

theorem pushExt_readwrite (acts : List Act) (held : Bool) (L : ExtLimits)
    (h : ∀ a ∈ acts, a.mem = .readwrite) : ∀ a ∈ Act.pushExt acts held L, a.mem = .readwrite := by
  unfold Act.pushExt
  split
  · exact h
  · split
    · split
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · have := h _ (List.mem_cons_self ..); exact this
        · exact h a (List.mem_cons_of_mem _ ha)
      · intro a ha; cases ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rfl
      · exact h a ha

/-- `Act.pushExt` keeps every activation's `errnomem` `readwrite` (`IR/Sem/Callback.lean:1763-1769`:
the held arm rewrites only `ext`/`nosync`, the fresh one has the default `errnomem`), for the errno
conjunct of `accessFree` (`IR/Sem/State.lean:1365-1367`). -/
theorem pushExt_errno_readwrite (acts : List Act) (held : Bool) (L : ExtLimits)
    (h : ∀ a ∈ acts, a.errnomem = .readwrite) :
    ∀ a ∈ Act.pushExt acts held L, a.errnomem = .readwrite := by
  unfold Act.pushExt
  split
  · exact h
  · split
    · split
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · have := h _ (List.mem_cons_self ..); exact this
        · exact h a (List.mem_cons_of_mem _ ha)
      · intro a ha; cases ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · rfl
      · exact h a ha

section
variable [Who]

theorem keepsFree_beginExit (e : EnvFrame) (how : EnvExit) :
    KeepsFree (beginExit e how : M StepRes) := by
  have hub : ∀ {β : Type} (msg : String), KeepsFree (ub msg : M β) := fun msg =>
    KeepsFree.of_afProj (Fixes.afProj_of_nonHeap (fixes_ub _))
  have tail : ∀ (s : St) (u : Unit), KeepsFree (do
      modify fun t : St => t.setAtexit { s.atexit with exiting := true }
      let mark ← LHeap.access ‹Who› (CReq.actMark false)
      modify fun t : St => t.setActs (Act.pushExt t.acts (!e.started) { e.extLimits with mark })
      pure (Sum.inl (CallFrame.env { e with exit := some how })) : M StepRes) := by
    intro s _
    refine FixesFrom.bind (KeepsFree.of_afProj (Fixes.modify' fun _ => rfl)) fun _ => ?_
    refine FixesFrom.bind (KeepsFree.of_afProj (Fixes.afProj_of_nonHeap
      (LHeapFrame.access _ _))) fun _ => ?_
    refine FixesFrom.bind (keepsFree_modify fun s hs => ?_) fun _ =>
      FixesFrom.of_fixes (Fixes.pure' _)
    rw [accessFree_iff] at hs ⊢
    exact ⟨hs.1, pushExt_readwrite _ _ _ hs.2.1,
      hs.2.2.imp id (pushExt_errno_readwrite _ _ _)⟩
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


open Equiv.Whole.UBFreeOracleIndepAStack in
theorem rets_exitStep_ok (m : Module) {e : EnvFrame} (he : e.attrs.mem = {}) (how : EnvExit) :
    Rets StepResOk (exitStep m e how : M StepRes) := by
  unfold exitStep
  repeat (first
    | exact Rets.throw _
    | exact Rets.pure trivial
    | exact Rets.pure ⟨rfl, he⟩
    | (refine Rets.bind fun _ => ?_)
    | split
    | (dsimp only))

theorem keepsFree_builtinResult (e : EnvFrame) (dc : Decl) (args : List Val) (v : Val)
    (hp : ∀ a ∈ dc.paramAttrs, a = {}) : KeepsFree (builtinResult e dc args v : M Val) := by
  refine KeepsFree.of_afProj ?_
  unfold builtinResult; rw [UBFreeOracleIndepB.exitParams_nil' _ _ _ _ _ hp]; af_fixes

theorem he_readwrite {e : EnvFrame} (he : e.attrs.mem = {}) :
    e.attrs.mem.uniform?.getD .readwrite = .readwrite := by
  rw [he]; decide

theorem keepsFree_envStep (m : Module) (hdb : Equiv.Corr.DeclsBuiltin m)
    (hpa : ∀ (d : Nat) (dc : Decl), m.decls[d]? = some dc → ∀ a ∈ dc.paramAttrs, a = {})
    (e : EnvFrame) (he : e.attrs.mem = {}) :
    KeepsFree (envStep {} m e : M StepRes) := by
  unfold envStep
  cases hx : e.exit with
  | some how =>
    exact KeepsFree.of_afProj (af_exitStep m e how)
  | none =>
    dsimp only
    cases hd : m.decls[e.decl]? with
    | none =>
      have : m.decl? e.decl = throwIllFormed "call: no such declaration" := by
        unfold Module.decl?; rw [hd]
      rw [this]
      have h0 : ∀ (g : Decl → M StepRes), ((throwIllFormed "call: no such declaration" : M Decl)
          >>= g) = throwIllFormed "call: no such declaration" := fun _ => rfl
      rw [h0]
      exact FixesFrom.of_fixes (Fixes.throwThe' _)
    | some dc =>
      obtain ⟨f, hb, hf⟩ := hdb _ _ hd
      have hp := hpa _ _ hd
      have this : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      rw [this, pure_bind, hb]
      dsimp only
      have hW := fun args => keepsFree_withLimits (stays := Libc.Res.endsRun) e (he_readwrite he)
        (keepsFree_exec_F4 {} m hf e dc args)
      have hP := KeepsFree.of_afProj (Fixes.afProj_of_nonHeap (nh_prelude f e dc))
      repeat' (first
        | with_reducible exact hW _
        | with_reducible exact hP
        | with_reducible exact keepsFree_beginExit _ _
        | with_reducible exact keepsFree_builtinResult _ _ _ _ hp
        | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
        | split
        | (dsimp only; done)
        | (refine KeepsFree.of_afProj ?_; af_fixes; done))


open Equiv.Whole.UBFreeOracleIndepAStack in
theorem rets_envStep_ok (m : Module) (hdb : Equiv.Corr.DeclsBuiltin m)
    (e : EnvFrame) (he : e.attrs.mem = {}) :
    Rets StepResOk (envStep {} m e : M StepRes) := by
  unfold envStep
  cases hx : e.exit with
  | some how => exact rets_exitStep_ok m he how
  | none =>
    dsimp only
    cases hd : m.decls[e.decl]? with
    | none =>
      have : m.decl? e.decl = throwIllFormed "call: no such declaration" := by
        unfold Module.decl?; rw [hd]
      rw [this]
      exact Rets.bind_of (Q := fun _ => False) (Rets.throw _) fun _ h => h.elim
    | some dc =>
      obtain ⟨f, hb, -⟩ := hdb _ _ hd
      have : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      rw [this, pure_bind, hb]
      dsimp only
      repeat (first
        | exact Rets.throw _
        | exact Rets.pure he
        | exact Rets.pure trivial
        | exact rets_mono (UBFreeOracleIndepAEnvCase.rets_beginExit _ _)
            fun y hy => by subst hy; exact he
        | (refine Rets.bind fun _ => ?_)
        | split
        | (dsimp only))


end

/-! ## At F6 -/

/-- An F6 module's declarations are F4 built-ins (`DeclsBuiltin`). -/
theorem declsBuiltin_of_inF6 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) : Equiv.Corr.DeclsBuiltin m :=
  Equiv.Corr.declsBuiltin_of_corr5 hc.1 (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp)

/-- An F6 module's declarations have no parameter attributes. -/
theorem declParamAttrs_of_inF6 {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) :
    ∀ (d : Nat) (dc : Decl), m.decls[d]? = some dc → ∀ a ∈ dc.paramAttrs, a = {} := by
  intro d dc hd
  obtain ⟨ws, hC⟩ := hc.1
  have hm : dc ∈ m.decls.toList := by
    rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hd
  obtain ⟨vd, hvd, hr⟩ := Equiv.Sim.HeapEnvF4.forall2_mem_right hC.decls hm
  exact Equiv.Sim.HeapDeclF4.paramAttrs_empty hr
    (List.all_eq_true.1 (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp) vd (List.mem_filter.1 hvd).1)

/-- **`FreeArms.envStep` at F6**: an environment
frame with the default `memory(...)` keeps `accessFree`, and what its step returns keeps the frame
invariant. -/
theorem freeArms_envStep_of_ctx {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.Fragment.InF6 p) (hc : Equiv.Corr.CorrP p m) :
    ∀ e : EnvFrame, e.attrs.mem = {} →
      (letI : Who := Who.main; KeepsFree (IR.envStep (H := Mem) {} m e : M StepRes)) ∧
      (letI : Who := Who.main; Rets StepResOk (IR.envStep (H := Mem) {} m e : M StepRes)) :=
  fun e he =>
    letI : Who := Who.main
    ⟨keepsFree_envStep m (declsBuiltin_of_inF6 hp hc) (declParamAttrs_of_inF6 hp hc) e he,
      rets_envStep_ok m (declsBuiltin_of_inF6 hp hc) e he⟩

/-! ## Rule 6

*Instance.* `dangle_load.ll` (F6 corpus) declares `free` at index 1; `freeArms_envStep_of_ctx` holds
at its environment frame (`envStep_free_dangle_load`), whose declaration is the built-in `free`.

*Mutations.* The premise `e.attrs.mem = {}` is needed on both sides. An environment frame with
`memory(read)` pushes an activation that is not `readwrite` (`withLimits`' `envAct`), so the state
after it is off the fast path (`accessFree_envAct_read`); and a continuing frame with that
`memory(...)` is not `StepResOk` (`not_stepResOk_read`). -/

theorem envStep_free_dangle_load :
    Equiv.Whole.F6Corpus.dangle_loadM.decls[1]?.bind (·.builtin?) = some .free ∧
    (letI : Who := Who.main; KeepsFree (IR.envStep (H := Mem) {}
      Equiv.Whole.F6Corpus.dangle_loadM { decl := 1, args := [.ptr .poison] } : M StepRes)) ∧
    (letI : Who := Who.main; Rets StepResOk (IR.envStep (H := Mem) {}
      Equiv.Whole.F6Corpus.dangle_loadM { decl := 1, args := [.ptr .poison] } : M StepRes)) :=
  ⟨by decide +kernel, freeArms_envStep_of_ctx Equiv.Whole.F6Corpus.inF6_dangle_load
    Equiv.Whole.F6Corpus.corrP_dangle_load _ rfl⟩

/-- `memory(read)`. -/
def readAttrs : FnAttrs :=
  { mem := { other := .read, argmem := .read, inaccessiblemem := .read, errnomem := .read } }

theorem readAttrs_ne : readAttrs.mem ≠ {} := by decide

theorem accessFree_envAct_read (s : St) (mark : Nat) :
    (s.setActs (readAttrs.envAct mark :: s.acts)).accessFree = false := by
  cases h : (s.setActs (readAttrs.envAct mark :: s.acts)).accessFree
  · rfl
  · rw [accessFree_iff] at h
    have hne : readAttrs.mem.uniform?.getD .readwrite ≠ .readwrite := by decide
    exact absurd (h.2.1 _ (List.mem_cons_self ..)) hne

theorem not_stepResOk_read (d : DeclId) :
    ¬ StepResOk (.inl (.env { decl := d, args := [], attrs := readAttrs })) := readAttrs_ne

end Equiv.Whole.ArgvStrEq
