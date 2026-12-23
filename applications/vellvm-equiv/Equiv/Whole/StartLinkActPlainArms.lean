import Equiv.Whole.StartLinkAccessFreeL
import Equiv.Whole.PlainActsCall
import Equiv.Whole.PlainActsEnv
import Equiv.Whole.PlainActsEnter

/-!
# `StartActPlain_stmt`: the `PF` arms at the linked module

`pfArms_lm`: on an F4 program, `PlainActsWalk.PFArms lm` holds at the linked module
`Start.link m = .ok lm`. These are the `KeepsPF` halves of the walk
(`PF s = s.accessFree && s.acts.all plainB`) that `StartLinkActPlain` runs at `lm`.
This file is the `PF` twin of `StartLinkAFL.freeArms_lm`, built from the same pieces:

* `fnStep` (`pfFnStep_of_block`) is the `PF` twin of `freeFnStep_of_block` over `BlockFree`. The
  `call`, `alloca`, generic and terminator arms are `PlainActs`' (`keepsPF_fnStep_call`,
  `keepsPF_allocaStep`, `fixes_exec_of_instRel` through `KeepsPF.of_afProj`,
  `keepsPF_fnStep_term`). `m`'s blocks come from `blockFree_of_ctx`, the start function's from
  `blockFree_start`.
* `envStep` (`keepsPF_envStepG`) is the twin of `keepsFree_envStepG` over `DeclsSomeBuiltin`.
  `m`'s declarations run `keepsPF_exec_F4`. The `.start op` built-ins keep `afProj`
  (`keepsFree_execStart`'s walk), and none of them returns `Libc.Res.exit` (`rets_execStart`), so
  the `beginExit` arm is never taken (`keepsPF_bind_res`), as in `PlainActsEnv`.
* `init` is `keepsPF_init` at `FnsFree lm`; the two resumes are `PlainActsEnter`'s.

Nothing here is assumed.
-/

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

namespace Equiv.Whole.StartLinkActPlainArms

open Equiv.Ops
open Equiv.Whole.ArgvStrEq
open Equiv.Whole.PlainActs
open Equiv.Whole.StartLinkAFL
open Equiv.Whole.StartLinkLinkedShape (DeclsSomeBuiltin)

/-! ## The `.start` built-ins -/

section
variable [Who]

/-- **The `.start` built-ins keep `PF`** (`keepsFree_execStart`'s walk: they keep `afProj`). -/
theorem keepsPF_execStart (op : Libc.StartFn) (args : List Val) :
    KeepsPF (Libc.execStart op args : M Libc.Res) := by
  refine KeepsPF.of_afProj ?_
  unfold Libc.execStart
  af_fixes
  all_goals first | exact fixes_startVec _ _ | skip

omit [Who] in
theorem rets_startVec [Who] (n : Nat) (ro : Bool) :
    Rets NotExit (Libc.startVec n ro : M Libc.Res) := by
  unfold Libc.startVec
  repeat' (first
    | exact Rets.pure trivial
    | exact Rets.throw _
    | with_reducible refine Rets.bind fun _ => ?_
    | split
    | (dsimp only))

/-- **No `.start` built-in begins exit processing.** -/
theorem rets_execStart (op : Libc.StartFn) (args : List Val) :
    Rets NotExit (Libc.execStart op args : M Libc.Res) := by
  unfold Libc.execStart
  repeat' (first
    | exact Rets.pure trivial
    | exact Rets.throw _
    | exact rets_startVec _ _
    | with_reducible refine Rets.bind fun _ => ?_
    | split
    | (dsimp only))

/-- `withLimits` keeps its body's `NotExit`. -/
theorem rets_withLimits_notExit (e : EnvFrame) {x : M Libc.Res} (hx : Rets NotExit x) :
    Rets NotExit (withLimits e x Libc.Res.endsRun : M Libc.Res) := by
  unfold withLimits
  exact Rets.bind fun _ => Rets.bind fun _ => Rets.bind_of hx
    fun r hr => Rets.bind fun _ => Rets.pure hr

/-! ## `envStep` over `DeclsSomeBuiltin` -/

/-- **`envStep` keeps `PF`** at a module whose declarations all have some built-in, given that
each one's run keeps `PF` and never begins exit processing (the twin of `keepsFree_envStepG`). -/
theorem keepsPF_envStepG (m : Module) (hdb : DeclsSomeBuiltin m)
    (hpa : ∀ (d : Nat) (dc : Decl), m.decls[d]? = some dc → ∀ a ∈ dc.paramAttrs, a = {})
    (hX : ∀ (d : Nat) (dc : Decl) (f : Libc.Fn), m.decls[d]? = some dc → dc.builtin? = some f →
      ∀ (e : EnvFrame) (args : List Val), KeepsPF (Libc.exec {} m f e dc args : M Libc.Res))
    (hN : ∀ (d : Nat) (dc : Decl) (f : Libc.Fn), m.decls[d]? = some dc → dc.builtin? = some f →
      ∀ (e : EnvFrame) (args : List Val), Rets NotExit (Libc.exec {} m f e dc args : M Libc.Res))
    (e : EnvFrame) (he : e.attrs.mem = {}) :
    KeepsPF (envStep {} m e : M StepRes) := by
  unfold envStep
  cases hx : e.exit with
  | some how =>
    exact KeepsPF.of_afProj (af_exitStep m e how)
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
      obtain ⟨f, hb⟩ := hdb _ _ hd
      have hp := hpa _ _ hd
      have this : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      rw [this, pure_bind, hb]
      dsimp only
      have hW := fun args => keepsPF_withLimits (stays := Libc.Res.endsRun) e (he_readwrite he)
        (hX _ dc f hd hb e args)
      have hR := fun args => rets_withLimits_notExit e (hN _ dc f hd hb e args)
      have hP := KeepsPF.of_afProj (Fixes.afProj_of_nonHeap (nh_prelude f e dc))
      repeat' (first
        | with_reducible exact hP
        | with_reducible refine keepsPF_bind_res (hW _) (hR _) (fun _ => ?_) ?_ ?_ (fun _ => ?_)
        | with_reducible exact keepsPF_builtinResult _ _ _ _ hp
        | with_reducible refine FixesFrom.bind ?_ fun _ => ?_
        | split
        | (dsimp only; done)
        | (refine KeepsPF.of_afProj ?_; af_fixes; done))

end

/-! ## `fnStep` over `BlockFree` -/

/-- A missing function or block: `fnStep` throws before touching the state. -/
theorem pf_throw_bindL {β : Type} (e : Outcome) (g : β → M StepRes) :
    (letI : Who := Who.main; KeepsPF ((throwThe Outcome e : M β) >>= g)) := by
  letI : Who := Who.main
  have h : ((throwThe Outcome e : M β) >>= g) = (throwThe Outcome e : M StepRes) := rfl
  rw [h]
  exact FixesFrom.of_fixes (Fixes.throwThe' _)

/-- **`fnStep` keeps `PF` at any module**, given the block's facts (the twin of
`freeFnStep_of_block`). -/
theorem pfFnStep_of_block {m0 m : Module} {fr : FnFrame}
    (hB : ∀ fn b, m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → BlockFree m0 b) :
    (letI : Who := Who.main; KeepsPF (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  letI : Who := Who.main
  cases hfn : m.funcs[fr.fn]? with
  | none =>
    unfold fnStep Module.func?
    rw [hfn]
    exact pf_throw_bindL _ _
  | some fn =>
    cases hb : fn.blocks[fr.blk]? with
    | none =>
      unfold fnStep Module.func?
      rw [hfn]
      simp only [pure_bind, Func.block?, hb]
      exact pf_throw_bindL _ _
    | some b =>
      have hF := hB fn b hfn hb
      cases hi : b.insts[fr.pc]? with
      | none => exact keepsPF_fnStep_term hfn hb hi hF.term
      | some i =>
        by_cases hcall : ∃ c, i = .call c
        · obtain ⟨c, rfl⟩ := hcall
          exact keepsPF_fnStep_call hfn hb hi (hF.call _ _ hi).1
        · by_cases hal : ∃ t cw count al sd, i = .alloca t cw count al sd
          · obtain ⟨t, cw, count, al, sd, rfl⟩ := hal
            have hP := hF.alloca _ _ _ _ _ _ hi
            rw [fnStep_alloca_free hfn hb hi]
            exact FixesFrom.bind (keepsPF_allocaStep _ _ _ _ _ hP _) fun _ =>
              FixesFrom.of_fixes (Fixes.pure' _)
          · have hcall' : ∀ c, i ≠ .call c := fun c h => hcall ⟨c, h⟩
            have hal' : ∀ t cw count al sd, i ≠ .alloca t cw count al sd :=
              fun t cw count al sd h => hal ⟨t, cw, count, al, sd, h⟩
            obtain ⟨⟨sc, id, ins, md, hI⟩, hcs⟩ := hF.inst _ _ hi hcall' hal'
            rw [fnStep_inst_free hfn hb hi hcall' hal']
            refine FixesFrom.bind (keepsPF_checkInstEffect _ _) fun x => ?_
            obtain ⟨ur, pz⟩ := x
            exact FixesFrom.bind (KeepsPF.of_afProj
                (fixes_exec_of_instRel hI hcall' hal' hcs _ _ _ _ _))
              fun v => FixesFrom.bind (keepsPF_checkCasWrite _ _ _) fun _ =>
                FixesFrom.bind (keepsPF_poisonInits _) fun _ =>
                  FixesFrom.bind (keepsPF_nosyncLate _ _) fun _ =>
                    FixesFrom.of_fixes (Fixes.pure' _)

/-! ## The arms at `lm` -/

/-- **`PFArms` at the linked module**: the `KeepsPF` halves of the `PF` walk at `lm`. -/
theorem pfArms_lm {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) : PlainActsWalk.PFArms lm := by
  have hp6 : Equiv.Fragment.InF6 p := hp.inF5.inF6
  obtain ⟨-, hDA, hSB⟩ := Equiv.Whole.StartLinkLinkedShape.linked_static hp hc hl
  have hShape := Equiv.Whole.StartLinkWf.shape_of_F6fr hp.inF5.inF6.inF6fr hc.1
  obtain ⟨f, main, start, -, hs, rfl⟩ := StartLinkRel.link_spec hl
  rw [hShape.envGlobals] at hs
  obtain ⟨hsm, hsp, hsv, hsb⟩ := startFunc_free hs
  have hfuncs : ∀ (g : Nat) (fn : Func), (Start.linkWith m main start false).funcs[g]? = some fn →
      (m.funcs[g]? = some fn) ∨ fn = start := by
    intro g fn hg
    simp only [Start.linkWith, Array.getElem?_push] at hg
    split at hg
    · cases hg; exact .inr rfl
    · exact .inl hg
  have hdecls : ∀ (d : Nat) (dc : Decl), (Start.linkWith m main start false).decls[d]? = some dc →
      m.decls[d]? = some dc ∨ ∃ op, dc = Start.startDecl op := by
    intro d dc hd
    simp only [Start.linkWith] at hd
    by_cases hlt : d < m.decls.size
    · rw [Array.getElem?_append_left hlt] at hd; exact .inl hd
    · rw [Array.getElem?_append_right (by omega)] at hd
      have hm := Array.mem_of_getElem? hd
      simp only [List.mem_toArray, List.mem_map] at hm
      obtain ⟨op, -, rfl⟩ := hm
      exact .inr ⟨op, rfl⟩
  have hFF : FnsFree (Start.linkWith m main start false) := by
    intro g fn hg
    rcases hfuncs g fn hg with h | rfl
    · exact fnsFree_of_ctx hp6 hc g fn h
    · exact ⟨hsm, hsp, hsv⟩
  have hpa : ∀ (d : Nat) (dc : Decl), (Start.linkWith m main start false).decls[d]? = some dc →
      ∀ a ∈ dc.paramAttrs, a = {} :=
    fun d dc hd => (hDA dc (Array.mem_toList_iff.2 (Array.mem_of_getElem? hd))).1
  have hXN : ∀ (d : Nat) (dc : Decl) (g : Libc.Fn),
      (Start.linkWith m main start false).decls[d]? = some dc →
      dc.builtin? = some g → ∀ (e : EnvFrame) (args : List Val),
        (letI : Who := Who.main;
          KeepsPF (Libc.exec {} (Start.linkWith m main start false) g e dc args : M Libc.Res) ∧
          Rets NotExit (Libc.exec {} (Start.linkWith m main start false) g e dc args
            : M Libc.Res)) := by
    intro d dc g hd hg e args
    letI : Who := Who.main
    rcases hdecls d dc hd with h | ⟨op, rfl⟩
    · obtain ⟨g', hg', hf4⟩ := declsBuiltin_of_inF6 hp6 hc d dc h
      rw [hg] at hg'; cases hg'
      exact ⟨keepsPF_exec_F4 {} _ hf4 e dc args, rets_exec_F4 {} _ hf4 e dc args⟩
    · have : (Start.startDecl op).builtin? = some (.start op) := by cases op <;> rfl
      rw [this] at hg; cases hg
      exact ⟨keepsPF_execStart op args, rets_execStart op args⟩
  refine ⟨keepsPF_init hFF, fun fr => ?_, fun e he => ?_,
    fun fr r hk => keepsPF_fnResume _ fr r hk, fun e r _ => keepsPF_envResume e r⟩
  · refine pfFnStep_of_block (m0 := m) fun fn b hfn hb => ?_
    rcases hfuncs _ _ hfn with h | rfl
    · exact blockFree_of_ctx hp6 hc h hb
    · obtain ⟨hT, hI⟩ := hsb _ _ hb
      exact blockFree_start hT hI
  · letI : Who := Who.main
    exact keepsPF_envStepG _ hSB hpa (fun d dc g hd hg e args => (hXN d dc g hd hg e args).1)
      (fun d dc g hd hg e args => (hXN d dc g hd hg e args).2) e he

end Equiv.Whole.StartLinkActPlainArms
