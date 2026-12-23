import Equiv.Whole.StartLinkActPlainDefs
import Equiv.Whole.StartLinkActPlainNF
import Equiv.Whole.StartLinkActPlainEnvExec
import Equiv.Whole.StartLinkActPlainEnvExit
import Equiv.Whole.StartLinkActPlainEnvShape

/-!
# `EnvNF_stmt`: an environment step at the linked module and the `nofree` flags

For the `nofree` walk (`StartLinkActPlain`).
`envNF : EnvNF_stmt` (`StartLinkActPlainDefs`), assembled from four pieces:

* exit processing (`e.exit = some how`, no handler): `exitStep_nil_run`
  (`StartLinkActPlainEnvExit`) keeps the state and returns `.inr (.inl _)`;
* the result's shape (no function frame, no call): `rets_envStep_shape`
  (`StartLinkActPlainEnvShape`);
* the built-in's run (a library head or a `.start` op of the link): it keeps `PNF` and the
  handlers and never begins exit processing (`StartLinkActPlainEnvExec`,
  `rets_exec_F4`, `rets_execStart`), collected in `lm_builtin`;
* the bookkeeping here (`okTo_withLimits`, `okTo_envStep_builtin`): `withLimits` pushes the
  built-in's activation and pops it unless the run ends (`Libc.Res.endsRun`), so the flags end at
  `NF s` (`.ret`, `.next`) or `b :: NF s` (`.hang`; `.trap` throws, `.exit` does not occur), and
  `Libc.prelude`, `builtinResult` (no parameter attributes) and `Libc.pending` keep the
  activations and the handlers. `beginExit` is unreachable (`NotExit`).

The missing-declaration case throws. No premise beyond the statement's; no `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

set_option autoImplicit false

namespace Equiv.Whole.StartLinkActPlainEnv

open Equiv.Ops
open Equiv.Whole.StartLinkActPlainNF
open Equiv.Whole.PlainActs (NotExit)

/-- `PF`, the flags at `v`, and no exit handler. -/
def Inv (v : List Bool) (s : St) : Prop := PF s = true ∧ NF s = v ∧ s.atexit.handlers = []

/-- No exit handler, and the flags at `v` or with one more on top. -/
def Good (v : List Bool) (s : St) : Prop :=
  s.atexit.handlers = [] ∧ (NF s = v ∨ ∃ b, NF s = b :: v)

theorem good_of_inv {v : List Bool} {s : St} (h : Inv v s) : Good v s := ⟨h.2.2, .inl h.2.1⟩

theorem okTo_inv {α : Type} {v : List Bool} {x : M α} (hp : KeepsPNF v x)
    (hh : Fixes (fun s : St => s.atexit.handlers) x) : OkTo (Inv v) (fun _ => Inv v) x := by
  intro o s l a s' ⟨h1, h2, h3⟩ hr
  obtain ⟨h1', h2'⟩ := (PNF_iff v s').1 (hp o s l (.ok a) s' ((PNF_iff v s).2 ⟨h1, h2⟩) hr)
  exact ⟨h1', h2', (hh.run hr).trans h3⟩

theorem okTo_nonHeap {α : Type} {v : List Bool} {x : M α} (h : Fixes StG.nonHeap x) :
    OkTo (Inv v) (fun _ => Inv v) x :=
  okTo_inv (keepsPNF_nh h) (h.comp fun t => t.atexit.handlers)

theorem okTo_good {α : Type} {v : List Bool} {x : M α} (ha : Fixes afProj x)
    (hh : Fixes (fun s : St => s.atexit.handlers) x) : OkTo (Good v) (fun _ => Good v) x := by
  intro o s l a s' ⟨h1, h2⟩ hr
  have hA := ha.run hr
  have hacts : s'.acts = s.acts := by simp only [afProj, Prod.mk.injEq] at hA; exact hA.2.1
  have hnf : NF s' = NF s := by simp only [NF, hacts]
  exact ⟨(hh.run hr).trans h1, hnf ▸ h2⟩

theorem okTo_and_rets {α : Type} {P : St → Prop} {Q : α → St → Prop} {R : α → Prop} {x : M α}
    (h : OkTo P Q x) (hr : Rets R x) : OkTo P (fun a s => R a ∧ Q a s) x :=
  fun o s l a s' hP h' => ⟨hr o s l a s' h', h o s l a s' hP h'⟩

section
variable [Who]

theorem okTo_withLimits (e : EnvFrame) (he : e.attrs.mem = {}) {x : M Libc.Res} (v : List Bool)
    (hx : ∀ w, KeepsPNF w x) (hh : Fixes (fun s : St => s.atexit.handlers) x)
    (hn : Rets NotExit x) :
    OkTo (Inv v) (fun r s => NotExit r ∧ Good v s) (withLimits e x Libc.Res.endsRun) := by
  have hrw := Equiv.Whole.ArgvStrEq.he_readwrite he
  unfold withLimits
  refine OkTo.bind (okTo_nonHeap (LHeapFrame.access _ _)) fun mark => ?_
  refine OkTo.bind (Q := fun _ => Inv ((e.attrs.envAct mark).nofree :: v)) ?_ fun _ => ?_
  · intro o s l u s' hP hr
    simp only [SemM.run_modify, T.ret.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, -, rfl⟩ := hr
    obtain ⟨h1, h2, h3⟩ := hP
    refine ⟨PF_setActs_cons (FnAttrs.envAct_rw hrw _).1 (FnAttrs.envAct_rw hrw _).2
      (FnAttrs.envAct_plain hrw _) h1, ?_, h3⟩
    simp only [NF, StG.setActs, List.map_cons] at h2 ⊢
    rw [h2]
  refine OkTo.bind (okTo_and_rets (okTo_inv (hx _) hh) hn) fun r => ?_
  refine OkTo.bind (Q := fun _ s => NotExit r ∧ Good v s) ?_ fun _ => OkTo.pure' fun _ h => h
  intro o s l u s' ⟨hn', h1, h2, h3⟩ hr
  refine ⟨hn', ?_⟩
  unfold exitLimits at hr
  split at hr
  · cases hr; exact ⟨h3, .inr ⟨_, h2⟩⟩
  · obtain ⟨l₁, a, s₁, l₂, hA, hM⟩ := run_bind_ok_inv hr
    have hnh := (LHeapFrame.access (H := Mem) _ _ : Fixes StG.nonHeap _).run hA
    simp only [SemM.run_modify, T.ret.injEq, Prod.mk.injEq] at hM
    obtain ⟨-, -, rfl⟩ := hM
    have ha : s₁.acts = s.acts := congrArg (·.acts) hnh
    have hx' : s₁.atexit = s.atexit := congrArg (·.atexit) hnh
    refine ⟨?_, .inl ?_⟩
    · show s₁.atexit.handlers = []; rw [hx', h3]
    · simp only [NF, StG.setActs, ha, List.map_tail] at h2 ⊢
      rw [h2]; rfl

omit [Who] in
theorem okTo_pre {α : Type} {R : Prop} {P : St → Prop} {Q : α → St → Prop} {x : M α}
    (h : R → OkTo P Q x) : OkTo (fun s => R ∧ P s) Q x :=
  fun o s l a s' hP hr => h hP.1 o s l a s' hP.2 hr

omit [Who] in
theorem okTo_weaken {α : Type} {P P' : St → Prop} {Q : α → St → Prop} {x : M α}
    (hw : ∀ s, P s → P' s) (h : OkTo P' Q x) : OkTo P Q x :=
  fun o s l a s' hP hr => h o s l a s' (hw s hP) hr

omit [Who] in
theorem okTo_of_rets_false {α : Type} {P : St → Prop} {Q : α → St → Prop} {x : M α}
    (h : Rets (fun _ => False) x) : OkTo P Q x :=
  fun o s l a s' _ hr => (h o s l a s' hr).elim

/-- **A built-in's environment step** (not in exit processing) keeps the handlers empty and the
flags, up to one more on top. -/
theorem okTo_envStep_builtin (m : Module) (e : EnvFrame) (dc : Decl) (f : Libc.Fn)
    (he : e.exit = none) (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some f)
    (hmem : e.attrs.mem = {}) (hp : ∀ a ∈ dc.paramAttrs, a = {})
    (hx : ∀ (args : List Val) (w : List Bool), KeepsPNF w (Libc.exec {} m f e dc args : M Libc.Res))
    (hh : ∀ args : List Val, Fixes (fun s : St => s.atexit.handlers)
      (Libc.exec {} m f e dc args : M Libc.Res))
    (hn : ∀ args : List Val, Rets NotExit (Libc.exec {} m f e dc args : M Libc.Res))
    (v : List Bool) : OkTo (Inv v) (fun _ => Good v) (envStep {} m e : M StepRes) := by
  unfold envStep
  rw [he]
  dsimp only
  have hdc : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
  rw [hdc, pure_bind, hb]
  dsimp only
  split
  · exact OkTo.pure' fun _ h => good_of_inv h
  refine OkTo.bind (okTo_nonHeap (Equiv.Whole.ArgvStrEq.nh_prelude f e dc)) fun args => ?_
  split
  · refine okTo_of_rets_false ?_
    repeat' (first
      | exact Rets.throw _
      | (unfold ub; exact Rets.throw _)
      | (unfold unsupported; exact Rets.throw _)
      | with_reducible refine Rets.bind fun _ => ?_
      | split
      | (dsimp only))
  refine OkTo.bind (okTo_nonHeap Fixes.get') fun st => ?_
  refine OkTo.bind (okTo_withLimits e hmem v (hx args) (hh args) (hn args)) fun r => ?_
  refine okTo_pre fun hne => ?_
  have hpend : ∀ (acts : List Act), OkTo (Good v) (fun _ => Good v)
      ((match Libc.pending f e dc acts m with
        | some why => unsupported why
        | none => pure () : M Unit)) := fun acts => by
    split
    · exact okTo_good (Fixes.afProj_of_nonHeap (fixes_unsupported _))
        ((fixes_unsupported _).comp fun t => t.atexit.handlers)
    · exact OkTo.pure' fun _ h => h
  cases r with
  | ret w =>
    refine OkTo.bind (okTo_good ?_ ?_) fun _ => OkTo.bind (hpend _) fun _ => OkTo.pure' fun _ h => h
    · unfold builtinResult
      rw [UBFreeOracleIndepB.exitParams_nil' _ _ _ _ _ hp]
      af_fixes
    · exact (Equiv.Whole.UBFreeVCNoHandlers.keeps_builtinResult e dc args w).comp
        fun a => a.handlers
  | exit c => exact hne.elim
  | trap =>
    refine OkTo.bind (hpend _) fun _ => OkTo.throw' _
  | hang =>
    exact OkTo.bind (hpend _) fun _ => OkTo.pure' fun _ h => h
  | next c =>
    exact OkTo.bind (hpend _) fun _ => OkTo.pure' fun _ h => h

end

/-! ## The linked module's declarations -/

/-- **A built-in of the linked module**: its run keeps the flags and the handlers and never
begins exit processing (an F4 library head or a `.start` op), and its declaration has no
parameter attributes. -/
theorem lm_builtin {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) (d : Nat) (dc : Decl) (f : Libc.Fn)
    (hd : lm.decls[d]? = some dc) (hb : dc.builtin? = some f) :
    (∀ a ∈ dc.paramAttrs, a = {}) ∧
    (letI : Who := Who.main
     ∀ (e : EnvFrame) (args : List Val),
      (∀ w, KeepsPNF w (Libc.exec {} lm f e dc args : M Libc.Res)) ∧
      Fixes (fun s : St => s.atexit.handlers) (Libc.exec {} lm f e dc args : M Libc.Res) ∧
      Rets NotExit (Libc.exec {} lm f e dc args : M Libc.Res)) := by
  have hp6 : Equiv.Fragment.InF6 p := hp.inF5.inF6
  obtain ⟨-, hDA, -⟩ := Equiv.Whole.StartLinkLinkedShape.linked_static hp hc hl
  refine ⟨(hDA dc (Array.mem_toList_iff.2 (Array.mem_of_getElem? hd))).1, ?_⟩
  obtain ⟨f', main, start, -, -, rfl⟩ := StartLinkRel.link_spec hl
  intro e args
  letI : Who := Who.main
  have hdecls : m.decls[d]? = some dc ∨ ∃ op, dc = Start.startDecl op := by
    simp only [Start.linkWith] at hd
    by_cases hlt : d < m.decls.size
    · rw [Array.getElem?_append_left hlt] at hd; exact .inl hd
    · rw [Array.getElem?_append_right (by omega)] at hd
      have hm := Array.mem_of_getElem? hd
      simp only [List.mem_toArray, List.mem_map] at hm
      obtain ⟨op, -, rfl⟩ := hm
      exact .inr ⟨op, rfl⟩
  rcases hdecls with h | ⟨op, rfl⟩
  · obtain ⟨g', hg', hf4⟩ := Equiv.Whole.ArgvStrEq.declsBuiltin_of_inF6 hp6 hc d dc h
    rw [hb] at hg'; cases hg'
    exact ⟨fun w => StartLinkActPlainEnvExec.keepsPNF_exec_F4 {} _ hf4 e dc args w,
      StartLinkActPlainEnvExec.fixesHandlers_exec_F4 {} _ hf4 e dc args,
      Equiv.Whole.PlainActs.rets_exec_F4 {} _ hf4 e dc args⟩
  · have : (Start.startDecl op).builtin? = some (.start op) := by cases op <;> rfl
    rw [this] at hb; cases hb
    exact ⟨fun w => StartLinkActPlainEnvExec.keepsPNF_execStart op args w,
      StartLinkActPlainEnvExec.fixesHandlers_execStart op args,
      StartLinkActPlainArms.rets_execStart op args⟩

/-! ## `EnvNF_stmt` -/

/-- **`EnvNF_stmt`**: an environment step at the linked module keeps no exit handler and only
prepends flags (exit processing keeps them and returns), and returns neither a function frame nor
a call. -/
theorem envNF : StartLinkActPlain.EnvNF_stmt := by
  intro p m lm hp hc hl e o s l y s' hh hpf hmem hr
  letI : Who := Who.main
  have hshape : ∀ dc f, e.exit = none → lm.decls[e.decl]? = some dc → dc.builtin? = some f →
      (∀ fr, y ≠ .inl (.fn fr)) ∧ (∀ c f, y ≠ .inr (.inr (c, f))) :=
    fun dc f he hd hb => StartLinkActPlainEnvShape.rets_envStep_shape lm e dc f he hd hb o s l y s' hr
  cases hx : e.exit with
  | some how =>
    have hr' : (exitStep (H := Mem) lm e how : M StepRes).run o s = .ret l (.ok y, s') := by
      unfold envStep at hr
      rw [hx] at hr
      simpa only [bind_pure] using hr
    obtain ⟨rfl, r, rfl⟩ := StartLinkActPlainEnvExit.exitStep_nil_run lm e how o s l _ s' hh hr'
    refine ⟨hh, ⟨[], rfl⟩, fun _ => ⟨rfl, r, rfl⟩, ?_, ?_⟩
    · intro fr h; cases h
    · intro c f h; cases h
  | none =>
    cases hd : lm.decls[e.decl]? with
    | none =>
      exfalso
      unfold envStep at hr
      rw [hx] at hr
      have : lm.decl? e.decl = throwIllFormed "call: no such declaration" := by
        unfold Module.decl?; rw [hd]
      rw [this] at hr
      cases hr
    | some dc =>
      obtain ⟨-, -, hSB⟩ := Equiv.Whole.StartLinkLinkedShape.linked_static hp hc hl
      obtain ⟨f, hb⟩ := hSB _ _ hd
      obtain ⟨hpa, hX⟩ := lm_builtin hp hc hl _ dc f hd hb
      have hG := okTo_envStep_builtin lm e dc f hx hd hb hmem hpa
        (fun args => (hX e args).1) (fun args => (hX e args).2.1) (fun args => (hX e args).2.2)
        (NF s) o s l y s' ⟨hpf, rfl, hh⟩ hr
      obtain ⟨hh', hnf⟩ := hG
      refine ⟨hh', ?_, fun h => (h rfl).elim, hshape dc f hx hd hb⟩
      rcases hnf with h | ⟨b, h⟩
      · exact ⟨[], h⟩
      · exact ⟨[b], h⟩

end Equiv.Whole.StartLinkActPlainEnv
