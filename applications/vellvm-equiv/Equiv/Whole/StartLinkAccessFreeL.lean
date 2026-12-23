import Equiv.Whole.StartLinkActPlainAFL
import Equiv.Whole.ArgvStrAccessFreeAsm
import Equiv.Whole.StartLinkLinkedShape
import Equiv.Whole.StartLinkStepMemProps
import Equiv.Whole.StartLinkExtraReach
import Equiv.Whole.StartLinkStepEnvKit

/-!
# `accessFreeL`: every linked configuration stays access-free

`StartLinkStepMem.accessFreeL_stmt`: on an F4 program, every configuration that `ReachL` reaches
on the linked module `lm` (`Start.link m = .ok lm`) has `accessFree = true` and a `FreeMS`
machine state. This is the `ArgvStrAccessFree.accessFree_reachL` walk at `lm`:

* `FreeArms lm` (`freeArms_lm`): the functions of `m` reuse the F6 facts (`fnsFree_of_ctx`,
  `blockFree_of_ctx`); the start function (`Start.startFunc`) has no memory attributes, no
  parameter attributes, no varargs, and only plain calls (`startFunc_free`); the `.start`
  builtins keep `afProj` (`keepsFree_execStart`); every linked decl has some builtin
  (`StartLinkLinkedShape.linked_static`), so `envStep` keeps the fast path (`keepsFree_envStepG`).
* the start (`accessFreeL_start`): `initModule lm` keeps `tagged = false ∧ acts = []`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Ops
variable [Who]
omit [Who] in
theorem fixes_chooseEnvs_af [Who] : ∀ n, Fixes afProj (chooseEnvs n : M (List Nat))
  | 0 => by rw [chooseEnvs]; exact Fixes.pure' _
  | n + 1 => by
    rw [chooseEnvs]
    exact Fixes.bind (Fixes.choose' fun _ => rfl) fun _ =>
      Fixes.bind (fixes_chooseEnvs_af n) fun _ => Fixes.pure' _

theorem fixes_startVec (n : Nat) (ro : Bool) : Fixes afProj (Libc.startVec n ro : M Libc.Res) := by
  unfold Libc.startVec
  af_fixes
  all_goals first | exact fixes_chooseEnvs_af _ | skip

theorem keepsFree_execStart (op : Libc.StartFn) (args : List Val) :
    KeepsFree (Libc.execStart op args : M Libc.Res) := by
  refine KeepsFree.of_afProj ?_
  unfold Libc.execStart
  af_fixes
  all_goals first | exact fixes_startVec _ _ | skip
end Equiv.Ops


namespace Equiv.Whole.StartLinkAFL
open Equiv.Ops Equiv.Whole.ArgvStrEq
open Equiv.Whole.StartLinkLinkedShape (DeclsSomeBuiltin)
set_option autoImplicit false

theorem mapM_some_forall {α β : Type} {g : α → Option β} {P : β → Prop}
    (hg : ∀ a y, g a = some y → P y) : ∀ (l : List α) (r : List β), l.mapM g = some r → ∀ y ∈ r, P y
  | [], r, h => by simp at h; subst h; simp
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, r', hr', rfl⟩ := h
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hg a z hy
    · exact mapM_some_forall hg l r' hr' z hz

theorem argsPlain_zip {ts : List Ty} {os : List Opd} (h : ∀ o ∈ os, OpdPlain o) :
    ArgsPlain ((ts.zip os).map (fun (x : Ty × Opd) => ({ ty := x.1, val := x.2 } : Arg))) := by
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨⟨t, o⟩, hm, rfl⟩ := ha
  exact h o (List.of_mem_zip hm).2

theorem locs_plain (l : List Nat) : ∀ o ∈ l.map Opd.loc, OpdPlain o := by
  intro o ho; obtain ⟨x, -, rfl⟩ := List.mem_map.mp ho; exact .inl ⟨_, rfl⟩

theorem mapM_zero_plain (ps : List Ty) (args : List Opd)
    (h : ps.mapM (fun
            | .int w => some (Opd.const (.zero (.int w)))
            | .fp t => some (Opd.const (.zero (.fp t)))
            | .ptr as => some (Opd.const (.null as))
            | _ => none) = some args) : ∀ o ∈ args, OpdPlain o := by
  refine mapM_some_forall (fun a y hy => ?_) _ _ h
  split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hy <;> subst hy
  · exact .inr ⟨_, rfl, .zero _⟩
  · exact .inr ⟨_, rfl, .zero _⟩
  · exact .inr ⟨_, rfl, .null _⟩

theorem args_plain {main : Func} {ops : List Libc.StartFn} {args : List Opd}
    (h : (if main.ty.params == [.int 32, .ptr] then
            some [Opd.loc (ops.idxOf .argc), .loc (ops.idxOf .argv)]
          else if main.ty.params == [.int 32, .ptr, .ptr] then
            some [Opd.loc (ops.idxOf .argc), .loc (ops.idxOf .argv), .loc (ops.idxOf .envp)]
          else main.ty.params.mapM fun
            | .int w => some (Opd.const (.zero (.int w)))
            | .fp t => some (Opd.const (.zero (.fp t)))
            | .ptr as => some (Opd.const (.null as))
            | _ => none) = some args) : ∀ o ∈ args, OpdPlain o := by
  split at h
  · cases h; intro o ho; simp at ho; rcases ho with rfl | rfl <;> exact .inl ⟨_, rfl⟩
  · split at h
    · cases h; intro o ho; simp at ho; rcases ho with rfl | rfl | rfl <;> exact .inl ⟨_, rfl⟩
    · refine mapM_some_forall (fun a y hy => ?_) _ _ h
      split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hy <;> subst hy
      · exact .inr ⟨_, rfl, .zero _⟩
      · exact .inr ⟨_, rfl, .zero _⟩
      · exact .inr ⟨_, rfl, .null _⟩

/-- **The start function on the fast path**: default `memory(...)`, no parameters, not variadic;
its block ends in a plain `ret`, and each instruction is a plain direct call with no attributes. -/
theorem startFunc_free {n f : Nat} {main start : Func} {ops : List Libc.StartFn}
    (hs : Start.startFunc n f main ops [] = some start) :
    start.attrs.mem = {} ∧ (∀ a ∈ start.paramAttrs, a = {}) ∧ start.ty.varargs = false ∧
      ∀ (l : Nat) (b : Block), start.blocks[l]? = some b →
        TermPlain b.term ∧ ∀ (pc : Nat) (i : Inst), b.insts[pc]? = some i →
          ∃ c, i = .call c ∧ CallPlain c ∧ c.attrs = {} := by
  unfold Start.startFunc at hs
  dsimp only at hs
  revert hs
  split <;> (try split) <;> intro hs <;>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hs
  all_goals obtain ⟨args, hargs, rfl⟩ := hs
  all_goals have hA : ∀ o ∈ args, OpdPlain o := (by first | (subst hargs; exact locs_plain [_, _]) | (subst hargs; exact locs_plain [_, _, _]) | exact mapM_zero_plain _ _ hargs)
  all_goals refine ⟨rfl, ?_, rfl, fun l b hb => ?_⟩
  rotate_left; all_goals try (intro a ha; cases ha)
  all_goals rcases l with _ | l <;> simp at hb
  all_goals subst hb
  all_goals refine ⟨?_, ?_⟩
  all_goals try (dsimp only; split <;> first | exact trivial | exact Or.inl ⟨_, rfl⟩)
  all_goals try (exact trivial)
  all_goals try (exact Or.inl ⟨_, rfl⟩)
  all_goals
    intro pc i hi
    have h := List.mem_of_getElem? hi
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
      refine ⟨_, rfl, ⟨argsPlain_zip ?_, fun q hq => (by cases hq), fun j hj => (by cases hj)⟩, rfl⟩
      intro o ho; split at ho <;> simp at ho
      subst ho; exact .inl ⟨_, rfl⟩
    · subst h
      exact ⟨_, rfl, ⟨argsPlain_zip hA, fun q hq => (by cases hq), fun j hj => (by cases hj)⟩, rfl⟩


section
variable [Who]

-- `envStep` unfolds to every environment-frame arm (exit processing, start ops, each F4
-- built-in) at once; elaborating the walk over that case split needs ~4M heartbeats.
set_option maxHeartbeats 4000000 in
theorem keepsFree_envStepG (m : Module) (hdb : DeclsSomeBuiltin m)
    (hpa : ∀ (d : Nat) (dc : Decl), m.decls[d]? = some dc → ∀ a ∈ dc.paramAttrs, a = {})
    (hX : ∀ (d : Nat) (dc : Decl) (f : Libc.Fn), m.decls[d]? = some dc → dc.builtin? = some f →
      ∀ (e : EnvFrame) (args : List Val), KeepsFree (Libc.exec {} m f e dc args : M Libc.Res))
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
      obtain ⟨f, hb⟩ := hdb _ _ hd
      have hp := hpa _ _ hd
      have this : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      rw [this, pure_bind, hb]
      dsimp only
      have hW := fun args => keepsFree_withLimits (stays := Libc.Res.endsRun) e (he_readwrite he)
        (hX _ dc f hd hb e args)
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

-- `envStep` unfolds to every environment-frame arm (exit processing, start ops, each F4
-- built-in) at once; elaborating the walk over that case split needs ~4M heartbeats.
set_option maxHeartbeats 4000000 in
open Equiv.Whole.UBFreeOracleIndepAStack in
theorem rets_envStepG (m : Module) (hdb : DeclsSomeBuiltin m)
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
      obtain ⟨f, hb⟩ := hdb _ _ hd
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

omit [Who] in
theorem siteAttrs_of_someBuiltin {m : Module} (hd : DeclsSomeBuiltin m) (a : FnAttrs)
    (r : ParamAttrs) (code : Code) : code.siteAttrs m a r = a := by
  cases code with
  | decl d =>
    simp only [Code.siteAttrs]
    split
    · split
      · rename_i dc hdc
        obtain ⟨f, hb⟩ := hd d dc hdc
        simp [Decl.isEnvFrame, hb]
      · rfl
    · rfl
  | _ => rfl

omit [Who] in
theorem rets_beginCallG [Who] (m : Module) (hd : DeclsSomeBuiltin m) (fn : Func) (ρ : Env)
    (c : Call) :
    Rets (SiteOf c) (beginCall {} m fn ρ c : M (CallTarget ⊕ Val)) := by
  unfold beginCall
  simp only [siteAttrs_of_someBuiltin hd]
  repeat' (first
    | (with_reducible refine Rets.pure ?_); first | exact trivial | rfl
    | exact Rets.throw _
    | exact Rets.bind_of (Q := fun _ => False) (fun _ _ _ _ _ h => by cases h) fun _ h => h.elim
    | with_reducible refine Rets.bind fun _ => ?_
    | split
    | (dsimp only; done)
    | (dsimp only))

theorem rets_fnStep_callG {m : Module} (hd : DeclsSomeBuiltin m) {fr : FnFrame} {fn : Func}
    {b : Block} {c : Call} (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.call c)) (ha : c.attrs = {}) :
    Rets StepResOk (IR.fnStep (H := Mem) {} m fr : M StepRes) := by
  simp only [fnStep, Module.func?, hfn, pure_bind, Func.block?, hb, hi]
  refine Rets.bind_of (rets_beginCallG m hd fn _ c) fun r hr => ?_
  cases r with
  | inr v => exact Rets.pure trivial
  | inl t =>
    have hs : t.site = {} := (show t.site = c.attrs from hr).trans ha
    dsimp only
    split
    · exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure (show StepResOk _ from ⟨hs, rfl⟩)
    · exact Rets.bind fun _ => Rets.pure (show StepResOk _ from ⟨hs, rfl⟩)

end

/-- The facts of one block that keep `fnStep` on the fast path. `m0` is the module whose
`InstRel` relates the generic instructions (`Inst.exec` does not read the module). -/
structure BlockFree (m0 : Module) (b : Block) : Prop where
  term : TermPlain b.term
  call : ∀ (pc : Nat) (c : Call), b.insts[pc]? = some (.call c) → CallPlain c ∧ c.attrs = {}
  alloca : ∀ (pc : Nat) (t : Ty) (cw : Nat) (count : Opd) (al : Nat) (sd : Bool),
    b.insts[pc]? = some (.alloca t cw count al sd) → OpdPlain count
  inst : ∀ (pc : Nat) (i : Inst), b.insts[pc]? = some i → (∀ c, i ≠ .call c) →
    (∀ t cw count al sd, i ≠ .alloca t cw count al sd) →
    (∃ sc id ins md, Equiv.Corr.InstRel m0 sc id ins md i) ∧
      ∀ op fl f a b cs, i = .fbin op fl f a b cs → cs = []

private theorem free_throw_bindL {β : Type} (e : Outcome) (g : β → M StepRes) :
    (letI : Who := Who.main; KeepsFree ((throwThe Outcome e : M β) >>= g)) ∧
    (letI : Who := Who.main; Rets StepResOk ((throwThe Outcome e : M β) >>= g)) := by
  letI : Who := Who.main
  have h : ((throwThe Outcome e : M β) >>= g) = (throwThe Outcome e : M StepRes) := rfl
  rw [h]
  exact ⟨FixesFrom.of_fixes (Fixes.throwThe' _), Rets.throw _⟩

/-- **`fnStep` keeps the fast path at any module**, given the block's facts. -/
theorem freeFnStep_of_block {m0 m : Module} (hd : DeclsSomeBuiltin m) {fr : FnFrame}
    (hB : ∀ fn b, m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → BlockFree m0 b) :
    (letI : Who := Who.main; KeepsFree (IR.fnStep (H := Mem) {} m fr : M StepRes)) ∧
    (letI : Who := Who.main; Rets StepResOk (IR.fnStep (H := Mem) {} m fr : M StepRes)) := by
  letI : Who := Who.main
  cases hfn : m.funcs[fr.fn]? with
  | none =>
    unfold fnStep Module.func?
    rw [hfn]
    exact free_throw_bindL _ _
  | some fn =>
    cases hb : fn.blocks[fr.blk]? with
    | none =>
      unfold fnStep Module.func?
      rw [hfn]
      simp only [pure_bind, Func.block?, hb]
      exact free_throw_bindL _ _
    | some b =>
      have hF := hB fn b hfn hb
      cases hi : b.insts[fr.pc]? with
      | none => exact ⟨keepsFree_fnStep_term hfn hb hi hF.term, rets_fnStep_term hfn hb hi hF.term⟩
      | some i =>
        by_cases hcall : ∃ c, i = .call c
        · obtain ⟨c, rfl⟩ := hcall
          obtain ⟨hP, ha⟩ := hF.call _ _ hi
          exact ⟨keepsFree_fnStep_call hfn hb hi hP, rets_fnStep_callG hd hfn hb hi ha⟩
        · by_cases hal : ∃ t cw count al sd, i = .alloca t cw count al sd
          · obtain ⟨t, cw, count, al, sd, rfl⟩ := hal
            have hP := hF.alloca _ _ _ _ _ _ hi
            rw [fnStep_alloca_free hfn hb hi]
            exact ⟨FixesFrom.bind (keepsFree_allocaStep _ _ _ _ _ hP _) fun _ =>
                FixesFrom.of_fixes (Fixes.pure' _),
              Rets.bind fun _ => Rets.pure trivial⟩
          · have hcall' : ∀ c, i ≠ .call c := fun c h => hcall ⟨c, h⟩
            have hal' : ∀ t cw count al sd, i ≠ .alloca t cw count al sd :=
              fun t cw count al sd h => hal ⟨t, cw, count, al, sd, h⟩
            obtain ⟨⟨sc, id, ins, md, hI⟩, hcs⟩ := hF.inst _ _ hi hcall' hal'
            rw [fnStep_inst_free hfn hb hi hcall' hal']
            refine ⟨FixesFrom.bind (keepsFree_checkInstEffect _ _) fun x => ?_,
              Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ =>
                Rets.bind fun _ => Rets.pure trivial⟩
            obtain ⟨ur, pz⟩ := x
            exact FixesFrom.bind (KeepsFree.of_afProj
                (fixes_exec_of_instRel hI hcall' hal' hcs _ _ _ _ _))
              fun v => FixesFrom.bind (keepsFree_checkCasWrite _ _ _) fun _ =>
                FixesFrom.bind (keepsFree_poisonInits _) fun _ =>
                  FixesFrom.bind (keepsFree_nosyncLate _ _) fun _ => FixesFrom.of_fixes (Fixes.pure' _)

/-- An F6 module's blocks are `BlockFree`. -/
theorem blockFree_of_ctx {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {f : FnId} {fn : Func} {l : Label} {b : Block}
    (hfn : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b) : BlockFree m b where
  term := termPlain_of_corrP hc hfn hb
  call _ _ hi := callFacts_of_corrP hp hc hfn hb hi
  alloca pc t cw count al sd hi := allocaPlainM_of_corrP hc f fn l b pc t cw count al sd hfn hb hi
  inst pc _ hi _ _ := instRel_of_corrP (fr := { fn := f, blk := l, pc := pc, env := default }) hp hc hfn hb hi


/-- The start function's block is `BlockFree` (at any `m0`: every instruction is a call). -/
theorem blockFree_start {m0 : Module} {b : Block} (hT : TermPlain b.term)
    (hI : ∀ (pc : Nat) (i : Inst), b.insts[pc]? = some i → ∃ c, i = .call c ∧ CallPlain c ∧ c.attrs = {}) :
    BlockFree m0 b where
  term := hT
  call pc c hi := by obtain ⟨c', he, h1, h2⟩ := hI pc _ hi; cases he; exact ⟨h1, h2⟩
  alloca pc t cw count al sd hi := by obtain ⟨c', he, -⟩ := hI pc _ hi; cases he
  inst pc i hi hc _ := by obtain ⟨c', rfl, -⟩ := hI pc _ hi; exact absurd rfl (hc c')

/-- **`FreeArms` at the linked module.** -/
theorem freeArms_lm {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) : FreeArms lm := by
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
  have hDF : DeclsFree (Start.linkWith m main start false) := by
    intro d dc hd
    rcases hdecls d dc hd with h | ⟨op, rfl⟩
    · exact declsFree_of_ctx hp6 hc d dc h
    · rfl
  have hpa : ∀ (d : Nat) (dc : Decl), (Start.linkWith m main start false).decls[d]? = some dc →
      ∀ a ∈ dc.paramAttrs, a = {} :=
    fun d dc hd => (hDA dc (Array.mem_toList_iff.2 (Array.mem_of_getElem? hd))).1
  have hX : ∀ (d : Nat) (dc : Decl) (g : Libc.Fn), (Start.linkWith m main start false).decls[d]? = some dc →
      dc.builtin? = some g → ∀ (e : EnvFrame) (args : List Val),
        (letI : Who := Who.main; KeepsFree (Libc.exec {} (Start.linkWith m main start false) g e dc args : M Libc.Res)) := by
    intro d dc g hd hg e args
    letI : Who := Who.main
    rcases hdecls d dc hd with h | ⟨op, rfl⟩
    · obtain ⟨g', hg', hf4⟩ := declsBuiltin_of_inF6 hp6 hc d dc h
      rw [hg] at hg'; cases hg'
      exact keepsFree_exec_F4 {} _ hf4 e dc args
    · have : (Start.startDecl op).builtin? = some (.start op) := by cases op <;> rfl
      rw [this] at hg; cases hg
      exact keepsFree_execStart op args
  refine ⟨freeInit hFF hDF, fun fr => ?_, fun e he => ?_, freeFnResume _, freeEnvResume⟩
  · refine freeFnStep_of_block (m0 := m) hSB fun fn b hfn hb => ?_
    rcases hfuncs _ _ hfn with h | rfl
    · exact blockFree_of_ctx hp6 hc h hb
    · obtain ⟨hT, hI⟩ := hsb _ _ hb
      exact blockFree_start hT hI
  · letI : Who := Who.main
    exact ⟨keepsFree_envStepG _ hSB hpa hX e he, rets_envStepG _ hSB e he⟩


/-! ## The start and the run -/

/-- **Every initialiser of the linked module keeps the state**: `m`'s (`initFixesId_of_corr`) and
`errno`'s (`errno_init`: a `pure`). -/
theorem initFixesId_lm {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) :
    ∀ g ∈ lm.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes (id : St → St) (Const.eval c : M Val)) := by
  letI : Who := Who.main
  obtain ⟨main, start, rfl⟩ := Equiv.Whole.StartLinkInit.link_eq hl
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hc.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp.inF5.inF6)
  have hsome : ∀ g ∈ m.globals.toList, g.init.isSome = true := by
    intro gl hgl
    obtain ⟨g, -, hr⟩ := Equiv.Corr.forall2_mem_right hM.globals gl hgl
    obtain ⟨-, -, -, -, -, ⟨e, c, -, hci, -⟩, -⟩ := hr
    simp [hci]
  have hg : (Start.linkWith m main start false).globals =
      m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[]) :=
    Equiv.Whole.StartLinkInit.linkGlobals_F4 hdb hsome
  intro g h c hgc
  rw [hg] at h
  have h' : g ∈ m.globals.toList ∨ g = Start.errnoGlobal := by split at h <;> simp_all
  rcases h' with h | rfl
  · exact Equiv.Whole.EntryF6LSet.initFixesId_of_corr hc g h c hgc
  · obtain ⟨v, hv, -⟩ := Equiv.Whole.StartLinkInit.errno_init c hgc
    rw [hv]
    exact Fixes.pure' _

/-- **The linked start is on the fast path**: `initModule lm` keeps `tagged = false ∧ acts = []`. -/
theorem accessFreeL_start {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) {f : FnId} {o : Orc}
    {l : List Event} {c : CallTarget} {s : St}
    (hrun : (mainSetupG lm f (pure [])).run o St.init = .ret l (.ok c, s)) :
    s.accessFree = true := by
  letI : Who := Who.main
  obtain ⟨l1, hi⟩ := StartLinkRel.ExtraReach.setup_initModule hrun
  have := (Equiv.Whole.EntryF6LSet.initModule_keeps (m := lm)
    (fun s => s.tagged = false ∧ s.acts = []) (initFixesId_lm hp hc hl)
    (fun s k h => by simpa [HasTicks.bump, HasTicks.setTicks] using h)
    (fun s _ h => by simpa using h) (fun s _ h => by simpa [StG.setAddrs] using h)).run
    (o := o) (s := St.init) ⟨rfl, rfl⟩
  rw [hi] at this
  obtain ⟨ht, ha⟩ := this
  simp [StG.accessFree, HeapReg.quiet_mem, ht, ha]

/-- **`FreeMS` and the fast path at every linked `ReachL` configuration** (any oracle). -/
theorem accessFree_reachLm {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) {f : FnId} {o : Orc} {x : MCfg}
    (hx : ReachL lm f (pure []) o x) : FreeMS x.1 ∧ x.2.accessFree = true := by
  have h := freeArms_lm hp hc hl
  induction hx with
  | start hrun => exact ⟨freeMS_start hrun, accessFreeL_start hp hc hl hrun⟩
  | step _ hstep ih =>
    obtain ⟨k, r⟩ := mstep_free h ih.1
    exact machineT_free k r ih.2 hstep

/-- **`accessFreeL_stmt`.** -/
theorem accessFreeL : StartLinkStepMem.accessFreeL_stmt := by
  intro p m lm file f args o h xL hx
  exact (accessFree_reachLm h.inF4 h.corr h.link hx).2

end Equiv.Whole.StartLinkAFL
