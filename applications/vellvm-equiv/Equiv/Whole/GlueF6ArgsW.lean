import Equiv.Whole.GlueF3

/-!
# The callee-entry argument check at `wild` (`StepF6G`'s `argsOk`)

`GlueF3.ArgsOKrP` is the argument check of `StepF6G`'s alternative 4 (the call of a definition): an
argument passes `checkAttrs "parameter"` unchanged if it is `ArgOK`, or the poison pointer under
empty attributes, or a pointer-free value under empty attributes. A full-F6 call may also pass a
pointer without provenance (`call @f(ptr %p)` with `%p = inttoptr …`;
`not_argsOKrP_noprov`). Under empty entry attributes `checkAttrs` returns it unchanged as
well (`checkAttrs_empty_noprov`: `applyLeaf` keeps a pointer with an address, here `noprov`'s own).

* `ArgsOKrP6 m ps wild`: `ArgsOKrP` at `false` (by `rfl`); at `true` a fourth
  alternative, a `noprov` pointer under empty entry attributes. It is the `ArgsOKrPW` text.
* `Spec_mapM_checkAttrsRP6`, `Spec_enterFnRP6`, `enterFn_run_rP6`, `callL_eqR6`: `GlueF3`'s
  `ArgsOKrP` lemmas at `ArgsOKrP6 · · wild`, so `EndsF6`'s call constructors read the call at `wild`.
-/

open LLVM2Lean.IR FVM
open Equiv.Whole.GlueF3

namespace Equiv.Whole.GlueF6ArgsW

set_option autoImplicit false

/-- **The callee-entry argument check at `wild`** (module docstring). At `false` it is
`GlueF3.ArgsOKrP` (F6a); at `true` an argument may also be a `noprov` pointer under empty entry
attributes. -/
@[reducible] def ArgsOKrP6 : Mem → List (Val × ParamAttrs) → (wild : Bool) → Prop
  | m, ps, false => Equiv.Whole.GlueF3.ArgsOKrP m ps
  | m, ps, true => ∀ x ∈ ps, ArgOK m x.1 x.2.forEntry ∨ (x.2.forEntry = {} ∧ x.1 = .ptr .poison) ∨
      (x.2.forEntry = {} ∧ Equiv.Sim.L.Val.ptrFreeTop x.1 = true) ∨
      (x.2.forEntry = {} ∧ ∃ (a : BitVec 64) (r : Option Ptr) (sl : Bool) (st : Option I2PStamp),
        x.1 = .ptr (.noprov a r sl st))

/-- `ArgsOKrP6` at `false` implies it at every `wild`. -/
theorem ArgsOKrP6.weaken {m : Mem} {ps : List (Val × ParamAttrs)} {wild : Bool}
    (h : ArgsOKrP6 m ps false) : ArgsOKrP6 m ps wild := by
  cases wild
  · exact h
  · exact fun x hx => (h x hx).imp_right (Or.imp_right .inl)

/-- `ArgsOKrP6` at any `wild` is the `true` form. -/
theorem ArgsOKrP6.toTrue {m : Mem} {ps : List (Val × ParamAttrs)} {wild : Bool}
    (h : ArgsOKrP6 m ps wild) : ArgsOKrP6 m ps true := by
  cases wild
  · exact ArgsOKrP6.weaken h
  · exact h

/-- `ArgsOKrP6` of a tail. -/
theorem ArgsOKrP6.tail {m : Mem} {p : Val × ParamAttrs} {ps : List (Val × ParamAttrs)}
    (h : ArgsOKrP6 m (p :: ps) true) : ArgsOKrP6 m ps true :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

section
variable {w : Who}

/-- `checkAttrs` of the empty attributes on a pointer without provenance returns it unchanged
(`PPtr.addr?_noprov`: it has an address, `nonnull`/`align` are off, `dereferenceable` is `0`). -/
theorem checkAttrs_empty_noprov (what : String) (a : BitVec 64) (r : Option Ptr) (sl : Bool)
    (st : Option I2PStamp) :
    (checkAttrs what ({} : ParamAttrs) (.ptr (.noprov a r sl st)) : M Val) =
      pure (.ptr (.noprov a r sl st)) := by
  simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
  simp only [Option.map_none, Val.noFPClass_none, Bool.false_eq_true, ↓reduceIte]
  simp [ValMd.applyPoison, ValMd.applyLeaf_ptr_mem, getMem_mem]
  rfl

open Std.WP FVM.SemM in
/-- **The entry checks under `ArgsOKrP6 … true`** (`GlueF3.Spec_mapM_checkAttrsRP` with `noprov`
pointers under empty attributes): the arguments, the state unchanged. -/
theorem Spec_mapM_checkAttrsRP6 (Q : List Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    ∀ ps : List (Val × ParamAttrs),
    Triple (ps.mapM fun (v, a) => checkAttrs "parameter" a.forEntry v)
      (fun o s h => ArgsOKrP6 s.mem ps true ∧ Q (ps.map (·.1)) o s h) Q E
  | [] => ⟨fun o s h hp => by simp only [List.mapM_nil]; rw [M.wp_pure]; exact hp.2⟩
  | (v, a) :: ps => by
    simp only [List.mapM_cons]
    refine Triple.bind _ _ (fun b o s h => b = v ∧ ArgsOKrP6 s.mem ps true ∧ Q (v :: ps.map (·.1)) o s h)
      ⟨fun o s h ⟨hargs, hq⟩ => ?_⟩ fun b => ?_
    · have hrest : ArgsOKrP6 s.mem ps true := ArgsOKrP6.tail hargs
      rcases hargs _ (List.mem_cons_self ..) with hok | ⟨ha, hv⟩ | ⟨ha, hf⟩ | ⟨ha, x, r, sl, st, hv⟩
      · rcases hok with hint | ⟨hp, p, rfl, hpa⟩
        · rw [checkAttrs_of_argOK _ hint, M.wp_pure]; exact ⟨rfl, hrest, hq⟩
        · exact wp_checkAttrs_ptr _ hp p _ E o s h hpa ⟨rfl, hrest, hq⟩
      · simp only at ha hv
        subst hv
        rw [ha, Equiv.Whole.GlueF3.checkAttrs_empty_poison, M.wp_pure]; exact ⟨rfl, hrest, hq⟩
      · simp only at ha hf
        rw [ha, Equiv.Sim.L.checkAttrs_empty_ptrFree _ hf, M.wp_pure]; exact ⟨rfl, hrest, hq⟩
      · simp only at ha hv
        subst hv
        rw [ha, checkAttrs_empty_noprov, M.wp_pure]; exact ⟨rfl, hrest, hq⟩
    · refine Triple.bind _ _ (fun bs o s h => b = v ∧ bs = ps.map (·.1) ∧ Q (v :: ps.map (·.1)) o s h)
        ⟨fun o s h ⟨hb, hrest, hq⟩ => (Spec_mapM_checkAttrsRP6 _ E ps).le_wp o s h ⟨hrest, hb, rfl, hq⟩⟩
        fun bs => ⟨fun o s h ⟨hb, hbs, hq⟩ => ?_⟩
      subst hb hbs; rw [M.wp_pure]; exact hq

end

open Std.WP FVM.SemM in
/-- **`Spec.enterFnR` under `ArgsOKrP6 … true`** (`GlueF3.Spec_enterFnRP` with
`Spec_mapM_checkAttrsRP6`). -/
theorem Spec_enterFnRP6 {w : Who} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {site : FnAttrs} (hf : m.funcs[f]? = some fn) (hok : entryOKr cfg fn args site = true)
    (Q : Env → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (LLVM2Lean.IR.enterFn cfg m f args site)
      (fun o s h => NorecOK m f s ∧ ArgsOKrP6 s.mem (argPairs fn.paramAttrs args) true ∧
        FrameRoom cfg f s.mem ∧
        Q (enterR cfg f fn site args s).1.toArray o (enterR cfg f fn site args s).2 h) Q E := by
  simp only [entryOKr, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨⟨hsite, hun⟩, hlen⟩, hva⟩ := hok
  have hc : (args.length = fn.ty.params.length) ↔ True := iff_true_intro hlen
  let a := fn.attrs.meet site
  have heq : LLVM2Lean.IR.enterFn cfg m f args site =
      ((argPairs fn.paramAttrs args).mapM
        (fun (v, a) => checkAttrs "parameter" a.forEntry v) >>= fun args' =>
        LLVM2Lean.IR.enterActive m f >>= fun _ => LLVM2Lean.IR.pushAct a >>= fun _ =>
        LLVM2Lean.IR.bindRoots cfg a.mem fn.paramAttrs args' >>= fun args' =>
        memWrite (·.pushFrameB cfg f) >>= fun _ =>
        pure (Env.jump #[] 0 args')) := by
    simp only [LLVM2Lean.IR.enterFn, LLVM2Lean.IR.enterFn0, func?_of hf, pure_bind, hsite,
      Bool.false_eq_true, ↓reduceIte, hc, hva]
    rfl
  rw [heq]
  refine Triple.bind _ _ (fun args' o s h => args' = args ∧ NorecOK m f s ∧ FrameRoom cfg f s.mem ∧
      Q (enterR cfg f fn site args s).1.toArray o (enterR cfg f fn site args s).2 h)
    ⟨fun o s h ⟨hn, hargs, hb, hq⟩ => (Spec_mapM_checkAttrsRP6 _ E _).le_wp o s h
      ⟨hargs, map_fst_zip_append args fn.paramAttrs, hn, hb, hq⟩⟩
    fun args' => ⟨fun o s h ⟨hargs', hn, hb, hq⟩ => ?_⟩
  subst args'
  let R3 : List Val → SemM.Assn St Event := fun l o s h =>
    FrameRoom cfg f s.mem ∧ Q (Env.jump #[] 0 l) o (s.setMem (pushMem cfg f s.mem)) h
  have t3 : ∀ l, Triple (memWrite (·.pushFrameB cfg f) >>= fun _ =>
      (pure (Env.jump #[] 0 l) : M Env)) (R3 l) Q E := fun l =>
    ⟨fun o s h ⟨hb, hq⟩ => (M.wp_of_run (run_pushFrameB_pure hb _ o) Q E h).symm ▸ hq⟩
  have t2 := Triple.bind _ _ R3
    (Spec.bindRoots (cfg := cfg) (eff := a.mem) (ps := fn.paramAttrs) (args := args) R3 E) t3
  have t1 := Triple.bind _ _ _ (Spec.pushAct (w := w) hun _ E) fun _ => t2
  have t0 := Triple.bind _ _ _ (Spec.enterActiveR (m := m) f _ E) fun _ => t1
  refine t0.le_wp o s h ⟨hn, ?_⟩
  have he : enterR cfg f fn site args s =
      ((bindRootsSt cfg a.mem fn.paramAttrs args
          ((s.setActive (f :: s.active)).setActs (a.act s.mem.blocks.size :: s.acts))).1,
        (bindRootsSt cfg a.mem fn.paramAttrs args
          ((s.setActive (f :: s.active)).setActs (a.act s.mem.blocks.size :: s.acts))).2.setMem
          (pushMem cfg f s.mem)) :=
    bindRootsSt_setMem ..
  have hj : ∀ l : List Val, Env.jump #[] 0 l = l.toArray := fun l => by simp [Env.jump]
  rw [he] at hq
  simp only [R3, bindRootsSt_mem, St.mem_setActs, St.mem_setActive, hj, St.acts_setActive]
  exact ⟨hb, hq⟩

open Std.WP FVM.SemM in
/-- **Entering through `entryOKr`, unrooted, at `wild`** (`GlueF3.enterFn_run_rP` under
`ArgsOKrP6 … wild`): the entry is `enterSt` with the arguments unchanged. -/
theorem enterFn_run_rP6 [Who] {m : Module} {g : FnId} {fng : Func} {vs : List Val} {s1 : St} {o : Orc}
    {wild : Bool} (hg : m.funcs[g]? = some fng) (hok : entryOKr {} fng vs {} = true)
    (hrn : rootsNeeded {} fng {} vs = false) (hA : ArgsOKrP6 s1.mem (argPairs fng.paramAttrs vs) wild)
    (hnr : NorecOK m g s1) :
    (LLVM2Lean.IR.enterFn {} m g vs {}).run o s1 =
      .ret [] (.ok vs.toArray, enterSt {} g (fng.attrs.meet {}) s1) := by
  apply Equiv.Sim.L.run_of_wp'
  have hR := enterR_of_unrooted (f := g) s1 hrn
  refine (Spec_enterFnRP6 hg hok _ ET).le_wp o s1 [] ⟨hnr, hA.toTrue, by simp [FrameRoom], ?_⟩
  rw [hR]; exact ⟨rfl, rfl, rfl⟩

/-- **LLVM2Lean's call through `entryOKr` at `wild`** (`GlueF3.callL_eqR` under `ArgsOKrP6 … wild`):
its entry segment's rest. -/
theorem callL_eqR6 (m : Module) (o : Orc) {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty}
    {s1 : St} {wild : Bool} (n : Nat) (hg : m.funcs[g]? = some fng) (hok : entryOKr {} fng vs {} = true)
    (hrn : rootsNeeded {} fng {} vs = false) (hA : ArgsOKrP6 s1.mem (argPairs fng.paramAttrs vs) wild)
    (hnr : NorecOK m g s1) :
    Equiv.Whole.GlueF1.callL m o g vs tys s1 =
      Equiv.Whole.GlueF1.restL m o (Equiv.Whole.GlueF1.entryL m o g fng vs s1 n) := by
  letI : Who := Who.main
  have he := enterFn_run_rP6 (o := o) hg hok hrn hA hnr
  unfold Equiv.Whole.GlueF1.callL
  rw [Module.call_fn {} m hg, run_bind_ret he]
  exact Equiv.Whole.GlueF1.runBM_run_eq m o g fng _ _

end Equiv.Whole.GlueF6ArgsW
