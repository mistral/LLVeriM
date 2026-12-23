import Equiv.Whole.UBFreeOracleIndepAReach
import Equiv.Whole.UBFreeOracleIndepBInit
import LLVM2Lean.IR.CallKept.Keeps

/-!
# Oracle independence (A): the `InitCase` of `invOwn4_of_reach`

`UBFreeOracleIndepAReach.invOwn4_of_reach` proves `InvOwn4` along `ReachL` from six case
lemmas. This file proves **`InitCase`**, the `.call c st` arm: the step `init {} m c`
(`IR/Sem/Frame.lean:1444`) keeps `InvOwn4` in the F4 setting.

| `c.code` | what `init` does | how `InvOwn4` is kept |
|---|---|---|
| `.fn f`, no such function | `throwIllFormed` | no `.ok` run |
| `.fn f`, call-site `norecurse` on a non-`norecurse` callee | `unsupported` | no `.ok` run |
| `.fn f` (F4: not varargs, `varargs_of_InF4L`) | `initFn` | `invOwn4_enterFn` then `invOwn4_keeps` with `memKeeps_charge` |
| `.decl d` | `decl?`, no memory change | `invOwn4_enterEnv` |
| `.block _ _` | not a call target | no `.ok` run |

**`initFn`'s byte effects** (`initFn_post`). In F4 every parameter has the default attributes
(`UBFreeOracleIndepB.paramAttrs_of_InF4L`). So `checkAttrs` (`Sem/Frame.lean:447`) is
`ValMd.applyPoison {}`, which only reads memory: each argument is kept or its pointer leaves are
poisoned. `bindRoots` (`Sem/Frame.lean:351`) only re-tags pointer arguments inside their own block.
`enterActive` and `pushAct` touch only the activation marks. Neither writes memory (the `mfix_*`
lemmas below). The only memory change is `Mem.pushFrameB` = `pushFrame` then `charge`. So the new
frame's registers are owned at the caller's depth because each comes from an argument (`BlkSub`).
That argument is owned by `InvOwn4`'s call clause.
-/

namespace Equiv.Whole.UBFreeOracleIndepAReachInit
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAFrame
open Equiv.Whole.UBFreeOracleIndepB (applyLeaf_empty_int' applyLeaf_empty_ptr)
set_option autoImplicit false

section
variable [Who]

omit [Who] in
/-- The throws and lookups of `init` leave the memory alone. -/
theorem mfix_ub {α : Type} (w : String) : Fixes (StG.mem (H := Mem)) (ub w : M α) := Fixes.throw' _
omit [Who] in
theorem mfix_unsupported {α : Type} (w : String) : Fixes (StG.mem (H := Mem)) (unsupported w : M α) :=
  Fixes.throw' _
omit [Who] in
theorem mfix_throwIllFormed {α : Type} (w : String) :
    Fixes (StG.mem (H := Mem)) (throwIllFormed w : M α) := Fixes.throw' _
omit [Who] in
theorem mfix_func? (m : Module) (f : FnId) : Fixes (StG.mem (H := Mem)) (m.func? f : M Func) := by
  unfold Module.func?; split
  · exact Fixes.pure' _
  · exact Fixes.throw' _
theorem mfix_actMark (nf : Bool) :
    Fixes (StG.mem (H := Mem)) (LHeap.access ‹Who› (.actMark nf) : M Nat) :=
  Fixes.of_run fun o s l r s' h => by
    rw [run_access_actMark] at h; cases h; rfl

attribute [local semwalk] mfix_ub mfix_unsupported mfix_throwIllFormed mfix_func? mfix_actMark

omit [Who] in
/-- `enterActive` touches only the activation marks. -/
theorem mfix_enterActive (m : Module) (f : FnId) : Fixes (StG.mem (H := Mem)) (enterActive m f : M Unit) := by
  unfold enterActive; semwalk (disch := first | rfl | (intro s; rfl))

/-- `pushAct` touches only the activation list. -/
theorem mfix_pushAct (a : FnAttrs) : Fixes (StG.mem (H := Mem)) (pushAct a : M Unit) := by
  unfold pushAct; semwalk (disch := first | rfl | (intro s; rfl))

omit [Who] in
/-- A memory read leaves the memory alone. -/
theorem mfix_memRead {α : Type} (g : Mem → Except Outcome α) :
    Fixes (StG.mem (H := Mem)) (memRead g : M α) :=
  Fixes.of_run fun o s l r s' h => by rw [run_memRead] at h; cases h; rfl

omit [Who] in
/-- `bindRoots` (`Sem/Frame.lean:351`) re-tags arguments without writing memory. -/
theorem mfix_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) (args : List Val) :
    Fixes (StG.mem (H := Mem)) (bindRoots cfg eff ps args : M (List Val)) := by
  unfold bindRoots; semwalk (disch := first | rfl | (intro s; rfl))

end

/-- `w` keeps every ownership fact of `v`. -/
def BlkSub (v w : Val) : Prop := ∀ mm d, VOwned mm d v → VOwned mm d w

/-- `BlkSub` is reflexive. -/
theorem blkSub_refl (v : Val) : BlkSub v v := fun _ _ h => h

/-- A poison pointer owns nothing. -/
theorem blkSub_poison (v : Val) : BlkSub v (.ptr .poison) := fun _ _ _ =>
  ⟨.poison, fun q hq => by cases hq⟩

/-- A pointer moved inside its block (a re-tag) keeps ownership. -/
theorem blkSub_ptr {q q' : Ptr} (hb : q'.blk = q.blk) : BlkSub (.ptr (.val q)) (.ptr (.val q')) :=
  fun _ _ h => by
    obtain ⟨hl, ho⟩ := h
    refine ⟨?_, fun r hr i fr h1 h2 => ?_⟩
    · cases hl with | ptr _ hk => exact .ptr _ (hb ▸ hk)
    · cases hr
      exact ho q .ptr i fr h1 (hb ▸ h2)


/-- A vector whose lanes are, index by index, `BlkSub` of another's. -/
theorem blkSub_vec {vs ws : List Val}
    (h : ∀ (i : Nat) (w : Val), ws[i]? = some w → ∃ v, vs[i]? = some v ∧ BlkSub v w) :
    BlkSub (.vec vs) (.vec ws) := fun mm d hv => by
  obtain ⟨hl, ho⟩ := hv
  have hl' : ∀ v ∈ vs, VLive mm v := by cases hl with | vec _ h => exact h
  have hown : ∀ v ∈ vs, VOwned mm d v := fun v hv =>
    ⟨hl' v hv, fun q hq i fr h1 h2 => ho q (.vec _ _ hv hq) i fr h1 h2⟩
  have hw : ∀ w ∈ ws, VOwned mm d w := fun w hw => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨v, hv, hvw⟩ := h i w hi
    exact hvw mm d (hown v (List.mem_of_getElem? hv))
  refine ⟨.vec _ fun w hw' => (hw w hw').1, fun q hq i fr h1 h2 => ?_⟩
  cases hq with
  | vec _ w hw' hq => exact (hw w hw').2 q hq i fr h1 h2

/-- `mapM` relates results to inputs index by index. -/
theorem rets_mapM_idx {α β : Type} {R : α → β → Prop} {g : α → M β} (hg : ∀ a, Rets (R a) (g a)) :
    ∀ xs : List α, Rets (fun ys : List β => ∀ (i : Nat) (y : β), ys[i]? = some y → ∃ x, xs[i]? = some x ∧ R x y)
      (xs.mapM g)
  | [] => by
    rw [List.mapM_nil]
    exact Rets.pure fun i y h => by simp at h
  | x :: xs => by
    rw [List.mapM_cons]
    refine Rets.bind_of (hg x) fun y hy => Rets.bind_of (rets_mapM_idx hg xs) fun ys hys => ?_
    refine Rets.pure fun i z hz => ?_
    cases i with
    | zero => cases hz; exact ⟨x, rfl, hy⟩
    | succ i => exact hys i z hz

section
variable [Who]

/-- `applyLeaf {}` keeps a value or poisons it. -/
theorem rets_applyLeaf (v : Val) : Rets (BlkSub v) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact Rets.pure (blkSub_refl _)
  | ptr p =>
    rw [applyLeaf_empty_ptr]
    intro o s l a s' h
    rw [run_memRead] at h
    cases h
    split
    · exact blkSub_refl _
    · exact blkSub_poison _
  | _ => exact Rets.pure (blkSub_refl _)

/-- `applyLeaf {}` only reads memory. -/
theorem mfix_applyLeaf (v : Val) : Fixes (StG.mem (H := Mem)) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact Fixes.pure' _
  | ptr p => rw [applyLeaf_empty_ptr]; exact mfix_memRead _
  | _ => exact Fixes.pure' _

/-- With default parameter attributes, `checkAttrs` is `applyPoison {}`. -/
theorem checkAttrs_forEntry_empty (v : Val) :
    (checkAttrs "parameter" ({} : ParamAttrs).forEntry v : M Val) = ValMd.applyPoison {} v := by
  have e : ({} : ParamAttrs).forEntry = {} := rfl
  rw [e]
  simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
  simp

/-- With default attributes, `checkAttrs`'s result is `BlkSub` of its argument. -/
theorem rets_checkAttrs (v : Val) :
    Rets (BlkSub v) (checkAttrs "parameter" ({} : ParamAttrs).forEntry v : M Val) := by
  rw [checkAttrs_forEntry_empty]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact Rets.bind_of (rets_mapM_idx rets_applyLeaf vs) fun ws hws => Rets.pure (blkSub_vec hws)
  | _ => simp only [ValMd.applyPoison]; exact rets_applyLeaf _

/-- With default attributes, `checkAttrs` (`Sem/Frame.lean:447`) writes no memory. -/
theorem mfix_checkAttrs (v : Val) :
    Fixes (StG.mem (H := Mem)) (checkAttrs "parameter" ({} : ParamAttrs).forEntry v : M Val) := by
  rw [checkAttrs_forEntry_empty]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact Fixes.bind (Fixes.mapM_list (g := fun v => (ValMd.applyLeaf {} v : M Val)) mfix_applyLeaf) fun _ => Fixes.pure' _
  | _ => simp only [ValMd.applyPoison]; exact mfix_applyLeaf _

end

/-- `rootArgs` per index: the result at `i` is the `i`-th argument, perhaps re-tagged, in the same
block. -/
theorem rootArgs_blkSub (cfg : SemCfg) (kinds : Bool) (acts : List Act) (act : Nat) :
    ∀ (j : Nat) (pairs : List (Val × ParamAttrs)) (i : Nat) (w : Val),
      (rootArgs cfg kinds acts act j pairs).1[i]? = some w →
        ∃ x : Val × ParamAttrs, pairs[i]? = some x ∧ BlkSub x.1 w
  | _, [], i, w, h => by simp [rootArgs] at h
  | j, (v, a) :: rest, i, w, h => by
    have ih := rootArgs_blkSub cfg kinds acts act (j + 1) rest
    have hd : ∀ (r : List Val), (v :: r)[i]? = some w → (∀ (k : Nat) (u : Val), r[k]? = some u →
        ∃ x : Val × ParamAttrs, rest[k]? = some x ∧ BlkSub x.1 u) →
        ∃ x : Val × ParamAttrs, ((v, a) :: rest)[i]? = some x ∧ BlkSub x.1 w := by
      intro r hr hrest
      cases i with
      | zero => cases hr; exact ⟨_, rfl, blkSub_refl _⟩
      | succ i => exact hrest i w hr
    unfold rootArgs at h
    split at h
    · split at h
      · cases i with
        | zero =>
          cases h
          exact ⟨_, rfl, blkSub_ptr rfl⟩
        | succ i => exact ih i w h
      · exact hd _ h ih
    · exact hd _ h ih

section
variable [Who]

omit [Who] in
/-- `bindRoots`'s results are, index by index, `BlkSub` of the arguments. -/
theorem rets_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) (args : List Val) :
    Rets (fun r : List Val => ∀ (i : Nat) (w : Val), r[i]? = some w →
        ∃ v, args[i]? = some v ∧ BlkSub v w) (bindRoots cfg eff ps args : M (List Val)) := by
  have hid : ∀ (i : Nat) (w : Val), args[i]? = some w → ∃ v, args[i]? = some v ∧ BlkSub v w :=
    fun i w h => ⟨w, h, blkSub_refl _⟩
  unfold bindRoots
  dsimp only
  split
  · refine Rets.bind fun s => ?_
    -- LLVM2Lean `IR/Sem/Frame.lean`: a second check, at the `errno`-aware kinds
    split
    · split
      · refine Rets.bind fun _ => Rets.pure fun i w hw => ?_
        obtain ⟨x, hx, hxw⟩ := rootArgs_blkSub cfg _ _ _ 0 _ i w hw
        obtain ⟨h1, _⟩ := List.getElem?_zip_eq_some.mp hx
        exact ⟨x.1, h1, hxw⟩
      · exact Rets.pure hid
    · exact Rets.pure hid
  · exact Rets.pure hid

end

/-- `rets_mapM_idx` with the relation needed only on the list's members. -/
theorem rets_mapM_mem {α β : Type} {R : α → β → Prop} {g : α → M β} :
    ∀ xs : List α, (∀ a ∈ xs, Rets (R a) (g a)) →
      Rets (fun ys : List β => ∀ (i : Nat) (y : β), ys[i]? = some y → ∃ x, xs[i]? = some x ∧ R x y)
        (xs.mapM g)
  | [], _ => by
    rw [List.mapM_nil]
    exact Rets.pure fun i y h => by simp at h
  | x :: xs, hg => by
    rw [List.mapM_cons]
    refine Rets.bind_of (hg x List.mem_cons_self) fun y hy =>
      Rets.bind_of (rets_mapM_mem xs fun a ha => hg a (List.mem_cons_of_mem _ ha)) fun ys hys => ?_
    refine Rets.pure fun i z hz => ?_
    cases i with
    | zero => cases hz; exact ⟨x, rfl, hy⟩
    | succ i => exact hys i z hz

/-- `mapM` fixes a projection if each call on the list's members does. -/
theorem fixes_mapM_mem {α β γ : Type} {F : St → γ} {g : α → M β} :
    ∀ xs : List α, (∀ a ∈ xs, Fixes F (g a)) → Fixes F (xs.mapM g)
  | [], _ => by rw [List.mapM_nil]; exact Fixes.pure' _
  | x :: xs, hg => by
    rw [List.mapM_cons]
    exact Fixes.bind (hg x List.mem_cons_self) fun _ =>
      Fixes.bind (fixes_mapM_mem xs fun a ha => hg a (List.mem_cons_of_mem _ ha)) fun _ =>
        Fixes.pure' _

section
variable [Who]

/-- **A finished `initFn` of a definition with default parameter attributes** (F4's,
`paramAttrs_of_InF4L`): the memory is the start's with one frame pushed and charged
(`Mem.pushFrameB`), the new frame's registers are the arguments, each perhaps poisoned or re-tagged
in its block, and it has no pending call arguments. -/
theorem initFn_post (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (site : FnAttrs)
    (hf : m.funcs[f]? = some fn) (hpa : ∀ x ∈ fn.paramAttrs, x = {}) {args : List Val}
    {o : Orc} {s s' : St} {l : List Event} {fr : FnFrame}
    (h : (initFn cfg m f args site : M FnFrame).run o s = .ret l (.ok fr, s')) :
    ∃ m1, s.mem.pushFrameB cfg f = .ok m1 ∧ s'.mem = m1 ∧
      (∀ v ∈ fr.env.toList, ∃ u ∈ args, BlkSub u v) ∧ fr.callArgs = [] := by
  unfold initFn at h
  simp only [func?_of hf, pure_bind] at h
  split at h
  · obtain ⟨l1, args1, s1, l2, h1, h⟩ := run_bind_ok_inv h
    obtain ⟨l3, u3, s3, l4, h3, h⟩ := run_bind_ok_inv h
    obtain ⟨l5, u5, s5, l6, h5, h⟩ := run_bind_ok_inv h
    obtain ⟨l7, args2, s7, l8, h7, h⟩ := run_bind_ok_inv h
    obtain ⟨l9, u9, s9, l10, h9, h⟩ := run_bind_ok_inv h
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    have hpairs : ∀ x ∈ args.zip (fn.paramAttrs ++ List.replicate args.length ({} : ParamAttrs)),
        x.2 = {} := fun x hx => by
      obtain ⟨_, h2⟩ := List.of_mem_zip hx
      rcases List.mem_append.mp h2 with h2 | h2
      · exact hpa _ h2
      · exact List.eq_of_mem_replicate h2
    have hm1 : s1.mem = s.mem :=
      (fixes_mapM_mem (F := StG.mem) _ fun x hx => by
        obtain ⟨v, a⟩ := x
        cases (hpairs _ hx : a = {})
        exact mfix_checkAttrs v).run h1
    have hm3 : s3.mem = s1.mem := (mfix_enterActive m f).run h3
    have hm5 : s5.mem = s3.mem := (mfix_pushAct _).run h5
    have hm7 : s7.mem = s5.mem := (mfix_bindRoots cfg _ _ args1).run h7
    have hr1 := rets_mapM_mem (R := fun x w => BlkSub x.1 w) _ (fun x hx => by
        obtain ⟨v, a⟩ := x
        cases (hpairs _ hx : a = {})
        exact rets_checkAttrs v) o s l1 args1 s1 h1
    have hr7 := rets_bindRoots cfg _ fn.paramAttrs args1 o s5 l7 args2 s7 h7
    have e : (LHeap.access ‹Who› (.pushFrame cfg f) : M Unit) = memWrite (·.pushFrameB cfg f) := rfl
    rw [e, run_memWrite] at h9
    split at h9
    · rename_i m1 hm1'
      simp only [T.ret.injEq, Prod.mk.injEq] at h9
      obtain ⟨-, -, rfl⟩ := h9
      refine ⟨m1, ?_, rfl, fun v hv => ?_, rfl⟩
      · rw [← hm1, ← hm3, ← hm5, ← hm7]; exact hm1'
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
        rw [Array.getElem?_toList, Env.getElem?_jump] at hi
        simp only [Array.size_empty, Nat.min_self, ite_false, Nat.sub_zero,
          Nat.not_lt_zero] at hi
        obtain ⟨u, hu, huv⟩ := hr7 i v hi
        obtain ⟨x, hx, hxu⟩ := hr1 i u hu
        obtain ⟨hx1, _⟩ := List.getElem?_zip_eq_some.mp hx
        exact ⟨x.1, List.mem_of_getElem? hx1, fun mm d h => huv mm d (hxu mm d h)⟩
    · simp at h9
  · obtain ⟨l1, u1, s1, l2, h1, h⟩ := run_bind_ok_inv h
    have : (throwIllFormed "call: argument count" : M Unit).run o s =
        .ret [] (.error (.illFormed "call: argument count"), s) := rfl
    rw [this] at h1; cases h1

end

open Equiv.Whole.UBFreeOracleIndepAReach

/-- The module of `invOwn4_stmt`'s setting is in F4. -/
theorem inF4L_of_setting {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    (h : InSetting m f args o) : Equiv.Corr.InF4L m := by
  obtain ⟨p, file, ⟨hp, hi, hc, -, -⟩, -, -⟩ := h
  exact Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p hp) hp hi hc

/-- **`InitCase`**: entering a call keeps `InvOwn4`. -/
theorem initCase : InitCase := by
  intro m f0 args0 o hS c st s _ h l fr s' hr
  letI : Who := Who.main
  have hm := inF4L_of_setting hS
  obtain ⟨code, args, argTys, site⟩ := c
  cases code with
  | fn f =>
    unfold IR.init at hr
    dsimp only at hr
    cases hf : m.funcs[f]? with
    | none =>
      simp only [Module.func?, hf] at hr
      obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
      cases h1
    | some fn =>
      have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hf
      simp only [func?_of hf, pure_bind, UBFreeOracleIndepB.varargs_of_InF4L hm hfn,
        Bool.false_eq_true, ite_false] at hr
      have key : ∀ {o' : Orc} {s0 : St} {l0 : List Event},
          (do let __do_lift ← initFn {} m f args site; pure (CallFrame.fn __do_lift) :
            M CallFrame).run o' s0 = .ret l0 (.ok fr, s') → s0.mem = s.mem →
          InvOwn4 (MState.exec fr st, s') := by
        intro o' s0 l0 hr0 hs0
        obtain ⟨l1, fr0, s1, l2, h1, h2⟩ := run_bind_ok_inv hr0
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
        obtain ⟨-, rfl, rfl⟩ := h2
        obtain ⟨m1, hpb, hm1, henv, hca⟩ := initFn_post {} m f fn site hf
          (UBFreeOracleIndepB.paramAttrs_of_InF4L hm hfn) h1
        rw [hs0] at hpb
        have hE := invOwn4_enterFn (s' := { s with mem := s.mem.pushFrame }) (fr' := fr0) h rfl
          (fun v hv => by
            obtain ⟨u, hu, huv⟩ := henv v hv
            exact huv _ _ (h.2.2.1 u hu))
          (by rw [hca]; intro v hv; cases hv)
        exact invOwn4_keeps hE (by rw [hm1]; exact memKeeps_charge hpb)
      split at hr
      · obtain ⟨l1, u1, s1, l2, h1, -⟩ := run_bind_ok_inv hr
        cases h1
      · exact key hr rfl
  | decl d =>
    unfold IR.init at hr
    dsimp only at hr
    obtain ⟨l1, dc, s1, l2, h1, h2⟩ := run_bind_ok_inv hr
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
    obtain ⟨-, rfl, rfl⟩ := h2
    have hs1 : s1 = s := by
      unfold Module.decl? at h1
      split at h1
      · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h1
        exact h1.2.2.symm
      · cases h1
    subst hs1
    exact invOwn4_enterEnv h (fun v hv => hv) rfl
  | block _ _ =>
    unfold IR.init at hr
    cases hr

end Equiv.Whole.UBFreeOracleIndepAReachInit
