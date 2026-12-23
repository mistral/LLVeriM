import Equiv.Whole.StartLinkErrnoCheckEffectOff

/-!
# (d3) `envStepSlow`: the built-in step at restricted rights (proof)

Proof of `Step.envStepSlow_stmt` (StartLinkErrnoStep.lean:70): a
built-in's environment step commutes with `withErrno (some q)` from the states with `G q Ni Ne`
when its attributes' uniform `memory(...)` is `a ≠ readwrite`. The statement, the slow-path guard
`SG` and the `checkEffect` leaf's statement are in StartLinkErrnoStepSlow.lean; the leaf
`checkEffectOff` is in StartLinkErrnoCheckEffectOff.lean.

Route, along `envStep`'s built-in arm (`Sem/Env.lean:107-158`), as in `EnvStep.envStepGA_of`:
* `uniform? = none` or `some readwrite` contradict the premise.
* `a ∈ {none, read}`: `postAt_prelude_noWrite`. The four built-ins' effects write
  `inaccessiblemem`, so `coversWrites` fails and `Libc.prelude` never returns: after
  `cw_prelude` nothing is left to show.
* `a = write`:
  * After the prelude: no `errno` object, both counters, a block (`PB`, from
    `PreludeG.postAt_G_prelude`); a defined `i64` head is `e.args`' (`rets_prelude_head64`); a
    pointer with provenance in the result is in `e.args` (`rets_prelude_ptr`: `checkArgs` returns
    each argument or a non-pointer, `PP`).
  * `withLimits` (`ce_withLimits_W`): the pushed activation's `mem = write`, so inside it the slow
    path holds (`SB`: `SG`, the counters, a block).
  * malloc: `ce_execMalloc` (no access check). free: `cw_execFree` (free's checks never read
    `addrs.errno`). putchar: `natArg`, `outEnd?`, and the write at an even answer (`ce_tail'`, the
    env counter alone). puts: `ptrVal` gives the argument itself (`postAt_ptrVal`); `cStr`'s
    `checkEffect` is `checkEffectOff` off `q.blk` (`CallOk.args`), or `[]` on both sides for a
    pointer without provenance (`ce_cStr_S`).
  * The result (`builtinResult`, `pending`, `beginExit`, the trap) commutes with no guard.

**Status: proved** (no `sorry`; axioms propext, Classical.choice, Quot.sound). No premise beyond
`envStepSlow_stmt`'s binders.
-/
open LLVM2Lean LLVM2Lean.IR FVM
namespace Equiv.Whole.StartLinkErrno.StepSlow
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Equiv.Whole.StateMapComm Equiv.Whole.StartLinkErrno.Leaves Equiv.Whole.StartLinkErrno.Step
open Equiv.Whole.StartLinkErrno.EnvStep (postAt_actMark)
open Equiv.Whole.LibOkExactEffect (tk k_cStr k_natArg tick_of_tk chooseEnv_inv outEnd_inv)

attribute [local semwalk] cw_pure cw_throw cw_throwThe cw_bind cw_get_bind cw_modify cw_map cw_emit
  cw_liftExcept cw_ub cw_unsupported cw_throwIllFormed cw_builtinResult cw_beginExit

section
variable [Who]

/-- **No write right**: the prelude never returns (`coversWrites` fails). -/
theorem postAt_prelude_noWrite {o : Orc} {P : St → Prop} (fn : Libc.Fn)
    (hf : fn = .malloc ∨ fn = .free ∨ fn = .puts ∨ fn = .putchar) (e : EnvFrame) (dc : Decl)
    (a : Access) (hu : e.attrs.mem.uniform? = some a) (hw : a.writes = false) :
    PostAt o P (Libc.prelude fn e dc : M (List Val)) fun _ _ => False := by
  have hcov : ∀ args, e.attrs.mem.coversWrites (fn.effectsOn args) = false := by
    intro args
    have he : fn.effectsOn args = fn.effects := by rcases hf with rfl|rfl|rfl|rfl <;> rfl
    rw [he]
    unfold MemEffects.uniform? at hu
    split at hu
    · rename_i h
      cases hu
      obtain ⟨h1, h2, h3⟩ := h
      unfold MemEffects.coversWrites
      rw [h1, h2, h3]
      revert hw
      generalize e.attrs.mem.other = x
      rcases hf with rfl|rfl|rfl|rfl <;> cases x <;> decide
    · cases hu
  intro s l r t _ hr
  unfold Libc.prelude at hr
  obtain ⟨_, args, s1, _, -, hr⟩ := run_bind_ok_inv hr
  dsimp only at hr
  split at hr
  · obtain ⟨_, u, s2, _, h1, -⟩ := run_bind_ok_inv hr
    simp [ub, SemM.run_throw] at h1
  · simp only [hcov, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hr
    obtain ⟨_, u, s2, _, h1, -⟩ := run_bind_ok_inv hr
    simp [ub, SemM.run_throw] at h1

/-- The guard before the limits. -/
def PB (Ni Ne : Nat) (t : St) : Prop :=
  t.addrs.errno = none ∧ HasTicks.tick t .int = Ni ∧ HasTicks.tick t .env = Ne ∧ 0 < t.mem.blocks.size
/-- The guard inside the limits. -/
def SB (Ni Ne : Nat) (t : St) : Prop :=
  SG t ∧ HasTicks.tick t .int = Ni ∧ HasTicks.tick t .env = Ne ∧ 0 < t.mem.blocks.size

theorem ce_withLimits_W [Who] {α : Type} {q : Ptr} {o : Orc} {Ni Ne : Nat} (e : EnvFrame) {x : M α}
    (st : α → Bool) (he : e.attrs.mem.uniform? = some .write)
    (hx : CE q o (SB Ni Ne) x) : CE q o (PB Ni Ne) (withLimits e x st) := by
  unfold withLimits
  refine ce_bind (ce_of_cw (cw_access _ _)) (postAt_actMark _ _) fun mark => ?_
  refine ce_bind (ce_of_cw (cw_modify fun _ => rfl)) (PostAt.modify (Q := fun _ t => SB Ni Ne t)
    fun s h => ⟨⟨h.1, ?_⟩, h.2.1, h.2.2.1, h.2.2.2⟩) fun _ => ?_
  · have hm : (e.attrs.envAct mark).mem = .write := by simp [FnAttrs.envAct, he]
    simp [St.accessFree_setActs, hm]
  refine ce_bind (Q := fun _ _ => True) hx (fun _ _ _ _ _ _ => trivial) fun r => ?_
  exact ce_of_cw (cw_bind (cw_exitLimits _) fun _ => cw_pure _)


/-- `r` is `v` whenever `r` is a pointer with provenance. -/
def PP (v r : Val) : Prop := ∀ p : Ptr, r = .ptr (.val p) → v = .ptr (.val p)

omit [Who] in
theorem pp_noFPClass (c : Option (FTy × BitVec 10)) (v : Val) : PP v (v.noFPClass c) := by
  intro p h
  rcases c with _ | ⟨f, mask⟩
  · exact h
  · cases v with
    | int n x =>
      cases x with
      | val x =>
        simp only [Val.noFPClass, noFPClassLeaf] at h
        split at h
        · split at h <;> cases h
        · cases h
      | poison => cases h
    | vec vs => cases h
    | _ => exact h

omit [Who] in
theorem pp_poisonInts (v : Val) : PP v v.poisonInts := by
  intro p h
  cases v <;> simp only [Val.poisonInts] at h <;> first | exact h | cases h

theorem rets_applyPoison_pp (md : ValMd) (u : Val) : Rets (PP u) (md.applyPoison u : M Val) := by
  cases u with
  | vec vs =>
    simp only [ValMd.applyPoison]
    exact Rets.bind fun _ => Rets.pure fun w h => by cases h
  | int n x =>
    cases x with
    | val x =>
      simp only [ValMd.applyPoison, ValMd.applyLeaf]
      split
      · split
        · exact Rets.pure fun w h => by cases h
        · exact Rets.pure fun w h => by cases h
      · exact Rets.pure fun w h => by cases h
    | poison =>
      simp only [ValMd.applyPoison, ValMd.applyLeaf]
      exact Rets.pure fun w h => h
  | ptr p =>
    simp only [ValMd.applyPoison, ValMd.applyLeaf]
    refine Rets.bind fun k => ?_
    repeat' (first
      | exact Rets.pure fun w h => h
      | exact Rets.pure fun w h => by cases h
      | (refine Rets.bind fun _ => ?_)
      | split)
  | _ =>
    simp only [ValMd.applyPoison, ValMd.applyLeaf]
    exact Rets.pure fun w h => h

theorem rets_applyPoison_in_pp (md : ValMd) (c : Option (FTy × BitVec 10)) (b : Bool) (v : Val) :
    Rets (PP v) (md.applyPoison (Val.noFPClass c (if b then v.poisonInts else v)) : M Val) := by
  intro o s l r s' h p hp
  have h1 := rets_applyPoison_pp md _ o s l r s' h p hp
  have h2 := pp_noFPClass c _ p h1
  split at h2
  · exact pp_poisonInts v p h2
  · exact h2

theorem rets_checkAttrsPP (what : String) (a : ParamAttrs) (v : Val) :
    Rets (PP v) (checkAttrs what a v : M Val) := by
  unfold checkAttrs
  dsimp only
  repeat' (first
    | exact Rets.throw _
    | (refine Rets.bind_of (rets_applyPoison_in_pp _ _ _ v) fun v' hv => ?_)
    | exact Rets.pure ‹_›
    | (refine Rets.bind fun _ => ?_)
    | split)

/-- **`Libc.prelude`'s pointers with provenance are the frame's**. -/
theorem rets_prelude_ptr (f : Libc.Fn) (e : EnvFrame) (dc : Decl) :
    FVM.Rets (fun args : List Val => ∀ p : Ptr, Val.ptr (.val p) ∈ args → Val.ptr (.val p) ∈ e.args)
      (Libc.prelude f e dc : M (List Val)) := by
  unfold Libc.prelude
  refine Rets.bind_of (Q := fun args : List Val =>
    ∀ p : Ptr, Val.ptr (.val p) ∈ args → Val.ptr (.val p) ∈ e.args) ?_ fun args hargs => ?_
  · unfold checkArgs
    intro o s l a t h p hp
    have H := Equiv.Whole.UBFreeOracleIndepAReachInit.rets_mapM_mem (R := fun x r => PP x.1 r)
      e.args.zipIdx (fun x _ => rets_checkAttrsPP _ _ _) o s l a t h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨x, hx, hpx⟩ := H i _ hi
    have hxm : x ∈ e.args.zipIdx := List.mem_of_getElem? hx
    have := List.fst_mem_of_mem_zipIdx hxm
    rw [← hpx p rfl]
    exact this
  · dsimp only
    repeat' (first
      | exact Rets.pure hargs
      | exact Rets.throw _
      | (refine Rets.bind fun _ => ?_)
      | split)


/-- `outEnd?` bumps the env counter. -/
theorem postAt_outEnd' {o : Orc} {N : Nat} (e : EnvFrame) :
    PostAt o (fun t => HasTicks.tick t .env = N) (Libc.outEnd? e : M _)
      fun _ t => HasTicks.tick t .env = N + 1 := by
  intro s l r t hs hr
  obtain ⟨rfl, -⟩ := outEnd_inv hr
  rw [FVM.HasTicks.tick_bump_self, hs]

/-- `Stdio.ce_tail` at the env counter alone (its proof reads only the counter). -/
theorem ce_tail' {q : Ptr} {o : Orc} {N : Nat} (e : EnvFrame) (dc : Decl) (out : Array Char)
    (v : Nat → Libc.Res) (hev : o.env (N + 1) % 2 = 0) (r : Option Libc.Res) :
    CE q o (fun t => HasTicks.tick t .env = N + 1) (match r with
      | some r => pure r
      | _ => do
        match ← (Libc.writeOrFail out : M (Except Nat Nat)) with
        | .ok j => pure (v j)
        | .error _ => do Libc.errnoSet e dc (code := none); pure (Libc.Res.ret Libc.eof)
      : M Libc.Res) := by
  rcases r with _ | r
  · refine ce_bind (ce_of_cw (cw_writeOrFail out 1))
      (fun s l a t hs hr => Stdio.postAt_writeOrFail_even out hev s l a t hs hr) fun x => ?_
    rcases x with x | j
    · intro s ⟨j, hj⟩; cases hj
    · exact ce_pure _
  · exact ce_pure _

omit [Who] in
theorem SG_of_afProj {s t : St} (h : Equiv.Ops.afProj t = Equiv.Ops.afProj s) (hs : SG s) : SG t := by
  refine ⟨?_, (Equiv.Ops.accessFree_of_afProj h).trans hs.2⟩
  simp only [Equiv.Ops.afProj, Prod.mk.injEq] at h
  rw [h.2.2]; exact hs.1

theorem postAt_SG_access {o : Orc} {β : Type} (w : Who) (r : CReq β) :
    PostAt o SG (LHeap.access (H := Mem) w r : M β) fun _ t => SG t :=
  fun _ _ _ _ hs hr =>
    SG_of_afProj ((Equiv.Ops.Fixes.afProj_of_nonHeap (LHeapFrame.access w r)).run hr) hs

/-- **`cStr` on the slow path**: its `checkEffect` is `checkEffectOff` for a pointer off `q.blk`,
and returns `[]` on both sides for a pointer without provenance. -/
theorem ce_cStr_S {q : Ptr} {o : Orc} (pp : PPtr) (hp : ∀ p : Ptr, pp = .val p → p.blk ≠ q.blk) :
    CE q o SG (Libc.cStr pp none false : M (List UInt8)) := by
  unfold Libc.cStr
  refine ce_bind (ce_of_cw (cw_access _ _)) (postAt_SG_access _ _) fun bs => ?_
  dsimp only
  split
  · refine ce_bind (Q := fun _ _ => True) ?_ (fun _ _ _ _ _ _ => trivial)
      fun _ => ce_of_cw (cw_access _ _)
    cases pp with
    | val p => exact CheckEffectOff.checkEffectOff q o p _ _ _ (hp p rfl)
    | noprov a res sole st =>
      unfold checkEffect
      refine CommAt.get_bind' (fun s hs => ?_) (fun s hs => ?_)
      · simp only [CheckEffectOff.accessFree_W q hs.1 hs.2, hs.2]
      · simp only [hs.2, Bool.false_eq_true, ↓reduceIte]
        exact CommAt.pure _
    | poison =>
      unfold checkEffect
      refine CommAt.get_bind' (fun s hs => ?_) (fun s hs => ?_)
      · simp only [CheckEffectOff.accessFree_W q hs.1 hs.2, hs.2]
      · simp only [hs.2, Bool.false_eq_true, ↓reduceIte]
        exact CommAt.pure _
  · rw [pure_bind]; exact ce_of_cw (cw_access _ _)

theorem postAt_ptrVal {o : Orc} {P : St → Prop} (a : Val) :
    PostAt o P (IR.liftExcept (Libc.ptrVal a) : M PPtr) fun p t => P t ∧ a = .ptr p := by
  intro s l x t hs hr
  cases a with
  | ptr p =>
    simp only [Libc.ptrVal, liftExcept_ok] at hr
    cases hr; exact ⟨hs, rfl⟩
  | _ =>
    simp only [Libc.ptrVal, Libc.wrongTy, Mem.ub, liftExcept_error] at hr
    exact absurd hr (by simp [SemM.run_throw])

theorem ce_puts_S {q : Ptr} {o : Orc} {Ni Ne : Nat} (e : EnvFrame) (dc : Decl) (args : List Val)
    (hin : ∀ p : Ptr, Val.ptr (.val p) ∈ args → p.blk ≠ q.blk) (hev : o.env (Ne + 1) % 2 = 0) :
    CE q o (SB Ni Ne) (Libc.execStdio {} .puts e dc args : M Libc.Res) := by
  match args with
  | [] => unfold Libc.execStdio; exact CommAt.throwThe _
  | [a] =>
    unfold Libc.execStdio
    refine ce_bind (ce_of_cw (cw_liftExcept _)) (postAt_ptrVal a) fun pp => ?_
    by_cases hpa : a = .ptr pp
    case neg => exact fun s hs => absurd hs.2 hpa
    refine ce_mono (P := SB Ni Ne) ?_ fun t ht => ht.1
    refine ce_bind (Q := fun _ t => HasTicks.tick t .env = Ne)
      (ce_mono (ce_cStr_S pp fun p hp => hin p (by rw [← hp, ← hpa]; exact List.mem_singleton_self _))
        fun _ h => h.1)
      (fun s l x t hs hr => (tick_of_tk ((k_cStr pp none false).run hr) _).trans hs.2.2.1) fun bs => ?_
    exact ce_bind (ce_of_cw (cw_outEnd e)) (postAt_outEnd' e)
      (ce_tail' e dc _ (fun j => .ret (.int 32 (.val (BitVec.ofNat 32 ((j + 1) % 2 ^ 31))))) hev)
  | _ :: _ :: _ => unfold Libc.execStdio; exact CommAt.throwThe _

theorem ce_putchar_S {q : Ptr} {o : Orc} {Ni Ne : Nat} (e : EnvFrame) (dc : Decl) (args : List Val)
    (hev : o.env (Ne + 1) % 2 = 0) :
    CE q o (SB Ni Ne) (Libc.execStdio {} .putchar e dc args : M Libc.Res) := by
  match args with
  | [] => unfold Libc.execStdio; exact CommAt.throwThe _
  | [a] =>
    unfold Libc.execStdio
    refine ce_bind (ce_of_cw (cw_natArg 32 a)) (Q := fun _ t => HasTicks.tick t .env = Ne)
      (fun s l x t hs hr => (tick_of_tk ((k_natArg 32 a).run hr) _).trans hs.2.2.1) fun c => ?_
    exact ce_bind (ce_of_cw (cw_outEnd e)) (postAt_outEnd' e)
      (ce_tail' e dc _ (fun _ => .ret (.int 32 (.val (BitVec.ofNat 32 (c % 256))))) hev)
  | _ :: _ :: _ => unfold Libc.execStdio; exact CommAt.throwThe _

end

/-- **(d3) The built-in step at restricted rights**: `Step.envStepSlow_stmt`, with no hypothesis. -/
theorem envStepSlow : envStepSlow_stmt := by
  intro m o e st dc q Ni Ne hC he
  letI : Who := Who.main
  refine CommAt.stepM_env ?_
  obtain ⟨fn, hbi, hf⟩ := hC.builtin _ _ hC.decl
  have hr : m.replaces? fn = none := by rcases hf with rfl | rfl | rfl | rfl <;> rfl
  simp only [envStep, hC.exit, Module.decl?, hC.decl, hbi, hr, hC.started, pure_bind,
    Bool.false_eq_true, ↓reduceIte]
  cases hu : e.attrs.mem.uniform? with
  | none => rw [hu] at he; exact absurd rfl he
  | some a =>
    cases a with
    | none =>
      exact ce_bind (ce_of_cw (cw_prelude _ _ _)) (postAt_prelude_noWrite fn hf e dc .none hu rfl)
        fun _ _ h => h.elim
    | read =>
      exact ce_bind (ce_of_cw (cw_prelude _ _ _)) (postAt_prelude_noWrite fn hf e dc .read hu rfl)
        fun _ _ h => h.elim
    | readwrite => rw [hu] at he; exact absurd rfl he
    | write =>
      let Hd : List Val → Prop := fun args => ∀ w : BitVec 64,
        args.head? = some (.int 64 (.val w)) → e.args.head? = some (.int 64 (.val w))
      let PI : List Val → Prop := fun args =>
        ∀ p : Ptr, Val.ptr (.val p) ∈ args → Val.ptr (.val p) ∈ e.args
      refine ce_bind (Q := fun args t => PB Ni Ne t ∧ Hd args ∧ PI args) (ce_of_cw (cw_prelude _ _ _))
        (fun s l a t hs hr => by
          have hG := PreludeG.postAt_G_prelude q o Ni Ne fn e dc s l a t hs hr
          exact ⟨⟨hG.1, hG.2.2.2.2.1, hG.2.2.2.2.2, Nat.lt_of_le_of_lt (Nat.zero_le _) hG.2.2.2.1⟩,
            Equiv.Whole.StartLinkErrno.Prelude.rets_prelude_head64 fn e dc o s l a t hr,
            rets_prelude_ptr fn e dc o s l a t hr⟩) fun args => ?_
      by_cases hH : Hd args
      case neg => exact fun s hs => absurd hs.2.1 hH
      by_cases hP : PI args
      case neg => exact fun s hs => absurd hs.2.2 hP
      refine CommAt.get_bind' (fun _ _ => rfl) fun s0 _ => ?_
      refine ce_bind (Q := fun _ _ => True) ?_ (fun _ _ _ _ _ _ => trivial) fun r => ?_
      · refine ce_mono (ce_withLimits_W e _ hu ?_) fun t ht => ht.1
        rcases hf with rfl | rfl | rfl | rfl
        · refine ce_mono (ce_execMalloc q o Ni e dc args (hC.intOk hbi) fun w hw => ?_) fun t ht =>
            ⟨ht.2.1, ht.2.2.2⟩
          exact hC.maxAlloc w hbi (hH w hw)
        · exact ce_of_cw (cw_execFree e dc args)
        · exact ce_puts_S e dc args (fun p hp => hC.args p (hP p hp)) (hC.envOk (.inl hbi))
        · exact ce_putchar_S e dc args (hC.envOk (.inr hbi))
      · refine ce_of_cw ?_
        rcases r <;> cwalk

end Equiv.Whole.StartLinkErrno.StepSlow
