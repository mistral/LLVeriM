import LLVM2Lean.IR.Sound.Callee

/-!
# Beginning a call (docs: calls, "Entering a function and resuming its caller")

`beginCall` on a checked call site: an intrinsic runs inline and returns a value of the call's
return type (given `IntrinsicOk`, the per-intrinsic lemma); any other callee becomes a call target
whose code has the call's return type, and the call's function type unless a K&R call reaches it
(`Call.knrOk`), and whose arguments fit it (`CallTarget.ArgsOk`).
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR

variable {m : Module} {n : Nat} {cfg : SemCfg}

section
variable [Who]

/-- **The intrinsics** (`Intrinsic.exec`): on arguments of the parameter types of a checked
signature, with literal immediate arguments, an intrinsic raises no `illFormed`, returns a value of
the return type, and keeps the invariant (inside a function: one frame at least). -/
def IntrinsicOk (cfg : SemCfg) (m : Module) : Prop :=
  ∀ (i : Intrinsic) (fty : FnTy) (args : List Val) (n : Nat), i.sigOk fty = true →
    Val.haveTys args fty.params = true →
    (∀ k ∈ i.immArgs, ∀ v, args[k]? = some v → ∃ w x, v = .int w (.val x)) →
    ST (Inv m (n + 1)) (Intrinsic.exec i args fty cfg)
      (fun v s => v.hasTy fty.ret = true ∧ Inv m (n + 1) s)

end

/-! ## Literal arguments stay literal -/

section
variable {w : Who}

theorem applyLeaf_int {md : ValMd} (hr : md.range = none) (w : Nat) (x : BitVec w) :
    md.applyLeaf (.int w (.val x)) = (pure (.int w (.val x)) : M Val) := by
  simp [ValMd.applyLeaf, hr]

theorem applyPoison_int {md : ValMd} (hr : md.range = none) (w : Nat) (x : BitVec w) :
    md.applyPoison (.int w (.val x)) = (pure (.int w (.val x)) : M Val) := by
  simp [ValMd.applyPoison, applyLeaf_int hr]

theorem foldlM_applyPoison_int {as : List ParamAttrs} (hk : ∀ a ∈ as, a.keepsInt = true)
    (w : Nat) (x : BitVec w) :
    as.foldlM (fun v a => ({ range := a.range.map ([·]), nonnull := a.nonnull, align := a.align } :
        ValMd).applyPoison ((if a.rangeEmpty then v.poisonInts else v).noFPClass a.nofpclass))
      (Val.int w (.val x)) =
      (pure (.int w (.val x)) : M Val) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have ha := hk a (List.mem_cons_self ..)
    simp only [ParamAttrs.keepsInt, Bool.and_eq_true, Option.isNone_iff_eq_none,
      Bool.not_eq_eq_eq_not, Bool.not_true] at ha
    rw [List.foldlM_cons, ha.1.2, ha.2]
    simp only [Bool.false_eq_true, ↓reduceIte, Val.noFPClass_none]
    rw [applyPoison_int (by simp [ha.1.1]), pure_bind]
    exact ih fun a h => hk a (List.mem_cons_of_mem _ h)

/-- `checkAttrsAll` leaves a defined integer unchanged when no attribute can poison it. -/
theorem ST.checkAttrsAll_int {P : St → Prop} {w' : String} {as : List ParamAttrs} {md : ValMd}
    (hr : md.range = none) (hk : ∀ a ∈ as, a.keepsInt = true) {t : Ty}
    (ha : ∀ a ∈ as, a.derefOnPtr t = true) (w : Nat) (x : BitVec w)
    (hv : (Val.int w (.val x)).hasTy t = true) {pend : Bool} :
    ST P (IR.checkAttrsAll w' as md (.int w (.val x)) pend)
      (fun v' s => v' = .int w (.val x) ∧ P s) := by
  unfold IR.checkAttrsAll
  refine (ST.forIn_list (fun _ s => P s) fun a _ _ => ?_).bind fun _ => ?_
  · split
    · split
      · exact ST.pure _ fun _ h => h
      · exact ST.unsupported_bind _
    · exact ST.pure _ fun _ h => h
  rw [foldlM_applyPoison_int hk, pure_bind, applyPoison_int hr, pure_bind]
  dsimp only
  have hnp : (Val.int w (.val x)).hasPoison = Bool.false := by simp [Val.hasPoison]
  simp only [hnp, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hneed0 : ¬ max (as.foldl (fun n a => max n a.derefBytes) 0)
      (as.foldl (fun n a => max n a.derefOrNull) 0) ≠ 0 := fun h => by
    have := derefNeed_ptr ha h; subst this; simp [Val.hasTy] at hv
  have hb0 : as.any (·.byval.isSome) = Bool.false := by
    cases h : as.any (·.byval.isSome)
    · rfl
    · have := byvalNeed_ptr ha h; subst this; simp [Val.hasTy] at hv
  unfold IR.checkDeref
  simp only [hneed0, hb0, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  exact ST.pure _ fun _ h => ⟨rfl, h⟩

end

section
variable [Who]

/-- What evaluating an intrinsic's argument guarantees: its declared type, and a literal stays
a defined integer when no attribute can poison it. -/
def ImmArg (a : Arg) (v : Val) : Prop :=
  v.hasTy a.ty = true ∧ (a.attrs.keepsInt = true → (∃ w x, a.val = .const (.int w x)) →
    ∃ w x, v = .int w (.val x))

end

section
variable {w : Who}

/-- `checkAbi` leaves a value that is not a pointer with provenance as it is, or refuses it
(`argPre`). -/
theorem ST.checkAbi_nonptr {P : St → Prop} {w' : String} {as : List ParamAttrs} {v : Val}
    (hv : ∀ p : Ptr, v ≠ .ptr (.val p)) :
    ST P (IR.checkAbi w' as v) (fun x s => x = argPre w' as v ∧ P s) := by
  unfold IR.checkAbi
  split
  · split
    · first | exact absurd rfl (hv _) | simp_all
    · exact ST.pure _ fun _ h => ⟨rfl, h⟩
  · exact ST.pure _ fun _ h => ⟨rfl, h⟩

/-- `checkArg` leaves a defined integer as it is when no attribute can poison it. -/
theorem ST.checkArg_int {P : St → Prop} {w' : String} {as : List ParamAttrs}
    (hk : ∀ a ∈ as, a.keepsInt = true) {t : Ty} (ha : ∀ a ∈ as, a.derefOnPtr t = true) (w : Nat)
    (x : BitVec w) (hv : (Val.int w (.val x)).hasTy t = true) :
    ST P (IR.checkArg w' as (.int w (.val x))) (fun x' s => x' = .val (.int w (.val x)) ∧ P s) := by
  unfold IR.checkArg
  refine (ST.checkAttrsAll_int rfl hk ha w x hv).bind fun v => ?_
  refine ST.pure_pre fun hv' => ?_
  subst hv'
  exact ST.checkAbi_nonptr fun p h => by cases h

theorem ST.checkCallArgs_imm {Γ : Ctx} {ρ : Env} (hC : ConstOk m) (hρ : Env.Typed Γ ρ) :
    ∀ (i : Nat) (args : List Arg), (∀ a ∈ args, Opd.HasTy m Γ a.val a.ty) →
      (∀ a ∈ args, a.val.gepSigned = true) →
      (∀ a ∈ args, a.attrs.derefOnPtr a.ty = true) →
      ST (Inv m n) (IR.checkCallArgs ρ [] i args)
        (fun xs s => ListRel (fun a x => x.Sat (ImmArg a)) args xs ∧ Inv m n s)
  | _, [], _, _, _ => ST.pure [] fun _ h => ⟨.nil, h⟩
  | i, ⟨t, o, a⟩ :: as, ho, hg, ha => by
    unfold IR.checkCallArgs
    have ho' := ho _ (List.mem_cons_self ..)
    have ha' := ha _ (List.mem_cons_self ..)
    have hattrs : ∀ a' ∈ [a, ([] : List ParamAttrs).getD i {}], a'.derefOnPtr t = true := by
      intro a' h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ha'
      · rfl
    have rest : ∀ x, ST (fun s => x.Sat (ImmArg ⟨t, o, a⟩) ∧ Inv m n s)
        (IR.checkCallArgs ρ [] (i + 1) as >>= fun xs => (Pure.pure (x :: xs) : M (List ArgPre)))
        (fun xs s => ListRel (fun a x => x.Sat (ImmArg a)) (⟨t, o, a⟩ :: as) xs ∧ Inv m n s) :=
        fun x => by
      refine ST.pure_pre fun hx => ?_
      refine (ST.checkCallArgs_imm hC hρ (i + 1) as (fun a h => ho a (List.mem_cons_of_mem _ h))
        (fun a h => hg a (List.mem_cons_of_mem _ h))
        (fun a h => ha a (List.mem_cons_of_mem _ h))).bind fun xs => ?_
      exact ST.pure _ fun _ ⟨h1, h2⟩ => ⟨.cons hx h1, h2⟩
    by_cases hlit : a.keepsInt = true ∧ ∃ w x, o = .const (.int w x)
    · obtain ⟨hk, w, x, rfl⟩ := hlit
      have hvt : (Val.int w (.val x)).hasTy t = true := by
        obtain ⟨-, h⟩ := ho'; obtain ⟨-, h⟩ := h; simp only [Const.ty] at h; subst h
        simp [Val.hasTy]
      rw [Opd.eval_const, Const.eval_int, pure_bind]
      refine (ST.checkArg_int (fun a' h => ?_) hattrs w x hvt).bind fun x' => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hk
        · rfl
      exact (rest x').pre fun s ⟨hx', hs⟩ => ⟨by subst hx'; exact ⟨hvt, fun _ _ => ⟨w, x, rfl⟩⟩, hs⟩
    · refine (ST.opdEval hC hρ ho' (hg _ (List.mem_cons_self ..))).bind fun v => ?_
      refine ST.pure_pre fun hv => ?_
      refine (ST.checkArg hattrs hv).bind fun x' => ?_
      exact (rest x').pre fun s ⟨hx', hs⟩ =>
        ⟨ArgPre.Sat.mono (fun _ hv' => ⟨hv', fun hk hl => absurd ⟨hk, hl⟩ hlit⟩) hx', hs⟩

theorem ST.evalCallArgs_imm {Γ : Ctx} {ρ : Env} (hC : ConstOk m) (hρ : Env.Typed Γ ρ) (i : Nat)
    (args : List Arg) (ho : ∀ a ∈ args, Opd.HasTy m Γ a.val a.ty)
    (hg : ∀ a ∈ args, a.val.gepSigned = true) (ha : ∀ a ∈ args, a.attrs.derefOnPtr a.ty = true)
    {pend : Option String} :
    ST (Inv m n) (IR.evalCallArgs cfg 0 ρ [] i args pend)
      (fun vs s => ListRel ImmArg args vs ∧ Inv m n s) := by
  unfold IR.evalCallArgs
  refine (ST.checkCallArgs_imm hC hρ i args ho hg ha).bind fun xs => ?_
  refine ST.pure_pre fun hxs => ?_
  exact (ST.checkStoreBacks xs).bind fun _ => (ST.raiseRefused pend xs).bind fun _ =>
    (ST.chargeCopies cfg 0).bind fun _ => ST.makeCopies xs args xs hxs

/-- The callee's parameter attributes a call checks its arguments against fit the callee's
parameter types, and there are no more of them than parameters. -/
theorem ST.codeParamAttrs (hm : m.wf = .ok ()) {code : Code}
    {fty : FnTy} (hcode : code.ty? m = some fty) :
    ST (Inv m n) (code.paramAttrs m) (fun ps s =>
      (∀ (j : Nat) (a : ParamAttrs) (t : Ty), ps[j]? = some a → fty.params[j]? = some t →
        a.derefOnPtr t = true) ∧ ps.length ≤ fty.params.length ∧ Inv m n s) := by
  have key : ∀ (dc : Decl), dc.derefOnPtrs = true → Decl.wf dc = .ok () → dc.ty = fty →
      (∀ (j : Nat) (a : ParamAttrs) (t : Ty), (dc.paramAttrs.map ParamAttrs.valueChecks)[j]? = some a →
        fty.params[j]? = some t → a.derefOnPtr t = true) ∧
      (dc.paramAttrs.map ParamAttrs.valueChecks).length ≤ fty.params.length := by
    intro dc hdc hw hty
    subst hty
    refine ⟨fun j a t ha ht => ?_, by simpa using (Decl.wf_facts hw).1⟩
    rw [List.getElem?_map] at ha
    cases ha' : dc.paramAttrs[j]? with
    | none => rw [ha'] at ha; cases ha
    | some a' =>
      rw [ha'] at ha; cases ha
      exact Decl.derefOnPtrs_param (a := a') hdc ha' ht
  cases code with
  | fn f =>
    simp only [Code.ty?, Option.map_eq_some_iff] at hcode
    obtain ⟨fn, hf, rfl⟩ := hcode
    simp only [Code.paramAttrs, Module.func?_eq hf, pure_bind]
    have := key fn.toDecl (derefOnPtrs_func hm hf).1 (Func.wf_facts (Module.wf_func hm hf)).1 rfl
    exact ST.pure _ fun _ h => ⟨this.1, this.2, h⟩
  | decl d =>
    simp only [Code.ty?, Option.map_eq_some_iff] at hcode
    obtain ⟨dc, hdc, rfl⟩ := hcode
    simp only [Code.paramAttrs, Module.decl?_eq hdc, pure_bind]
    have := key dc (derefOnPtrs_decl hm hdc) (Module.wf_decl hm hdc) rfl
    exact ST.pure _ fun _ h => ⟨this.1, this.2, h⟩
  | block => simp [Code.ty?] at hcode

/-- The callee's return attributes (`Code.retAttrs`), read from code of the module: the state
unchanged. -/
theorem ST.codeRetAttrs {code : Code} {fty : FnTy} (hcode : code.ty? m = some fty) (s₀ : St) :
    ST (fun s => s = s₀) (code.retAttrs m) (fun _ s => s = s₀) := by
  cases code with
  | fn f =>
    simp only [Code.ty?, Option.map_eq_some_iff] at hcode
    obtain ⟨fn, hf, rfl⟩ := hcode
    simp only [Code.retAttrs, Module.func?_eq hf, pure_bind]
    exact ST.pure _ fun _ h => h
  | decl d =>
    simp only [Code.ty?, Option.map_eq_some_iff] at hcode
    obtain ⟨dc, hdc, rfl⟩ := hcode
    simp only [Code.retAttrs, Module.decl?_eq hdc, pure_bind]
    exact ST.pure _ fun _ h => h
  | block => simp [Code.ty?] at hcode

/-- A call's note of a variadic definition's extra arguments (`vaNoteCall`): the caller's
activation only. -/
theorem ST.vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    ST (Inv m n) (IR.vaNoteCall fty code args : M Unit) (fun _ s => Inv m n s) := by
  unfold IR.vaNoteCall
  repeat' (first
    | exact ST.pure _ fun _ h => h
    | exact ST.modify fun _ hs => ⟨hs.ok.setActs _, hs.frames⟩
    | split)

/-- Arguments typed by a call site well formed at its own type, for a callee whose type `t` the
call may run at (`CalleeTyOk`), fit the callee. -/
theorem argsOk_of {code : Code} {c : Call} {t : FnTy} (_hm : m.wf = .ok ())
    (hcode : code.ty? m = some t) (hfit : CalleeTyOk c t) (htail : c.tailOk) {args : List Val}
    (hargs : Val.haveTys args (c.args.map (·.ty)) = true) (attrs : FnAttrs) :
    CallTarget.ArgsOk m { code, args, argTys := c.args.map (·.ty), site := attrs } := by
  have htake := hfit.argTys htail
  obtain ⟨-, -, hlen⟩ := hfit
  have hargs' : Val.haveTys (args.take t.params.length) t.params = true := by
    have := Typing.haveTys_take t.params.length hargs
    rwa [← List.map_take, htake] at this
  have hlenA : args.length = c.args.length := by
    rw [Typing.haveTys_length hargs, List.length_map]
  cases code with
  | fn f =>
    simp only [Code.ty?, Option.map_eq_some_iff] at hcode
    obtain ⟨fn, hf, hty⟩ := hcode
    refine ⟨fn, hf, hty ▸ hargs', ?_⟩
    rw [hty]
    rcases hlen with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [hlenA, h])
  | decl d =>
    simp only [Code.ty?, Option.map_eq_some_iff] at hcode
    obtain ⟨dc, hdc, hty⟩ := hcode
    refine ⟨dc, hdc, hty ▸ hargs', ?_, hargs⟩
    rw [hty]
    rcases hlen with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [hlenA, h])
  | block => simp [Code.ty?] at hcode

/-- The sources of a variadic call's arguments (`varargSources`), position by position. -/
theorem varargSources_getElem? {n : Nat} {ps : List ParamAttrs} {args : List Arg}
    (hl : ps.length ≤ n) (j : Nat) :
    (varargSources n ps args)[j]? =
      if j < ps.length then ps[j]? else if j < n then some {}
      else (args[j]?).map fun a => ({ byval := a.attrs.byval, align := a.attrs.align } : ParamAttrs) := by
  unfold varargSources
  rw [List.getElem?_append]
  simp only [List.length_append, List.length_replicate]
  split
  · rw [List.getElem?_append]
    split
    · rename_i h1 h2; simp [h2]
    · rename_i h1 h2
      rw [List.getElem?_replicate]
      simp [show j < n by omega, show j - ps.length < n - ps.length by omega]
  · rename_i h1
    simp only [show ¬ j < ps.length by omega, show ¬ j < n by omega, ↓reduceIte]
    rw [List.getElem?_map, List.getElem?_drop]
    congr 2; omega

/-- An extra argument's own `byval` and `align` fit its type when its call-site attributes do. -/
theorem derefOnPtr_vararg {a : Arg} (h : a.attrs.derefOnPtr a.ty = true) :
    ({ byval := a.attrs.byval, align := a.attrs.align } : ParamAttrs).derefOnPtr a.ty = true := by
  simp only [ParamAttrs.derefOnPtr, ParamAttrs.derefBytes] at h ⊢
  cases hb : a.attrs.byval <;> simp_all

/-- `byvalSiteAligns` changes the callee's attributes in their `align` only. -/
theorem derefOnPtr_byvalSiteAligns :
    ∀ (site ps : List ParamAttrs) (j : Nat) (t : Ty),
      ((byvalSiteAligns site ps).getD j {}).derefOnPtr t = (ps.getD j {}).derefOnPtr t
  | _ :: _, _ :: _, 0, _ => by
    simp only [byvalSiteAligns, List.getD_cons_zero]
    split <;> rfl
  | _ :: site, _ :: ps, j + 1, t => by
    simp only [byvalSiteAligns, List.getD_cons_succ]
    exact derefOnPtr_byvalSiteAligns site ps j t
  | [], _, _, _ => by simp only [byvalSiteAligns]
  | _ :: _, [], _, _ => by simp only [byvalSiteAligns]

end

section
variable [Who]

/-- What `beginCall` returns: an intrinsic's value of the call's return type, or a call target
whose code has a function type of the call's return type (the callee's type, which a K&R call
need not have, `Call.knrOk`) and whose arguments fit it. -/
def BeginOk (m : Module) (c : Call) : CallTarget ⊕ Val → Prop
  | .inr v => v.hasTy c.fty.ret = true
  | .inl tgt => ∃ fty, tgt.code.ty? m = some fty ∧ c.fty.ret = fty.ret ∧ tgt.ArgsOk m

end

section
variable {w : Who}

/-- The marks of the hide LLVM exploits around a `tail` call (`markNoModRef`) change flags only. -/
theorem ST.markNoModRef {k : Nat} (h : Bool) :
    ST (Inv m k) (IR.markNoModRef h) (fun _ s => Inv m k s) := by
  unfold IR.markNoModRef
  simp only [access_mem, memAccess_setNoModRef]
  exact ST.get.bind fun _ => (ST.memWrite_ok fun mm => by simp).pre fun _ h => h.2

/-- Hiding or revealing a frame's stack around a `tail` call changes flags only. -/
theorem ST.hideFrame {k : Nat} (fn : Func) (ρ : Env) (h : Bool) :
    ST (Inv m k) (IR.hideFrame fn ρ h) (fun _ s => Inv m k s) := by
  unfold IR.hideFrame IR.hideByval
  simp only [access_mem, memAccess_setFrameHidden, memAccess_setHidden]
  refine (ST.memWrite_ok fun mm => by simp).bind fun _ => ?_
  refine ST.bind (R := fun _ s => Inv m k s) ?_ fun _ => ST.markNoModRef h
  refine (ST.forIn_list (fun _ s => Inv m k s) fun x _ _ => ?_).bind fun _ => ST.pure _ fun _ h => h
  repeat' (first
    | exact ST.pure _ fun _ h => h
    | refine (ST.memWrite_ok fun mm => by simp).bind fun _ => ?_
    | split)

/-- A `tail` `va_start`'s tag check (`vaTailTag`): a hide, the record check, a reveal. -/
theorem ST.vaTailTag {k : Nat} (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    ST (Inv m k) (IR.vaTailTag fn ρ tl i args) (fun _ s => Inv m k s) := by
  unfold IR.vaTailTag
  split
  · split
    · exact (ST.hideFrame _ _ _).bind fun _ => (ST.checkR _ _ _ _).bind fun _ => ST.hideFrame _ _ _
    · exact ST.pure _ fun _ h => h
  · exact ST.pure _ fun _ h => h

theorem ST.beginCall (hm : m.wf = .ok ()) (hC : ConstOk m)
    (hI : IntrinsicOk cfg m) {Γ : Ctx} {ρ : Env} (hρ : Env.Typed Γ ρ) {c : Call}
    (hshape : Call.shapeOk m c = .ok ()) (hopds : ∀ p ∈ c.opdTys, Opd.HasTy m Γ p.1 p.2)
    (hgs : ∀ p ∈ c.opdTys, p.1.gepSigned = true)
    (hcd : c.derefOnPtrs = true) (himm : c.immArgsPlain = true) (fn : Func) :
    ST (Inv m (n + 1)) (IR.beginCall cfg m fn ρ c) (fun r s => BeginOk m c r ∧ Inv m (n + 1) s) := by
  obtain ⟨htail, hcal⟩ := Call.shapeOk_facts hshape
  simp only [LLVM2Lean.IR.Call.derefOnPtrs, Bool.and_eq_true, List.all_eq_true] at hcd
  obtain ⟨hcdArgs, hcdRet⟩ := hcd
  have hargOpds : ∀ a ∈ c.args, Opd.HasTy m Γ a.val a.ty := fun a ha =>
    hopds (a.val, a.ty) (by simp only [Call.opdTys, List.mem_append, List.mem_map]; exact Or.inr ⟨a, ha, rfl⟩)
  have hargG : ∀ a ∈ c.args, a.val.gepSigned = true := fun a ha =>
    hgs (a.val, a.ty) (by simp only [Call.opdTys, List.mem_append, List.mem_map]; exact Or.inr ⟨a, ha, rfl⟩)
  unfold IR.beginCall
  dsimp only
  split
  · rename_i i hci
    simp only [hci] at hcal
    obtain ⟨hsig, himmLit⟩ := hcal
    have hnv : c.fty.varargs = Bool.false := by
      cases i <;> simp_all [Intrinsic.sigOk]
    have hparams : c.args.map (·.ty) = c.fty.params := by
      obtain ⟨hlen, htake⟩ := htail
      simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hlen
      rwa [hlen, List.take_length] at htake
    have hexec : ∀ (args : List Val), ListRel ImmArg c.args args →
        ST (Inv m (n + 1)) (Intrinsic.exec i args c.fty cfg)
          (fun v s => v.hasTy c.fty.ret = true ∧ Inv m (n + 1) s) := fun args hrel => by
      refine hI i c.fty args n hsig ?_ fun k hk v hv => ?_
      · rw [← hparams, Typing.haveTys_iff]
        refine ⟨by rw [← hrel.length_eq, List.length_map], fun j v t hv ht => ?_⟩
        obtain ⟨a, ha, hav⟩ := hrel.getElem?_rev hv
        rw [List.getElem?_map, ha] at ht; cases ht
        exact hav.1
      · obtain ⟨a, ha, hav⟩ := hrel.getElem?_rev hv
        have hk1 : a.attrs.keepsInt = true := by
          simp only [LLVM2Lean.IR.Call.immArgsPlain, hci, List.all_eq_true] at himm
          have := himm k hk; rw [ha] at this; simpa using this
        have hk2 : ∃ w x, a.val = .const (.int w x) := by
          simp only [List.all_eq_true] at himmLit
          have := himmLit k hk; rw [ha] at this
          simp only [Option.all_some] at this
          revert this
          cases hv' : a.val with
          | loc _ => simp [Opd.intVal?]
          | const c' => cases c' <;> simp [Opd.intVal?, Const.intVal?]
        exact hav.2 hk1 hk2
    split
    · exact ST.unsupported_bind _
    split
    · -- A `byval` argument: its arguments' checks, then `unsupported`.
      exact (ST.checkCallArgs_imm hC hρ 0 c.args hargOpds hargG fun a ha => hcdArgs a ha).bind
        fun xs => ((ST.checkStoreBacks xs).pre fun _ h => h.2).bind fun _ => ST.unsupported _
    · refine ST.bind (R := fun args s => ListRel ImmArg c.args args ∧ Inv m (n + 1) s) ?_
        fun args => ?_
      · exact ST.evalCallArgs_imm hC hρ 0 c.args hargOpds hargG fun a ha => hcdArgs a ha
      refine ST.pure_pre fun hrel => ?_
      repeat' (first
        | refine (ST.hideFrame _ _ _).bind fun _ => ?_
        | refine (hexec args hrel).bind fun v => ST.pure_pre fun hv => ?_
        | refine (ST.callResult hv rfl hcdRet).bind fun x => ?_
        | exact ST.unsupported _
        | exact ST.pure _ fun _ h => h
        | with_reducible refine (ST.vaTailTag _ _ _ _ _).bind fun _ => ?_
        | split)
  · rename_i callee hni
    refine (ST.resolve hC hρ hshape hopds hgs hni).bind fun r => ?_
    refine ST.pure_pre fun hres => ?_
    rcases r with code | why
    case inr =>
      -- A refused call: the call site's argument checks, then `unsupported`.
      dsimp only
      exact (ST.checkCallArgs_imm hC hρ 0 c.args hargOpds hargG fun a ha => hcdArgs a ha).bind
        fun xs => ((ST.checkStoreBacks xs).pre fun _ h => h.2).bind fun _ => ST.unsupported _
    dsimp only
    obtain ⟨t, hcode, hfit⟩ := hres code rfl
    refine (ST.codeTy_of hcode).bind fun fty => ?_
    refine ST.pure_pre fun hft => ?_
    subst fty
    have htake := hfit.argTys htail
    refine (ST.codeParamAttrs hm hcode).bind fun ps => ?_
    refine ST.intro fun s₀ ⟨hps, hpsl, hs₀⟩ => ?_
    refine (ST.codeRetAttrs hcode s₀).bind fun r => ?_
    split
    · exact ST.unsupported_bind _
    have hdecl : ∀ (j : Nat) (a : Arg), c.args[j]? = some a →
        (ps[j]?.getD {}).derefOnPtr a.ty = true := fun j a ha => by
      cases hp : ps[j]? with
      | none => rfl
      | some p =>
        have hj : j < t.params.length := by
          have := (List.getElem?_eq_some_iff.mp hp).1; omega
        have ht : t.params[j]? = some a.ty := by
          rw [← htake, List.getElem?_map, List.getElem?_take, ite_eq_left hj, ha]; rfl
        exact hps j p a.ty hp ht
    have hpsOk : ∀ (j : Nat) (a : Arg), c.args[j]? = some a →
        ((if t.varargs = true then varargSources t.params.length ps c.args else ps).getD
          (0 + j) {}).derefOnPtr a.ty = true := fun j a ha => by
      rw [Nat.zero_add, List.getD_eq_getElem?_getD]
      split
      · rw [varargSources_getElem? hpsl]
        split
        · exact hdecl j a ha
        split
        · rfl
        · rw [ha]; exact derefOnPtr_vararg (hcdArgs a (List.mem_of_getElem? ha))
      · exact hdecl j a ha
    -- A refused call's `byval` at another `align`: the call site's stands for the callee's.
    replace hpsOk : ∀ (b : Bool) (j : Nat) (a : Arg), c.args[j]? = some a →
        ((if b = true then byvalSiteAligns (c.args.map (·.attrs))
            (if t.varargs = true then varargSources t.params.length ps c.args else ps)
          else if t.varargs = true then varargSources t.params.length ps c.args else ps).getD
          (0 + j) {}).derefOnPtr a.ty = true := fun b j a ha => by
      split
      · rw [derefOnPtr_byvalSiteAligns]; exact hpsOk j a ha
      · exact hpsOk j a ha
    split
    · -- A refused call (`Call.targetRefusal?`): its arguments' checks, then `unsupported`.
      exact ((ST.checkCallArgs hC hρ 0 c.args hargOpds hargG hcdArgs (hpsOk _)).pre
        fun s h => h ▸ hs₀).bind fun xs =>
          ((ST.checkStoreBacks xs).pre fun _ h => h.2).bind fun _ => ST.unsupported _
    refine ((ST.evalCallArgs cfg _ hC hρ 0 c.args hargOpds hargG hcdArgs (hpsOk _)).pre
        fun s h => h ▸ hs₀).bind
      fun args => ?_
    refine ST.pure_pre fun hargs => ?_
    refine (ST.vaNoteCall t code c.args).bind fun _ => ?_
    exact ST.pure _ fun s h => ⟨⟨t, hcode, hfit.1, argsOk_of hm hcode hfit htail hargs _⟩, h⟩

end

end LLVM2Lean.IR.Sound
