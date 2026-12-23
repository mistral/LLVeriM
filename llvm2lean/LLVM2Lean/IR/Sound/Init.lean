import LLVM2Lean.IR.Sound.Call

/-!
# Entering a call: `init` and `initFn` (docs: calls, "Entering a function and resuming its caller")

From a call's precondition (`Pre`), `init` sets up a frame satisfying the frame invariant
(`FrameOk`): a defined function's entry block with its typed parameters, one memory frame deeper;
or an environment frame.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

variable {m : Module} {n : Nat}

theorem Module.func?_eq {f : FnId} {fn : Func} (h : m.funcs[f]? = some fn) :
    m.func? f = pure fn := by
  simp [Module.func?, h]

theorem Module.decl?_eq {d : DeclId} {dc : Decl} (h : m.decls[d]? = some dc) :
    m.decl? d = pure dc := by
  simp [Module.decl?, h]

theorem Func.block?_eq {fn : Func} {l : Label} {b : Block} (h : fn.blocks[l]? = some b) :
    fn.block? l = pure b := by
  simp [Func.block?, h]

theorem ST.enterActive {f : FnId} (hf : f < m.funcs.size) :
    ST (Inv m n) (IR.enterActive m f) (fun _ s => Inv m n s) := by
  unfold IR.enterActive
  refine ST.get.bind fun s₁ => ?_
  refine ST.intro fun s₀ ⟨h₁, hs₀⟩ => ?_
  subst h₁
  refine ST.bind (R := fun _ s => s = s₁) ?_ fun _ => ST.modify fun s hs => ?_
  · refine ST.forIn_list (fun _ s => s = s₁) fun g hg _ => ?_
    have hg' : g ∈ s₁.active := List.mem_reverse.mp ((List.dropWhile_sublist _).subset hg)
    obtain ⟨fn, hfn⟩ : ∃ fn, m.funcs[g]? = some fn :=
      ⟨_, Array.getElem?_eq_getElem (hs₀.ok.active g hg')⟩
    rw [Module.func?_eq hfn, pure_bind]
    split
    · exact ST.ub_bind _
    · exact ST.pure _ fun _ h => h
  · subst hs
    refine ⟨{ globals := hs₀.ok.globals, funcs := hs₀.ok.funcs, decls := hs₀.ok.decls,
               blocks := hs₀.ok.blocks, active := fun g hg => ?_, handlers := hs₀.ok.handlers },
      hs₀.frames⟩
    simp only [St.active_setActive, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact hf
    · exact hs₀.ok.active g hg

theorem ST.pushAct (a : FnAttrs) : ST (Inv m n) (IR.pushAct a) (fun _ s => Inv m n s) := by
  unfold IR.pushAct
  split
  · exact ST.unsupported_bind _
  · refine ST.actMark.bind fun _ => ?_
    exact ST.modify fun s hs => hs.setActs _

/-! ## The module's attributes -/

/-- The parameter attributes of a declaration fit its parameter types. -/
theorem Decl.derefOnPtrs_param {dc : Decl} (h : dc.derefOnPtrs = true) {i : Nat} {a : ParamAttrs}
    {t : Ty} (ha : dc.paramAttrs[i]? = some a) (ht : dc.ty.params[i]? = some t) :
    a.derefOnPtr t = true := by
  simp only [LLVM2Lean.IR.Decl.derefOnPtrs, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 (a, t) (List.mem_iff_getElem?.mpr ⟨i, by simp [List.getElem?_zip_eq_some, ha, ht]⟩)

theorem Decl.derefOnPtrs_ret {dc : Decl} (h : dc.derefOnPtrs = true) :
    dc.retAttrs.derefOnPtr dc.ty.ret = true := by
  simp only [LLVM2Lean.IR.Decl.derefOnPtrs, Bool.and_eq_true] at h; exact h.2

/-- An attribute that is not there constrains nothing. -/
theorem ParamAttrs.derefOnPtr_default (t : Ty) : ({} : ParamAttrs).derefOnPtr t = true := rfl

theorem _root_.LLVM2Lean.IR.ListRel.getElem?_fwd {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel R as bs) : ∀ {i : Nat} {a : α}, as[i]? = some a → ∃ b, bs[i]? = some b ∧ R a b := by
  induction h with
  | nil => intro i a h; simp at h
  | cons hab _ ih =>
    intro i a h
    cases i with
    | zero => simp at h; subst h; exact ⟨_, rfl, hab⟩
    | succ i => exact ih (by simpa using h)

theorem _root_.LLVM2Lean.IR.ListRel.getElem?_rev {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel R as bs) : ∀ {i : Nat} {b : β}, bs[i]? = some b → ∃ a, as[i]? = some a ∧ R a b := by
  induction h with
  | nil => intro i b h; simp at h
  | cons hab _ ih =>
    intro i b h
    cases i with
    | zero => simp at h; subst h; exact ⟨_, rfl, hab⟩
    | succ i => exact ih (by simpa using h)

/-! ## Signed `getelementptr` indices (`Sound/Gaps.lean`) -/

theorem Inst.gepSigned_opds {i : Inst} (h : i.gepSigned = true) :
    ∀ p ∈ i.opdTys, p.1.gepSigned = true := by
  simp only [LLVM2Lean.IR.Inst.gepSigned, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1

theorem Term.gepSigned_opds {t : Term} (h : t.gepSigned = true) (ret : Ty) :
    ∀ p ∈ t.opdTys ret, p.1.gepSigned = true := by
  simp only [LLVM2Lean.IR.Term.gepSigned, Bool.and_eq_true, List.all_eq_true] at h
  intro p hp
  have : (t.opdTys ret).map (·.1) = (t.opdTys .void).map (·.1) := by
    cases t with
    | ret v => cases v <;> simp [Term.opdTys]
    | _ => simp [Term.opdTys]
  have hp' : p.1 ∈ (t.opdTys .void).map (·.1) := this ▸ List.mem_map_of_mem hp
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp'
  rw [← hqe]; exact h.1 q hq

theorem Term.gepSigned_jump {t : Term} (h : t.gepSigned = true) {Γ : Ctx} {e : Edge}
    (he : e ∈ t.edges Γ) : ∀ o ∈ e.jump.args, o.gepSigned = true := by
  simp only [LLVM2Lean.IR.Term.gepSigned, Bool.and_eq_true, List.all_eq_true] at h
  have : (t.edges Γ).map (·.jump) = (t.edges #[]).map (·.jump) := by
    cases t <;> simp [Term.edges]
  have he' : e.jump ∈ (t.edges #[]).map (·.jump) := this ▸ List.mem_map_of_mem he
  obtain ⟨e', he', hee⟩ := List.mem_map.mp he'
  intro o ho
  rw [← hee] at ho
  exact h.2 e' he' o ho

/-! ## `initFn` and `init` -/

variable {cfg : SemCfg}

/-- The parameter attribute of position `i` of a call with `k` arguments, as `initFn` pairs
them: the declared one, or none. -/
theorem attrAt_derefOnPtr {fn : Func} (hdecl : fn.toDecl.derefOnPtrs = true) {k i : Nat}
    {a : ParamAttrs} {t : Ty} (ha : (fn.paramAttrs ++ List.replicate k ({} : ParamAttrs))[i]? = some a)
    (ht : fn.ty.params[i]? = some t) : a.derefOnPtr t = true := by
  rw [List.getElem?_append] at ha
  split at ha
  · exact Decl.derefOnPtrs_param hdecl ha ht
  · rw [List.getElem?_replicate] at ha
    split at ha
    · cases ha; rfl
    · cases ha

/-- The arguments checked against the callee's parameter attributes keep their types. -/
theorem ST.checkParams (hm : m.wf = .ok ()) {f : FnId} {fn : Func}
    (hf : m.funcs[f]? = some fn) {args : List Val} (hargs : Val.haveTys args fn.ty.params = true)
    {k : Nat} (hk : args.length ≤ k) :
    ST (Inv m n) ((args.zip (fn.paramAttrs ++ List.replicate k ({} : ParamAttrs))).mapM
        fun (p : Val × ParamAttrs) => IR.checkAttrs "parameter" p.2.forEntry p.1)
      (fun args' s => Val.haveTys args' fn.ty.params = true ∧ Inv m n s) := by
  have hdecl := (derefOnPtrs_func hm hf).1
  rw [Typing.haveTys_iff] at hargs
  obtain ⟨hl, hty⟩ := hargs
  refine (ST.mapM_list (Inv m n) (fun (p : Val × ParamAttrs) v' => SameTy p.1 v')
    fun p hp => ?_).post fun args' s ⟨hrel, hs⟩ => ⟨?_, hs⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    rw [List.getElem?_zip_eq_some] at hi
    obtain ⟨h1, h2⟩ := hi
    obtain ⟨t, ht⟩ : ∃ t, fn.ty.params[i]? = some t := by
      have := (List.getElem?_eq_some_iff.mp h1).1
      exact ⟨_, List.getElem?_eq_getElem (hl ▸ this)⟩
    have hd' : p.2.derefOnPtr t = true := attrAt_derefOnPtr hdecl h2 ht
    exact ST.checkAttrs (a := p.2.forEntry) hd' (hty i _ t h1 ht)
  · rw [Typing.haveTys_iff]
    have hzl : (args.zip (fn.paramAttrs ++ List.replicate k ({} : ParamAttrs))).length =
        args.length := by simp <;> omega
    refine ⟨by rw [← hrel.length_eq, hzl, hl], fun i v' t hv' ht => ?_⟩
    obtain ⟨⟨v, a⟩, hp, hpv⟩ := hrel.getElem?_rev hv'
    rw [List.getElem?_zip_eq_some] at hp
    exact hpv t (hty i v t hp.1 ht)

theorem ST.pushFrameB (cfg : SemCfg) (f : FnId) :
    ST (Inv m n) (IR.memWrite (·.pushFrameB cfg f)) (fun _ s => Inv m (n + 1) s) :=
  ST.memWrite_inv (fun _ _ => Mem.pushFrameB_noIll _ _) fun s _ hs h => by
    rw [Mem.pushFrameB_frames h, hs.frames]

theorem ST.initFn (hm : m.wf = .ok ()) {f : FnId} {fn : Func}
    (hf : m.funcs[f]? = some fn) {args : List Val} (hargs : Val.haveTys args fn.ty.params = true)
    (site : FnAttrs) :
    ST (Inv m n) (IR.initFn cfg m f args site)
      (fun fr s => fr.fn = f ∧ fr.Placed fn ∧ Inv m (n + 1) s) := by
  unfold IR.initFn
  rw [Module.func?_eq hf, pure_bind]
  have hlen := Typing.haveTys_length hargs
  simp only [hlen, ↓reduceIte]
  refine (ST.checkParams hm hf hargs (by omega)).bind fun args' => ?_
  refine ST.pure_pre fun hargs' => ?_
  refine (ST.enterActive (Array.getElem?_eq_some_iff.mp hf).1).bind fun _ => ?_
  refine (ST.pushAct _).bind fun _ => ?_
  refine (ST.bindRoots cfg _ _ _).bind fun args'' => ?_
  refine ST.pure_pre fun hrel => ?_
  have hargs'' := SameTy.haveTys hrel hargs'
  refine (ST.pushFrameB _ f).bind fun _ => ST.pure _ fun s hs => ⟨rfl, ?_, hs⟩
  obtain ⟨b, hb, -, -, he⟩ := entry_typed hm hf
  refine ⟨b, hb, Nat.zero_le _, ?_⟩
  have := he args'' hargs''
  simpa [Env.jump] using this

/-- The call's note of a variadic definition's extra arguments, taken (`vaTakeCall`): the
activations only. -/
theorem ST.vaTakeCall :
    ST (Inv m n) (IR.vaTakeCall : M (Option (List (Ty × Option (Nat × Nat)))))
      (fun _ s => Inv m n s) := by
  unfold IR.vaTakeCall
  refine ST.get.bind fun s₁ => ?_
  refine ST.intro fun s₀ ⟨h₁, hs₀⟩ => ?_
  subst h₁
  split
  · exact (ST.modify (Q := fun _ s => Inv m n s) fun s hs => hs ▸ ⟨hs₀.ok.setActs _,
      hs₀.frames⟩).bind fun _ => ST.pure _ fun _ h => h
  · exact ST.pure _ fun _ h => h ▸ hs₀

/-- A variadic definition's layout (`vaPrep`): reads of the `byval` copies, `unsupported`, no
illFormed. -/
theorem ST.vaPrep {fn : Func} {args : List Val} {ins : List (Ty × Option (Nat × Nat))} :
    ST (Inv m n) (IR.vaPrep fn args ins : M VaPrep) (fun _ s => Inv m n s) := by
  unfold IR.vaPrep
  simp only [access_mem, memAccess_byvalBytes]
  try dsimp only
  repeat' (first
    | with_reducible exact ST.unsupported_bind _
    | with_reducible exact ST.unsupported _
    | with_reducible refine (ST.mapM_list (fun s => Inv m n s) (fun _ _ => True)
        fun x _ => ?_).bind fun _ => ?_
    | with_reducible refine (ST.memRead_inv (R := fun _ => True)
        (fun _ _ => Mem.byvalBytes_noIll _ _ _) fun _ _ _ _ => trivial).bind fun bs => ?_
    | with_reducible exact ST.pure _ fun _ h => h
    | with_reducible exact ST.pure _ fun _ h => ⟨trivial, h⟩
    | with_reducible exact ST.pure _ fun _ h => ⟨trivial, h.2⟩
    | with_reducible exact ST.pure _ fun _ h => h.2
    | split
    | dsimp only)

/-- **Entering a variadic definition** (`vaInit`): the note taken, the layout prepared, the fixed
arguments entered (`ST.initFn`), the layout recorded on the activation. -/
theorem ST.vaInit (hm : m.wf = .ok ()) {f : FnId} {fn : Func}
    (hf : m.funcs[f]? = some fn) {args : List Val}
    (hargs : Val.haveTys (args.take fn.ty.params.length) fn.ty.params = true) (site : FnAttrs) :
    ST (Inv m n) (IR.vaInit cfg m f args site)
      (fun fr s => fr.fn = f ∧ fr.Placed fn ∧ Inv m (n + 1) s) := by
  unfold IR.vaInit
  rw [Module.func?_eq hf, pure_bind]
  refine ST.vaTakeCall.bind fun x => ?_
  split
  all_goals first
    | refine ST.vaPrep.bind fun pr => ?_
    | simp only [pure_bind]
  all_goals
    refine (ST.initFn hm hf hargs site).bind fun fr => ?_
    refine ST.intro fun s₀ ⟨h1, h2, hs₀⟩ => ?_
    exact (ST.modify (Q := fun _ s => fr.fn = f ∧ fr.Placed fn ∧ Inv m (n + 1) s)
      fun s hs => hs ▸ ⟨h1, h2, hs₀.ok.setActs _, hs₀.frames⟩).bind fun _ =>
      ST.pure _ fun _ h => h

/-- **`init` sets up an invariant frame** (`FrameSteps.init`). -/
theorem ST.init (hm : m.wf = .ok ()) (g : Nat) (c : CallTarget) :
    ST (Pre m g c) (IR.init cfg m c) (FrameOk m g c) := by
  unfold IR.init
  split
  · rename_i f hc
    refine ST.intro fun s₀ ⟨hs₀, hargs⟩ => ?_
    simp only [CallTarget.ArgsOk, hc] at hargs
    obtain ⟨fn, hf, hargs, hlen⟩ := hargs
    rw [Module.func?_eq hf, pure_bind]
    dsimp only
    split
    · exact ST.unsupported_bind _
    simp only [pure_bind]
    split
    · refine ((ST.vaInit hm hf hargs c.site).pre fun s h => h ▸ hs₀).bind fun fr => ?_
      exact ST.pure _ fun s ⟨h1, h2, h3⟩ => ⟨by rw [hc, h1], ⟨fn, h1 ▸ hf, h2⟩, h3⟩
    · rename_i hva
      have hl : c.args.length = fn.ty.params.length := by
        rcases hlen with h | h
        · exact absurd h hva
        · exact h
      rw [← hl, List.take_length] at hargs
      refine ((ST.initFn hm hf hargs c.site).pre fun s h => h ▸ hs₀).bind fun fr => ?_
      exact ST.pure _ fun s ⟨h1, h2, h3⟩ => ⟨by rw [hc, h1], ⟨fn, h1 ▸ hf, h2⟩, h3⟩
  · rename_i d hc
    refine ST.intro fun s₀ ⟨hs₀, hargs⟩ => ?_
    simp only [CallTarget.ArgsOk, hc] at hargs
    obtain ⟨dc, hdc, h1, h2, h3⟩ := hargs
    rw [Module.decl?_eq hdc, pure_bind]
    exact ST.pure _ fun s h => ⟨⟨hc, Or.inl rfl, dc, hdc, h1, h2, h3⟩, h ▸ hs₀⟩
  · exact ST.ub _

end LLVM2Lean.IR.Sound
