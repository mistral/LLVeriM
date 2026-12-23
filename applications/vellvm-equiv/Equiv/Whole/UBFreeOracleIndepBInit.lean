import Equiv.Whole.UBFreeOracleIndepBMemOps

/-!
# Oracle independence (B), M3 share C: frame entry

Proof of `init_self : InitStmt` in `UBFreeOracleIndepBShares`. Entering a call target whose arguments
avoid the argv blocks `A` is blind to the layout under `MemJ A`, and the frame it makes avoids `A`:

* a defined function (`initFn`): its lookups and checks are pure; the parameter checks
  (`checkAttrs` at F4's default attributes, `funcL4`) read only whether a pointer has an address,
  which renaming keeps (`addr?_isSome_ren`), and return the pointer or poison; `enterActive` and
  `pushAct` touch the active stack and read the block count (`AddrRen.size`); `bindRoots` adds
  tags to pointers, keeping their blocks (`rootArgs_avoid`); the frame push is the `WriteBlind`
  push half of share H's `frameLeaf : FrameLeafStmt` (`UBFreeOracleIndepBMemOps`). An F4
  definition is not variadic (`sigL3?`), so `vaInit` is not reached.
* an external declaration: a lookup, and its frame carries the call's arguments.
* a block address: UB.
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
set_option autoImplicit false

/-- Renaming keeps whether a pointer has an address. -/
theorem addr?_isSome_ren {m m' : Mem} (h : AddrRen m m') (p : PPtr) :
    (p.addr? m).isSome = (p.addr? m').isSome := by
  cases p with
  | val q =>
    have hb := h.meta?_blind q.blk
    simp only [PPtr.addr?_val, Mem.addrOf, Option.isSome_map]
    cases h1 : m.meta? q.blk <;> cases h2 : m'.meta? q.blk <;> rw [h1, h2] at hb <;> simp_all
  | _ => rfl

/-! ## `SelfA` combinators -/

section Kit
variable {A : List BlockId}

theorem SelfA.toR {α : Type} {P : α → Prop} {x : M α} (h : SelfA A P x) : SelfR (MemJ A) x :=
  RSI.mono h fun _ _ h => h.1

theorem SelfA.pure' {α : Type} {P : α → Prop} {a : α} (h : P a) : SelfA A P (Pure.pure a : M α) :=
  RSI.pure ⟨rfl, h⟩

theorem SelfA.bind' {α β : Type} {P : α → Prop} {Q : β → Prop} {x : M α} {f : α → M β}
    (hx : SelfA A P x) (hf : ∀ a, P a → SelfA A Q (f a)) : SelfA A Q (x >>= f) :=
  RSI.bind hx fun a _ h => h.1 ▸ hf a h.2

theorem SelfA.bindR {α β : Type} {Q : β → Prop} {x : M α} {f : α → M β}
    (hx : SelfR (MemJ A) x) (hf : ∀ a, SelfA A Q (f a)) : SelfA A Q (x >>= f) :=
  RSI.bind hx fun a _ h => h ▸ hf a

theorem SelfA.throw_bind {α β : Type} {Q : β → Prop} (e : Outcome) {f : α → M β} :
    SelfA A Q ((throw e : M α) >>= f) :=
  RSI.bind (RSI.throw (Rv := fun (_ _ : α) => False) e) fun _ _ h => h.elim

theorem SelfA.ofR {α : Type} {P : α → Prop} {x : M α} (h : SelfR (MemJ A) x) (hP : ∀ a, P a) :
    SelfA A P x :=
  RSI.mono h fun a _ h => ⟨h, hP a⟩

/-- A blind memory read, with a postcondition on every value it can return. -/
theorem SelfA.memRead' {α : Type} {P : α → Prop} {f : Mem → Except Outcome α}
    (h : ReadBlind (MemJ A) f) (hP : ∀ mm a, f mm = .ok a → P a) : SelfA A P (memRead f : M α) := by
  intro o o' s s' l r t _ hI hI' hs hx
  rw [run_memRead] at hx; cases hx
  refine .inr (.inr ⟨_, _, run_memRead _ _ _, ?_, hs, hI, hI'⟩)
  have hR := h _ _ hs.mem hI hI'
  cases h1 : f s.mem <;> cases h2 : f s'.mem <;> rw [h1, h2] at hR
  · exact hR
  · exact hR.elim
  · exact hR.elim
  · exact ⟨hR, hP _ _ h1⟩

/-- A `get` whose continuation does not see addresses. -/
theorem SelfA.get_bind {α : Type} {P : α → Prop} {k : St → M α} (hk : ∀ s, k (St.blind s) = k s)
    (hk' : ∀ s, SelfA A P (k s)) : SelfA A P (get >>= k) := by
  have e : ∀ o s, (get >>= k : M α).run o s = (k s).run o s := fun o s => by
    rw [run_bind_ok (IR.run_get o s), T.prepend_nil]
  intro o o' s s' l r t he hI hI' hs hx
  rw [e] at hx
  have hks : k s' = k s := by rw [← hk s', ← hk s]; exact congrArg k hs.symm
  rw [e, hks]
  exact hk' s o o' s s' l r t he hI hI' hs hx

theorem SelfA.mapM' {α β : Type} {Pa : α → Prop} {Pb : β → Prop} {g : α → M β}
    (hg : ∀ a, Pa a → SelfA A Pb (g a)) :
    ∀ xs : List α, (∀ a ∈ xs, Pa a) → SelfA A (fun ys => ∀ b ∈ ys, Pb b) (xs.mapM g)
  | [], _ => SelfA.pure' (by simp)
  | a :: as, h => by
    rw [List.mapM_cons]
    refine SelfA.bind' (hg a (h a List.mem_cons_self)) fun b hb => ?_
    refine SelfA.bind' (SelfA.mapM' hg as fun x hx => h x (List.mem_cons_of_mem _ hx)) fun bs hbs => ?_
    exact SelfA.pure' fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hb
      · exact hbs y hy

/-- `mapM` with a postcondition per index, relating each result to its input. -/
theorem SelfA.mapMIdx {α β : Type} {Pa : α → Prop} {Q : α → β → Prop} {g : α → M β}
    (hg : ∀ a, Pa a → SelfA A (Q a) (g a)) :
    ∀ xs : List α, (∀ a ∈ xs, Pa a) →
      SelfA A (fun ys : List β => ∀ (i : Nat) (b : β), ys[i]? = some b →
        ∃ a, xs[i]? = some a ∧ Q a b) (xs.mapM g)
  | [], _ => SelfA.pure' (by simp)
  | a :: as, h => by
    rw [List.mapM_cons]
    refine SelfA.bind' (hg a (h a List.mem_cons_self)) fun b hb => ?_
    refine SelfA.bind' (SelfA.mapMIdx hg as fun x hx => h x (List.mem_cons_of_mem _ hx))
      fun bs hbs => ?_
    refine SelfA.pure' fun i c hc => ?_
    cases i with
    | zero => cases hc; exact ⟨a, rfl, hb⟩
    | succ i => exact hbs i c hc

end Kit

section
variable [Who] {A : List BlockId}

/-! ## The leaves of `initFn` -/

omit [Who] in
theorem selfR_func? (m : Module) (f : FnId) : SelfR (MemJ A) (m.func? f : M Func) := by
  unfold Module.func?
  split
  · exact SelfR.pure' _
  · exact SelfR.throwIllFormed' _

omit [Who] in
theorem selfR_decl? (m : Module) (d : DeclId) : SelfR (MemJ A) (m.decl? d : M Decl) := by
  unfold Module.decl?
  split
  · exact SelfR.pure' _
  · exact SelfR.throwIllFormed' _

theorem selfR_actMark (nf : Bool) : SelfR (MemJ A) (LHeap.access ‹Who› (.actMark nf) : M Nat) := by
  have e : (LHeap.access ‹Who› (.actMark nf) : M Nat) = memRead (fun mm => .ok mm.blocks.size) := by
    apply SemM.ext; intro o s; rw [run_access_actMark, run_memRead]
  rw [e]
  exact SelfR.memRead' fun m m' h _ _ => by
    show m.blocks.size = m'.blocks.size
    exact h.size

theorem selfR_pushFrame (cfg : SemCfg) (f : Nat) :
    SelfR (MemJ A) (LHeap.access ‹Who› (.pushFrame cfg f) : M Unit) := by
  have e : (LHeap.access ‹Who› (.pushFrame cfg f) : M Unit) = memWrite (·.pushFrameB cfg f) := rfl
  rw [e]
  exact SelfR.memWrite' (frameLeaf A cfg f).1

theorem applyLeaf_empty_int' (n : Nat) (x : PVal n) :
    (ValMd.applyLeaf {} (.int n x) : M Val) = pure (.int n x) := by
  cases x <;> rfl

/-- `ValMd.applyLeaf {}` of a pointer: the pointer if it has an address, else poison. -/
theorem applyLeaf_empty_ptr (p : PPtr) :
    (ValMd.applyLeaf {} (.ptr p) : M Val) =
      memRead (fun mm => .ok (if (p.addr? mm).isSome then .ptr p else .ptr .poison)) := by
  rw [ValMd.applyLeaf_ptr_mem]
  apply SemM.ext; intro o s
  rw [run_memRead, run_bind_ok (run_getMem o s)]
  cases h : p.addr? s.mem <;> simp [run_pure]

theorem selfA_applyLeaf {v : Val} (hv : VAvoid A v) :
    SelfA A (VAvoid A) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact SelfA.pure' hv
  | ptr p =>
    rw [applyLeaf_empty_ptr]
    refine SelfA.memRead' (fun m m' h _ _ => ?_) fun mm a ha => ?_
    · show (if (p.addr? m).isSome then Val.ptr p else .ptr .poison) =
        (if (p.addr? m').isSome then Val.ptr p else .ptr .poison)
      rw [addr?_isSome_ren h p]
    · cases ha
      split
      · exact hv
      · exact .ptr _ (PAvoid.poison A)
  | _ => exact SelfA.pure' hv

theorem selfA_checkAttrs_empty {v : Val} (hv : VAvoid A v) :
    SelfA A (VAvoid A) (checkAttrs "parameter" {} v : M Val) := by
  have e : (checkAttrs "parameter" {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    cases hv with
    | vec _ hvs =>
      refine SelfA.bind' (SelfA.mapM' (fun a ha => selfA_applyLeaf ha) vs hvs) fun ws hws => ?_
      exact SelfA.pure' (.vec _ hws)
  | _ => exact selfA_applyLeaf hv

/-- `applyLeaf {}` is blind on any value (`addr?_isSome_ren`), and keeps avoidance. -/
theorem selfA_applyLeaf_wk (v : Val) :
    SelfA A (fun w => VAvoid A v → VAvoid A w) (ValMd.applyLeaf {} v : M Val) := by
  cases v with
  | int n x => rw [applyLeaf_empty_int']; exact SelfA.pure' id
  | ptr p =>
    rw [applyLeaf_empty_ptr]
    refine SelfA.memRead' (fun m m' h _ _ => ?_) fun mm a ha hv => ?_
    · show (if (p.addr? m).isSome then Val.ptr p else .ptr .poison) =
        (if (p.addr? m').isSome then Val.ptr p else .ptr .poison)
      rw [addr?_isSome_ren h p]
    · cases ha
      split
      · exact hv
      · exact .ptr _ (PAvoid.poison A)
  | _ => exact SelfA.pure' id

/-- `checkAttrs` at the default attributes is blind on any value (`@main`'s `argv` included), and
keeps avoidance. -/
theorem selfA_checkAttrs_empty_wk (v : Val) :
    SelfA A (fun w => VAvoid A v → VAvoid A w) (checkAttrs "parameter" {} v : M Val) := by
  have e : (checkAttrs "parameter" {} v : M Val) = ValMd.applyPoison {} v := by
    simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
    simp
  rw [e]
  cases v with
  | vec vs =>
    simp only [ValMd.applyPoison]
    refine SelfA.bind' (SelfA.mapMIdx (Pa := fun _ => True) (fun a _ => selfA_applyLeaf_wk a) vs
      fun _ _ => trivial) fun ws hws => SelfA.pure' fun hv => ?_
    cases hv with
    | vec _ hvs =>
      refine .vec _ fun b hb => ?_
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
      obtain ⟨a, ha, hab⟩ := hws i b hi
      exact hab (hvs a (List.mem_of_getElem? ha))
  | _ => exact selfA_applyLeaf_wk _

theorem selfR_enterActive (m : Module) (f : FnId) : SelfR (MemJ A) (enterActive m f : M Unit) := by
  unfold enterActive
  semwalk (disch := first | rfl | (intro s; rfl))
  all_goals exact selfR_func? m _

theorem selfR_pushAct (a : FnAttrs) : SelfR (MemJ A) (pushAct a : M Unit) := by
  unfold pushAct
  semwalk (disch := first | rfl | (intro s; rfl))
  all_goals exact selfR_actMark _

omit [Who] in
/-- `rootArgs` only adds tags to the pointers it roots: the blocks, and so the avoidance, stay. -/
theorem rootArgs_avoid (cfg : SemCfg) (kinds : Bool) (acts : List Act) (act : Nat) :
    ∀ (i : Nat) (pairs : List (Val × ParamAttrs)), (∀ x ∈ pairs, VAvoid A x.1) →
      ∀ v ∈ (rootArgs cfg kinds acts act i pairs).1, VAvoid A v
  | _, [], _ => by simp [rootArgs]
  | i, (v, a) :: rest, h => by
    have ih := rootArgs_avoid cfg kinds acts act (i + 1) rest
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hv : VAvoid A v := h _ List.mem_cons_self
    intro w hw
    unfold rootArgs at hw
    split at hw
    · split at hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · rename_i q _
          cases hv with
          | ptr _ hp =>
            exact .ptr _ (PAvoid.val (hp.1 q rfl))
        · exact ih w hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact hv
        · exact ih w hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact hv
      · exact ih w hw

omit [Who] in
/-- `rootArgs` per index: the result at `i` is the `i`-th argument, perhaps re-tagged, in the same
block (`@main`'s `argv` is carried along unchanged in avoidance terms). -/
theorem rootArgs_idx (cfg : SemCfg) (kinds : Bool) (acts : List Act) (act : Nat) :
    ∀ (j : Nat) (pairs : List (Val × ParamAttrs)) (i : Nat) (w : Val),
      (rootArgs cfg kinds acts act j pairs).1[i]? = some w →
        ∃ x : Val × ParamAttrs, pairs[i]? = some x ∧ (VAvoid A x.1 → VAvoid A w)
  | _, [], i, w, h => by simp [rootArgs] at h
  | j, (v, a) :: rest, i, w, h => by
    have ih := rootArgs_idx cfg kinds acts act (j + 1) rest
    have hd : ∀ (r : List Val), (v :: r)[i]? = some w → (∀ (k : Nat) (u : Val), r[k]? = some u →
        ∃ x : Val × ParamAttrs, rest[k]? = some x ∧ (VAvoid A x.1 → VAvoid A u)) →
        ∃ x : Val × ParamAttrs, ((v, a) :: rest)[i]? = some x ∧ (VAvoid A x.1 → VAvoid A w) := by
      intro r hr hrest
      cases i with
      | zero => cases hr; exact ⟨_, rfl, id⟩
      | succ i => exact hrest i w hr
    unfold rootArgs at h
    split at h
    · split at h
      · cases i with
        | zero =>
          cases h
          rename_i q _
          refine ⟨_, rfl, fun hv => ?_⟩
          cases hv with
          | ptr _ hp => exact .ptr _ (PAvoid.val (hp.1 q rfl))
        | succ i => exact ih i w h
      · exact hd _ h ih
    · exact hd _ h ih

theorem selfA_bindRoots_idx (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) :
    SelfA A (fun r : List Val => ∀ (i : Nat) (w : Val), r[i]? = some w →
        ∃ v, args[i]? = some v ∧ (VAvoid A v → VAvoid A w))
      (bindRoots cfg eff ps args : M (List Val)) := by
  have hid : ∀ (i : Nat) (w : Val), args[i]? = some w →
      ∃ v, args[i]? = some v ∧ (VAvoid A v → VAvoid A w) :=
    fun i w h => ⟨w, h, id⟩
  unfold bindRoots
  dsimp only
  split
  · refine SelfA.get_bind (fun s => rfl) fun s => ?_
    -- LLVM2Lean `IR/Sem/Frame.lean`: a second check, at the `errno`-aware kinds
    split
    · split
      · refine SelfA.bindR (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => ?_
        refine SelfA.pure' fun i w hw => ?_
        obtain ⟨x, hx, hxw⟩ := rootArgs_idx cfg _ _ _ 0 _ i w hw
        obtain ⟨h1, _⟩ := List.getElem?_zip_eq_some.mp hx
        exact ⟨x.1, h1, hxw⟩
      · exact SelfA.pure' hid
    · exact SelfA.pure' hid
  · exact SelfA.pure' hid

theorem selfA_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) {args : List Val}
    (hargs : ∀ v ∈ args, VAvoid A v) :
    SelfA A (fun r => ∀ v ∈ r, VAvoid A v) (bindRoots cfg eff ps args : M (List Val)) := by
  unfold bindRoots
  dsimp only
  split
  · refine SelfA.get_bind (fun s => rfl) fun s => ?_
    -- LLVM2Lean `IR/Sem/Frame.lean`: a second check, at the `errno`-aware kinds
    split
    · split
      · refine SelfA.bindR (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => ?_
        refine SelfA.pure' (rootArgs_avoid cfg _ _ _ 0 _ fun x hx => ?_)
        exact hargs _ (List.of_mem_zip hx).1
      · exact SelfA.pure' hargs
    · exact SelfA.pure' hargs
  · exact SelfA.pure' hargs

/-! ## `initFn` and `init` -/

/-- `initFn` of an F4 definition, from arguments that avoid `A` but for `@main`'s `argv`: the
parameter checks and roots act per argument and keep its block, so the frame's registers satisfy
`EnvAvoidL`. -/
theorem selfA_initFn (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (site : FnAttrs)
    (hf : m.funcs[f]? = some fn) (hpa : ∀ x ∈ fn.paramAttrs, x = {}) {args : List Val}
    (hargs : ∀ i v, args[i]? = some v → VAvoid A v ∨ ArgvL fn i) :
    SelfA A (fun fr => CFAvoid m A (.fn fr)) (initFn cfg m f args site : M FnFrame) := by
  unfold initFn
  simp only [func?_of hf, pure_bind]
  split
  · refine SelfA.bind' (SelfA.mapMIdx (Q := fun x w => VAvoid A x.1 → VAvoid A w)
      (Pa := fun x : Val × ParamAttrs => x.2 = {}) (fun x hx => ?_) _
      fun x hx => ?_) fun args1 h1 => ?_
    · obtain ⟨v, a⟩ := x
      cases hx
      exact selfA_checkAttrs_empty_wk v
    · obtain ⟨_, h2⟩ := List.of_mem_zip hx
      rcases List.mem_append.mp h2 with h2 | h2
      · exact hpa _ h2
      · exact (List.eq_of_mem_replicate h2)
    · refine SelfA.bindR (selfR_enterActive m f) fun _ => ?_
      refine SelfA.bindR (selfR_pushAct _) fun _ => ?_
      refine SelfA.bind' (selfA_bindRoots_idx cfg _ _ args1) fun args2 h2 => ?_
      refine SelfA.bindR (selfR_pushFrame cfg f) fun _ => ?_
      refine SelfA.pure' ⟨fun fn' hfn' k w hw => ?_, (by simp),
        FrameF4.of_default _ (fun _ _ h => by cases h) rfl rfl rfl rfl⟩
      have e : fn' = fn := Option.some.inj (hfn'.symm.trans hf)
      subst e
      simp only [Env.getElem?_jump, Array.size_empty, Nat.min_self, Nat.lt_irrefl, ite_false,
        Nat.sub_zero] at hw
      obtain ⟨u, hu, huw⟩ := h2 k w hw
      obtain ⟨x, hx, hxu⟩ := h1 k u hu
      obtain ⟨hx1, _⟩ := List.getElem?_zip_eq_some.mp hx
      rcases hargs k x.1 hx1 with h | h
      · exact .inl (huw (hxu h))
      · exact .inr h
  · exact SelfA.throw_bind _

omit [Who] in
/-- An F4 definition is not variadic (`sigL3?`: `@main` at `mainSigL`, the others `!varargs`). -/
theorem varargs_of_InF4L {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    fn.ty.varargs = false := by
  have h := hm.2
  simp only [Equiv.Corr.sigL4?, Equiv.Corr.sigL3?, Bool.and_eq_true,
    Array.all_eq_true_iff_forall_mem] at h
  have h2 := h.2 fn hfn
  split at h2
  · simp only [Equiv.Corr.mainSigL, decide_eq_true_eq] at h2
    rcases h2 with h2 | h2 <;> rw [h2]
  · simp only [Bool.not_eq_true', Bool.and_eq_true] at h2
    exact h2.1.1

omit [Who] in
/-- F4's definitions have default parameter attributes (`funcL4`). -/
theorem paramAttrs_of_InF4L {m : Module} (hm : Equiv.Corr.InF4L m) {fn : Func} (hfn : fn ∈ m.funcs) :
    ∀ x ∈ fn.paramAttrs, x = {} := by
  have h := hm.1
  simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  have h2 := h.2 fn hfn
  simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
  exact h2.1.1.2

/-- **Share C: `init` is blind, and its frame avoids `A`.** -/
theorem init_self : InitStmt := by
  intro cfg m A hm _ c hc
  obtain ⟨code, args, argTys, site⟩ := c
  obtain ⟨hc, hcd⟩ := hc
  cases code with
  | fn f =>
    unfold IR.init
    dsimp only
    cases hf : m.funcs[f]? with
    | none =>
      simp only [Module.func?, hf]
      exact SelfA.throw_bind _
    | some fn =>
      have hfn : fn ∈ m.funcs := Array.mem_of_getElem? hf
      simp only [func?_of hf, pure_bind, varargs_of_InF4L hm hfn, Bool.false_eq_true, ite_false]
      have hargs : ∀ i v, args[i]? = some v → VAvoid A v ∨ ArgvL fn i := fun i v hv => by
        rcases hc i v hv with h | ⟨f', fn', hc', hf', ha⟩
        · exact .inl h
        · cases hc'
          rw [hf] at hf'
          cases hf'
          exact .inr ha
      have hI : SelfA A (CFAvoid m A) (do
          let fr ← initFn cfg m f args site
          pure (CallFrame.fn fr) : M CallFrame) :=
        SelfA.bind' (selfA_initFn cfg m f fn site hf (paramAttrs_of_InF4L hm hfn) hargs)
          fun fr h => SelfA.pure' h
      split
      · exact SelfA.throw_bind _
      · exact hI
  | decl d =>
    unfold IR.init
    dsimp only
    have hav : ∀ v ∈ args, VAvoid A v := fun v hv => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      rcases hc i v hi with h | ⟨_, _, hc', _⟩
      · exact h
      · cases hc'
    exact SelfA.bindR (selfR_decl? m d) fun dc => SelfA.pure' (P := CFAvoid m A)
      ⟨hav, (fun _ h => by cases h), fun _ => hcd d rfl⟩
  | block _ _ =>
    unfold IR.init
    exact RSI.throw _

end

end Equiv.Whole.UBFreeOracleIndepB
