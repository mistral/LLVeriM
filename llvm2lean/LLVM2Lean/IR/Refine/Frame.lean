import LLVM2Lean.IR.Refine.Inst
import LLVM2Lean.IR.Spec.Call

/-!
# Refinement of calls, functions and blocks (docs: refinement, "Refinement between LLVM programs")

Instruction-level refinement lifts to blocks, functions and `Module.call` through the generic
congruences of `FVM/Core/Choice/Congruence.lean`:

* **`Module.call_refines`** (the main theorem): if the target module's frames refine the source's,
  in the per-frame sense of `FrameRefinedBy` (set-up, one call-free step, resumption, each refining for
  related inputs, the source's relocatable), then `Module.call` refines, for any state relation
  `Rs` (`StRel j` for the LLVM memory relation, `IntEqv` for behaviour inclusion). This is
  `refines_callBig` on `sem`: calls and (mutual) recursion are handled by the machine.
* **`Module.call_fn_refines`**: function-body replacement through the block view
  (`Module.call_fn`): related entries and block bodies refining in lock-step at **block**
  granularity (`refines_iter` over `runBM`) give a refining call. A block may run a different
  number of instructions on each side (an instruction folded or removed), which the frame-level
  `FrameRefinedBy`, lock-step per instruction, cannot express.
* **`refines_blockStep_lift_bind`**: an instruction (an `M` step lifted into a block) followed by
  related continuations: the instruction-to-block step.
-/

open Lean.Order

namespace LLVM2Lean.IR

open LLVM2Lean FVM FVM.SemM

section
variable {w : Who}

/-- **The main theorem: module refinement.** Per-frame refinement of the target's frame semantics
(`FrameRefinedBy`) gives refinement of every call related by `RC`. -/
theorem Module.call_refines {cfg cfg' : SemCfg} {ms mt : Module} {U : Outcome → Prop}
    {Rs : St → St → Prop} {RC : CallTarget → CallTarget → Prop}
    {RF : CallFrame → CallFrame → Prop} {Rv : Ret → Ret → Prop}
    (h : FrameRefinedBy RC RF Rv U Rs (sem cfg ms) (sem cfg' mt)) {c c' : CallTarget} (hc : RC c c') :
    RefinedBy U Rv Rs (Module.call cfg ms c) (Module.call cfg' mt c') :=
  refines_callBig h c c' hc

/-- A call of a module whose frame steps are relocatable is relocatable. -/
theorem Module.reloc_call {cfg : SemCfg} {m : Module} (hi : ∀ c, Reloc ((sem cfg m).init c))
    (hf : ∀ f, Reloc ((sem cfg m).fstep f)) (hr : ∀ f r, Reloc ((sem cfg m).resume f r))
    (c : CallTarget) : Reloc (Module.call cfg m c) :=
  reloc_callBig hi hf hr c

/-- **Function-body replacement** (block view): entries related by `RJ` at block 0, and block
bodies that refine in lock-step at block granularity, give a refining call of `f`. The callee
meanings inside the bodies are the modules' own `Module.call`; for call-free bodies they are
never used. -/
theorem Module.call_fn_refines {cfg : SemCfg} {ms mt : Module} {f : FnId} {fs ft : Func}
    (hfs : ms.funcs[f]? = some fs) (hft : mt.funcs[f]? = some ft) {args args' : List Val}
    {tys : List Ty} {site : FnAttrs} {U : Outcome → Prop} {Rs : St → St → Prop}
    {Rv : Ret → Ret → Prop} {RJ : Label × Env → Label × Env → Prop}
    (henter : RefinedBy U (fun ρ ρ' => RJ (0, ρ) (0, ρ')) Rs (enterFn cfg ms f args site)
      (enterFn cfg mt f args' site))
    (hblk : ∀ x y, RJ x y → RefinedBy U (SumRel RJ Rv) Rs
      (blockStep (fnBody cfg ms (Module.call cfg ms) f fs x))
      (blockStep (fnBody cfg mt (Module.call cfg mt) f ft y)))
    (hre : Reloc (enterFn cfg ms f args site))
    (hrb : ∀ x, Reloc (blockStep (fnBody cfg ms (Module.call cfg ms) f fs x))) :
    RefinedBy U Rv Rs (Module.call cfg ms ⟨.fn f, args, tys, site⟩)
      (Module.call cfg mt ⟨.fn f, args', tys, site⟩) := by
  rw [Module.call_fn cfg ms hfs, Module.call_fn cfg mt hft]
  exact refines_bind hre (fun ρ => reloc_iter hrb (0, ρ)) henter
    (fun ρ ρ' h => refines_iter hrb hblk (0, ρ) (0, ρ') h)

/-- **An instruction lifted into a block**: a refining `M` step followed by block continuations
that refine for related results. -/
theorem refines_blockStep_lift_bind {α β R R' : Type} {U : Outcome → Prop} {Rs : St → St → Prop}
    {Rv : α → β → Prop} {Rw : (Label × Env) ⊕ R → (Label × Env) ⊕ R' → Prop}
    {x : M α} {y : M β} {f : α → BMl R} {g : β → BMl R'}
    (hx : Reloc x) (hf : ∀ a, Reloc (blockStep (f a))) (h : RefinedBy U Rv Rs x y)
    (hk : ∀ a b, Rv a b → RefinedBy U Rw Rs (blockStep (f a)) (blockStep (g b))) :
    RefinedBy U Rw Rs (blockStep (liftM x >>= f : BMl R)) (blockStep (liftM y >>= g : BMl R')) := by
  rw [blockStep_lift_bind, blockStep_lift_bind]
  exact refines_bind hx hf h hk

end

/-! ## Function bodies replaced, headers kept -/

section
variable [Who]

/-- Two modules whose functions have the same headers (`Decl`: name, type, attributes): they may
differ in function bodies only, as far as entering a function is concerned. -/
structure Module.SameHeaders (ms mt : Module) : Prop where
  size : ms.funcs.size = mt.funcs.size
  hdr : ∀ g (hs : g < ms.funcs.size) (ht : g < mt.funcs.size), ms.funcs[g].toDecl = mt.funcs[g].toDecl

end

section
variable {w : Who}

/-- A function lookup followed by a use of its header only is the same in both modules. -/
theorem Module.SameHeaders.func?_bind {ms mt : Module} (h : ms.SameHeaders mt) {α : Type}
    {k : Func → M α} (hk : ∀ fn fn', fn.toDecl = fn'.toDecl → k fn = k fn') (g : FnId) :
    (ms.func? g >>= k) = (mt.func? g >>= k) := by
  unfold Module.func?
  by_cases hg : g < ms.funcs.size
  · have hg' : g < mt.funcs.size := h.size ▸ hg
    rw [Array.getElem?_eq_getElem hg, Array.getElem?_eq_getElem hg', pure_bind, pure_bind]
    exact hk _ _ (h.hdr g hg hg')
  · have hg' : ¬ g < mt.funcs.size := h.size ▸ hg
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt hg), Array.getElem?_eq_none (Nat.le_of_not_lt hg')]

/-- The `norecurse` stack check reads function headers only. -/
theorem Module.SameHeaders.enterActive_eq {ms mt : Module} (h : ms.SameHeaders mt) (f : FnId) :
    enterActive ms f = enterActive mt f := by
  unfold enterActive
  congr 1; funext s
  congr 1
  congr 1; funext g r
  exact h.func?_bind (fun fn fn' e => by
    have ha : fn.attrs = fn'.attrs := congrArg Decl.attrs e
    have hn : fn.name = fn'.name := congrArg Decl.name e
    simp only [ha, hn]) g

theorem reloc_func? (m : Module) (g : FnId) : Reloc (m.func? g) := by
  unfold Module.func?; split
  · exact reloc_pure _
  · exact reloc_throw _

theorem reloc_enterActive (m : Module) (f : FnId) : Reloc (enterActive m f) := by
  unfold enterActive
  refine reloc_get_bind (fun _ _ => rfl) fun s => reloc_bind (reloc_forIn (fun g _ => ?_) _ _)
    fun _ => reloc_modify fun _ _ => rfl
  refine reloc_bind (reloc_func? m g) fun fn => ?_
  split
  · exact reloc_bind (reloc_throw _) fun _ => reloc_pure _
  · exact reloc_pure _

theorem reloc_pushAct (a : FnAttrs) : Reloc (pushAct a) := by
  unfold pushAct
  split
  · exact reloc_bind (reloc_throw _) fun _ =>
      reloc_bind (reloc_access _) fun _ => reloc_modify fun _ _ => rfl
  · exact reloc_bind (reloc_access _) fun _ => reloc_modify fun _ _ => rfl

theorem reloc_checkFree (b : BlockId) (via : Option Ptr := none) (fam : Option Fam := none) :
    Reloc (checkFree b via fam) := by
  unfold checkFree
  refine reloc_get_bind (fun _ _ => rfl) fun s => ?_
  split
  · split
    · simp only [St.freeAgeUnknown_eq, Bool.false_eq_true, ↓reduceIte]
      exact reloc_pure _
    · split
      · exact reloc_throw _
      · exact reloc_throw _
  · exact reloc_pure _

theorem reloc_fnNofreeAfter {α : Type} (why : Option String) (v : α) :
    Reloc (fnNofreeAfter why v : M α) := by
  unfold fnNofreeAfter
  split
  · exact reloc_throw _
  · exact reloc_pure _

theorem reloc_freeGuard (dc : Decl) (pa : ParamAttrs) (p : PPtr) (fam : Option Fam)
    (size : Option Nat) (frees noreturn : Bool) :
    Reloc (Libc.freeGuard dc pa p fam size frees noreturn) := by
  unfold Libc.freeGuard
  repeat' (first
    | with_reducible exact reloc_pure _
    | with_reducible exact reloc_access _
    | with_reducible exact reloc_checkFree _ _ _
    | with_reducible exact reloc_throw _
    | (unfold ub; exact reloc_throw _)
    | (unfold unsupported; exact reloc_throw _)
    | with_reducible refine reloc_get_bind (fun _ _ => rfl) fun _ => ?_
    | with_reducible refine reloc_bind ?_ fun _ => ?_
    | split)

/-- The store into the `errno` object (`Libc.errnoStore`): it reads the object's address, then
may read an environment answer, has the live `noalias` shadows judge the store, and writes the
object. -/
theorem reloc_errnoStore (code : Option Nat) : Reloc (Libc.errnoStore code : M Unit) := by
  unfold Libc.errnoStore
  simp only [checkForeign_mem, pure_bind]
  refine reloc_get_bind (fun _ _ => rfl) fun s => ?_
  repeat' (first
    | with_reducible exact reloc_pure _
    | with_reducible exact reloc_access _
    | with_reducible exact reloc_choose _
    | with_reducible exact reloc_modify (fun _ _ => rfl)
    | (unfold ub; exact reloc_throw _)
    | with_reducible refine reloc_bind ?_ fun _ => ?_
    | split)

/-- `errno` set on a built-in's failure path (`Libc.errnoSet`): it reads the activations, then
stores into the `errno` object (`reloc_errnoStore`). -/
theorem reloc_errnoSet (e : EnvFrame) (dc : Decl) (failed : Bool) (code : Option Nat) :
    Reloc (Libc.errnoSet e dc failed code : M Unit) := by
  unfold Libc.errnoSet
  refine reloc_get_bind (fun _ _ => rfl) fun s => ?_
  repeat' (first
    | with_reducible exact reloc_errnoStore _
    | with_reducible exact reloc_pure _
    | with_reducible exact reloc_throw _
    | with_reducible exact reloc_access _
    | with_reducible exact reloc_choose _
    | (unfold ub; exact reloc_throw _)
    | with_reducible refine reloc_bind ?_ fun _ => ?_
    | split)

/-- `__errno_location` (`Libc.execErrno`) reads the state only. -/
theorem reloc_execErrno (args : List Val) : Reloc (Libc.execErrno args : M Libc.Res) := by
  unfold Libc.execErrno
  repeat' (first
    | with_reducible exact reloc_pure _
    | with_reducible exact reloc_throw _
    | (unfold unsupported; exact reloc_throw _)
    | (unfold throwIllFormed; exact reloc_throw _)
    | with_reducible refine reloc_get_bind (fun _ _ => rfl) fun _ => ?_
    | split)

/-- A call's copies' charge and its release run on the stack alone (`chargeCopies`,
`releaseCopies`). -/
theorem reloc_chargeCopies (cfg : SemCfg) (n : Nat) : Reloc (chargeCopies cfg n : M Unit) := by
  unfold chargeCopies
  simp only [stackWrite_charge]
  split
  · exact reloc_pure _
  · exact reloc_memWrite _

theorem reloc_releaseCopies (n : Nat) : Reloc (releaseCopies n : M Unit) := by
  unfold releaseCopies
  simp only [stackWrite_uncharge]
  split
  · exact reloc_pure _
  · exact reloc_memWrite _

/-- **A pointer resolved at its use** (`PPtr.resolveR`): a read of the records and activations,
which ignores the internal counter. -/
theorem reloc_resolveR (p : PPtr) (n al : Nat) (c : Bool) :
    Reloc (p.resolveR n al c : M (PPtr × Nat)) := by
  unfold PPtr.resolveR
  split
  · split
    · refine reloc_get_bind (fun _ _ => rfl) fun _ => ?_
      split
      · unfold ub; exact reloc_throw _
      · exact reloc_pure _
    · exact reloc_pure _
  all_goals exact reloc_pure _

theorem reloc_resolveP (p : PPtr) (n : Nat) (c : Bool) : Reloc (p.resolveP n c : M PPtr) := by
  unfold PPtr.resolveP
  exact reloc_bind (reloc_resolveR p n 1 c) fun _ => reloc_pure _

end

attribute [semwalk] reloc_func? reloc_enterActive reloc_pushAct reloc_checkFree reloc_freeGuard
  reloc_fnNofreeAfter
  reloc_chargeCopies reloc_releaseCopies reloc_errnoStore reloc_errnoSet reloc_execErrno
  reloc_resolveR
  reloc_resolveP

/-- `reloc`: close `Reloc x` for a program built from the primitives of this file by `bind`, `if`
and `match`. -/
macro "reloc" : tactic => `(tactic| repeat (first
  | with_reducible refine reloc_get_bind (fun _ _ => rfl) (fun _ => ?_)
  | with_reducible refine reloc_bind ?_ (fun _ => ?_)
  | with_reducible exact reloc_pure _
  | with_reducible exact reloc_throw _
  | with_reducible exact reloc_chooseInt
  | with_reducible exact reloc_getMem
  | with_reducible exact reloc_memWrite _
  | with_reducible exact reloc_memRead _
  | with_reducible exact reloc_liftMem _
  | with_reducible exact reloc_access _
  | with_reducible exact reloc_liftExcept _
  | with_reducible exact reloc_emit _
  | with_reducible exact reloc_popFrame
  | with_reducible exact reloc_enterActive _ _
  | with_reducible exact reloc_pushAct _
  | with_reducible exact reloc_freeGuard _ _ _ _ _ _ _
  | with_reducible exact reloc_errnoSet _ _ _ _
  | with_reducible exact reloc_fnNofreeAfter _ _
  | with_reducible exact reloc_chargeCopies _ _
  | with_reducible exact reloc_releaseCopies _
  | with_reducible exact reloc_resolveR _ _ _ _
  | with_reducible exact reloc_resolveP _ _ _
  | with_reducible exact reloc_modify (fun _ _ => rfl)
  | (unfold ub; exact reloc_throw _)
  | (unfold unsupported; exact reloc_throw _)
  | split))

/-- `refine_common`: peel a step common to both sides (`refines_bind_refl`), closing its `Reloc`
side conditions with `reloc`. -/
macro "refine_common" : tactic =>
  `(tactic| (refine refines_bind_refl ?_ (fun _ => ?_) (fun _ => ?_); reloc; reloc))

section
variable {w : Who}

/-- **A call of a defined function, entry decided**: under `entryOK` (`Spec/Call.lean`), the
call records the activation and its limits, pushes the frame and runs the body from block 0 on the
arguments. -/
theorem Module.call_fn_entry {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func}
    (hf : m.funcs[f]? = some fn) {args : List Val} {tys : List Ty} {site : FnAttrs}
    (hok : entryOK m fn args site = true) :
    Module.call cfg m ⟨.fn f, args, tys, site⟩ =
      (enterActive m f >>= fun _ => pushAct (fn.attrs.meet site) >>= fun _ =>
        memWrite (·.pushFrameB cfg f) >>= fun _ =>
        runBM (fnBody cfg m (Module.call cfg m) f fn) (0, args.toArray)) := by
  rw [Module.call_fn cfg m hf, enterFn_eq hf hok]
  simp only [bind_assoc, pure_bind]

/-- A block that returns without jumping is the whole run of its function body. -/
theorem runBM_ret {body : Label × Env → BMl Ret} {j : Label × Env} {X : M Ret}
    (h : blockStep (body j) = X >>= fun r => pure (.inr r)) : runBM body j = X := by
  rw [runBM_unfold, h, bind_assoc]
  simp only [pure_bind, kont_inr, bind_pure]

end

section
variable [Who]

/-- What a built-in's frame does after `Libc.exec` ended the run with `exit(c)`: exit processing
in the machine (`beginExit`, then the frame loop). -/
def Module.builtinExit (cfg : SemCfg) (m : Module) (e : EnvFrame) (c : BitVec 32) : M Ret :=
  beginExit e (.status c) >>= bigK (sem cfg m) (callBig (sem cfg m)) >>=
    kont (iter (bigStep (sem cfg m) (callBig (sem cfg m))))

/-- What a built-in's frame does after `Libc.exec` answered that the call has not returned: the
frame `e` goes on in the machine's loop. After `Libc.Res.hang` it is started and steps silently for
ever; after `Libc.Res.next c` it keeps the system call's next phase (`EnvFrame.sys`), which its next
step runs. -/
def Module.builtinHang (cfg : SemCfg) (m : Module) (e : EnvFrame) : M Ret :=
  (pure (.inl (.env e)) : M StepRes) >>= bigK (sem cfg m) (callBig (sem cfg m)) >>=
    kont (iter (bigStep (sem cfg m) (callBig (sem cfg m))))

end

section
variable {w : Who}

/-- **A call of a built-in library function** (docs: library functions, "Built-in C library
functions"): the argument checks (`Libc.prelude`), the activations the call starts under (`get`),
its semantics (`Libc.exec`) under its own limits (`withLimits`), then the result check
(`builtinResult`), exit processing, a trap or a frame that steps silently for ever
(`Module.builtinHang`), each after the call's `unsupported` answers (`Libc.pending`). The module
replaces no function the built-in's default form calls (`hr`, by `rfl` for every built-in but the
C++ ones of `Libc.Fn.defaultCalls`); otherwise the call is `unsupported` (`envStep`). -/
theorem Module.call_builtin {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl} {fb : Libc.Fn}
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some fb) (args : List Val) (tys : List Ty)
    (site : FnAttrs) (hr : m.replaces? fb = none := by rfl) :
    Module.call cfg m ⟨.decl d, args, tys, site⟩ =
      (Libc.prelude fb ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc >>=
        fun as =>
        get >>= fun s =>
        withLimits ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩
          (Libc.exec cfg m fb ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩
            dc as)
          Libc.Res.endsRun >>= fun r =>
        match r with
        | .ret v => builtinResult
            ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc as v >>=
            fun v => (match Libc.pending fb
                ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit) >>= fun _ => pure (Ret.ret v)
        | .exit c => (match Libc.pending fb
                ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit) >>= fun _ =>
            Module.builtinExit cfg m
              ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ c
        | .trap => (match Libc.pending fb
                ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit) >>= fun _ => throw .trap
        | .hang => (match Libc.pending fb
                ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit) >>= fun _ =>
            Module.builtinHang cfg m ⟨d, args, tys, dc.attrs.meet site, true, none, false, none⟩
        | .next c => (match Libc.pending fb
                ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit) >>= fun _ =>
            Module.builtinHang cfg m
              ⟨d, args, tys, dc.attrs.meet site, false, none, false, some c⟩) := by
  have hinit : (sem cfg m).init ⟨.decl d, args, tys, site⟩ =
      pure (.env ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩) := by
    simp [sem, init, Module.decl?, hd]
  have hstep : (sem cfg m).fstep (.env
      ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩) =
      (Libc.prelude fb ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc >>=
        fun as =>
        get >>= fun s =>
        withLimits ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩
          (Libc.exec cfg m fb ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩
            dc as)
          Libc.Res.endsRun >>= fun r =>
        match r with
        | .ret v => builtinResult
            ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc as v >>=
            fun v => (match Libc.pending fb
                ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit) >>=
              fun _ => pure (.inr (.inl (Ret.ret v)))
        | .exit c => (match Libc.pending fb
                ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit) >>= fun _ =>
            beginExit ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ (.status c)
        | .trap => (match Libc.pending fb
                ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit) >>= fun _ =>
            throw .trap
        | .hang => (match Libc.pending fb
                ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit) >>= fun _ =>
            pure (.inl (.env ⟨d, args, tys, dc.attrs.meet site, true, none, false, none⟩))
        | .next c => (match Libc.pending fb
                ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩ dc s.acts m with
              | some why => unsupported why
              | none => pure () : M Unit) >>= fun _ =>
            pure (.inl (.env
              ⟨d, args, tys, dc.attrs.meet site, false, none, false, some c⟩))) := by
    simp only [sem, envStep, Module.decl?, hd, hb, hr, pure_bind, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hthrow : ∀ {α β : Type} (x : Outcome) (f : α → M β),
      (throw x >>= f : M β) = throw x :=
    fun x f => SemM.ext fun o s => by
      rw [SemM.run_bind, SemM.run_throw, SemM.run_throw]
      exact pure_bind _ _
  rw [Module.call, callBig_unfold, hinit, pure_bind, iter_unfold,
    show bigStep (sem cfg m) (callBig (sem cfg m)) (.env
        ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩)
      = ((sem cfg m).fstep
          (.env ⟨d, args, tys, dc.attrs.meet site, false, none, false, none⟩) >>=
        bigK (sem cfg m) (callBig (sem cfg m))) from rfl, hstep]
  simp only [bind_assoc]
  congr 1; funext as
  congr 1; funext s
  congr 1; funext r
  generalize Libc.pending fb _ dc s.acts m = pend
  cases r with
  | ret v => cases pend <;> simp [bigK_ret, kont_inr, unsupported, hthrow]
  | exit c =>
    cases pend <;> simp only [Module.builtinExit, bind_assoc, pure_bind, unsupported, hthrow]
  | trap => cases pend <;> simp only [pure_bind, unsupported, hthrow]
  | hang =>
    cases pend <;> simp only [Module.builtinHang, pure_bind, unsupported, hthrow]
  | next c =>
    cases pend <;> simp only [Module.builtinHang, pure_bind, unsupported, hthrow]

end

/-! ## Boundary checks of pointers with plain attributes -/

section
variable [Who]

/-- The value check of a pointer with no attribute: one read of the memory; a pointer whose block
does not exist becomes poison (`ValMd.applyLeaf`). -/
def ptrCheck (p : PPtr) : M Val :=
  getMem >>= fun m => pure (.ptr (if (p.addr? m).isSome then p else .poison))

end

section
variable {w : Who}

theorem ValMd.applyPoison_empty_ptr (p : PPtr) :
    (({ range := none, nonnull := false, align := none } : ValMd).applyPoison (.ptr p) : M Val) =
      ptrCheck p := by
  simp only [ValMd.applyPoison]
  exact ValMd.applyLeaf_empty_ptr p

theorem foldlM_plain_ptr : ∀ (as : List ParamAttrs), as.all (·.plain) = true → ∀ q : PPtr,
    ((as.foldlM (init := Val.ptr q) fun v a =>
      ({ range := a.range.map ([·]), nonnull := a.nonnull, align := a.align } : ValMd).applyPoison
        ((if a.rangeEmpty then v.poisonInts else v).noFPClass a.nofpclass) : M Val) >>=
      fun v => ({} : ValMd).applyPoison v) = ptrCheck q
  | [], _, q => by
    rw [List.foldlM_nil, pure_bind]
    exact ValMd.applyPoison_empty_ptr q
  | a :: as, h, q => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨-, -, -, hr, hre, hnn, hal⟩ := ParamAttrs.of_plain h.1
    rw [List.foldlM_cons]
    simp only [hr, hre, hnn, hal, Option.map_none, Bool.false_eq_true, ↓reduceIte,
      Val.noFPClass_ptr, ValMd.applyPoison_empty_ptr]
    simp only [ptrCheck, bind_assoc, pure_bind, foldlM_plain_ptr as h.2, getMem_bind_getMem,
      PPtr.addr?_check, ite_check]

/-- **A boundary check of a pointer against plain sources without `noundef`** is `ptrCheck`. -/
theorem checkAttrsAll_plain_ptr (what : String) {as : List ParamAttrs}
    (ha : as.all (·.plain) = true) (hn : as.any (·.noundef) = false) (p : PPtr) {pend : Bool} :
    checkAttrsAll what as {} (.ptr p) pend = ptrCheck p := by
  obtain ⟨hd, hdn⟩ := foldl_deref_plain as 0 ha
  have hb : as.any (fun a => a.byval.isSome) = false := List.any_eq_false.mpr fun a h => by
    simp [ParamAttrs.byval_of_plain (List.all_eq_true.mp ha a h)]
  unfold checkAttrsAll
  rw [forIn_plain_yield _ (fun a h => by simp [(ParamAttrs.of_plain h).1]) as ha, pure_bind]
  simp only [hn, hd, hdn, hb, Bool.or_false, Bool.false_and, Bool.and_false, Bool.false_eq_true,
    ↓reduceIte, checkDeref, Nat.max_self, ne_eq, not_true_eq_false, bind_pure, decide_false]
  exact foldlM_plain_ptr as ha p

end

end LLVM2Lean.IR
