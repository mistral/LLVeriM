import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlState
import LLVM2Lean.IR.Concurrency.Bind.ThreadWalk.CtlLink

/-!
# Well-formed controls kept by a step (`ctlWfS_keep`, `thrWfS_keep`)

A step does not keep `CtlWf` (`ThreadWalk/Views.lean`), which says nothing of the frames below the
top, which a return resumes, nor of a function's entry block; `ctlWfS_keep` states the kept form,
over `CtlWfS`.

`CtlWf` (an environment frame not started, with no exit pending) is not kept at one more step: the
entry function's return into the start frame (`EnvFrame.start`, `exit = some .main`) leaves the
frame at its exit processing (`exit = some (.ret v)`, `EnvFrame.resume`), which no `CtlWf` control
is. `ctlWfS_keep` admits that end (`CtlExit`), and `ctlExit_keep` takes the next step, back to a
`CtlWfS` return when no exit handler is registered (`ctl_exitRet`). The thread form
(`thrWfS_keep`, `thrExit_keep`) carries the same split: `ThrWfS` implies `ThrWf`, `ThrExit` is the
root's exit processing.
-/

set_option linter.unusedSectionVars false

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels

/-- **Every definition has an entry block** (decided): the condition `ctlWfS_keep` asks. -/
def LLVM2Lean.IR.Module.entryBlocks (m : Module) : Bool :=
  m.funcs.toList.all fun fn => decide (0 < fn.blocks.size)

theorem LLVM2Lean.IR.Module.entryBlocks_spec {m : Module} (h : m.entryBlocks = true) :
    ∀ (f : FnId) (fn : Func), m.funcs[f]? = some fn → 0 < fn.blocks.size := by
  intro f fn hf
  unfold Module.entryBlocks at h
  rw [List.all_eq_true] at h
  have := h fn (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf))
  simpa using this

namespace LLVM2Lean.IR.ThreadWalk

/-! ## Well-formed stacks -/

/-- **A frame below the top of a stack**, as the fragment leaves it: a function frame suspended at a
call instruction of a block of its function (`k = .inst`), or the start frame: an environment frame
of a declaration of the module whose exit is the entry function's (`exit = some .main`). -/
def FrameWf (m : Module) : CallFrame → Prop
  | .fn fr => fr.k = .inst ∧ ∃ fn bk, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some bk ∧
      fr.pc < bk.insts.length
  | .env e => (∃ dc, m.decls[e.decl]? = some dc) ∧ e.exit = some .main

/-- The stack below a control's top. -/
def ctlStack {pick : Pick} : TCtlG (GMem pick) → List CallFrame
  | .mach (.call _ st) | .mach (.ret _ st) | .mach (.exec _ st) | .answer _ _ st => st
  | _ => []

/-- **A well-formed control with a well-formed stack.** -/
def CtlWfS {pick : Pick} (m : Module) (c : TCtlG (GMem pick)) : Prop :=
  CtlWf m c ∧ ∀ f ∈ ctlStack c, FrameWf m f

/-- **The start frame's exit processing** (the entry function returned into it, `EnvFrame.resume`),
with a well-formed stack below: not a `CtlWf` control. -/
def CtlExit {pick : Pick} (m : Module) : TCtlG (GMem pick) → Prop
  | .mach (.exec (.env e) st) =>
    (e.exit = some .main ∨ ∃ v, e.exit = some (.ret v)) ∧ ∀ f ∈ st, FrameWf m f
  | _ => False

/-- **The set-up is the entry set-up of a function of the module, or a spawned thread's start
call** (`ChildCall`). -/
def EntryOk {pick : Pick} (m : Module) : TCtlG (GMem pick) → Prop
  | .init su => (∃ f args fn, su = entrySetup m f args ∧ m.funcs[f]? = some fn) ∨
      ∃ ct : CallTarget, su = pure ct ∧ ChildCall m ct
  | _ => True

theorem entryOk_of {pick : Pick} {m : Module} {c : TCtlG (GMem pick)} (h : ∀ su, c ≠ .init su) :
    EntryOk m c := by
  cases c with
  | init su => exact absurd rfl (h su)
  | _ => trivial

/-- A running function frame at a point of its function. -/
def FnWf (m : Module) (fr : FnFrame) : Prop :=
  ∃ fn bk, m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some bk ∧ fr.pc ≤ bk.insts.length

/-- Code that is a function or a declaration of the module. -/
def CodeWf (m : Module) (code : Code) : Prop :=
  (∃ f fn, code = .fn f ∧ m.funcs[f]? = some fn) ∨ (∃ d dc, code = .decl d ∧ m.decls[d]? = some dc)

/-- **A well-formed call target** (`CtlWf`'s clause): code of the module, from a site whose
`memory(...)` does not split `argmem`. -/
def CallWf (m : Module) (t : CallTarget) : Prop :=
  CodeWf m t.code ∧ t.site.mem.splitsArgmem = false

/-- **Where a frame step may leave its frame**: a running frame at a point, an environment frame
`CtlWf` admits, a return of a value, or a call of a well-formed target above a frame `FrameWf`. -/
def StepWf (m : Module) : StepRes → Prop
  | .inl (.fn f') => FnWf m f'
  | .inl (.env e') => (∃ dc, m.decls[e'.decl]? = some dc) ∧ e'.started = false ∧ e'.exit = none
  | .inr (.inl r) => ∃ v, r = .ret v
  | .inr (.inr (t, f)) => CallWf m t ∧ FrameWf m f

/-- **Where a well-formed control's step may go**: the next control well-formed with its stack, or
the start frame's exit processing; a spawn's child well-formed or at a spawned thread's set-up
(`ChildCall`), and the parent's resumption well-formed; a
join's resumptions well-formed; no other wait. No end returns to a set-up. -/
def NxWf {pick : Pick} (m : Module) : NxC pick → Prop
  | .cont c => (CtlWfS m c ∨ CtlExit m c) ∧ ∀ su, c ≠ .init su
  | .done _ => True
  | .spawn c₀ _ k _ =>
      ((CtlWfS m c₀ ∧ ∀ su, c₀ ≠ .init su) ∨ ∃ ct, c₀ = .init (pure ct) ∧ ChildCall m ct) ∧
      ∀ n, CtlWfS m (k n) ∧ ∀ su, k n ≠ .init su
  | .block (.join _ k) => ∀ r, CtlWfS m (k r) ∧ ∀ su, k r ≠ .init su
  | .block _ => False

theorem Yields.and' {ε σ E α : Type} {x : SemM ε σ E α} {P Q : α → Prop} (h1 : Yields x P)
    (h2 : Yields x Q) : Yields x fun a => P a ∧ Q a :=
  fun o s l a s' hr => ⟨h1 o s l a s' hr, h2 o s l a s' hr⟩

theorem StepCtl.mono {pick : Pick} {m : Module} {i : Tid} {c : TCtlG (GMem pick)}
    {st₀ : StG (GMem pick)} {Q R : NxC pick → StG (GMem pick) → Prop}
    (h : StepCtl pick m i c st₀ Q) (hqr : ∀ nx s, Q nx s → R nx s) : StepCtl pick m i c st₀ R :=
  fun o x l nx s₁ hr => hqr _ _ (h o x l nx s₁ hr)

/-! ## Module facts -/

section ModFacts
variable {m : Module}

theorem decl_inFrag (hfr : m.SumFrag = true) {d : DeclId} {dc : Decl}
    (h : m.decls[d]? = some dc) : dc.inFrag = true := by
  unfold Module.SumFrag at hfr
  rw [Bool.and_eq_true_iff, List.all_eq_true, List.all_eq_true] at hfr
  exact (Bool.and_eq_true_iff.mp (hfr.2 dc (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h)))).1

theorem frag_blk (hfr : m.SumFrag = true) {f : FnId} {fn : Func} {l : Label} {bk : Block}
    (hf : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some bk) :
    bk.term.inFrag = true ∧ ∀ ins ∈ bk.insts, ins.inFrag = true := by
  unfold Module.SumFrag at hfr
  rw [Bool.and_eq_true_iff, List.all_eq_true, List.all_eq_true] at hfr
  have h1 := hfr.1 fn (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf))
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  have h2 := h1.2 bk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb))
  exact ⟨h2.2, h2.1⟩

/-- **A call instruction of the module does not split `argmem`**, in a module none of whose sites
does (`Module.rootsNoParam`). -/
theorem call_argmem (hrt : m.rootsNoParam = true) {f : FnId} {fn : Func} {l : Label} {bk : Block}
    {c : Call} (hf : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some bk)
    (hc : Inst.call c ∈ bk.insts) : c.attrs.mem.splitsArgmem = false := by
  unfold Module.rootsNoParam at hrt
  have hs : m.splitsArgmem = false := by simpa using (Bool.and_eq_true_iff.mp hrt).2
  unfold Module.splitsArgmem at hs
  rw [List.any_eq_false] at hs
  have h1 := hs fn (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf))
  rw [Bool.not_eq_true, Bool.or_eq_false_iff, List.any_eq_false] at h1
  have h2 := h1.2 bk (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb))
  rw [Bool.not_eq_true, Bool.or_eq_false_iff, List.any_eq_false] at h2
  have h3 := h2.1 _ hc
  simpa [MemEffects.splitsArgmem] using h3

theorem root_wf (hsp : m.spawns = true) : ∀ f ∈ rootStack, FrameWf m f := by
  intro f hf
  simp only [rootStack, List.mem_singleton] at hf
  subst hf
  refine ⟨?_, rfl⟩
  unfold Module.spawns at hsp
  obtain ⟨dc, hdc, -⟩ := List.any_eq_true.mp hsp
  cases h0 : m.decls[0]? with
  | some dc0 => exact ⟨dc0, h0⟩
  | none =>
    exfalso
    have hs : m.decls.size = 0 := by simpa using h0
    have he : m.decls = #[] := Array.eq_empty_of_size_eq_zero hs
    rw [he] at hdc
    simp at hdc

end ModFacts

section WfLeaves
variable {pick : Pick} [Who]

/-- **A jump's target block exists** in the function it is taken in. -/
theorem takeJump_blk (fn : Func) (fr : FnFrame) (ρ : Env) (v p : List Val) (j : Jump) :
    Yields (takeJump (H := GMem pick) fn fr ρ v p j)
      (fun r => ∃ f', r = .fn f' ∧ f'.fn = fr.fn ∧ f'.blk = j.target ∧ f'.pc = 0 ∧
        ∃ b, fn.blocks[j.target]? = some b) := by
  unfold takeJump
  refine Yields.bind (block?_yields fn j.target) fun b hb => ?_
  exact Yields.bind_any fun _ => Yields.pure' ⟨_, rfl, rfl, rfl, rfl, b, hb⟩

theorem fnStep_wf_jump {m : Module} {fn : Func} {fr : FnFrame} (hf : m.funcs[fr.fn]? = some fn)
    (ρ : Env) (v p : List Val) (j : Jump) :
    Yields (takeJump (H := GMem pick) fn fr ρ v p j >>= fun x => pure (Sum.inl x))
      (StepWf m) :=
  Yields.bind (takeJump_blk fn fr ρ v p j) fun _ ⟨f', h, h1, h2, h3, b, hb⟩ =>
    Yields.pure' (by subst h; exact ⟨fn, b, h1 ▸ hf, h2 ▸ hb, by rw [h3]; exact Nat.zero_le _⟩)

theorem leave_wf {m : Module} (fn : Func) (ρ : Env) (v : Val) :
    Yields (leave (H := GMem pick) fn ρ (.ret v)) (StepWf m) :=
  (leave_ret fn ρ (.ret v)).mono fun _ h => by subst h; exact ⟨v, rfl⟩

end WfLeaves

/-- Steps through a `do` block, a jump's target block kept. -/
local macro "wf_steps" : tactic => `(tactic| repeat' (first
  | with_reducible exact fnStep_wf_jump ‹_› _ _ _ _
  | with_reducible exact leave_wf _ _ _
  | with_reducible refine Yields.bind_any fun _ => ?_
  | with_reducible refine Yields.pure' ?_
  | with_reducible refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Yields.throw'
  | (unfold ub; exact Yields.throw')
  | (unfold unsupported; exact Yields.throw')
  | (unfold throwIllFormed; exact Yields.throw')
  | (dsimp only; done)
  | split
  | dsimp only))

/-- Steps through a `do` block to its returns. -/
local macro "bc_steps" : tactic => `(tactic| repeat' (first
  | with_reducible refine Yields.bind_any fun _ => ?_
  | with_reducible refine Yields.pure' ?_
  | with_reducible refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | with_reducible exact Yields.throw'
  | (unfold ub; exact Yields.throw')
  | (unfold unsupported; exact Yields.throw')
  | (unfold throwIllFormed; exact Yields.throw')
  | (dsimp only; done)
  | split
  | dsimp only))

section WfCall
variable {pick : Pick} {m : Module}

theorem codeTy_wf [Who] (code : Code) :
    Yields (codeTy (H := GMem pick) m code) (fun _ => CodeWf m code) := by
  cases code with
  | fn f =>
    unfold codeTy
    exact Yields.bind (func?_yields m f) fun fn h => Yields.pure' (.inl ⟨f, fn, rfl, h⟩)
  | decl d =>
    unfold codeTy
    refine Yields.bind (Q := fun dc => m.decls[d]? = some dc) ?_
      fun dc h => Yields.pure' (.inr ⟨d, dc, rfl, h⟩)
    unfold Module.decl?
    split
    · rename_i dc h; exact Yields.pure' h
    · exact Yields.throw'
  | block f l => unfold codeTy ub; exact Yields.throw'

/-- A call target's site attributes keep the call's memory effects (`Code.siteAttrs` adds only the
call site's return attributes). -/
theorem siteAttrs_mem (code : Code) (a : FnAttrs) (r : ParamAttrs) :
    (code.siteAttrs m a r).mem = a.mem := by
  cases code <;> simp only [Code.siteAttrs] <;> (repeat' split) <;> rfl

/-- **A call's target is code of the module, at the call's memory effects** (`beginCall`: the
callee resolves to code whose type `codeTy` reads, a function or a declaration of the module). -/
theorem beginCall_wf [Who] (cfg : SemCfg) (fn : Func) (ρ : Env) (c : Call) :
    Yields (beginCall (H := GMem pick) cfg m fn ρ c)
      (fun r => ∀ t, r = .inl t → CodeWf m t.code ∧ t.site.mem = c.attrs.mem) := by
  unfold beginCall
  split
  · bc_steps
    all_goals (intro t ht; cases ht)
  · refine Yields.bind_any fun r => ?_
    cases r with
    | inr why =>
      dsimp only
      bc_steps
    | inl code =>
      dsimp only
      refine Yields.bind (codeTy_wf code) fun _ hc => ?_
      bc_steps
      all_goals (intro t ht; cases ht; exact ⟨hc, siteAttrs_mem _ _ _⟩)

/-- **A start routine `startPending` admits is a function of the module.** -/
theorem startPending_wf [Who] (code : Code) :
    Yields (startPending (H := GMem pick) m code)
      (fun r => r = none → ∃ f fn, code = .fn f ∧ m.funcs[f]? = some fn) := by
  unfold startPending
  split
  · rename_i f
    refine Yields.bind (func?_yields m f) fun fn hfn => ?_
    bc_steps
    all_goals (intro h; first | exact ⟨f, fn, rfl, hfn⟩ | cases h)
  · exact Yields.pure' fun h => by cases h

/-- **A successful `pthread_create`'s checks** answer a function of the module. -/
theorem createChecks_wf [Who] (e : EnvFrame) (dc : Decl) (args : List Val) (attrNull : Bool)
    (start : Val) :
    Yields (createChecks (H := GMem pick) m e dc args attrNull start)
      (fun c => ∃ f fn, c = .fn f ∧ m.funcs[f]? = some fn) := by
  unfold createChecks
  repeat' (first
    | with_reducible refine Yields.bind (startPending_wf _) fun _ hp => ?_
    | with_reducible refine Yields.bind (Q := fun _ => False) Yields.throw' fun _ h => h.elim
    | (unfold unsupported
       with_reducible refine Yields.bind (Q := fun _ => False) Yields.throw' fun _ h => h.elim)
    | with_reducible exact Yields.throw'
    | (unfold ub; exact Yields.throw')
    | (unfold unsupported; exact Yields.throw')
    | split
    | with_reducible refine Yields.bind_any fun _ => ?_
    | with_reducible refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
    | dsimp only)
  all_goals first
    | exact Yields.pure' (hp rfl)
    | (rename_i hn
       exact Yields.pure' (hp (Option.eq_none_iff_forall_ne_some.mpr fun w h => hn w h)))

end WfCall

section WfFn
variable {pick : Pick} {m : Module}

/-- **A frame step at an instruction** leaves its frame at a point, or suspended at its call of a
well-formed target. -/
theorem fnStep_wf_inst [Who] (hrt : m.rootsNoParam = true) {fr : FnFrame} {ins : Inst}
    (hi : InstAt m fr ins) : Yields (fnStep (H := GMem pick) {} m fr) (StepWf m) := by
  obtain ⟨fn, bk, hf, hb, hi⟩ := hi
  have hlt : fr.pc < bk.insts.length := (List.getElem?_eq_some_iff.mp hi).1
  have hmem : ins ∈ bk.insts := List.mem_of_getElem? hi
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure bk := by simp only [Func.block?, hb]
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  simp only [hi]
  split
  · rename_i c heq
    cases heq
    have ham := call_argmem hrt hf hb hmem
    refine Yields.bind (beginCall_wf {} fn fr.env c) fun r hr => ?_
    cases r with
    | inr v => exact Yields.pure' ⟨fn, bk, hf, hb, hlt⟩
    | inl tgt =>
      obtain ⟨hcode, hsite⟩ := hr tgt rfl
      have hcall : CallWf m tgt := ⟨hcode, by rw [hsite]; exact ham⟩
      dsimp only
      wf_steps
      all_goals exact ⟨hcall, rfl, fn, bk, hf, hb, hlt⟩
  · exact Yields.bind_any fun _ => Yields.pure' ⟨fn, bk, hf, hb, hlt⟩
  · exact Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.bind_any fun _ =>
      Yields.bind_any fun _ => Yields.bind_any fun _ => Yields.pure' ⟨fn, bk, hf, hb, hlt⟩
  · rename_i heq; cases heq

/-- **A frame step at a `br`, a conditional `br` or a `ret`.** -/
theorem fnStep_wf_term [Who] {fr : FnFrame} {tm : Term} (ht : TermAt m fr tm)
    (htm : tm.inFrag = true) : Yields (fnStep (H := GMem pick) {} m fr) (StepWf m) := by
  obtain ⟨fn, bk, hf, hb, hn, htm'⟩ := ht
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure bk := by simp only [Func.block?, hb]
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  subst htm'
  cases htk : bk.term <;> rw [htk] at htm <;> simp only [Term.inFrag] at htm
  all_goals try (exact absurd htm (by decide))
  case br j => simp only [hn]; exact fnStep_wf_jump hf _ _ _ _
  case condBr c t e =>
    simp only [hn]
    exact Yields.bind_any fun _ => Yields.bind_any fun _ => fnStep_wf_jump hf _ _ _ _
  case ret o =>
    cases o with
    | none => simp only [hn]; exact leave_wf _ _ _
    | some o =>
      simp only [hn]
      exact Yields.bind_any fun _ => Yields.bind_any fun _ => leave_wf _ _ _

end WfFn

section WfEnv
variable {pick : Pick} {m : Module}

theorem envFrameStep_none [Who] (dc : Decl) (e : EnvFrame) {P : StepRes → Prop} :
    Yields (EnvFrame.step (H := GMem pick) {} m dc e) P := by
  unfold EnvFrame.step
  dsimp only
  split <;> (refine Yields.bind_any fun _ => ?_; simp only [wholeMem_gmem]; exact Yields.throw')

end WfEnv

local macro "rets_steps" : tactic => `(tactic| repeat' (first
  | exact Rets.throw _
  | refine Rets.bind fun _ => ?_
  | refine Rets.pure ?_
  | split
  | dsimp only))

section WfMain
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame}

theorem init_fn_none_y [Who] {ct : CallTarget} {f : FnId} (hc : ct.code = .fn f)
    (hfn : m.funcs[f]? = none) : Yields (init (H := GMem pick) {} m ct) (fun _ => False) :=
  fun o s l a s' hr =>
    init_fn_none_ht hc hfn (P := fun _ => True) (Q := fun _ _ => False) o s l a s' trivial hr

theorem init_decl_some [Who] {ct : CallTarget} {d : DeclId} (hc : ct.code = .decl d) :
    Yields (init (H := GMem pick) {} m ct) (fun _ => ∃ dc, m.decls[d]? = some dc) := by
  unfold init
  simp only [hc]
  refine Yields.bind (Q := fun _ => ∃ dc, m.decls[d]? = some dc) ?_ fun _ h => Yields.pure' h
  unfold Module.decl?
  split
  · rename_i dc h; exact Yields.pure' ⟨dc, h⟩
  · exact Yields.throw'

theorem threadCallAt?_some {ms : MState CallTarget CallFrame Ret} {f : ThreadFn} {dc : Decl}
    {e : EnvFrame} {st : List CallFrame} (h : threadCallAt? m ms = some (f, dc, e, st)) :
    ms = .exec (.env e) st ∧ m.decls[e.decl]? = some dc ∧ dc.threadFn? = some f := by
  unfold threadCallAt? at h
  split at h
  · split at h
    · split at h
      · rename_i dc' hdc
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨a, ha, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, hdc, ha⟩
      · cases h
    · cases h
  · cases h

/-- **`pthread_create`** (`ctl_create`), the spawned thread's code a function of the module
(`createChecks`: `startPending` admits only those). -/
theorem ctl_create_fn {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hf : threadCallAt? m (.exec (.env e) st) = some (.create, dc, e, st)) :
    StepCtlN pick m i (.mach (.exec (.env e) st)) st₀ fun nx =>
      nx = .cont (.mach (.exec (.env e) st)) ∨ ∃ args : List Val,
      nx = .cont (.answer .failed { e with args, started := true } st) ∨
      ∃ code arg s₀, (∃ f fn, code = .fn f ∧ m.funcs[f]? = some fn) ∧
        nx = .spawn (childCtl st₀ { code, args := [arg], argTys := [.ptr] }) s₀
          (fun n => .answer (.created n) { e with args, started := true } st) := by
  refine stepCtl_of_inv hsp (fun s => s.addrs = st₀.addrs) (fun _ => rfl) ?_
  letI : Who := Who.ofTid i
  unfold tstepT
  refine HT.bind HT.modify' fun _ => ?_
  refine HT.pre (P' := fun s => s.addrs = st₀.addrs) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
  dsimp only
  rw [hf]
  dsimp only
  exact ht_threadCall_createA (s₀ := st₀) (R := fun _ => True) (fun _ h => h) HT.any
    (fun _ _ _ _ => .inl rfl) (fun args _ _ _ => .inr ⟨args, .inl rfl⟩)
    fun a0 a1 a2 a3 _ o s l code s₁ _ hr _ =>
      .inr ⟨[a0, a1, a2, a3], .inr ⟨code, a3, _, createChecks_wf _ dc _ _ a2 o s l code s₁ hr, rfl⟩⟩

/-- **The start frame's exit processing never steps** (`ctl_exitMain`'s proof, its claim
`False`). -/
theorem ctl_exitMain_none {e : EnvFrame} (hsp : m.spawns = true) (he : e.exit = some .main) :
    StepCtlN pick m i (.mach (.exec (.env e) st)) st₀ fun _ => False := by
  refine stepCtlN_of hsp ?_
  have hn : threadCallAt? m (.exec (.env e) st) = none := by simp [threadCallAt?, he]
  letI : Who := Who.ofTid i
  refine rets_tstepT_mach (P := fun _ => False) hn ?_ (fun _ h => h) (fun _ h => h)
  show Rets _ (execK st <$> envStep (H := GMem pick) {} m e)
  rw [map_eq_pure_bind]
  refine Rets.bind_of (Q := fun _ => False) ?_ fun _ h => h.elim
  unfold envStep
  simp only [he]
  unfold exitStep
  rets_steps

/-- **Well-formed controls with well-formed stacks stay so** in a module of the fragment whose
functions have an entry block and whose call sites do not split `argmem`, from the entry set-up of
a function of the module: every end is well-formed (`NxWf`), the next
control `CtlWfS` or, after the entry function's return into the start frame, the frame's exit
processing (`CtlExit`); no end returns to a set-up. -/
theorem ctlWfS_keep {c : TCtlG (GMem pick)} (hsp : m.spawns = true) (hfr : m.SumFrag = true)
    (hrt : m.rootsNoParam = true) (hen : m.entryBlocks = true) (hini : EntryOk m c)
    (hc : CtlWfS m c) : StepCtlN pick m i c st₀ (NxWf m) := by
  obtain ⟨hw, hs⟩ := hc
  cases c with
  | init su =>
    rcases hini with ⟨f, args, fn, rfl, hfn⟩ | ⟨ct, rfl, g, fn, arg, hg, rfl⟩
    · intro o x l nx s₁ hr
      rw [ctl_init hsp o x l nx s₁ hr]
      by_cases hi : i = .root
      case neg =>
        rw [ite_eq_right hi]
        exact ⟨.inl ⟨⟨.inl ⟨f, fn, rfl, hfn⟩, rfl⟩, fun _ h => by cases h⟩, fun su h => by cases h⟩
      rw [ite_eq_left hi]
      exact ⟨.inl ⟨⟨.inl ⟨f, fn, rfl, hfn⟩, rfl⟩, root_wf hsp⟩, fun su h => by cases h⟩
    · intro o x l nx s₁ hr
      rw [ctl_init_pure hsp o x l nx s₁ hr]
      by_cases hi : i = .root
      case neg =>
        rw [ite_eq_right hi]
        exact ⟨.inl ⟨⟨.inl ⟨g, fn, rfl, hg⟩, rfl⟩, fun _ h => by cases h⟩, fun su h => by cases h⟩
      rw [ite_eq_left hi]
      exact ⟨.inl ⟨⟨.inl ⟨g, fn, rfl, hg⟩, rfl⟩, root_wf hsp⟩, fun su h => by cases h⟩
  | answer a e st =>
    intro o x l nx s₁ hr
    obtain ⟨v, rfl⟩ := ctl_answer hsp o x l nx s₁ hr
    exact ⟨.inl ⟨⟨v, rfl⟩, hs⟩, fun su h => by cases h⟩
  | sync _ _ _ => exact hw.elim
  | wait _ _ => exact hw.elim
  | mach ms =>
    cases hn : threadCallAt? m ms with
    | some x =>
      obtain ⟨f, dc, e, st⟩ := x
      obtain ⟨rfl, hdc, hthr⟩ := threadCallAt?_some hn
      have hin := decl_inFrag hfr hdc
      cases f
      all_goals first
        | (intro o x l nx s₁ hr
           rcases ctl_create_fn hsp hn o x l nx s₁ hr with
             h | ⟨args, h | ⟨code, arg, s₀', ⟨g, fn, rfl, hg⟩, h⟩⟩
           · subst h; exact ⟨.inl ⟨hw, hs⟩, fun su h => by cases h⟩
           · subst h; exact ⟨.inl ⟨trivial, hs⟩, fun su h => by cases h⟩
           · subst h
             refine ⟨?_, fun n => ⟨⟨trivial, hs⟩, fun su h => by cases h⟩⟩
             unfold childCtl
             split
             · exact .inr ⟨_, rfl, g, fn, arg, hg, rfl⟩
             · exact .inl ⟨⟨⟨.inl ⟨g, fn, rfl, hg⟩, rfl⟩, fun _ h => by cases h⟩,
                 fun su h => by cases h⟩)
        | (intro o x l nx s₁ hr
           obtain ⟨u, args, rfl⟩ := ctl_join hsp hn o x l nx s₁ hr
           exact fun r => ⟨⟨trivial, hs⟩, fun su h => by cases h⟩)
        | (intro o x l nx s₁ hr
           obtain ⟨r, rfl⟩ := ctl_exit hsp hn o x l nx s₁ hr
           trivial)
        | (simp [Decl.inFrag, hthr] at hin)
    | none =>
      cases ms with
      | call ct st =>
        obtain ⟨⟨f, fn, hcf, hfn⟩ | ⟨d, dc, hcd, hdc⟩, -⟩ := hw
        · intro o x l nx s₁ hr
          obtain ⟨fr, rfl, h1, h2, h3⟩ := ctl_enter_fn hsp hcf o x l nx s₁ hr
          have hpos := Module.entryBlocks_spec hen f fn hfn
          refine ⟨.inl ⟨⟨fn, fn.blocks[0], ?_, ?_, ?_⟩, hs⟩, fun su h => by cases h⟩
          · rw [h1]; exact hfn
          · rw [h2]; exact Array.getElem?_eq_getElem hpos
          · rw [h3]; exact Nat.zero_le _
        · intro o x l nx s₁ hr
          obtain ⟨e, rfl, h1, -, h3, h4⟩ := ctl_enter_decl hsp hcd o x l nx s₁ hr
          exact ⟨.inl ⟨⟨⟨dc, h1 ▸ hdc⟩, h3, h4⟩, hs⟩, fun su h => by cases h⟩
      | ret r st =>
        obtain ⟨v, rfl⟩ := hw
        cases st with
        | nil =>
          intro o x l nx s₁ hr
          obtain ⟨-, rfl⟩ := ctl_end hsp o x l nx s₁ hr
          trivial
        | cons f st =>
          have hf := hs f List.mem_cons_self
          have hst : ∀ g ∈ st, FrameWf m g := fun g hg => hs g (List.mem_cons_of_mem _ hg)
          cases f with
          | fn fr =>
            obtain ⟨hk, fn, bk, hfn, hbk, hlt⟩ := hf
            intro o x l nx s₁ hr
            rcases ctl_resume_any hsp o x l nx s₁ hr with ⟨fr', rfl, h1, h2, -⟩ | ⟨e, he, -⟩
            · rcases h2 with ⟨-, h3, h4⟩ | ⟨n, u, hk', -⟩
              · refine ⟨.inl ⟨⟨fn, bk, ?_, ?_, ?_⟩, hst⟩, fun su h => by cases h⟩
                · rw [h1]; exact hfn
                · rw [h3]; exact hbk
                · rw [h4]; exact hlt
              · rw [hk] at hk'; cases hk'
            · cases he
          | env e =>
            obtain ⟨-, hmain⟩ := hf
            intro o x l nx s₁ hr
            rcases ctl_resume_env hsp o x l nx s₁ hr with ⟨e', rfl, -, h2⟩ | ⟨-, ⟨p, hp⟩, -⟩
            · refine ⟨.inr ⟨?_, hst⟩, fun su h => by cases h⟩
              rcases h2 with h2 | ⟨-, w, -, h2⟩
              · exact .inl (h2.trans hmain)
              · exact .inr ⟨w, h2⟩
            · cases hp
      | exec cf st =>
        cases cf with
        | fn fr =>
          have hfin : ∀ r : StepRes, StepWf m r → ∀ s', execK st r = .inl s' →
              CtlWfS (pick := pick) m (.mach s') := by
            intro r hr s' hs'
            rcases r with (f' | e') | (r' | ⟨t, f⟩) <;> simp only [execK, Sum.inl.injEq] at hs' <;>
              subst hs'
            · exact ⟨hr, hs⟩
            · exact ⟨hr, hs⟩
            · exact ⟨hr, hs⟩
            · refine ⟨hr.1, fun g hg => ?_⟩
              rcases List.mem_cons.mp hg with rfl | hg
              · exact hr.2
              · exact hs g hg
          refine stepCtlN_mach hsp hn
            (P := fun y => ∀ s', y = .inl s' → CtlWfS (pick := pick) m (.mach s'))
            (fun _ => ?_) fun nx h => ?_
          · have hk := ctlKind_of_wf (pick := pick) hfr hw
            rw [mstep_exec]
            refine Yields.map (Q := StepWf m) ?_ fun r hr s' hs' => hfin r hr s' hs'
            rcases hk with ⟨ins, hi, -⟩ | ⟨tm, ht, htm⟩
            · exact fnStep_wf_inst hrt hi
            · exact fnStep_wf_term ht htm
          · rcases h with ⟨s', rfl, h⟩ | ⟨r, rfl, -, -⟩
            · exact ⟨.inl (h s' rfl), fun su h => by cases h⟩
            · trivial
        | env e =>
          obtain ⟨⟨dc, hdc⟩, hs0, hx⟩ := hw
          have hin := decl_inFrag hfr hdc
          have ht : dc.threadFn? = none := by
            simp only [threadCallAt?, hx, hs0, hdc, Option.isNone_none, Bool.not_false,
              Bool.and_self, ↓reduceIte, Option.map_eq_none_iff] at hn
            exact hn
          have hb : dc.builtin? = some .printf := by
            unfold Decl.inFrag at hin; rw [ht] at hin; simpa using hin
          intro o x l nx s₁ hr
          exact (ctl_printf hsp hdc hb hs0 hx o x l nx s₁ hr).elim

/-- **The start frame's exit processing** goes to the return of its value below it when no exit
handler is registered (`ctl_exitRet`; the processing of the entry function's own exit never steps,
`ctl_exitMain_none`). -/
theorem ctlExit_keep {c : TCtlG (GMem pick)} (hsp : m.spawns = true) (hc : CtlExit m c)
    (hat : st₀.atexit.handlers = []) : StepCtlN pick m i c st₀ (NxWf m) := by
  cases c with
  | mach ms =>
    cases ms with
    | exec cf st =>
      cases cf with
      | env e =>
        obtain ⟨hx | ⟨v, hx⟩, hs⟩ := hc
        · intro o x l nx s₁ hr
          exact (ctl_exitMain_none hsp hx o x l nx s₁ hr).elim
        · intro o x l nx s₁ hr
          rw [ctl_exitRet hsp hx hat o x l nx s₁ hr]
          exact ⟨.inl ⟨⟨v, rfl⟩, hs⟩, fun su h => by cases h⟩
      | fn _ => exact hc.elim
    | call _ _ => exact hc.elim
    | ret _ _ => exact hc.elim
  | init _ => exact hc.elim
  | answer _ _ _ => exact hc.elim
  | sync _ _ _ => exact hc.elim
  | wait _ _ => exact hc.elim

end WfMain

/-! ## Threads: well-formed entries stay so through a move -/

section Threads
variable {pick : Pick} {m : Module} {po : POrc}
  {k k' : Cfg (StG (GMem pick)) GSh Event (TCtlG (GMem pick)) Ret} {i : Tid} {th : ThrG pick}
  {l : List (Ev Event BAcc)}

/-- **A well-formed thread entry, its stacks well-formed**: running at a `CtlWfS` control (the
set-up the entry set-up of a function of the module), blocked on a join whose every resumption is
`CtlWfS`, or done. -/
def ThrWfS (m : Module) (th : ThrG pick) : Prop :=
  match th.status with
  | .run c => CtlWfS m c ∧ EntryOk m c
  | .blocked (.join _ kr) => ∀ r, CtlWfS m (kr r) ∧ EntryOk m (kr r)
  | .done _ => True
  | _ => False

/-- **A thread at the start frame's exit processing** (the root, after its entry function
returned). -/
def ThrExit (m : Module) (th : ThrG pick) : Prop :=
  match th.status with
  | .run c => CtlExit m c
  | _ => False

theorem ThrWfS.toThrWf {th : ThrG pick} (h : ThrWfS m th) : ThrWf m th := by
  unfold ThrWfS at h
  unfold ThrWf
  cases hst : th.status with
  | run c => rw [hst] at h; exact h.1.1
  | blocked w =>
    rw [hst] at h
    cases w with
    | join _ _ => trivial
    | cond _ _ => exact h.elim
    | bar _ => exact h.elim
    | detach _ _ => exact h.elim
  | done r => trivial

/-- A running thread's move is the answer to a run of its step (WinFollows' `moveOk_run`, without
the signature). -/
theorem moveOk_step {c : TCtlG (GMem pick)} (hk : k.get i = some th) (hat : th.status = .run c)
    (hmv : MoveOk (Pg pick m) po k i l k') :
    ∃ l₀ nx s₁, ((Pg pick m).step i c).run (po.thr i) ((Pg pick m).L.set k.mem th.st) =
        .ret l₀ (.ok nx, s₁) ∧ k' = k.after (Pg pick m) i th l₀ s₁ nx := by
  unfold MoveOk FVM.Concurrency.move at hmv
  rw [hk] at hmv
  dsimp only at hmv
  rw [hat] at hmv
  simp only [Option.some.injEq] at hmv
  cases hr : ((Pg pick m).step i c).run (po.thr i) (k.stateOf (Pg pick m) th) with
  | div d => rw [hr] at hmv; cases hmv
  | ret l₀ x =>
    rw [hr] at hmv
    obtain ⟨r, s₁⟩ := x
    cases r with
    | error e => simp [Cfg.answerT, Cfg.answer] at hmv
    | ok nx =>
      simp only [Cfg.answerT, Cfg.answer] at hmv
      split at hmv
      · simp at hmv
      · simp only [T.ret.injEq, Prod.mk.injEq] at hmv
        exact ⟨l₀, nx, s₁, hr, hmv.2.2.symm⟩

theorem cfgAfter_self (hk : k.get i = some th) (l₀ : List Event) (s₁ : StG (GMem pick))
    (nx : NxC pick) :
    (k.after (Pg pick m) i th l₀ s₁ nx).get i = some { th with kids := nx.kids th.kids, st := s₁, hist := th.hist ++ l₀, status := nx.status th.next } := by
  rw [Cfg.get_after _ _ hk]; simp

theorem cfgAfter_new (hk : k.get i = some th) {l₀ : List Event} {s₁ : StG (GMem pick)}
    {nx : NxC pick} {t : Tid} {u : ThrG pick} (ht : k.get t = none)
    (hu : (k.after (Pg pick m) i th l₀ s₁ nx).get t = some u) :
    ∃ c₀ s₀ kk kd, nx = .spawn c₀ s₀ kk kd ∧ u.status = .run c₀ := by
  rw [Cfg.get_after _ _ hk] at hu
  have hti : t ≠ i := fun h => by rw [h, hk] at ht; cases ht
  simp only [hti, ↓reduceIte, ht, Option.none_or] at hu
  obtain ⟨-, h2⟩ := Next.find?_child hu
  cases nx with
  | spawn c₀ s₀ kk kd =>
    simp only [Next.child, List.mem_singleton] at h2
    subst h2
    exact ⟨c₀, s₀, kk, kd, rfl, rfl⟩
  | _ => simp [Next.child] at h2

/-- **A blocked join's wake-up** (`ctl_wake`): the thread runs at a control the wait resumes at, and
the move makes no thread. -/
theorem ctl_wake_new {u : Tid} {kr : Ret → TCtlG (GMem pick)} (hk : k.get i = some th)
    (hat : th.status = .blocked (.join u kr)) (hmv : MoveOk (Pg pick m) po k i l k') :
    ∃ r, ∀ t th', k'.get t = some th' → (t = i ∨ k.get t = none) → th'.status = .run (kr r) := by
  unfold MoveOk move at hmv
  rw [hk] at hmv
  simp only [hat] at hmv
  dsimp only [Cfg.resume] at hmv
  split at hmv
  next uu hu =>
    split at hmv
    next r hr =>
      split at hmv
      · simp at hmv
      · split at hmv
        · simp at hmv
        · simp only [Option.some.injEq, T.ret.injEq, Prod.mk.injEq, true_and] at hmv
          obtain ⟨-, rfl⟩ := hmv
          refine ⟨r, fun t th' ht hnew => ?_⟩
          have hid : th.id = i := Cfg.get_id hk
          have hu' : uu.id = u := Cfg.get_id hu
          unfold Cfg.wake at ht
          rw [Cfg.get_upd _ (show ({ th with status := .run (kr r) } : ThrG pick).id = i from hid)]
            at ht
          by_cases hti : t = i
          · subst hti
            simp only [↓reduceIte, Option.map_eq_some_iff] at ht
            obtain ⟨_, -, rfl⟩ := ht
            rfl
          · simp only [hti, ↓reduceIte] at ht
            rcases hnew with h | h
            · exact absurd h hti
            · rw [Cfg.get_upd _ (show ({ uu with joined := true } : ThrG pick).id = u from hu')]
                at ht
              split at ht
              · rename_i htu; subst htu; rw [h] at ht; cases ht
              · rw [h] at ht; cases ht
    next => split at hmv <;> simp at hmv
  next => simp at hmv

theorem thrWfS_run {th' : ThrG pick} {c : TCtlG (GMem pick)} (h : th'.status = .run c)
    (h1 : CtlWfS m c) (h2 : ∀ su, c ≠ .init su) : ThrWfS m th' := by
  unfold ThrWfS; rw [h]; exact ⟨h1, entryOk_of h2⟩

theorem thrExit_run {th' : ThrG pick} {c : TCtlG (GMem pick)} (h : th'.status = .run c)
    (h1 : CtlExit m c) : ThrExit m th' := by
  unfold ThrExit; rw [h]; exact h1

theorem thrWfS_done {th' : ThrG pick} {r : Ret} (h : th'.status = .done r) : ThrWfS m th' := by
  unfold ThrWfS; rw [h]; trivial

theorem thrWfS_join {th' : ThrG pick} {u : Tid} {kr : Ret → TCtlG (GMem pick)}
    (h : th'.status = .blocked (.join u kr)) (h1 : ∀ r, CtlWfS m (kr r) ∧ ∀ su, kr r ≠ .init su) :
    ThrWfS m th' := by
  unfold ThrWfS; rw [h]; exact fun r => ⟨(h1 r).1, entryOk_of (h1 r).2⟩

/-- **A move from a running thread whose step's ends are well-formed** leaves the mover and a
spawned child well-formed, or the mover at the start frame's exit processing. -/
theorem thr_after_nxWf {c : TCtlG (GMem pick)} (hk : k.get i = some th)
    (hat : th.status = .run c) (hmv : MoveOk (Pg pick m) po k i l k')
    (hQ : StepCtlN pick m i c th.st (NxWf m)) {t : Tid} {th' : ThrG pick}
    (ht : k'.get t = some th') (hnew : t = i ∨ k.get t = none) :
    ThrWfS m th' ∨ ThrExit m th' := by
  obtain ⟨l₀, nx, s₁, hr, rfl⟩ := moveOk_step hk hat hmv
  have hnx : NxWf m nx := hQ (po.thr i) k.mem l₀ nx s₁ hr
  rcases hnew with rfl | hnone
  · have hst' : th'.status = nx.status th.next := by rw [cfgAfter_self hk] at ht; cases ht; rfl
    cases nx with
    | cont c' =>
      obtain ⟨h1 | h1, h2⟩ := hnx
      · exact .inl (thrWfS_run hst' h1 h2)
      · exact .inr (thrExit_run hst' h1)
    | done r => exact .inl (thrWfS_done hst')
    | spawn c₀ s₀ kk kd => exact .inl (thrWfS_run hst' (hnx.2 _).1 (hnx.2 _).2)
    | block w =>
      cases w with
      | join u kr => exact .inl (thrWfS_join hst' hnx)
      | cond _ _ => exact hnx.elim
      | bar _ => exact hnx.elim
      | detach _ _ => exact hnx.elim
  · obtain ⟨c₀, s₀, kk, kd, rfl, hst'⟩ := cfgAfter_new hk hnone ht
    rcases hnx.1 with h | ⟨ct, rfl, hct⟩
    · exact .inl (thrWfS_run hst' h.1 h.2)
    · refine .inl ?_
      unfold ThrWfS
      rw [hst']
      exact ⟨⟨.inr ⟨ct, rfl, hct⟩, fun f hf => by cases hf⟩, .inr ⟨ct, rfl, hct⟩⟩

/-- **A well-formed thread stays well-formed through a move**, and so does a thread the move
creates, except the root at the start frame's exit processing (`ThrExit`: after the entry function
returned, `ctlWfS_keep`); in a module of the fragment that spawns, whose definitions have an entry
block and whose activations are never rooted. -/
theorem thrWfS_keep (hfr : m.SumFrag = true) (hsp : m.spawns = true)
    (hen : m.entryBlocks = true) (hrt : m.rootsNoParam = true)
    (hwf : ThrWfS m th) (hk : k.get i = some th) (hmv : MoveOk (Pg pick m) po k i l k')
    {t : Tid} {th' : ThrG pick} (ht : k'.get t = some th') (hnew : t = i ∨ k.get t = none) :
    ThrWfS m th' ∨ ThrExit m th' := by
  unfold ThrWfS at hwf
  cases hst : th.status with
  | run c =>
    rw [hst] at hwf
    exact thr_after_nxWf hk hst hmv
      (ctlWfS_keep hsp hfr hrt hen hwf.2 hwf.1) ht hnew
  | blocked w =>
    rw [hst] at hwf
    cases w with
    | join u kr =>
      obtain ⟨r, hr⟩ := ctl_wake_new hk hst hmv
      left
      unfold ThrWfS
      rw [hr t th' ht hnew]
      exact hwf r
    | cond _ _ => exact hwf.elim
    | bar _ => exact hwf.elim
    | detach _ _ => exact hwf.elim
  | done r =>
    exfalso
    unfold MoveOk FVM.Concurrency.move at hmv
    rw [hk] at hmv
    simp [hst] at hmv

/-- **A thread at the start frame's exit processing** goes back to a well-formed return, when no
exit handler is registered (the fragment registers none: `ctl_atexit_keep`). -/
theorem thrExit_keep (hsp : m.spawns = true) (hwf : ThrExit m th)
    (hat : th.st.atexit.handlers = []) (hk : k.get i = some th)
    (hmv : MoveOk (Pg pick m) po k i l k') {t : Tid} {th' : ThrG pick} (ht : k'.get t = some th')
    (hnew : t = i ∨ k.get t = none) : ThrWfS m th' ∨ ThrExit m th' := by
  unfold ThrExit at hwf
  cases hst : th.status with
  | run c =>
    rw [hst] at hwf
    exact thr_after_nxWf hk hst hmv (ctlExit_keep hsp hwf hat) ht hnew
  | blocked w => rw [hst] at hwf; exact hwf.elim
  | done r => rw [hst] at hwf; exact hwf.elim

end Threads

/-! ## `ctl_keep`: the kinds proved here -/

section Keep
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame}

theorem ht_of_yields_false {α : Type} {x : MG (GMem pick) α} {P : StG (GMem pick) → Prop}
    {Q : α → StG (GMem pick) → Prop} (h : Yields x fun _ => False) : HT P x Q :=
  fun o s l a s₁ _ hr => (h o s l a s₁ hr).elim

theorem stepCtl_of_false {c : TCtlG (GMem pick)} {Q : NxC pick → StG (GMem pick) → Prop}
    (h : StepCtlN pick m i c st₀ fun _ => False) : StepCtl pick m i c st₀ Q :=
  fun o x l nx s₁ hr => (h o x l nx s₁ hr).elim

/-- `ctl_keep` at the call of a block address (`init`'s UB). -/
theorem ctl_keep_block {ct : CallTarget} (hsp : m.spawns = true) (hf : ∀ f, ct.code ≠ .fn f)
    (hd : ∀ d, ct.code ≠ .decl d) :
    StepCtl pick m i (.mach (.call ct st)) st₀ fun _ s₁ => StateKeep st₀ s₁ :=
  stepCtl_keep_mach hsp rfl fun _ => by
    rw [mstep_call]
    refine ht_of_yields_false (Yields.map (Q := fun _ => False) ?_ fun _ h => h)
    show Yields (init (H := GMem pick) {} m ct) _
    unfold init
    split
    · rename_i f h; exact absurd h (hf f)
    · rename_i d h; exact absurd h (hd d)
    · exact Yields.throw'

/-- `ctl_keep` at the machine's end. -/
theorem ctl_keep_end {r : Ret} (hsp : m.spawns = true) :
    StepCtl pick m i (.mach (.ret r [])) st₀ fun _ s₁ => StateKeep st₀ s₁ :=
  stepCtl_keep_mach hsp rfl fun _ => by
    rw [mstep_ret_nil]; exact HT.pure' fun _ h => h

theorem envResume_ops [Who] (e : EnvFrame) (r : Ret) (s : StG (GMem pick)) :
    OpsAt StateKeep (EnvFrame.resume (H := GMem pick) e r) s := by
  unfold EnvFrame.resume
  cases r <;> dsimp only <;> split <;> (try simp only [wholeMem_gmem]) <;> ctl_walk

/-- `ctl_keep` at a return into an environment frame. -/
theorem ctl_keep_resume_env {r : Ret} {e : EnvFrame} (hsp : m.spawns = true) :
    StepCtl pick m i (.mach (.ret r (.env e :: st))) st₀ fun _ s₁ => StateKeep st₀ s₁ :=
  stepCtl_keep_mach hsp rfl fun _ => by
    rw [mstep_ret_cons, map_eq_pure_bind]
    exact HT.bind (ht_of_ops (closed_keep st₀) fun _ => envResume_ops e r _) fun _ =>
      HT.pure' fun _ h => h

theorem ctl_keep_exec_of {fr : FnFrame} (hsp : m.spawns = true)
    (h : ∀ _ : Who, ∀ s, OpsAt StateKeep (fnStep (H := GMem pick) {} m fr) s) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) st₀ fun _ s₁ => StateKeep st₀ s₁ :=
  stepCtl_keep_mach hsp rfl fun w => by
    rw [mstep_exec, map_eq_pure_bind]
    exact HT.bind (ht_of_ops (closed_keep st₀) fun _ => h w _) fun _ => HT.pure' fun _ h => h

theorem fnStep_bin_ops [Who] {fr : FnFrame} {op : IBinOp} {fl : IFlags} {w : Nat} {a b : Opd}
    {ln : Option Nat} (hi : InstAt m fr (.bin op fl w a b ln)) (s : StG (GMem pick)) :
    OpsAt StateKeep (fnStep (H := GMem pick) {} m fr) s := by
  obtain ⟨fn, bk, hf, hb, hi⟩ := hi
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure bk := by simp only [Func.block?, hb]
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  simp only [hi, checkInstEffect, Inst.exec, checkCasWrite, nosyncLate]
  ctl_walk

theorem fnStep_icmp_ops [Who] {fr : FnFrame} {pr : ICmpPred} {ss : Bool} {t : Ty} {a b : Opd}
    (hi : InstAt m fr (.icmp pr ss t a b)) (s : StG (GMem pick)) :
    OpsAt StateKeep (fnStep (H := GMem pick) {} m fr) s := by
  obtain ⟨fn, bk, hf, hb, hi⟩ := hi
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure bk := by simp only [Func.block?, hb]
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  simp only [hi, checkInstEffect, Inst.exec, checkCasWrite, nosyncLate]
  ctl_walk

/-- `ctl_keep` at an integer `bin`. -/
theorem ctl_keep_bin {fr : FnFrame} {op : IBinOp} {fl : IFlags} {w : Nat} {a b : Opd}
    {ln : Option Nat} (hsp : m.spawns = true) (hi : InstAt m fr (.bin op fl w a b ln)) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) st₀ fun _ s₁ => StateKeep st₀ s₁ :=
  ctl_keep_exec_of hsp fun _ => fnStep_bin_ops hi

/-- `ctl_keep` at an `icmp`. -/
theorem ctl_keep_icmp {fr : FnFrame} {pr : ICmpPred} {ss : Bool} {t : Ty} {a b : Opd}
    (hsp : m.spawns = true) (hi : InstAt m fr (.icmp pr ss t a b)) :
    StepCtl pick m i (.mach (.exec (.fn fr) st)) st₀ fun _ s₁ => StateKeep st₀ s₁ :=
  ctl_keep_exec_of hsp fun _ => fnStep_icmp_ops hi

theorem exitStep_ops [Who] (e : EnvFrame) (how : EnvExit) (s : StG (GMem pick)) :
    OpsAt StateKeep (exitStep (H := GMem pick) m e how) s := by
  unfold exitStep
  ctl_walk

theorem ehOfDecl_none {dc : Decl} {tf : ThreadFn} (h : dc.threadFn? = some tf) :
    Eh.Fn.ofDecl? dc = none := by
  have hall : ∀ tf ∈ ThreadFn.all, Eh.Fn.ofName? tf.name = none := by decide
  unfold Decl.threadFn? ThreadFn.ofName? at h
  cases hf : ThreadFn.all.find? (·.name == dc.name) with
  | none => rw [hf] at h; cases h
  | some tf' =>
    have h1 : tf'.name = dc.name := by simpa using List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    unfold Eh.Fn.ofDecl?
    rw [← h1, hall tf' h2]
    rfl

/-- `ctl_keep` at an environment frame of the fragment away from the thread library: exit
processing, a started frame, or `printf` (which never goes on). -/
theorem ctl_keep_env {e : EnvFrame} {dc : Decl} (hsp : m.spawns = true)
    (hdc : m.decls[e.decl]? = some dc) (hin : dc.inFrag = true)
    (hn : threadCallAt? m (.exec (.env e) st) = none) :
    StepCtl pick m i (.mach (.exec (.env e) st)) st₀ fun _ s₁ => StateKeep st₀ s₁ := by
  cases hx : e.exit with
  | some how =>
    refine stepCtl_keep_mach hsp hn fun _ => ?_
    show HT _ (execK st <$> envStep (H := GMem pick) {} m e) _
    rw [map_eq_pure_bind]
    refine HT.bind (ht_of_ops (closed_keep st₀) fun s => ?_) fun _ => HT.pure' fun _ h => h
    unfold envStep
    simp only [hx]
    exact exitStep_ops e how s
  | none =>
    cases hs : e.started with
    | false =>
      have ht : dc.threadFn? = none := by
        simp only [threadCallAt?, hx, hs, hdc, Option.isNone_none, Bool.not_false,
          Bool.and_self, ↓reduceIte, Option.map_eq_none_iff] at hn
        exact hn
      have hb : dc.builtin? = some .printf := by
        unfold Decl.inFrag at hin; rw [ht] at hin; simpa using hin
      exact stepCtl_of_false (ctl_printf hsp hdc hb hs hx)
    | true =>
      refine stepCtl_keep_mach hsp hn fun _ => ?_
      show HT _ (execK st <$> envStep (H := GMem pick) {} m e) _
      rw [map_eq_pure_bind]
      refine HT.bind (Q := fun _ => StateKeep st₀) ?_ fun _ => HT.pure' fun _ h => h
      have h1 : (m.decl? e.decl : MG (GMem pick) Decl) = pure dc := by simp only [Module.decl?, hdc]
      unfold envStep
      simp only [hx, h1, pure_bind]
      cases hb : dc.builtin? with
      | some f => simp only [hs, ↓reduceIte]; exact HT.pure' fun _ h => h
      | none =>
        obtain ⟨tf, htf⟩ : ∃ tf, dc.threadFn? = some tf := by
          unfold Decl.inFrag at hin
          cases h : dc.threadFn? with
          | some tf => exact ⟨tf, rfl⟩
          | none => rw [h, hb] at hin; simp at hin
        simp only [ehOfDecl_none htf]
        exact ht_of_yields_false (envFrameStep_none _ _)

/-- **`ctl_keep` from the kinds left open** (no unwinding return into a function frame, `hu`; such
a return pops the frame's window, `popFrame`). The kinds proved here: the call of a
declaration or of a block address, every return but an unwinding one into a function frame, a
`br`, a conditional `br`, an integer `bin`, an `icmp`, an environment frame away from the thread
library (exit processing, started frames, `printf`). Left open as hypotheses: the other
instructions of the fragment (`load`, `store`, `atomicrmw`, `alloca`, `call`, `hins`), the
thread-library calls (`hth`), the answers (`hans`). -/
theorem ctl_keep_of {c : TCtlG (GMem pick)} (hsp : m.spawns = true) (_hfr : m.SumFrag = true)
    (hk : CtlKind m c) (hi : ∀ su, c ≠ .init su)
    (he : ∀ ct st', c = .mach (.call ct st') → ∀ f, ct.code ≠ .fn f)
    (hr : ∀ fr st', c = .mach (.exec (.fn fr) st') → ∀ o, ¬ TermAt m fr (.ret o))
    (hu : ∀ p fr st', c ≠ .mach (.ret (.unwind p) (.fn fr :: st')))
    (hins : ∀ fr st' ins, c = .mach (.exec (.fn fr) st') → InstAt m fr ins → ins.inFrag = true →
      (∀ op fl w a b ln, ins ≠ .bin op fl w a b ln) → (∀ pr ss t a b, ins ≠ .icmp pr ss t a b) →
      StepCtl pick m i c st₀ fun _ s₁ => StateKeep st₀ s₁)
    (hth : ∀ ms f dc e st', c = .mach ms → threadCallAt? m ms = some (f, dc, e, st') →
      StepCtl pick m i c st₀ fun _ s₁ => StateKeep st₀ s₁)
    (hans : ∀ a e st', c = .answer a e st' → StepCtl pick m i c st₀ fun _ s₁ => StateKeep st₀ s₁) :
    StepCtl pick m i c st₀ fun _ s₁ => StateKeep st₀ s₁ := by
  cases c with
  | init su => exact absurd rfl (hi su)
  | answer a e st' => exact hans a e st' rfl
  | sync _ _ _ => exact hk.elim
  | wait _ _ => exact hk.elim
  | mach ms =>
    cases hn : threadCallAt? m ms with
    | some x =>
      obtain ⟨f, dc, e, st'⟩ := x
      exact hth ms f dc e st' rfl hn
    | none =>
      cases ms with
      | call ct st' =>
        cases hc : ct.code with
        | fn f => exact absurd hc (he ct st' rfl f)
        | decl d => exact ctl_keep_decl hsp hc
        | block f l =>
          exact ctl_keep_block hsp (fun _ h => by rw [hc] at h; cases h) (fun _ h => by rw [hc] at h; cases h)
      | ret r st' =>
        cases st' with
        | nil => exact ctl_keep_end hsp
        | cons f st' =>
          cases f with
          | fn fr =>
            cases r with
            | ret v => exact ctl_keep_resume hsp
            | unwind p => exact absurd rfl (hu p fr st')
          | env e => exact ctl_keep_resume_env hsp
      | exec cf st' =>
        cases cf with
        | fn fr =>
          rcases hk with ⟨ins, hia, hin⟩ | ⟨tm, ht, htm⟩
          · by_cases hb : ∃ op fl w a b ln, ins = .bin op fl w a b ln
            · obtain ⟨op, fl, w, a, b, ln, rfl⟩ := hb
              exact ctl_keep_bin hsp hia
            by_cases hc : ∃ pr ss t a b, ins = .icmp pr ss t a b
            · obtain ⟨pr, ss, t, a, b, rfl⟩ := hc
              exact ctl_keep_icmp hsp hia
            exact hins fr st' ins rfl hia hin (fun op fl w a b ln h => hb ⟨op, fl, w, a, b, ln, h⟩)
              (fun pr ss t a b h => hc ⟨pr, ss, t, a, b, h⟩)
          · cases htk : tm <;> rw [htk] at htm <;> simp only [Term.inFrag] at htm <;>
              rw [htk] at ht
            all_goals try (exact absurd htm (by decide))
            · exact ctl_keep_br hsp ht (.inl ⟨_, rfl⟩)
            · exact ctl_keep_br hsp ht (.inr ⟨_, _, _, rfl⟩)
            · exact absurd ht (hr fr st' rfl _)
        | env e =>
          obtain ⟨dc, hdc, hin⟩ := hk
          exact ctl_keep_env hsp hdc hin hn

end Keep

/-! ## The address table through a constant -/

section ConstAddrs
variable {pick : Pick}

/-- **A constant's evaluation keeps the address table** (and the window counters). The hypothesis
`hev : Fixes StG.nonHeap (Const.eval c)` of `ctl_init_addrs` does not hold: a `getelementptr`
constant with `inrange` sets `StG.tagged`, a field of `StG.nonHeap`. -/
theorem constEval_addrs [Who] (c : Const) (A : Addrs) :
    HT (fun s : StG (GMem pick) => s.addrs = A) (Const.eval (H := GMem pick) c)
      (fun _ s => s.addrs = A) :=
  ht_of_ops (A := fun s => s.addrs = A) (fun _ _ h k => k.1.trans h)
    fun _ => CS.Const.eval_ops (R := StateKeep) c

end ConstAddrs

/-! ## `ctl_exec_create` from the frame fact of `beginCall` -/

section Create
variable {pick : Pick} {m : Module} {i : Tid} {st₀ : StG (GMem pick)} {st : List CallFrame}

/-- What `ctl_exec_create` asks of a third argument. -/
def ArgOk (A : Addrs) (h : FnId) (x : Option Val) : Prop :=
  x = some (.int 64 .poison) ∨ x = some (.ptr .poison) ∨
    ∃ q, A.funcs[h]? = some q ∧ x = some (.ptr (.val q))

/-- **The frame fact left open**: a call of the fragment with constant start routine `@h` starts
with `h`'s address in the address table it starts from, or poison, as its third argument (through
`Opd.eval` and `checkArg` of the arguments before it, `checkAttrsAll` and `checkAbi` of `@h`, and
`makeCopies`). -/
def BeginCallArgs (pick : Pick) (m : Module) : Prop :=
  ∀ (_ : Who) (A : Addrs) (fn : Func) (ρ : Env) (c : Call) (h : FnId), m.createdFn? c = some h →
    c.inFrag = true →
    HT (fun s : StG (GMem pick) => s.addrs = A) (beginCall (H := GMem pick) {} m fn ρ c)
      (fun r _ => ∀ t, r = .inl t → ArgOk A h t.args[2]?)

local macro "ysteps" : tactic => `(tactic| repeat' (first
  | exact Yields.throw'
  | refine Yields.bind_any fun _ => ?_
  | refine Yields.pure' ?_
  | refine Yields.ite' (fun _ => ?_) (fun _ => ?_)
  | refine Yields.dite' (fun _ => ?_) (fun _ => ?_)
  | (dsimp only; done)
  | split))

local macro "rsteps" : tactic => `(tactic| repeat' (first
  | with_reducible refine Rets.bind fun _ => ?_
  | with_reducible refine Rets.pure ?_
  | with_reducible exact Rets.throw _
  | (unfold ub; exact Rets.throw _)
  | (unfold unsupported; exact Rets.throw _)
  | (unfold throwIllFormed; exact Rets.throw _)
  | split
  | dsimp only))

/-- In the fragment, the call at a frame's point is a `call` instruction of the fragment. -/
theorem callAt_frag (hfr : m.SumFrag = true) {fr : FnFrame} {c : Call} (h : CallAt m fr c) :
    InstAt m fr (.call c) ∧ c.inFrag = true := by
  rcases h with ⟨fn, bk, hf, hb, hi⟩ | ⟨n, u, fn, bk, hf, hb, -, ht⟩
  · exact ⟨⟨fn, bk, hf, hb, hi⟩, (frag_blk hfr hf hb).2 _ (List.mem_of_getElem? hi)⟩
  · have := (frag_blk hfr hf hb).1
    rw [ht] at this
    cases this

theorem fnStep_create_ht [Who] (hbc : BeginCallArgs pick m) {fr : FnFrame} {c : Call} {h : FnId}
    (hi : InstAt m fr (.call c)) (hin : c.inFrag = true) (hcr : m.createdFn? c = some h)
    (A : Addrs) :
    HT (fun s : StG (GMem pick) => s.addrs = A) (fnStep (H := GMem pick) {} m fr)
      (fun r _ => ∀ t fr', r = .inr (.inr (t, .fn fr')) → ArgOk A h t.args[2]?) := by
  obtain ⟨fn, bk, hf, hb, hi⟩ := hi
  have h1 : (m.func? fr.fn : MG (GMem pick) Func) = pure fn := by simp only [Module.func?, hf]
  have h2 : (fn.block? fr.blk : MG (GMem pick) Block) = pure bk := by simp only [Func.block?, hb]
  unfold fnStep
  rw [h1, pure_bind, h2, pure_bind]
  split
  · rename_i c' hc'
    rw [hi] at hc'; cases hc'
    have hbc' : HT (fun s : StG (GMem pick) => s.addrs = A)
        (beginCall (H := GMem pick) {} m fn fr.env c)
        (fun r _ => ∀ t, r = .inl t → ArgOk A h t.args[2]?) := hbc _ A fn fr.env c h hcr hin
    refine HT.zeta ?_
    refine HT.bind hbc' fun r => ?_
    cases r with
    | inr v => exact HT.pure' fun _ _ t fr' hr => by cases hr
    | inl tgt =>
      refine HT.of_rets_pre fun hc => ?_
      try dsimp only
      ysteps
      all_goals (intro t fr' hr; cases hr; exact hc _ rfl)
  · rename_i hc'; rw [hi] at hc'; cases hc'
  · rename_i i' hnc _ hc'; rw [hi] at hc'; cases hc'; exact absurd rfl (hnc c)
  · rename_i hc'; rw [hi] at hc'; cases hc'

theorem machStep_create_ht [Who] (hbc : BeginCallArgs pick m) {fr : FnFrame} {c : Call}
    {h : FnId} (hi : InstAt m fr (.call c)) (hin : c.inFrag = true)
    (hcr : m.createdFn? c = some h) (A : Addrs) :
    HT (fun s : StG (GMem pick) => s.addrs = A) (machStep (H := GMem pick) {} m i (.exec (.fn fr) st))
      (fun y _ => ∀ ct fr' st', y = .inl (.call ct (.fn fr' :: st')) → ArgOk A h ct.args[2]?) := by
  unfold machStep
  refine HT.get_bind fun s₀ _ => ?_
  refine HT.bind (Q := fun y _ => ∀ ct fr' st', y = .inl (.call ct (.fn fr' :: st')) →
    ArgOk A h ct.args[2]?) ?_ fun y => ?_
  · refine HT.pre (P' := fun s : StG (GMem pick) => s.addrs = A) ?_ fun _ hp => hp.1
    rw [mstep_exec, map_eq_pure_bind]
    refine HT.bind (fnStep_create_ht hbc hi hin hcr A) fun r => HT.pure' fun _ hr => ?_
    intro ct fr' st' hx
    rcases r with (f' | e') | (r' | ⟨t, f' | e'⟩) <;> simp [execK] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact hr _ _ rfl
  · refine HT.of_rets_pre fun hy => ?_
    rsteps
    all_goals exact hy

/-- **`ctl_exec_create` from `beginCall`'s frame fact** (`BeginCallArgs`, open). -/
theorem ctl_exec_create_of {fr : FnFrame} (hsp : m.spawns = true) (hfr : m.SumFrag = true)
    (hbc : BeginCallArgs pick m) :
    StepCtlN pick m i (.mach (.exec (.fn fr) st)) st₀ fun nx => ∀ ct fr' st',
      nx = .cont (.mach (.call ct (.fn fr' :: st'))) → ∀ c h, CallAt m fr c → m.createdFn? c = some h →
        ct.args[2]? = some (.int 64 .poison) ∨ ct.args[2]? = some (.ptr .poison) ∨
          ∃ q, st₀.addrs.funcs[h]? = some q ∧ ct.args[2]? = some (.ptr (.val q)) := by
  intro o x l nx s₁ hr ct fr' st' hnx c h hca hcr
  obtain ⟨hi, hin⟩ := callAt_frag hfr hca
  have hS : StepCtl pick m i (.mach (.exec (.fn fr) st)) st₀ fun nx _ => ∀ ct fr' st',
      nx = .cont (.mach (.call ct (.fn fr' :: st'))) → ArgOk st₀.addrs h ct.args[2]? := by
    refine stepCtl_of_inv hsp (fun s => s.addrs = st₀.addrs) (fun _ => rfl) ?_
    letI : Who := Who.ofTid i
    unfold tstepT
    refine HT.bind HT.modify' fun _ => ?_
    refine HT.pre (P' := fun s => s.addrs = st₀.addrs) ?_ fun s ⟨s0, h, hs⟩ => hs ▸ h
    dsimp only
    rw [show threadCallAt? m (.exec (.fn fr) st) = none from rfl]
    dsimp only
    refine HT.bind (machStep_create_ht hbc hi hin hcr st₀.addrs) fun y => ?_
    rcases y with s' | r
    · exact HT.pure' fun _ hy ct fr' st' hn => by cases hn; exact hy _ _ _ rfl
    · refine HT.of_rets (Q := fun (nx : NxC pick) => ∀ ct fr' st',
          nx = .cont (.mach (.call ct (.fn fr' :: st'))) → ArgOk st₀.addrs h ct.args[2]?) ?_
      show Rets _ (threadEnd (H := GMem pick) i r)
      unfold threadEnd
      rsteps
      all_goals (intro _ _ _ hn; cases hn)
  exact hS o x l nx s₁ hr ct fr' st' hnx

end Create

end LLVM2Lean.IR.ThreadWalk
