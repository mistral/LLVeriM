import LLVM2Lean.IR.Sjlj.Prim
import LLVM2Lean.IR.Sem.Env

/-!
# Non-local jumps: LLVM's frame semantics under the jump wrapper

`semJ cfg m b` is `IR.sem` of `m.forJumps`, unchanged, under the generic wrapper
`FrameWrap.withJump`, with hooks compiled by the records layer (`FrameWrap.JumpHooks.ofRecs`) from
LLVM's record hooks (`recHooks`). A frame is `CallFrame` with its activation's records beside it
(`JmpSt`): the block view rebuilds a `FnFrame` at every branch, so the records cannot be one of its
fields. A result is `Ret`, or a jump in flight (`LongJmp`) that left the outer call.

The record hooks' bodies (`Bodies`: what `setjmp` writes, what a jump reads, the watch, the landing,
the passing) are parameters here; transparency never runs them. The instance fixes the rest: which
calls are primitives (`classify`), where a primitive takes effect (`siteOK`, checked before any body
runs), and the first return of `setjmp`.

What holds:
* **for a module that declares no primitive** (`usesJumps = false`): the wrapped call is
  `Module.call` with its result on the left (`callJ_eq`, no hypothesis), so every triple carries
  (`semJ_triple_eq`); the two refinements (`semJ_refines_call`, `call_refines_semJ`) hold given the
  `Reloc` facts of `IR.sem` (`SemReloc`);
* **for any module**: `semJ_refines_call_on` relates the calls that reach no primitive to the plain
  semantics of `m.forJumps`, under `FrameWrap.JumpFreeOn`; `callJ_refines` gives module refinement
  of two jumping modules from a frame-wise refinement of their plain semantics and of their hooks;
  `semJ_reloc_call` makes every wrapped call relocatable.

`SemReloc` is a hypothesis at every heap. The walk of `IR.sem`'s steps proves it at the real heap
`Mem` only.
-/

namespace LLVM2Lean.IR.Sjlj

open LLVM2Lean FVM FVM.SemM FrameWrap Std.WP

/-- A non-local jump in flight: the buffer's location, the bytes of the register area the jump read
there, and its value argument, if the primitive takes one. Not `Jump`: `LLVM2Lean.IR.Jump` is a
branch edge. -/
abbrev LongJmp := Jmp Loc (List Byte) (Option Val)

/-- A `setjmp` record of an activation, with `W` what its landing watches. -/
abbrev JmpRec (W : Type) := Rec CallFrame Loc (List Byte) W

/-- An activation's records, beside its frame. They die with the frame. -/
abbrev JmpSt (W : Type) := RecSt CallFrame Loc (List Byte) W

section
variable {H : Type} [LHeap H] [Who] {W : Type}

/-- **The bodies of LLVM's record hooks** (`FrameWrap.RecHooks`), with `W` what a landing watches.
Each runs from the suspended caller of the primitive's call, after `siteOK` has admitted the call.
-/
structure Bodies (H : Type) [LHeap H] (W : Type) where
  /-- A `setjmp`: write the bytes it records into the buffer's register area. -/
  mark : CallFrame → Loc → Prim → MG H (List Byte)
  /-- What the landing will need, taken at the `setjmp`. -/
  watch0 : CallFrame → Loc → Prim → MG H W
  /-- The watch, brought up to date before each step of the recording activation. -/
  watchStep : CallFrame → W → MG H W
  /-- Whether the buffer still holds a record's bytes. -/
  intact : Loc → List Byte → MG H Bool
  /-- A jump: the bytes of the buffer's register area. -/
  read : CallFrame → Loc → Prim → MG H (List Byte)
  /-- Land at a record: check it against the jump, restore, and give the frame that continues. -/
  land : CallFrame → JmpRec W → LongJmp → MG H CallFrame
  /-- End a frame the jump passes. -/
  pass : CallFrame → LongJmp → MG H Unit

/-- The first return of a `setjmp`: the `int` zero (C17 7.13.1.1p3: "If the return is from a direct
invocation, the setjmp macro returns the value zero"). -/
def firstRet : Ret := .ret (.int 32 (.val 0))

/-- Why a primitive's call is refused where `siteOK` does not admit it. -/
def siteRefusal : String :=
  "a jump primitive where LLVM gives the call no second return, or one the semantics does not \
  follow: an invoke, a tail call, a setjmp through a pointer or declared without returns_twice, or \
  a call by the environment"

/-- **LLVM's record hooks**: the primitives by `classify`, `siteOK` checked before a body writes or
reads the buffer (the call is `unsupported` where it fails, as `Call.targetRefusal?` makes a call
that may return twice), the primitive's zero as the first return (`Prim.firstRet`: C's `int`,
TinyGo's `i64`), the rest the bodies'. -/
def recHooks (m : Module) (b : Bodies H W) :
    RecHooks (MG H) CallTarget CallFrame Ret Loc (List Byte) (Option Val) Prim W where
  classify := classify m
  mark fr l p := if siteOK m p fr then b.mark fr l p else unsupported siteRefusal
  watch0 := b.watch0
  watchStep := b.watchStep
  intact := b.intact
  first c := ((primOfCall m c).map Prim.firstRet).getD firstRet
  read fr l p := if siteOK m p fr then b.read fr l p else unsupported siteRefusal
  land := b.land
  pass := b.pass

/-- The wrapper's hooks: the record hooks compiled by the records layer, over the plain semantics of
`m.forJumps`, whose `resume` gives a `setjmp`'s first return. -/
def hooks (cfg : SemCfg) (m : Module) (b : Bodies H W) :
    JumpHooks (MG H) CallTarget CallFrame Ret LongJmp (JmpSt W) :=
  JumpHooks.ofRecs (sem cfg m.forJumps) (recHooks m b)

/-- **The LLVM frame semantics with non-local jumps**: `IR.sem` of `m.forJumps` under the generic
wrapper. -/
def semJ (cfg : SemCfg) (m : Module) (b : Bodies H W) :
    FrameSem (MG H) CallTarget (CallFrame × JmpSt W) (Ret ⊕ LongJmp) :=
  withJump (sem cfg m.forJumps) (hooks cfg m b)

theorem semJ_of_usesJumps (cfg : SemCfg) {m : Module} (hm : m.usesJumps = false) (b : Bodies H W) :
    semJ cfg m b = withJump (sem cfg m) (hooks cfg m b) := by
  rw [semJ, forJumps_of_usesJumps hm]

/-- **The `Reloc` facts of `IR.sem`**: the hypotheses of `Module.reloc_call`, the only ones the
refinements keep about the plain semantics. The walk of `init`, `fstep` and `resume` proves them at
the real heap `Mem` (`SemRelocMem`); at any other heap they stay a hypothesis. -/
structure SemReloc (cfg : SemCfg) (m : Module) : Prop where
  init : ∀ c, Reloc ((sem (H := H) cfg m).init c)
  fstep : ∀ f, Reloc ((sem (H := H) cfg m).fstep f)
  resume : ∀ f r, Reloc ((sem (H := H) cfg m).resume f r)

/-- The same three facts discharge `Module.reloc_call`'s hypotheses: one walk serves both. -/
theorem SemReloc.call {cfg : SemCfg} {m : Module} (hR : SemReloc (H := H) cfg m) (c : CallTarget) :
    Reloc (Module.call (H := H) cfg m c) :=
  reloc_callBig hR.init hR.fstep hR.resume c

/-- `SemReloc` at the real heap, the form the walk of `IR.sem` discharges. -/
abbrev SemRelocMem (cfg : SemCfg) (m : Module) : Prop := SemReloc (H := Mem) cfg m

theorem hooks_pre_fresh (cfg : SemCfg) (m : Module) (b : Bodies H W) (fr : CallFrame) :
    (hooks cfg m b).pre fr (hooks cfg m b).fresh = pure (hooks cfg m b).fresh := rfl

theorem hooks_prim_none (cfg : SemCfg) {m : Module} (hm : m.usesJumps = false) (b : Bodies H W)
    (c : CallTarget) : (hooks cfg m b).prim c = none :=
  ofRecs_prim_none _ _ (classify_eq_none hm c)

/-- A call names no primitive of the hooks exactly when `classify` names none: the form
`JumpFreeOn.prim` takes for a set of calls that reach no primitive. -/
theorem hooks_prim_eq_none (cfg : SemCfg) (m : Module) (b : Bodies H W) {c : CallTarget} :
    (hooks cfg m b).prim c = none ↔ classify m c = none := by
  simp [hooks, JumpHooks.ofRecs, recHooks]

/-! ## Any module: relocatability -/

/-- **Every call of `semJ` is relocatable** (so `semJ` can be the source of a later refinement),
given `SemReloc` of `m.forJumps` and the `Reloc` facts of the hooks: `pre`, `arrive` and the
primitives' bodies. -/
theorem semJ_reloc_call (cfg : SemCfg) (m : Module) (b : Bodies H W)
    (hR : SemReloc (H := H) cfg m.forJumps)
    (rpre : ∀ fr a, Reloc ((hooks cfg m b).pre fr a))
    (rprim : ∀ c p, (hooks cfg m b).prim c = some p → ∀ fr a, Reloc (p fr a))
    (rarr : ∀ fr a j, Reloc ((hooks cfg m b).arrive fr a j)) (c : CallTarget) :
    Reloc (callBig (semJ cfg m b) c) :=
  reloc_callBig (reloc_withJump_init hR.init) (reloc_withJump_fstep hR.fstep rpre rprim)
    (reloc_withJump_resume hR.resume rarr) c

/-! ## A module that declares no jump primitive: transparency -/

/-- `JumpFreeOn` for a module that declares no jump primitive, every call and every frame
qualifying. -/
theorem jumpFree_of_usesJumps (cfg : SemCfg) {m : Module} (hm : m.usesJumps = false)
    (b : Bodies H W) : JumpFreeOn (sem cfg m) (hooks cfg m b) (fun _ => True) (fun _ => True) :=
  JumpFreeOn.of_noPrim (hooks_prim_none cfg hm b) (hooks_pre_fresh cfg m b)

/-- **Transparency, as an equation**: in a module that declares no jump primitive, the wrapped call
is `Module.call` with its result on the left. No hypothesis: no `Reloc`, no state relation. -/
theorem callJ_eq (cfg : SemCfg) {m : Module} (hm : m.usesJumps = false) (b : Bodies H W)
    (c : CallTarget) : callBig (semJ cfg m b) c = Sum.inl <$> Module.call cfg m c := by
  rw [semJ_of_usesJumps cfg hm b]
  exact callBig_withJump_noPrim _ _ (hooks_prim_none cfg hm b) (hooks_pre_fresh cfg m b) c

/-- **Every triple carries, by the equation**: a triple of `Module.call` in a module that declares no
jump primitive holds of the wrapped call, its postcondition `False` on a jump. No side condition. -/
theorem semJ_triple_eq (cfg : SemCfg) {m : Module} (hm : m.usesJumps = false) (b : Bodies H W)
    (c : CallTarget) {pre : Assn (StG H) Event} {post : Ret → Assn (StG H) Event}
    {EU : Outcome → StG H → List Event → Prop} {D : DivPost Event}
    (hsrc : Triple (Module.call cfg m c) pre post (EU, D)) :
    Triple (callBig (semJ cfg m b) c) pre (JumpPost post) (EU, D) := by
  rw [semJ_of_usesJumps cfg hm b]
  exact withJump_triple_eq _ _ (hooks_prim_none cfg hm b) (hooks_pre_fresh cfg m b) c hsrc

/-- **Transparency, as a refinement**: in a module that declares no jump primitive, every wrapped
call refines `Module.call`, the result on the left and the states equal, given `SemReloc`. Implied
by `callJ_eq`; it is the form that composes with other `FrameRefinedBy` steps. -/
theorem semJ_refines_call (cfg : SemCfg) {m : Module} (hm : m.usesJumps = false) (b : Bodies H W)
    {U : Outcome → Prop} (hR : SemReloc (H := H) cfg m) (c : CallTarget) :
    RefinedBy U JumpRet (· = ·) (Module.call cfg m c) (callBig (semJ cfg m b) c) := by
  rw [semJ_of_usesJumps cfg hm b]
  exact withJump_callBig_refines _ _ _ _ (jumpFree_of_usesJumps cfg hm b) hR.init hR.fstep
    hR.resume c trivial

/-- A triple carries through the refinement (`triple_of_refines`), for assertions blind to the
oracle, given `SemReloc`. -/
theorem semJ_triple (cfg : SemCfg) {m : Module} (hm : m.usesJumps = false) (b : Bodies H W)
    {U : Outcome → Prop} (hR : SemReloc (H := H) cfg m) (c : CallTarget)
    {pre : Assn (StG H) Event} {post : Ret → Assn (StG H) Event}
    {EU : Outcome → StG H → List Event → Prop} {D : DivPost Event}
    (hub : ∀ e s l, EU e s l → ¬ U e)
    (hpreInt : ∀ i i' env s l, pre ⟨i, env⟩ s l → pre ⟨i', env⟩ s l)
    (hpostInt : ∀ a i i' env s l, post a ⟨i', env⟩ s l → post a ⟨i, env⟩ s l)
    (hsrc : Triple (Module.call cfg m c) pre post (EU, D)) :
    Triple (callBig (semJ cfg m b) c) pre (JumpPost post) (EU, D) := by
  rw [semJ_of_usesJumps cfg hm b]
  exact withJump_triple_noPrim (U := U) _ _ (hooks_prim_none cfg hm b) (hooks_pre_fresh cfg m b)
    hR.init hR.fstep hR.resume c hub hpreInt hpostInt hsrc

/-- **The converse refinement**: in a module that declares no jump primitive, `Module.call` refines
the wrapped call, given `SemReloc` and the `Reloc` facts of the hooks a wrapped frame may run (`pre`
and `arrive`; no primitive's body runs). -/
theorem call_refines_semJ (cfg : SemCfg) {m : Module} (hm : m.usesJumps = false) (b : Bodies H W)
    {U : Outcome → Prop} (hR : SemReloc (H := H) cfg m)
    (rpre : ∀ fr a, Reloc ((hooks cfg m b).pre fr a))
    (rarr : ∀ fr a j, Reloc ((hooks cfg m b).arrive fr a j)) (c : CallTarget) :
    RefinedBy U (fun r' r => JumpRet r r') (· = ·) (callBig (semJ cfg m b) c)
      (Module.call cfg m c) := by
  rw [semJ_of_usesJumps cfg hm b]
  exact withJump_callBig_refines_rev _ _ _ _ (jumpFree_of_usesJumps cfg hm b) hR.init hR.fstep
    hR.resume rpre (fun c p hp => by simp [hooks_prim_none cfg hm b c] at hp) rarr c trivial

/-! ## Two modules that jump: module refinement -/

/-- **Module refinement, both modules jumping**: a frame-wise refinement between the plain semantics
of the two `forJumps` modules, and hooks that refine for related inputs (`HooksRefinedBy`: the
bodies' obligations), give refinement of every related wrapped call. -/
theorem callJ_refines {cfg cfg' : SemCfg} {ms mt : Module} {bs bt : Bodies H W}
    {U : Outcome → Prop} {Rs : StG H → StG H → Prop} {RC : CallTarget → CallTarget → Prop}
    {RF : CallFrame → CallFrame → Prop} {Rv : Ret → Ret → Prop} {RJ : LongJmp → LongJmp → Prop}
    {RA : JmpSt W → JmpSt W → Prop}
    (h : FrameRefinedBy RC RF Rv U Rs (sem cfg ms.forJumps) (sem cfg' mt.forJumps))
    (hH : HooksRefinedBy RC RF Rv RJ RA U Rs (hooks cfg ms bs) (hooks cfg' mt bt))
    {c c' : CallTarget} (hc : RC c c') :
    RefinedBy U (SumRel Rv RJ) Rs (callBig (semJ cfg ms bs) c) (callBig (semJ cfg' mt bt) c') :=
  withJump_callBig_congr h hH c c' hc

/-! ## A module that declares primitives: the calls that reach none -/

/-- **Calls that reach no primitive**, in a module that may jump elsewhere: under `JumpFreeOn` on a
set of calls `Q` and frames `P`, every call in `Q` of `semJ` refines the same call of the plain
semantics of `m.forJumps`. For LLVM, `Q` is the calls into a set of functions closed under the
module's call graph, indirect calls included, that holds no primitive; `JumpFreeOn`'s field `prim`
is then `classify m c = none` on `Q` (`hooks_prim_eq_none`). -/
theorem semJ_refines_call_on (cfg : SemCfg) (m : Module) (b : Bodies H W) (Q : CallTarget → Prop)
    (P : CallFrame → Prop) (hP : JumpFreeOn (sem cfg m.forJumps) (hooks cfg m b) Q P)
    {U : Outcome → Prop} (hR : SemReloc (H := H) cfg m.forJumps) (c : CallTarget) (hc : Q c) :
    RefinedBy U JumpRet (· = ·) (Module.call cfg m.forJumps c) (callBig (semJ cfg m b) c) :=
  withJump_callBig_refines _ _ Q P hP hR.init hR.fstep hR.resume c hc

end

end LLVM2Lean.IR.Sjlj
