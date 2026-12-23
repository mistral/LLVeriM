import LLVM2Lean.IR.CallKept.Resume
import LLVM2Lean.IR.CallKept.Inst
import LLVM2Lean.IR.CallKept.Intrinsic
import LLVM2Lean.IR.Spec.MemModel.Ops

/-!
# The `fnStep` obligation: one step of a defined function's frame

From a running frame's assertion (`FnKept g`), one step of a defined function's frame (`fnStep`,
`IR/Sem/Step.lean`) ends in its activation's assertion again, in the call's postcondition, or in
the link of a suspension (`StepA m g`):

* an instruction other than a call or an `alloca` keeps `CallKept`, its effect check too
  (`inst_exec_keeps`, `checkInstEffect_keeps`); an `alloca` charges `used` without moving the
  frame's `usedAt` (`fnKept_charge`, `IR/CallKept/Mem.lean`), then adds a fresh block to the
  running frame's memory frame (`fnKept_alloca`);
* `br`, `condBr`, `switch` and `indirectbr` read the scope, the memory and the address table and
  jump (`takeJump`); `unreachable` is UB; `ret` and `resume` end the frame (`leave`: the
  `dead_on_*` parameters and the `initializes` shadows keep `CallKept`, and the pop gives the
  call's postcondition, `post_popFrame`);
* a `call` or an `invoke` begins (`beginCall`): its arguments are checked and its `byval` copies
  made, each keeping `CallKept` (`IR/CallKept/Attrs.lean`: a copy is a fresh block owned by no
  frame), and the copies' charge moves `used` only (`fnKept_evalCallArgs`); an intrinsic runs inline, with the caller's stack hidden around it when
  it is a `tail` memory intrinsic (`fnKept_hidden_bind`, `IR/CallKept/Tail.lean`); any other callee
  suspends the frame, after a `tail` call has hidden its stack (`suspKept_hideFrame`,
  `kt_hide_suspend`) or with nothing hidden (`FnKept.suspKept`; an `invoke` is never a `tail`
  call).

The proofs walk each `do` block with `kt_step`: a throw ends a branch, a prefix that keeps
`CallKept` (`keeps_close`) is passed, a case split or a join point is opened.

The last section proves the two halves of `freeCopy`'s guard at their sites: the copies a suspended
call made are marked as copies (`kt_fnStep_copies`), and where they still are, the free is the
layer's operation (`argAtExit_freeCopy_eq`). `callInst_freeCopy` (`IR/CallKept/Steps.lean`) links
them at every call instruction of the reference run (`runAt_callInst_freeCopy`,
`IR/CallKept/Owned.lean`).
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst
variable {w : Who}

/-! ## A tactic for a running frame's `do` blocks -/

/-- Decompose a `Keeps` goal on a `do` block as far as it goes, by `repeat'`: the `ck_keeps` steps
with the lemmas of the operands, the attribute checks and the parameters' ends. Goals no step
applies to are left open; the tactic does not fail on its own. Inside `kt_step` it runs under
`case`, which fails unless it closes every goal. -/
syntax "keeps_close" : tactic
macro_rules
  | `(tactic| keeps_close) => `(tactic| (repeat' (first
      | keeps_struct
      | with_reducible exact keeps_opdEval
      | with_reducible exact keeps_opdEvalList
      | with_reducible exact keeps_asInt
      | with_reducible exact keeps_asPtr
      | with_reducible exact keeps_asCond
      | with_reducible exact keeps_getDefined
      | with_reducible exact keeps_blockQ
      | with_reducible exact keeps_takeJump
      | with_reducible exact keeps_checkAttrs _ _ _
      | with_reducible exact keeps_checkAttrsAll
      | with_reducible exact keeps_callResult
      | with_reducible exact keeps_exitParams _ _
      | with_reducible exact keeps_func? _ _
      | with_reducible exact keeps_decl? _ _
      | with_reducible exact Keeps.getAddrs
      | with_reducible exact Keeps.chooseInt
      | with_reducible exact keeps_resolve
      | with_reducible exact keeps_codeTy _
      | with_reducible exact keeps_codeParamAttrs _
      | with_reducible exact keeps_codeRetAttrs _
      | with_reducible exact keeps_targetRetAttrs
      | with_reducible exact keeps_evalCallArgs _ _
      | with_reducible exact keeps_excBlock
      | with_reducible exact keeps_thrownType
      | with_reducible exact keeps_checkEffect
      | with_reducible exact keeps_checkRead
      | with_reducible exact keeps_poisonInits
      | with_reducible exact keeps_storeBackRead
      | with_reducible exact keeps_checkDerefBytes _ _ _ _
      | with_reducible exact keeps_byvalForbidden
      | with_reducible exact keeps_applyPoison _ _
      | ck_keeps_leaf)))

/-- One step of a state-triple proof of a `do` block whose precondition `CallKept` extends (`hP`,
as `Keeps.kt_bind` asks): a throw, a prefix that keeps `CallKept`, a case split, a join point. -/
syntax "kt_step" term : tactic
macro_rules
  | `(tactic| kt_step $hP) => `(tactic| first
      | with_reducible exact KT.ub_bind _
      | with_reducible exact KT.unsupported_bind _
      | with_reducible exact KT.throwIllFormed_bind _
      | with_reducible exact KT.throw_bind _
      | with_reducible exact KT.ub _
      | with_reducible exact KT.unsupported _
      | with_reducible exact KT.throwIllFormed _
      | with_reducible exact KT.throw _
      | (with_reducible refine Keeps.kt_bind ?kx $hP fun _ => ?_
         case kx => keeps_close)
      | split
      | dsimp only)

/-- `kt_step` from a running frame's assertion (from the snapshot `g`). -/
macro "fk_step" g:term : tactic => `(tactic| kt_step (fnKept_ext $g))

/-- `resume`'s check of its payload (`Eh.checkResume`) reads the exception's block. -/
theorem keeps_checkResume {e : Val} : Keeps (Eh.checkResume e) := by
  unfold Eh.checkResume
  keeps_close

/-! ## `alloca` -/

/-- **`allocaStep`** keeps a running frame's assertion. -/
theorem fnKept_allocaStep (g : Glob) (cfg : SemCfg) (ρ : Env) (static sd : Bool) (t : Ty)
    (cw : Nat) (count : Opd) (align : Nat) :
    KT (fun s => FnKept g (globOf s.mem)) (allocaStep cfg ρ static sd t cw count align)
      (fun _ s => FnKept g (globOf s.mem)) := by
  unfold allocaStep
  simp only [stackWrite_charge]
  refine keeps_opdEval.kt_bind (fnKept_ext g) fun _ => ?_
  refine keeps_asInt.kt_bind (fnKept_ext g) fun _ => ?_
  refine keeps_getDefined.kt_bind (fnKept_ext g) fun _ => ?_
  repeat' (first
    | exact KT.bind (R := fun _ s => FnKept g (globOf s.mem))
        (KT.memWrite fun _ h _ hm => fnKept_charge h hm) fun _ =>
        KT.bind (R := fun _ s => FnKept g (globOf s.mem))
          (KT.liftMem fun _ h _ _ hm => fnKept_alloca h hm) fun _ => KT.pure _ fun _ h => h
    | fk_step g)

/-! ## Ending the frame: `leave` -/

/-- One step of `kt_leave`'s walk: the pop and the return, the outer frame's check after the
pop, or `fk_step`. -/
macro "leave_step " g:term : tactic => `(tactic| first
    | exact (post_popFrame $g).bind fun _ => KT.pure _ fun _ h => h
    | with_reducible exact (post_popFrame $g).bind fun _ => KT.unsupported_bind _
    | (refine (post_popFrame $g).bind fun _ =>
          KT.bind (R := fun _ s => Post $g s) ?_ fun _ => KT.pure _ fun _ h => h
       refine KT.get.bind fun _ => ?_
       split
       · exact KT.unsupported _
       · exact KT.pure _ fun _ h => h.2)
    | fk_step $g)

/-- `kt_leave` for an unwinding: the `nounwind` check, then the parameters' ends and the pop, a
join point walked once. -/
theorem kt_leave_unwind (m : Module) (g : Glob) (fn : Func) (ρ : Env) (e : Val) :
    KT (fun s => FnKept g (globOf s.mem)) (leave fn ρ (.unwind e)) (StepA m g) := by
  unfold leave
  dsimp (config := { zeta := false }) only
  lift_lets; extract_lets jp0 jp
  have hjp : ∀ x, KT (fun s => FnKept g (globOf s.mem)) (jp x) (StepA m g) := by
    intro x; simp only [jp, jp0]; repeat' leave_step g
  clear_value jp
  repeat' (first | with_reducible exact hjp _ | leave_step g)

/-- `kt_leave` for a return: the `noreturn` check, then the parameters' ends, the pop and the outer
frame's check, a join point walked once. -/
theorem kt_leave_ret (m : Module) (g : Glob) (fn : Func) (ρ : Env) (v : Val) :
    KT (fun s => FnKept g (globOf s.mem)) (leave fn ρ (.ret v)) (StepA m g) := by
  unfold leave
  dsimp (config := { zeta := false }) only
  lift_lets; extract_lets jp0 jp
  have hjp : ∀ x, KT (fun s => FnKept g (globOf s.mem)) (jp x) (StepA m g) := by
    intro x; simp only [jp, jp0]; repeat' leave_step g
  clear_value jp
  repeat' (first | with_reducible exact hjp _ | leave_step g)

/-- **`leave`**: the checks and the parameters' ends keep `CallKept`, the pop ends the call. -/
theorem kt_leave (m : Module) (g : Glob) (fn : Func) (ρ : Env) (r : Ret) :
    KT (fun s => FnKept g (globOf s.mem)) (leave fn ρ r) (StepA m g) := by
  cases r with
  | unwind e => exact kt_leave_unwind m g fn ρ e
  | ret v => exact kt_leave_ret m g fn ρ v

/-- A jump continues a defined function's frame (`StepA`). -/
theorem kt_takeJump_step {m : Module} {g : Glob} {fn : Func} {fr : FnFrame} {ρ : Env}
    {vis pushed : List Val} {j : Jump} :
    KT (fun s => FnKept g (globOf s.mem))
      (takeJump fn fr ρ vis pushed j >>= fun x => pure (Sum.inl x)) (StepA m g) :=
  kt_takeJump_sumInl fun _ _ h => h

/-! ## Beginning a call -/

/-- **A call's arguments** keep a running frame's assertion: the checks and the copies keep
`CallKept`, the copies' charge moves `used` only (`fnKept_charge`). -/
theorem fnKept_evalCallArgs (g : Glob) {cfg : SemCfg} {n : Nat} {ρ : Env} {ps : List ParamAttrs}
    {i : Nat} {as : List Arg} {pend : Option String} :
    KT (fun s => FnKept g (globOf s.mem)) (evalCallArgs cfg n ρ ps i as pend)
      (fun _ s => FnKept g (globOf s.mem)) := by
  unfold evalCallArgs
  refine (keeps_checkCallArgs i as).kt_bind (fnKept_ext g) fun _ => ?_
  refine (keeps_checkStoreBacks _).kt_bind (fnKept_ext g) fun _ => ?_
  refine (keeps_raiseRefused _).kt_bind (fnKept_ext g) fun _ => ?_
  refine (KT.chargeCopies (Q' := fun _ s => FnKept g (globOf s.mem)) (fun _ _ h => h)
    fun _ h _ hm => fnKept_charge h hm).bind fun _ => ?_
  exact (keeps_makeCopies _ _).fnKept g

/-- **A `tail` `va_start`'s tag check** (`vaTailTag`) keeps a running frame's assertion: the check
keeps `CallKept` between a hide and a reveal (`fnKept_hidden_bind`). -/
theorem fnKept_vaTailTag (g : Glob) (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic)
    (args : List Val) :
    KT (fun s => FnKept g (globOf s.mem)) (vaTailTag fn ρ tl i args : M Unit)
      (fun _ s => FnKept g (globOf s.mem)) := by
  unfold vaTailTag
  split
  · split
    · rename_i q
      have h := fnKept_hidden_bind (w := w) (g := g) (fn := fn) (ρ := ρ) (x := checkR q 24 1 .write)
        (f := fun _ => (pure () : M Unit)) (Q := fun _ s => FnKept g (globOf s.mem)) keeps_checkR
        fun _ => KT.pure _ fun _ h => h
      simpa only [bind_pure_unit] using h
    · exact KT.pure _ fun _ h => h
  · exact KT.pure _ fun _ h => h

/-- **`beginCall`** keeps a running frame's assertion: the checks, the callee's lookups and the
arguments keep `CallKept`, the copies' charge the running frame's assertion; an intrinsic keeps the running frame's assertion (`intrinsic_fnKept`),
and a `tail` memory intrinsic keeps `CallKept` between a hide and a reveal
(`intrinsic_keeps_of_mem`, `fnKept_hidden_bind`). -/
theorem fnKept_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) (g : Glob) :
    KT (fun s => FnKept g (globOf s.mem)) (beginCall cfg m fn ρ c)
      (fun _ s => FnKept g (globOf s.mem)) := by
  unfold beginCall
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible refine (fnKept_evalCallArgs g).bind fun _ => ?_
    | with_reducible refine (fnKept_vaTailTag g _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine (keeps_checkCallArgs _ _).kt_bind (fnKept_ext g) fun _ => ?_
    | with_reducible refine (keeps_checkStoreBacks _).kt_bind (fnKept_ext g) fun _ => ?_
    | with_reducible refine fnKept_hidden_bind (intrinsic_keeps_of_mem _ _ _ _ ?_) fun _ => ?_
    | with_reducible refine (intrinsic_fnKept _ _ _ _ _).bind fun _ => ?_
    | with_reducible exact KT.unsupported_bind _
    | rw [bind_assoc]
    | fk_step g)
  -- The hidden intrinsic accesses memory: the hide's test.
  all_goals simp_all

/-! ## The suspension of a call -/

/-- **A `tail` call suspends the frame** with its stack hidden (`suspKept_hideFrame`): the link
of a frame of the same function and scope whose `tail` flag is set. -/
theorem kt_hide_suspend {m : Module} {g : Glob} {fn : Func} {fr : FnFrame}
    (hf : m.funcs[fr.fn]? = some fn) {f : Unit → M StepRes}
    (hk : ∀ u, KT (fun s => SuspKept m g { fr with tail := true } (globOf s.mem)) (f u)
      (StepA m g)) :
    KT (fun s => FnKept g (globOf s.mem)) (hideFrame fn fr.env true >>= f) (StepA m g) :=
  (suspKept_hideFrame (m := m) (fr := { fr with tail := true }) hf rfl rfl).bind hk

/-- The callee's return attributes, read while the frame is suspended. -/
theorem kt_retAttrs_susp {m : Module} {g : Glob} {fr : FnFrame} {t : CallTarget}
    {f : ParamAttrs → M StepRes} {Q : StepRes → St → Prop}
    (hf : ∀ a, KT (fun s => SuspKept m g fr (globOf s.mem)) (f a) Q) :
    KT (fun s => SuspKept m g fr (globOf s.mem)) (t.retAttrs m >>= f) Q :=
  keeps_targetRetAttrs.kt_bind (fun _ _ h hk => h.callKept hk) hf

/-- A step that continues the frame. -/
theorem kt_pure_fn {m : Module} {g : Glob} {fr' : FnFrame} :
    KT (fun s => FnKept g (globOf s.mem)) (pure (Sum.inl (CallFrame.fn fr')) : M StepRes)
      (StepA m g) :=
  KT.pure _ fun _ h => h

/-- A call that hides nothing suspends the frame: its running assertion is the link. -/
theorem kt_pure_susp {m : Module} {g : Glob} {t : CallTarget} {fr' : FnFrame} :
    KT (fun s => FnKept g (globOf s.mem))
      (pure (Sum.inr (Sum.inr (t, CallFrame.fn fr'))) : M StepRes) (StepA m g) :=
  KT.pure _ fun _ h => FnKept.suspKept fr' h

/-- A `tail` call suspends the frame with the link its hide made. -/
theorem kt_pure_susp_tail {m : Module} {g : Glob} {fr : FnFrame} {t : CallTarget} {fr' : FnFrame}
    (hfn : fr'.fn = fr.fn) (he : fr'.env = fr.env) (ht : fr'.tail = true) :
    KT (fun s => SuspKept m g { fr with tail := true } (globOf s.mem))
      (pure (Sum.inr (Sum.inr (t, CallFrame.fn fr'))) : M StepRes) (StepA m g) :=
  KT.pure _ fun _ h => h.of_eq hfn he ht

/-- A step's postcondition at a suspension only: `Q` of the call target and the suspended frame. The
`byval` copies of a suspended call (`SuspCopies`, below) and the caller's relation (`CallerSusp`,
`IR/CallKept/Steps.lean`) are such postconditions. -/
def SuspPost (Q : CallTarget → FnFrame → St → Prop) (r : StepRes) (s : St) : Prop :=
  ∀ t fr', r = .inr (.inr (t, .fn fr')) → Q t fr' s

section SuspPost
variable {P : St → Prop} {Q : CallTarget → FnFrame → St → Prop}

theorem kt_susp_inl {f : CallFrame} : KT P (pure (Sum.inl f) : M StepRes) (SuspPost Q) :=
  KT.pure _ fun _ _ _ _ ht => by cases ht

theorem kt_susp_ret {r : Ret} : KT P (pure (Sum.inr (Sum.inl r)) : M StepRes) (SuspPost Q) :=
  KT.pure _ fun _ _ _ _ ht => by cases ht

theorem kt_leave_susp {fn : Func} {ρ : Env} {r : Ret} : KT P (leave fn ρ r) (SuspPost Q) := by
  unfold leave
  repeat' (first
    | with_reducible exact kt_susp_ret
    | kt_step (fun _ _ h _ => h)
    | with_reducible refine KT.any_bind fun _ => ?_)

end SuspPost

/-! ## The `fnStep` obligation -/

/-- **The `fnStep` obligation**: one step of a defined function's frame keeps its activation's
assertion, ends the call (`Post`), or suspends it with the link to the callee's snapshot. -/
theorem fnStep_kept (cfg : SemCfg) (m : Module) (g : Glob) (fr : FnFrame) :
    KT (FrameA g (.fn fr)) (fnStep cfg m fr) (StepA m g) := by
  refine KT.conseq (P := fun s => FnKept g (globOf s.mem)) ?_ (fun _ h => h) (fun _ _ h => h)
  unfold IR.fnStep
  refine KT.bind kt_funcQ fun fn => KT.intro fun s₀ ⟨hf, hs₀⟩ => ?_
  refine KT.conseq (P := fun s => FnKept g (globOf s.mem)) ?_ (fun _ h => h ▸ hs₀)
    (fun _ _ h => h)
  repeat' (first
    | with_reducible exact kt_pure_fn
    | with_reducible exact kt_pure_susp
    | with_reducible exact kt_pure_susp_tail rfl rfl ‹_›
    | with_reducible refine kt_retAttrs_susp fun _ => ?_
    | with_reducible refine keeps_checkResume.kt_bind (fnKept_ext g) fun _ => ?_
    | with_reducible exact kt_takeJump_step
    | with_reducible exact kt_leave m g _ _ _
    | with_reducible refine (fnKept_allocaStep g _ _ _ _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine (fnKept_beginCall _ _ _ _ _ g).bind fun _ => ?_
    | with_reducible refine (checkInstEffect_keeps _ _).kt_bind (fnKept_ext g) fun _ => ?_
    | with_reducible refine (inst_exec_keeps _ _ _ _ _ _).kt_bind (fnKept_ext g) fun _ => ?_
    | with_reducible refine kt_hide_suspend hf fun _ => ?_
    | fk_step g)

/-! ## `freeCopy`'s guard at its call site

`freeCopy`'s guard (`memWrite_freeCopy_eq`, `IR/Spec/MemModel/Ops.lean`) is that the block is
marked as a `byval` copy where it is freed (`Mem.copyAt`; `argAtExit`, in `fnResume`). Its two
halves, at the real sites:

* **made marked** (`beginCall`): `allocCopy` marks its block (`Mem.allocCopy_copyAt`). A step that
  suspends the frame on a call then leaves the call's `byval` arguments marked
  (`kt_fnStep_copies`);
* **still marked at the free**: the mark is a static field (`stat`), so every step's `GRel` keeps
  it. The callee keeps `CallKept` (`CopiesOK.callKept`), a `tail` call's reveal sets `hidden`
  flags only (`copiesOK_hideFrame`), and each argument's end keeps the others'
  (`kt_argAtExit_copies`); where the copy is still marked, its end is the layer's `Op.freeCopy`
  (`argAtExit_freeCopy_eq`).

The halves are linked at the caller's level, not in the frame assertions: `callInst_freeCopy`
(`IR/CallKept/Steps.lean`) composes `kt_fnStep_copies`, the callee's `CallKept` (`Module.call_kept`,
`CopiesOK.callKept`) and `fnResume_eq_layer`. The chain is stated from `OwnedLt` at the call
instruction's start, the state predicate of the layer equivalence (`IR/CallKept/Layer.lean`); the
mark does not need it. `OwnedLt` holds at every configuration of the reference run, from the empty
memory through module initialisation (`runAt_reach_ownedLt`, `IR/CallKept/Owned.lean`), so the guard
holds at every call instruction of that run with no hypothesis (`runAt_callInst_freeCopy`), and the
whole reference run equals the run of the layer semantics `semL` (`runAt_eq_layer`,
`IR/CallKept/Layer.lean`). -/

/-- **A `byval` copy is owned by no frame**, without `Mem.Wf`: given `OwnedLt` where it is made
(`Mem.Wf.allocCopy_not_owned` assumes `Mem.Wf`). -/
theorem allocCopy_ownedLt {mm mm' : Mem} {size align c : Nat} {bs : List Byte} {p : Ptr}
    (h : OwnedLt (globOf mm)) (hc : mm.allocCopy size align bs c = .ok (p, mm')) :
    p.blk ∉ (globOf mm').owned ∧ OwnedLt (globOf mm') := by
  have hk := callKept_allocCopy hc
  refine ⟨fun ho => ?_, h.callKept hk⟩
  have ho' := hk.owned_eq ▸ ho
  obtain ⟨x, -, rfl, -⟩ := Mem.allocCopy_eq_ok hc
  have := h _ ho'
  simp [globOf] at this

/-- A `byval` argument `v` checked against the attributes `as` (`checkAttrsAll`): if one of them
is `byval`, the value is a copy, marked as one in `g` (`Glob.copyAt`). -/
def CopyOK (as : List ParamAttrs) (v : Val) (g : Glob) : Prop :=
  as.any (·.byval.isSome) = true → ∀ q : Ptr, v = .ptr (.val q) → g.copyAt q.blk = true

/-- The arguments `xs` of a call whose call-site arguments are `args`: the `byval` ones (those the
call frees, `argAtExit`) are marked as copies in `g`. -/
def CopiesOK (args : List Arg) (xs : List Val) (g : Glob) : Prop :=
  ∀ a x, (a, x) ∈ args.zip xs → a.attrs.byval.isSome = true →
    ∀ q : Ptr, x = .ptr (.val q) → g.copyAt q.blk = true

theorem CopyOK.callKept {as : List ParamAttrs} {v : Val} {g g' : Glob} (h : CopyOK as v g)
    (hk : CallKept g g') : CopyOK as v g' :=
  fun hb q hq => Glob.copyAt_of_grel hk.grel (h hb q hq)

theorem CopiesOK.callKept {args : List Arg} {xs : List Val} {g g' : Glob}
    (h : CopiesOK args xs g) (hk : CallKept g g') : CopiesOK args xs g' :=
  fun a x hm hb q hq => Glob.copyAt_of_grel hk.grel (h a x hm hb q hq)

theorem any_byval_of_findSome?_none {as : List ParamAttrs} (h : as.findSome? (·.byval) = none) :
    as.any (·.byval.isSome) = false := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.findSome?_cons] at h
    split at h
    · cases h
    · rename_i hn
      simp only [List.any_cons, Bool.or_eq_false_iff]
      exact ⟨by simp [hn], ih h⟩

theorem CopyOK.of {as : List ParamAttrs} {v : Val} {g : Glob}
    (h : ∀ q : Ptr, v = .ptr (.val q) → g.copyAt q.blk = true) : CopyOK as v g :=
  fun _ => h

theorem CopyOK.of_any_false {as : List ParamAttrs} {v : Val} {g : Glob}
    (h : as.any (·.byval.isSome) = false) : CopyOK as v g :=
  fun hb => by rw [h] at hb; cases hb

/-- `OwnedLt` and a `CallKept`-stable `R` are extended by `CallKept`. -/
theorem ownedR_ext {R : St → Prop}
    (hR : ∀ s₀ s, R s₀ → CallKept (globOf s₀.mem) (globOf s.mem) → R s) (s₀ s : St)
    (h : OwnedLt (globOf s₀.mem) ∧ R s₀) (hk : CallKept (globOf s₀.mem) (globOf s.mem)) :
    OwnedLt (globOf s.mem) ∧ R s :=
  ⟨h.1.callKept hk, hR s₀ s h.2 hk⟩

/-- **What the check pass leaves for a `byval` argument** (`checkArg`, `ArgPre`): a copy to make,
a value that is not a pointer with provenance (the call is then UB before any copy), or a refusal
(the call is then `unsupported` before any copy). -/
def ArgIsCopy : ArgPre → Prop
  | .copy .. => True
  | .val v => ∀ q : Ptr, v ≠ .ptr (.val q)
  | .storeBack .. => False
  | .refused _ => True

/-- A checked argument `x` against the attributes `as`: if one of them is `byval`, `x` is a copy
to make (`ArgIsCopy`). -/
def ArgCopyOK (as : List ParamAttrs) (x : ArgPre) : Prop :=
  as.any (·.byval.isSome) = true → ArgIsCopy x

/-- The checked arguments `xs` of a call whose call-site arguments are `args`: the `byval` ones are
copies to make. -/
def PreCopiesOK : List Arg → List ArgPre → Prop
  | a :: as, x :: xs => (a.attrs.byval.isSome = true → ArgIsCopy x) ∧ PreCopiesOK as xs
  | _, _ => True

theorem ArgCopyOK.copy {as : List ParamAttrs} {n al : Nat} {bs : List Byte} {pz : Option InitPz}
    {src : Ptr} : ArgCopyOK as (.copy n al bs pz src) :=
  fun _ => trivial

theorem ArgCopyOK.refused {as : List ParamAttrs} {why : String} : ArgCopyOK as (.refused why) :=
  fun _ => trivial

/-- An argument the call does not act on that is not a pointer with provenance (`argPre`): its
value or a refusal, never a pointer to copy. -/
theorem ArgCopyOK.ofArgPre {what : String} {as : List ParamAttrs} {v : Val}
    (hv : ∀ q : Ptr, v ≠ .ptr (.val q)) : ArgCopyOK as (IR.argPre what as v) := by
  unfold IR.argPre
  split
  · split
    · exact fun _ => trivial
    · exact fun _ q hq => by cases hq
  · exact fun _ => hv

theorem ArgCopyOK.of_any_false {as : List ParamAttrs} {x : ArgPre}
    (h : as.any (·.byval.isSome) = false) : ArgCopyOK as x :=
  fun hb => by rw [h] at hb; cases hb

section Copies
variable {R : St → Prop} (hR : ∀ s₀ s, R s₀ → CallKept (globOf s₀.mem) (globOf s.mem) → R s)
include hR

/-- **`abiCheck`**: a `byval` argument leaves a copy to make. -/
theorem kt_abiCheck_copy {what : String} {as : List ParamAttrs} {need : Nat} {p : Ptr} :
    KT (fun s => OwnedLt (globOf s.mem) ∧ R s) (abiCheck what as need p)
      (fun x s => (OwnedLt (globOf s.mem) ∧ R s) ∧ ArgCopyOK as x) := by
  unfold abiCheck
  simp only [access_mem, memAccess_byvalBytes, checkR_mem]
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => ⟨h, ArgCopyOK.copy⟩
    | with_reducible exact KT.pure _ fun _ h => ⟨h, ArgCopyOK.refused⟩
    | with_reducible exact KT.pure _ fun _ h =>
        ⟨h, ArgCopyOK.of_any_false (any_byval_of_findSome?_none ‹_›)⟩
    | kt_step (ownedR_ext hR))

/-- **`checkAbi`**: a `byval` argument leaves a copy to make, or a value that is not a pointer with
provenance. -/
theorem kt_checkAbi_copy {what : String} {as : List ParamAttrs} {v : Val} :
    KT (fun s => OwnedLt (globOf s.mem) ∧ R s) (checkAbi what as v)
      (fun x s => (OwnedLt (globOf s.mem) ∧ R s) ∧ ArgCopyOK as x) := by
  unfold checkAbi
  split
  · split
    · split
      · exact kt_abiCheck_copy hR
      · rename_i hg
        refine KT.pure _ fun _ h => ⟨h, ArgCopyOK.of_any_false ?_⟩
        cases hb : as.any (·.byval.isSome)
        · rfl
        · exact absurd (ParamAttrs.derefChecked_of_byval hb) hg
    · rename_i hv
      exact KT.pure _ fun _ h => ⟨h, ArgCopyOK.ofArgPre hv⟩
  · rename_i ha
    refine KT.pure _ fun _ h => ⟨h, ArgCopyOK.of_any_false ?_⟩
    simp only [Bool.not_eq_true, List.any_eq_false, ParamAttrs.abiAction, Bool.or_eq_false_iff]
      at ha ⊢
    exact fun a h => by simp [(ha a h).1.1]

/-- **`checkArg`**: a `byval` argument leaves a copy to make, or a value that is not a pointer
with provenance. -/
theorem kt_checkArg_copy {what : String} {as : List ParamAttrs} {v : Val} :
    KT (fun s => OwnedLt (globOf s.mem) ∧ R s) (checkArg what as v)
      (fun x s => (OwnedLt (globOf s.mem) ∧ R s) ∧ ArgCopyOK as x) := by
  unfold checkArg
  exact keeps_checkAttrsAll.kt_bind (ownedR_ext hR) fun _ => kt_checkAbi_copy hR

/-- The copy itself (`makeCopies`' `allocCopy`), marked as one. -/
theorem kt_allocCopy_copy {size al c : Nat} {bs : List Byte} :
    KT (fun s => OwnedLt (globOf s.mem) ∧ R s) (liftMem (·.allocCopy size al bs c))
      (fun q s => (OwnedLt (globOf s.mem) ∧ R s) ∧ (globOf s.mem).copyAt q.blk = true) :=
  KT.liftMem fun s h q mm' hc => by
    have hk := callKept_allocCopy hc
    exact ⟨⟨h.1.callKept hk, hR s _ h.2 hk⟩, by rw [copyAt_glob]; exact Mem.allocCopy_copyAt hc⟩

end Copies

/-- **The check pass of a call's arguments**: the `byval` ones (the call site's) leave copies to
make. -/
theorem kt_checkCallArgs_pre {ρ : Env} {ps : List ParamAttrs} :
    ∀ (i : Nat) (as : List Arg) (R : St → Prop),
      (∀ s₀ s, R s₀ → CallKept (globOf s₀.mem) (globOf s.mem) → R s) →
      KT (fun s => OwnedLt (globOf s.mem) ∧ R s) (checkCallArgs ρ ps i as)
        (fun xs s => (OwnedLt (globOf s.mem) ∧ R s) ∧ PreCopiesOK as xs)
  | _, [], R, _ => by
    unfold checkCallArgs
    exact KT.pure _ fun _ h => ⟨h, trivial⟩
  | i, ⟨t, o, a⟩ :: as, R, hR => by
    unfold checkCallArgs
    refine keeps_opdEval.kt_bind (ownedR_ext hR) fun v => ?_
    refine (kt_checkArg_copy hR).bind fun x => ?_
    refine KT.conseq (P := fun s => OwnedLt (globOf s.mem) ∧
        (R s ∧ ArgCopyOK [a, ps.getD i {}] x)) ?_
      (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) (fun _ _ h => h)
    refine (kt_checkCallArgs_pre (i + 1) as _ fun s₀ s h hk =>
      ⟨hR s₀ s h.1 hk, h.2⟩).bind fun xs => KT.pure _ fun _ h => ⟨⟨h.1.1, h.1.2.1⟩, ?_, h.2⟩
    exact fun hb => h.1.2.2 (by simp [hb])

/-- **The write pass of a call's arguments**: the `byval` ones (copies to make) are marked copies
when `makeCopies` ends. -/
theorem kt_makeCopies_copies (pre : List ArgPre) :
    ∀ (xs : List ArgPre) (as : List Arg) (R : St → Prop),
      (∀ s₀ s, R s₀ → CallKept (globOf s₀.mem) (globOf s.mem) → R s) → PreCopiesOK as xs →
      KT (fun s => OwnedLt (globOf s.mem) ∧ R s) (makeCopies pre xs)
        (fun vs s => (OwnedLt (globOf s.mem) ∧ R s) ∧ CopiesOK as vs (globOf s.mem))
  | [], _, R, _, _ => by
    unfold makeCopies
    exact KT.pure _ fun _ h => ⟨h, fun _ _ hm => by simp at hm⟩
  | x :: xs, [], R, hR, _ =>
    (keeps_makeCopies pre (x :: xs)).kt fun _ s₀ s h hk =>
      ⟨ownedR_ext hR s₀ s h hk, fun _ _ hm => by simp at hm⟩
  | x :: xs, ⟨t, o, a⟩ :: as, R, hR, ⟨hx, hxs⟩ => by
    -- The rest of the arguments, with the head's value `v` whose mark `C` stays (`CallKept`).
    have rest : ∀ (v : Val) (C : Glob → Prop),
        (∀ g g', C g → CallKept g g' → C g') →
        (a.byval.isSome = true → ∀ q : Ptr, v = .ptr (.val q) → ∀ g, C g → g.copyAt q.blk = true) →
        KT (fun s => OwnedLt (globOf s.mem) ∧ R s ∧ C (globOf s.mem))
          (makeCopies pre xs >>= fun vs => pure (v :: vs))
          (fun vs s => (OwnedLt (globOf s.mem) ∧ R s) ∧
            CopiesOK (⟨t, o, a⟩ :: as) vs (globOf s.mem)) := by
      intro v C hC hv
      refine (kt_makeCopies_copies pre xs as (fun s => R s ∧ C (globOf s.mem))
        (fun s₀ s h hk => ⟨hR s₀ s h.1 hk, hC _ _ h.2 hk⟩) hxs).bind fun vs =>
        KT.pure _ fun _ h => ⟨⟨h.1.1, h.1.2.1⟩, ?_⟩
      intro a' x' hm hb q hq
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact hv hb q hq _ h.1.2.2
      · exact h.2 a' x' hm hb q hq
    cases x with
    | val u =>
      unfold makeCopies
      refine (rest u (fun _ => True) (fun _ _ _ _ => trivial) fun hb q hq => ?_).conseq
        (fun _ h => ⟨h.1, h.2, trivial⟩) (fun _ _ h => h)
      exact absurd hq (hx hb q)
    | copy n al bs pz src =>
      unfold makeCopies
      simp only [access_mem, memAccess_allocCopy, stackWrite_noteCopy]
      -- The order of the copy and the store-backs that overlap it: an internal choice, or none.
      refine Keeps.kt_bind ?_ (ownedR_ext hR) fun bs' => ?_
      · repeat' (first | keeps_struct | with_reducible exact Keeps.chooseInt | ck_keeps_leaf)
      refine Keeps.chooseInt.kt_bind (ownedR_ext hR) fun c => ?_
      refine (kt_allocCopy_copy hR).bind fun q => ?_
      refine (Keeps.memWrite fun mm mm' h => by cases h; exact callKept_setCopies _ _).kt_bind
        (P := fun s => (OwnedLt (globOf s.mem) ∧ R s) ∧ (globOf s.mem).copyAt q.blk = true)
        (fun s₀ s h hk => ⟨ownedR_ext hR s₀ s h.1 hk, Glob.copyAt_of_grel hk.grel h.2⟩)
        fun _ => ?_
      refine keeps_poisonInits.kt_bind
        (P := fun s => (OwnedLt (globOf s.mem) ∧ R s) ∧ (globOf s.mem).copyAt q.blk = true)
        (fun s₀ s h hk => ⟨ownedR_ext hR s₀ s h.1 hk, Glob.copyAt_of_grel hk.grel h.2⟩)
        fun _ => ?_
      exact (rest (.ptr (.val q)) (fun g => g.copyAt q.blk = true)
        (fun _ _ h hk => Glob.copyAt_of_grel hk.grel h)
        fun _ q' hq' _ hg => by cases hq'; exact hg).conseq
        (fun _ h => ⟨h.1.1, h.1.2, h.2⟩) (fun _ _ h => h)
    | storeBack p n mask =>
      unfold makeCopies
      simp only [access_mem, memAccess_storeBack]
      refine (Keeps.memWrite fun mm mm' h => by cases h; exact callKept_maskUnread _ _ _).kt_bind
        (ownedR_ext hR) fun _ => ?_
      refine (rest (.ptr (.val p)) (fun _ => True) (fun _ _ _ _ => trivial) fun hb => ?_).conseq
        (fun _ h => ⟨h.1, h.2, trivial⟩) (fun _ _ h => h)
      exact (hx hb).elim
    | refused why =>
      unfold makeCopies
      exact KT.unsupported _

/-- **The arguments of a call, at `beginCall`**: the `byval` ones (the call site's, those
`argAtExit` frees) are marked copies when `evalCallArgs` ends. -/
theorem kt_evalCallArgs_copies {cfg : SemCfg} {n : Nat} {ρ : Env} {ps : List ParamAttrs}
    (i : Nat) (as : List Arg) {pend : Option String} :
    KT (fun s => OwnedLt (globOf s.mem) ∧ True) (evalCallArgs cfg n ρ ps i as pend)
      (fun vs s => (OwnedLt (globOf s.mem) ∧ True) ∧ CopiesOK as vs (globOf s.mem)) := by
  have hR : ∀ s₀ s : St, True → CallKept (globOf s₀.mem) (globOf s.mem) → True :=
    fun _ _ _ _ => trivial
  unfold evalCallArgs
  refine (kt_checkCallArgs_pre i as _ hR).bind fun xs => KT.intro fun s₀ hs₀ => ?_
  refine KT.conseq (P := fun s => OwnedLt (globOf s.mem) ∧ True) ?_
    (fun _ h => by subst h; exact hs₀.1) (fun _ _ h => h)
  refine (keeps_checkStoreBacks xs).kt_bind (ownedR_ext hR) fun _ => ?_
  refine (keeps_raiseRefused xs).kt_bind (ownedR_ext hR) fun _ => ?_
  refine (KT.chargeCopies (Q' := fun _ s => OwnedLt (globOf s.mem) ∧ True) (fun _ _ h => h)
    fun _ h _ hm => by obtain rfl := charge_ok hm; exact ⟨h.1, trivial⟩).bind fun _ => ?_
  exact kt_makeCopies_copies xs xs as _ hR hs₀.2

/-- The suspension's half of `beginCall`: the arguments, the note of a variadic definition's
extra arguments (`vaNoteCall`, which keeps `CallKept`), then the call target. -/
theorem kt_evalCallArgs_target {cfg : SemCfg} {n : Nat} {ρ : Env} {ps : List ParamAttrs}
    {as : List Arg} {code : Code} {tys : List Ty} {site : FnAttrs} {fty : FnTy}
    {pend : Option String} :
    KT (fun s => OwnedLt (globOf s.mem) ∧ True)
      (evalCallArgs cfg n ρ ps 0 as pend >>= fun args => vaNoteCall fty code as >>= fun _ =>
        pure (Sum.inl { code, args, argTys := tys, site } : CallTarget ⊕ Val))
      (fun r s => ∀ t, r = .inl t → CopiesOK as t.args (globOf s.mem)) :=
  (kt_evalCallArgs_copies 0 as).bind fun args =>
    (keeps_vaNoteCall.kt (Q := fun _ s => CopiesOK as args (globOf s.mem))
      fun _ _ _ h hk => h.2.callKept hk).bind fun _ =>
    KT.pure _ fun _ h t ht => by cases ht; exact h

/-- An intrinsic's result makes no call target. -/
theorem kt_pure_inr {P : St → Prop} {v : Val} {Q : CallTarget → St → Prop} :
    KT P (pure (Sum.inr v) : M (CallTarget ⊕ Val)) (fun r s => ∀ t, r = .inl t → Q t s) :=
  KT.pure _ fun _ _ _ ht => by cases ht

/-- A call target resolved (`beginCall`'s `.inl`): the fact on it. -/
theorem KT.of_inl {α : Type} {tgt : CallTarget} {P : CallTarget → St → Prop} {x : M α}
    {Q : α → St → Prop} (h : KT (P tgt) x Q) :
    KT (fun s => ∀ t, (Sum.inl tgt : CallTarget ⊕ Val) = Sum.inl t → P t s) x Q :=
  h.conseq (fun _ h => h _ rfl) (fun _ _ h => h)

/-- **The copies a call's begin makes** (`beginCall`): when the call suspends on a target, its
`byval` arguments are marked copies. -/
theorem kt_beginCall_copies (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    KT (fun s => OwnedLt (globOf s.mem)) (beginCall cfg m fn ρ c)
      (fun r s => ∀ t, r = .inl t → CopiesOK c.args t.args (globOf s.mem)) := by
  refine KT.conseq (P := fun s => OwnedLt (globOf s.mem) ∧ True) ?_ (fun _ h => ⟨h, trivial⟩)
    (fun _ _ h => h)
  unfold beginCall
  repeat' (first
    | with_reducible exact kt_evalCallArgs_target
    | with_reducible refine (keeps_checkCallArgs _ _).kt_bind (ownedR_ext (R := fun _ => True) fun _ _ h _ => h) fun _ => ?_
    | with_reducible refine (keeps_checkStoreBacks _).kt_bind (ownedR_ext (R := fun _ => True) fun _ _ h _ => h) fun _ => ?_
    | with_reducible exact kt_pure_inr
    | kt_step (ownedR_ext (R := fun _ => True) fun _ _ h _ => h)
    | with_reducible refine KT.any_bind fun _ => ?_)

/-- **A `tail` call's hide and reveal set `hidden` flags only**: the copies stay marked. -/
theorem copiesOK_hideFrame {args : List Arg} {xs : List Val} {fn : Func} {ρ : Env} {h : Bool} :
    KT (fun s => CopiesOK args xs (globOf s.mem)) (hideFrame fn ρ h)
      (fun _ s => CopiesOK args xs (globOf s.mem)) :=
  KT.intro fun s₀ hs₀ => (hideFrame_mem fn ρ h s₀).conseq (fun _ h => h) fun _ s ⟨L, hs⟩ => by
    have h₁ : CopiesOK args xs
        (globOf (hideAll (byvalBlks fn ρ) h (hideAll (topBlks s₀.mem) h s₀.mem))) := by
      intro a x hm hb q hq
      have := hs₀ a x hm hb q hq
      rw [copyAt_glob] at this ⊢
      rw [copyAt_hideAll, copyAt_hideAll]
      exact this
    rw [hs]
    exact h₁.callKept (callKept_setNoModRef _ L h)

/-- The suspended frame's `byval` arguments are marked copies (vacuous for a step that does not
suspend). -/
def SuspCopies (r : StepRes) (g : Glob) : Prop :=
  ∀ t fr', r = .inr (.inr (t, .fn fr')) → CopiesOK fr'.site.args fr'.callArgs g

theorem kt_pure_nosusp_inl {P : St → Prop} {f : CallFrame} :
    KT P (pure (Sum.inl f) : M StepRes) (fun r s => SuspCopies r (globOf s.mem)) :=
  kt_susp_inl

theorem kt_pure_nosusp_ret {P : St → Prop} {r : Ret} :
    KT P (pure (Sum.inr (Sum.inl r)) : M StepRes) (fun r s => SuspCopies r (globOf s.mem)) :=
  kt_susp_ret

/-- The suspension of a call: the target's arguments are the frame's, the call site its `site`. -/
theorem kt_pure_susp_copies {c : Call} {t : CallTarget} {fr' : FnFrame} (hs : fr'.site = c)
    (ha : fr'.callArgs = t.args) :
    KT (fun s => CopiesOK c.args t.args (globOf s.mem))
      (pure (Sum.inr (Sum.inr (t, CallFrame.fn fr'))) : M StepRes)
      (fun r s => SuspCopies r (globOf s.mem)) :=
  KT.pure _ fun _ h _ _ ht => by cases ht; rw [hs, ha]; exact h

theorem kt_leave_nosusp {fn : Func} {ρ : Env} {r : Ret} {P : St → Prop} :
    KT P (leave fn ρ r) (fun r s => SuspCopies r (globOf s.mem)) :=
  kt_leave_susp

/-- **The copies of a suspended call** (`fnStep`): a step that suspends the frame on a call leaves
its `byval` arguments (`fr'.callArgs`, freed by `fnResume`) marked as copies. The rest of
`fnResume` keeps that until each is freed (`CopiesOK.callKept`, `copiesOK_hideFrame`,
`kt_argAtExit_copies`). Stated from `OwnedLt`, which the layer equivalence carries
(`IR/CallKept/Layer.lean`); the mark does not need it. -/
theorem kt_fnStep_copies (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    KT (fun s => OwnedLt (globOf s.mem)) (fnStep cfg m fr)
      (fun r s => SuspCopies r (globOf s.mem)) := by
  unfold IR.fnStep
  repeat' (first
    | with_reducible exact kt_pure_nosusp_inl
    | with_reducible exact kt_pure_nosusp_ret
    | with_reducible exact kt_leave_nosusp
    | with_reducible exact kt_pure_susp_copies rfl rfl
    | with_reducible refine (kt_beginCall_copies _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine KT.of_inl ?_
    | with_reducible refine copiesOK_hideFrame.bind fun _ => ?_
    | with_reducible refine keeps_targetRetAttrs.kt_bind (fun _ _ h hk => CopiesOK.callKept h hk) fun _ => ?_
    | kt_step (fun _ _ h hk => OwnedLt.callKept h hk)
    | with_reducible refine KT.any_bind fun _ => ?_)

/-- **At the free**: the end of the first argument (`argAtExit`, its copy freed when it is
`byval`) keeps the others' copies marked, and its own guard is the precondition's head. -/
theorem kt_argAtExit_copies {t : Ty} {o : Opd} {a : ParamAttrs} {as : List Arg} {x : Val}
    {xs : List Val} {unwind : Bool} :
    KT (fun s => CopiesOK (⟨t, o, a⟩ :: as) (x :: xs) (globOf s.mem)) (argAtExit a unwind x)
      (fun _ s => CopiesOK as xs (globOf s.mem)) :=
  keeps_argAtExit.kt fun _ _ _ h hk a' x' hm =>
    (h.callKept hk) a' x' (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hm)

theorem CopiesOK.guard {t : Ty} {o : Opd} {a : ParamAttrs} {as : List Arg} {x : Val}
    {xs : List Val} {g : Glob} (h : CopiesOK (⟨t, o, a⟩ :: as) (x :: xs) g)
    (hb : a.byval.isSome = true) : ∀ q : Ptr, x = .ptr (.val q) → g.copyAt q.blk = true :=
  h ⟨t, o, a⟩ x (by simp) hb

open Memory MemModel in
/-- **`freeCopy`'s guard discharged at its call site**: where the arguments not yet ended satisfy
`CopiesOK`, the end of the first `byval` one (`argAtExit`, in `checkReturnedArgs` or
`unwindCopies`) is the layer's operation `Op.freeCopy` (`memWrite_freeCopy_eq`), then the copy
leaves the stack's list. -/
theorem argAtExit_freeCopy_eq {t : Ty} {o : Opd} {a : ParamAttrs} {as : List Arg} {x : Val}
    {xs : List Val} {unwind : Bool} (orc : Orc) (s : St)
    (h : CopiesOK (⟨t, o, a⟩ :: as) (x :: xs) (globOf s.mem)) (hb : a.byval.isSome = true) :
    (argAtExit a unwind x).run orc s =
      (do memOp stL id (Op.freeCopy x); stackWrite (Stack.dropCopy x) : M Unit).run orc s := by
  unfold argAtExit IR.freeCopy
  simp only [hb, ↓reduceIte]
  rw [SemM.run_bind, SemM.run_bind]
  have h1 : (LHeap.access w (.freeCopy x) : M Unit).run orc s =
      (memWrite fun mm => .ok (mm.freeCopy x)).run orc s := rfl
  rw [h1, memWrite_freeCopy_eq orc s fun q hq => by rw [← copyAt_glob]; exact h.guard hb q hq]

end LLVM2Lean.IR.CallKept
