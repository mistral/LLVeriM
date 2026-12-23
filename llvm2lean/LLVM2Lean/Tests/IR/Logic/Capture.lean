import LLVM2Lean.Tests.IR.Logic.Support
import LLVM2Lean.Tests.IR.Logic.CaptureSchema
import LLVM2Lean.IR.Sem.RunSimp
import Std.Tactic.Do
import LLVM2Lean.IR.Own.PtrToInt
import LLVM2Lean.IR.Own.BlockExit
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.IR.Own.CallLocal

/-!
# (k) Address capture from total contracts of parsed LLVM functions

Each function's block is walked over owned memory (`llvm_lvcgen`, owning nothing, the state and
the history named exactly); the call is a native contract (`address_local`: the address-only entry,
the one-block body, the exit back to the caller's state), and the whole-state contracts
(`leak_spec`, `constant_spec`, the blocks `leak_blk`, `constant_blk`) follow with `Mem.Wf`, which
the empty memory and the entered state have. Total correctness then characterizes the observations
at every oracle. Experimental address noninterference conditions are proved from those
observations, without directly unfolding the whole interpreter. `CaptureSchema` is test support,
not an exported LLVM capture rule: ordinary return/trace observations do not identify LangRef's
location-independent direct inspection. The local address-only entry bridges a gap in the shared
pointer specs; the conversion of an address-only pointer is the library's
(`Spec.castVal_ptrtoint_noprov`: no provenance, nothing exposed).
-/

namespace LLVM2Lean.Tests.IR.Logic.Capture

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Tests.IR.Logic
open LLVM2Lean.Tests.IR.Logic.CaptureSchema
open FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp
/-- The tests run as the main thread of a sequential run. -/
local instance : Who := Who.main
set_option experimental.vcgen true

/-! ## Parsed LLVM and an address-parametric calling environment

The pointer has an address but no access provenance. These functions never dereference it, so
all 64-bit addresses, null included, are valid. This isolates address capture from object layout
and provenance. Actual full-call runs supply the behavior set below; the environment oracle is
quantified, not fixed to one sample. -/

ll_def captureIR "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i64 @leak(ptr %p) {
  %a = ptrtoint ptr %p to i64
  ret i64 %a
}
define i64 @constant(ptr %p) {
  ret i64 7
}"

/-- The external context fixes memory and varies only the argument's address. -/
def addressCall (f : FnId) (a : BitVec 64) : M Ret :=
  Module.call {} captureIR ⟨.fn f, [.ptr (.noprov a)], [], {}⟩

/-- Every oracle run is retained, with actual finite trace and return, and no hidden state
projection. These examples restore the entire start state and emit no event (proved below). -/
def irBehavior (f : FnId) (a : BitVec 64)
    (o : Observation (BitVec 64) (List Event)) : Prop :=
  ∃ oracle r, o.returned = some r ∧
    (addressCall f a).run oracle { mem := Mem.empty } =
      .ret o.other (.ok (.ret (.int 64 (.val r))), { mem := Mem.empty })

/-- No function of the module is variadic. -/
private theorem captureIR_novar {f : FnId} {fn : Func} (hf : captureIR.funcs[f]? = some fn) :
    fn.ty.varargs = false := by
  have hall : captureIR.funcs.toList.all (fun g => !g.ty.varargs) = true := by decide
  have hmem : fn ∈ captureIR.funcs.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hf)
  simpa using List.all_eq_true.mp hall fn hmem

/-- The two parsed functions have the same plain pointer entry convention. -/
private theorem enter_address (f : FnId) (fn : Func) (hf : captureIR.funcs[f]? = some fn)
    (hp : fn.paramAttrs = [{}]) (ht : fn.ty.params = [.ptr]) (ha : fn.attrs = {})
    (a : BitVec 64) :
    enterFn {} captureIR f [.ptr (.noprov a)] {} =
      (enterActive captureIR f >>= fun _ => pushAct {} >>= fun _ =>
        memWrite (·.pushFrameB {} f) >>= fun _ => pure #[.ptr (.noprov a)]) := by
  have hc (what : String) : checkAttrs what {} (.ptr (.noprov a)) = pure (.ptr (.noprov a)) := rfl
  rw [enterFn, func?_of hf]
  simp only [Bool.false_and, Bool.false_eq_true, reduceIte, pure_bind, captureIR_novar hf]
  simp [enterFn0, func?_of hf, hp, ht, ha, hc, ParamAttrs.forEntry,
    bindRoots, needsRoot, FnAttrs.meet, MemEffects.meet, Access.meet,
    Env.jump]

/-- Caller state and entered state for the empty-memory address-only context. -/
def initial : St := { mem := Mem.empty }
def entered (f : FnId) : St := enterSt {} f {} initial

/-- Entry for the address-only argument, before any instruction has run. -/
private theorem enter_address_spec (f : FnId) (fn : Func)
    (hf : captureIR.funcs[f]? = some fn) (hp : fn.paramAttrs = [{}])
    (ht : fn.ty.params = [.ptr]) (ha : fn.attrs = {}) (a : BitVec 64)
    (Q : Env → SemM.Assn St Event) :
    Triple (enterFn {} captureIR f [.ptr (.noprov a)] {})
      (fun o s h => s = initial ∧ Q #[.ptr (.noprov a)] o (entered f) h) Q ET := by
  refine ⟨fun o s h ⟨hs, hq⟩ => ?_⟩
  subst s
  rw [enter_address f fn hf hp ht ha a]
  have hr : (enterActive captureIR f >>= fun _ => pushAct {} >>= fun _ =>
      memWrite (·.pushFrameB {} f) >>= fun _ => pure #[.ptr (.noprov a)] : M Env).run o initial =
      .ret [] (.ok #[.ptr (.noprov a)], entered f) := by
    simp only [enterActive, pushAct, SemM.run_bind, run_get, run_modify,
      run_memWrite, SemM.run_pure, T.ret_bind, T.prepend_nil,
      initial, Mem.empty, StG.setActive, StG.setActs, StG.setMem]
    simp [FnAttrs.unchecked, FnAttrs.act, MemEffects.uniform?, Mem.pushFrameB, Mem.charge,
      Mem.pushFrame, FrameCost.ir, FrameCost.push, SemM.run_bind, run_memRead,
      run_modify, entered, enterSt, pushMem, initial, Mem.empty, StG.setMem, StG.setActive, StG.setActs]
  exact (M.wp_of_run hr Q ET h).symm ▸ hq

/-- The entered state's memory is well formed: one frame pushed on the empty memory. -/
theorem entered_wf (f : FnId) : (entered f).mem.Wf :=
  Mem.Wf.pushFrameB Mem.Wf.empty (pushFrameB_of_room trivial)

theorem entered_top (f : FnId) : TopFrameEmpty (entered f).mem :=
  enterSt_topFrameEmpty {} f {} initial

/-- The `ret`'s frame pop from `entered f` gives back `initial`. -/
theorem entered_exit (f : FnId) (m : Mem) (h : (entered f).mem.popFrame = .ok m) :
    (((entered f).setMem m).setActive ((entered f).setMem m).active.tail).setActs
      ((entered f).setMem m).acts.tail = initial := by
  simp only [entered, enterSt, pushMem, initial, Mem.empty, Mem.pushFrame, Mem.popFrame,
    Mem.endAll, FrameCost.ir, FrameCost.push] at h
  cases h
  rfl

/-- **The `ret`'s frame pop from a named state**: from `s₁` (its frame owning no block) and the
history `h₀`, the state `s₂` the pop gives (`hs`), the history kept; any owned frame passes. -/
theorem ltripleL_popFrame_at (s₁ s₂ : St) (h₀ : List Event) (ht : TopFrameEmpty s₁.mem)
    (hs : ∀ m, s₁.mem.popFrame = .ok m →
      (((s₁.setMem m).setActive (s₁.setMem m).active.tail).setActs (s₁.setMem m).acts.tail) = s₂)
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s hi r => (s = s₁ ∧ hi = h₀) ∧ F r)
      (fun _ _ s hi r => (s = s₂ ∧ hi = h₀) ∧ F r) QE D := by
  have ht' : Triple (IR.popFrame : M Unit) (fun _ s hi => s = s₁ ∧ hi = h₀)
      (fun _ _ s hi => s = s₂ ∧ hi = h₀) (fun _ _ _ => True, D) := by
    refine ⟨fun o s h ⟨hs₁, hh⟩ => ?_⟩
    subst hs₁
    obtain ⟨m', hm⟩ := popFrame_ok_of_empty ht
    apply (Spec.popFrame (fun _ _ s hi => s = s₂ ∧ hi = h₀) (fun _ _ _ => True, D)).le_wp
    show wp (liftExcept s.mem.popFrame >>= setMem) _ _ o s h
    rw [hm, M.wp_of_run (s' := s.setMem m') (a := ()) rfl]
    exact ⟨hs m' hm, by simp [hh]⟩
  exact ((lspec_popFrame F QE D).andTriple (D' := D) ht').conseq
    (fun _ s _ _ ⟨hΦ, hF⟩ => ⟨⟨hΦ.1 ▸ ht, hF⟩, hΦ⟩) (fun _ _ _ _ _ ⟨hF, hk⟩ => ⟨hk, hF⟩)
    (fun _ _ _ _ h => h)

/-- **`@leak`'s block over owned memory**, owning nothing: the `ptrtoint` of the address-only
argument (`Spec.castVal_ptrtoint_noprov`: the address, nothing exposed), the `ret`, the pop back to
`initial`; the history stays empty. -/
theorem leak_body (a : BitVec 64) (call : CallTarget → M Ret) :
    LTriple stL (fnBody {} captureIR call 0 captureIR.f0 (0, #[.ptr (.noprov a)])).run
      (fun _ s hi r => (s = entered 0 ∧ hi = []) ∧ emp r)
      (fun v _ s hi r => (v = .ok (.ret (.int 64 (.val a))) ∧ s = initial ∧ hi = []) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen specs [ltripleL_popFrame_at (entered 0) initial [] (entered_top 0) (entered_exit 0)]

/-- **`@constant`'s block over owned memory**, owning nothing: the `ret` of `7`, the pop back to
`initial`. -/
theorem constant_body (a : BitVec 64) (call : CallTarget → M Ret) :
    LTriple stL (fnBody {} captureIR call 1 captureIR.f1 (0, #[.ptr (.noprov a)])).run
      (fun _ s hi r => (s = entered 1 ∧ hi = []) ∧ emp r)
      (fun v _ s hi r => (v = .ok (.ret (.int 64 (.val 7#64))) ∧ s = initial ∧ hi = []) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  llvm_lvcgen specs [ltripleL_popFrame_at (entered 1) initial [] (entered_top 1) (entered_exit 1)]

theorem leak_blk (a : BitVec 64) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s h => s = entered 0 ∧ h = []⦄
      fnBody {} captureIR call 0 captureIR.f0 (0, #[.ptr (.noprov a)])
    ⦃fun r _ s h => r = .ret (.int 64 (.val a)) ∧ s = initial ∧ h = []; (I, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_pure (leak_body a call)
    (fun _ s _ ⟨hs, hh⟩ => ⟨hs ▸ entered_wf 0, ⟨hs, hh⟩, own_emp _⟩)
    (fun _ _ _ _ r _ _ _ ⟨hr, hs, hh⟩ => by subst hr; exact ⟨rfl, hs, hh⟩))

theorem constant_blk (a : BitVec 64) (call : CallTarget → M Ret)
    (I : Label × Env → SemM.Assn St Event) :
    ⦃fun _ s h => s = entered 1 ∧ h = []⦄
      fnBody {} captureIR call 1 captureIR.f1 (0, #[.ptr (.noprov a)])
    ⦃fun r _ s h => r = .ret (.int 64 (.val 7#64)) ∧ s = initial ∧ h = []; (I, ET)⦄ :=
  triple_block_of_run (triple_of_ltripleL_pure (constant_body a call)
    (fun _ s _ ⟨hs, hh⟩ => ⟨hs ▸ entered_wf 1, ⟨hs, hh⟩, own_emp _⟩)
    (fun _ _ _ _ r _ _ _ ⟨hr, hs, hh⟩ => by subst hr; exact ⟨rfl, hs, hh⟩))

/-- The cut map of a one-block function entered at `entered f` with the address `a`. -/
def cutA (f : FnId) (a : BitVec 64) :
    Label × Env → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event
  | (0, ρ), _, s, hi, r => ρ = #[.ptr (.noprov a)] ∧ (s = entered f ∧ hi = []) ∧ emp r
  | _, _, _, _, _ => False

/-- **The call of a one-block function over owned memory**, owning nothing: the address-only entry
(`enter_address_spec`), its block (`hb`), returning `r` to `initial` with the history empty. -/
theorem address_local (f : FnId) (fn : Func) (hf : captureIR.funcs[f]? = some fn)
    (hp : fn.paramAttrs = [{}]) (ht : fn.ty.params = [.ptr]) (ha : fn.attrs = {}) (a r : BitVec 64)
    (hb : LTriple stL
      (fnBody {} captureIR (Module.call {} captureIR) f fn (0, #[.ptr (.noprov a)])).run
      (fun _ s hi res => (s = entered f ∧ hi = []) ∧ emp res)
      (fun v _ s hi res => (v = .ok (.ret (.int 64 (.val r))) ∧ s = initial ∧ hi = []) ∧ emp res)
      (fun _ _ _ _ => False) DivPost.total) :
    LTriple stL (addressCall f a) (fun _ s hi res => (s = initial ∧ hi = []) ∧ emp res)
      (fun v _ s hi res => (v = .ret (.int 64 (.val r)) ∧ s = initial ∧ hi = []) ∧ emp res)
      (fun _ _ _ _ => False) DivPost.total := by
  unfold addressCall
  refine ltripleL_call_fn hf _ _ _ (Ψ := fun ρ _ s hi res =>
      ρ = #[.ptr (.noprov a)] ∧ (s = entered f ∧ hi = []) ∧ emp res)
    ((ltripleL_enterFn {} captureIR f [.ptr (.noprov a)] {}
      (Ψ := fun ρ _ s hi => ρ = #[.ptr (.noprov a)] ∧ s = entered f ∧ hi = [])
      (EΦ := fun _ _ _ => False) (D := DivPost.total)
      ⟨fun o s h ⟨hs, hh⟩ => (enter_address_spec f fn hf hp ht ha a _).le_wp o s h
        ⟨hs, rfl, rfl, hh⟩⟩ emp).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  refine LTriple.pure_pre fun hρ => ?_
  subst hρ
  refine (LTriple.runBM_total (cutA f a) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ h => ⟨rfl, h⟩
  match l with
  | 0 =>
    refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact hb.conseq (fun _ _ _ _ h => h)
      (fun v _ _ _ _ ⟨⟨hv, hs, hh⟩, he⟩ => by subst hv; exact ⟨⟨rfl, hs, hh⟩, he⟩)
      (fun _ _ _ _ h => h)
  | _ + 1 => exact LTriple.of_false fun _ _ _ _ h => h

theorem leak_spec (a : BitVec 64) :
    ⦃fun _ s h => s = initial ∧ h = []⦄ addressCall 0 a
    ⦃fun r _ s h => r = .ret (.int 64 (.val a)) ∧ s = initial ∧ h = []; ET⦄ :=
  triple_of_ltripleL_pure
    (address_local 0 captureIR.f0 captureIR.get_f0 rfl rfl rfl a a (leak_body a _))
    (fun _ s _ ⟨hs, hh⟩ => ⟨by subst hs; exact Mem.Wf.empty, ⟨hs, hh⟩, own_emp _⟩)
    (fun _ _ _ _ _ _ _ _ h => h)

theorem constant_spec (a : BitVec 64) :
    ⦃fun _ s h => s = initial ∧ h = []⦄ addressCall 1 a
    ⦃fun r _ s h => r = .ret (.int 64 (.val 7#64)) ∧ s = initial ∧ h = []; ET⦄ :=
  triple_of_ltripleL_pure
    (address_local 1 captureIR.f1 captureIR.get_f1 rfl rfl rfl a 7#64 (constant_body a _))
    (fun _ s _ ⟨hs, hh⟩ => ⟨by subst hs; exact Mem.Wf.empty, ⟨hs, hh⟩, own_emp _⟩)
    (fun _ _ _ _ _ _ _ _ h => h)

/-- Total correctness fixes the whole observation of every oracle run. -/
private theorem run_of_spec (f : FnId) (a r : BitVec 64)
    (hspec : ⦃fun _ s h => s = initial ∧ h = []⦄ addressCall f a
      ⦃fun ret _ s h => ret = .ret (.int 64 (.val r)) ∧ s = initial ∧ h = []; ET⦄)
    (o : Orc) : (addressCall f a).run o initial =
      .ret [] (.ok (.ret (.int 64 (.val r))), initial) := by
  have hw := hspec.le_wp o initial [] ⟨rfl, rfl⟩
  rw [SemM.wp_eq] at hw
  cases hr : (addressCall f a).run o initial with
  | div t => simp [hr] at hw
  | ret evs p =>
    rcases p with ⟨result, s⟩
    cases result with
    | error e => simp [hr] at hw
    | ok result =>
      simp only [hr, List.nil_append] at hw
      rcases hw with ⟨rfl, rfl, rfl⟩
      rfl

theorem leak_run (a : BitVec 64) (o : Orc) :
    (addressCall 0 a).run o { mem := Mem.empty } =
      .ret [] (.ok (.ret (.int 64 (.val a))), { mem := Mem.empty }) :=
  run_of_spec 0 a a (leak_spec a) o

theorem constant_run (a : BitVec 64) (o : Orc) :
    (addressCall 1 a).run o { mem := Mem.empty } =
      .ret [] (.ok (.ret (.int 64 (.val 7#64))), { mem := Mem.empty }) :=
  run_of_spec 1 a 7#64 (constant_spec a) o

/-- The leak's behavior is derived from the parsed function, not postulated. -/
theorem leak_behavior (a : BitVec 64) (x : Observation (BitVec 64) (List Event)) :
    irBehavior 0 a x ↔ x = ⟨some a, []⟩ := by
  constructor
  · rintro ⟨o, r, hr, hrun⟩
    rw [leak_run] at hrun
    cases x with
    | mk returned other =>
      simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, Ret.ret.injEq,
        Val.int.injEq] at hrun
      rcases hrun with ⟨ho, hval, _⟩
      subst other
      have : a = r := by simpa using hval
      subst r
      change returned = some a at hr
      subst returned
      rfl
  · intro hx
    subst x
    exact ⟨Orc.zero, a, rfl, leak_run a Orc.zero⟩

/-- The positive control also gets its observation from every full-call execution. -/
theorem constant_behavior (a : BitVec 64) (x : Observation (BitVec 64) (List Event)) :
    irBehavior 1 a x ↔ x = ⟨some 7#64, []⟩ := by
  constructor
  · rintro ⟨o, r, hr, hrun⟩
    rw [constant_run] at hrun
    cases x with
    | mk returned other =>
      simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq, Ret.ret.injEq,
        Val.int.injEq] at hrun
      rcases hrun with ⟨ho, hval, _⟩
      subst other
      have : 7#64 = r := by simpa using hval
      subst r
      change returned = some 7#64 at hr
      subst returned
      rfl
  · intro hx
    subst x
    exact ⟨Orc.zero, 7#64, rfl, constant_run a Orc.zero⟩

/-- A parsed function can establish no address capture without an enforcement shortcut. -/
example : AddressContract (Permissions.uniform .none) (fun _ => True) (irBehavior 1) := by
  intro a b _ _ _ x hx
  rw [constant_behavior] at hx
  subst x
  exact ⟨⟨some 7#64, []⟩, (constant_behavior _ _).mpr rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- An actual translated address leak violates no-capture. -/
example : ¬ AddressContract (Permissions.uniform .none) (fun _ => True) (irBehavior 0) := by
  intro h
  have hx := (leak_behavior 1 ⟨some 1, []⟩).mpr rfl
  obtain ⟨y, hy, hr, _⟩ := h 1 2 trivial trivial (Or.inl trivial) ⟨some 1, []⟩ hx
  rw [leak_behavior] at hy
  subst y
  have bad : (1#64) = 2#64 := hr trivial
  exact (by decide : (1#64) ≠ 2#64) bad

/-- `@leak` directly inspects `%p` with `ptrtoint`. LangRef counts that inspection on the other
channel even though only the integer is returned. This test-specific augmentation records the
inspection using the parsed function's known body; it is not a general capture instrumentation. -/
def inspectedBehavior (a : BitVec 64)
    (x : Observation (BitVec 64) (List Event × BitVec 64)) : Prop :=
  irBehavior 0 a ⟨x.returned, x.other.1⟩ ∧ x.other.2 = a

/-- Once direct inspection is counted at its LLVM location, `@leak` is not return-only capture. -/
example : ¬ AddressContract ⟨⟨.all, .none⟩, .none⟩ (fun _ => True) inspectedBehavior := by
  intro h
  have hx : inspectedBehavior 1 ⟨some 1, ([], 1)⟩ :=
    ⟨(leak_behavior _ _).mpr rfl, rfl⟩
  obtain ⟨y, hy, _, ho⟩ := h 1 2 trivial trivial (Or.inr trivial)
    ⟨some 1, ([], 1)⟩ hx
  have hb : (1#64) = 2#64 := (congrArg Prod.snd (ho trivial).2).trans hy.2
  exact (by decide : (1#64) ≠ 2#64) hb

/-! ## Schema-level controls -/

/-- A singleton behavior set that returns its address. -/
def leak (a : BitVec 64) (o : Observation (BitVec 64) Unit) : Prop :=
  o = ⟨some a, ()⟩

/-- The observational schema permits this return-only dependence. Without an account of direct
inspection, this abstract behavior set does not justify an LLVM `captures(ret: address)` claim. -/
example : AddressContract ⟨⟨.all, .none⟩, .none⟩ (fun _ => True) leak := by
  intro a b _ _ _ x hx
  subst x
  refine ⟨⟨some b, ()⟩, rfl, ?_, ?_⟩
  · intro hab
    change a = b at hab
    subst b
    rfl
  · intro _; exact ⟨rfl, rfl⟩

/-- No capture forbids even a leak solely through the return value. -/
example : ¬ AddressContract (Permissions.uniform .none) (fun _ => True) leak := by
  intro h
  obtain ⟨y, hy, hr, _⟩ := h 1 2 trivial trivial (Or.inl trivial) ⟨some 1, ()⟩ rfl
  subst y
  have bad : (1#64) = 2#64 := hr trivial
  have ne : (1#64) ≠ 2#64 := by decide
  exact ne bad

/-- Null-only capture cannot reveal distinctions between non-null addresses. -/
example : ¬ AddressContract (Permissions.uniform ⟨.isNull, .none⟩)
    (fun _ => True) leak := by
  intro h
  have he : AddressEquivalent .isNull 1 2 := by
    change ((1#64) = 0 ↔ (2#64) = 0)
    decide
  obtain ⟨y, hy, hr, _⟩ := h 1 2 trivial trivial (Or.inl he) ⟨some 1, ()⟩ rfl
  subst y
  have bad : (1#64) = 2#64 := hr he
  have ne : (1#64) ≠ 2#64 := by decide
  exact ne bad

/-- An internal address test is allowed if its observation reveals only nullness. -/
def nullTest (a : BitVec 64) (o : Observation Bool Unit) : Prop :=
  o = ⟨some (a == 0), ()⟩

example : AddressContract (Permissions.uniform ⟨.isNull, .none⟩)
    (fun _ => True) nullTest := by
  intro a b _ _ hab x hx
  have he : AddressEquivalent .isNull a b := hab.elim id id
  have hz : (a == 0) = (b == 0) := by
    change (a = 0 ↔ b = 0) at he
    apply Bool.eq_iff_iff.mpr
    simpa only [beq_iff_eq] using he
  subst x
  refine ⟨⟨some (b == 0), ()⟩, rfl, ?_, ?_⟩
  · intro _; exact hz
  · intro _; exact ⟨rfl, rfl⟩

/-- Observations may agree despite address-dependent internal control flow. -/
example : AddressContract (Permissions.uniform .none) (fun _ => True)
    (fun a (o : Observation Nat Unit) => o = ⟨some (if a == 0 then 7 else 7), ()⟩) := by
  intro a b _ _ _ x hx
  simp only [ite_self] at hx
  subst x
  exact ⟨⟨some 7, ()⟩, by simp, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Unwinds exactly at 0x1000, otherwise returns 0. The Boolean records unwinding on the other
channel; whenever a return value exists, it is the same constant. -/
def unwindAt (a : BitVec 64) (o : Observation Nat Bool) : Prop :=
  o = if a = 0x1000 then ⟨none, true⟩ else ⟨some 0, false⟩

/-- Unrestricted information on the other channel permits address-dependent unwinding. -/
example : AddressContract ⟨⟨.none, .all⟩, .all⟩ (fun _ => True) unwindAt := by
  intro a b _ _ _ x hx
  subst x
  refine ⟨if b = 0x1000 then ⟨none, true⟩ else ⟨some 0, false⟩, rfl, ?_, ?_⟩
  · intro _
    by_cases ha : a = (0x1000 : BitVec 64) <;>
      by_cases hb : b = (0x1000 : BitVec 64) <;>
      simp only [ha, hb, ite_true, ite_false, ReturnValuesAgree] <;> trivial
  · intro hab
    change a = b at hab
    subst b
    exact ⟨rfl, rfl⟩

/-- Restricting the other channel also restricts unwinding, despite identical normal returns. -/
example : ¬ AddressContract (Permissions.uniform .none) (fun _ => True) unwindAt := by
  intro h
  obtain ⟨y, hy, _, ho⟩ := h 0x2000 0x1000 trivial trivial (Or.inl trivial)
    ⟨some 0, false⟩ (by simp [unwindAt])
  simp only [unwindAt, ite_true] at hy
  subst y
  have bad : (false : Bool) = true := (ho trivial).2
  exact Bool.false_ne_true bad

/-- Normal-return status cannot be hidden by an observation type that omits it. -/
example : ¬ AddressContract (Permissions.uniform .none) (fun _ => True)
    (fun a (o : Observation Nat Unit) =>
      o = if a = 0x1000 then ⟨none, ()⟩ else ⟨some 0, ()⟩) := by
  intro h
  obtain ⟨y, hy, _, ho⟩ := h 0x2000 0x1000 trivial trivial (Or.inl trivial)
    ⟨some 0, ()⟩ (by simp)
  simp only [ite_true] at hy
  subst y
  have bad : (true : Bool) = false := (ho trivial).1
  exact Bool.false_ne_true bad.symm

/-- Correlated channels must match jointly: each projection alone has the same possible bits,
but revealing the two together leaks which address supplied the correlation. -/
def correlated (a : BitVec 64) (o : Observation Bool Bool) : Prop :=
  ∃ bit, o = ⟨some bit, if a == 1 then bit else !bit⟩

example : ¬ AddressContract (Permissions.uniform .none) (fun _ => True) correlated := by
  intro h
  obtain ⟨y, ⟨bit, hy⟩, hr, ho⟩ := h 1 2 trivial trivial (Or.inl trivial)
    ⟨some true, true⟩ ⟨true, rfl⟩
  subst y
  have hr' := hr trivial
  have ho' := ho trivial
  cases bit <;> simp [ReturnValuesAgree] at hr' ho'

example : AccessAllowed (Permissions.uniform .none) ⟨.other, false, true, true⟩ := by
  simp [AccessAllowed]
example : AccessAllowed (Permissions.uniform .none) ⟨.other, true, false, true⟩ := by
  simp [AccessAllowed]
example : ¬ AccessAllowed (Permissions.uniform .none) ⟨.returned, true, true, false⟩ := by
  simp [AccessAllowed, Permissions.uniform, Permissions.at, Captures.none]
example : AccessAllowed (Permissions.uniform ⟨.none, .read⟩) ⟨.other, true, true, false⟩ := by
  simp [AccessAllowed, Permissions.uniform, Permissions.at]
example : ¬ AccessAllowed (Permissions.uniform ⟨.none, .read⟩) ⟨.other, true, true, true⟩ := by
  simp [AccessAllowed, Permissions.uniform, Permissions.at]
example : AccessAllowed ⟨.all, .none⟩ ⟨.returned, true, true, true⟩ := by
  simp [AccessAllowed, Permissions.at]
example : ¬ AccessAllowed ⟨.all, .none⟩ ⟨.other, true, true, true⟩ := by
  simp [AccessAllowed, Permissions.at, Captures.none]

/-- Allowing address capture in the return value does not authorize a leak through other effects. -/
example : ¬ AddressContract ⟨⟨.all, .none⟩, .none⟩ (fun _ => True)
    (fun a (o : Observation Unit (BitVec 64)) => o = ⟨some (), a⟩) := by
  intro h
  obtain ⟨y, hy, _, ho⟩ := h 1 2 trivial trivial (Or.inr trivial) ⟨some (), 1⟩ rfl
  subst y
  have bad : (1#64) = 2#64 := (ho trivial).2
  have ne : (1#64) ≠ 2#64 := by decide
  exact ne bad

-- Storing a pointer without later accessing through it does not itself violate provenance.
example : ProvenanceContract (Permissions.uniform .none) (fun _ => False) := by
  intro a h; exact h.elim

example : ¬ ProvenanceContract (Permissions.uniform .none)
    (fun a => a = ⟨.other, true, true, false⟩) := by
  intro h
  exact h ⟨.other, true, true, false⟩ rfl rfl rfl

end LLVM2Lean.Tests.IR.Logic.Capture
