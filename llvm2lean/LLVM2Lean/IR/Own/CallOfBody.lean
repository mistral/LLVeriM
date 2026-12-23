import LLVM2Lean.IR.Own.Call
import LLVM2Lean.IR.Sem.MemWf

/-!
# A call contract from a body proved over owned memory

The ownership logic's call-level rule: a defined function's call (`Module.call`) is its entry
(`enterFn`) then the `runBM` of its body (`Module.call_fn`). The entry pushes a frame that owns no
block, activates the function and, at `-O1`, roots its pointer arguments (`enterR`): it changes no
block and no contents, so every owned resource passes it (`keepsOwn_keptRel`), and the frame's
push keeps `Mem.Wf` (`Wf.pushFrameB`). With the entry's whole-state step specification
(`Spec.enterFnR`, any arguments, rooted or not), a body proved as a local triple from the entered
state gives the call's local triple, the caller's owned memory `F` framed (`ltripleL_call_of_body`),
the case at `Module.call` of the activation at any meaning of calls (`ltripleL_init_of_body`, the
step of a fixpoint induction on `callBig`).

Nothing here unfolds the body: the body's proof is the caller's (`llvm_lvcgen` per block).
-/

open Std.WP

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory MemModel MemInst MProp

section
variable {w : Who}

/-- The frame push keeps the blocks and the contents, and `Mem.Wf` where it has room. -/
theorem keptRel_pushMem {cfg : SemCfg} {f : FnId} {mm : Mem} (hw : mm.Wf)
    (hr : FrameRoom cfg f mm) : KeptRel mm (pushMem cfg f mm) :=
  ⟨rfl, rfl, Mem.Wf.pushFrameB hw (pushFrameB_of_room hr)⟩

/-- **The entry of a defined function, as a local triple**: from a state of `A` (no `norecurse`
cycle, the arguments' boundary checks, room for the frame), `enterFn` returns the arguments
`bindRoots` makes in the entered state (`enterR`); any owned memory `F` passes it. -/
theorem ltripleL_enterFn_enterR {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {site : FnAttrs} (hf : m.funcs[f]? = some fn) (hok : entryOKr cfg fn args site = true)
    {A : St → Prop}
    (hA : ∀ s, A s → NorecOK m f s ∧ ArgsOKr s.mem (argPairs fn.paramAttrs args) ∧
      FrameRoom cfg f s.mem)
    (F : MProp BlockId (BlockId × Nat) (Option Byte) Live)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event) (D : DivPost Event) :
    LTriple stL (enterFn cfg m f args site : M Env) (fun _ s _ r => A s ∧ F r)
      (fun ρ _ s _ r => (∃ s₀, A s₀ ∧ ρ = (enterR cfg f fn site args s₀).1.toArray ∧
        s = (enterR cfg f fn site args s₀).2) ∧ F r) QE D := by
  have ht : Triple (enterFn cfg m f args site : M Env) (fun _ s _ => A s)
      (fun ρ _ s _ => ∃ s₀, A s₀ ∧ ρ = (enterR cfg f fn site args s₀).1.toArray ∧
        s = (enterR cfg f fn site args s₀).2) (fun _ _ _ => False, D) :=
    ⟨fun o s hi ha => by
      obtain ⟨hn, hargs, hr⟩ := hA s ha
      exact (Spec.enterFnR hf hok _ _).le_wp o s hi ⟨hn, hargs, hr, s, ha, rfl, rfl⟩⟩
  refine (ltripleL_of_relWf (G := fun _ => True) keepsOwn_keptRel ht (fun m₀ => ?_) F).conseq
    (fun _ _ _ _ ⟨ha, hF⟩ => ⟨⟨ha, trivial⟩, hF⟩) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ h => h.1.elim)
  refine ⟨fun o s hi ⟨hΦ, _, hwf, hm⟩ => ?_⟩
  obtain ⟨hn, hargs, hr⟩ := hA s hΦ
  refine (Spec.enterFnR hf hok _ _).le_wp o s hi ⟨hn, hargs, hr, ?_⟩
  show KeptRel m₀ (enterR cfg f fn site args s).2.mem
  rw [enterR_mem, ← show s.mem = m₀ from hm]
  exact keptRel_pushMem hwf hr

/-- **An activation from a body proved over owned memory, at any meaning of calls** `call`: the
frame set up by the call's `init` and run by the big step with the calls inside through `call`
(`init_iter_fn`), from a caller state of `A` with owned memory `F`, meets the body's postcondition,
provided the body, from the state entering it from any `s₀` of `A`, meets it with `F` still owned.
With `call := Module.call cfg m` it is `ltripleL_call_of_body`; at an approximant it is the step of
`callBig`'s fixpoint induction (`IR/Own/Rec.lean`). -/
theorem ltripleL_init_of_body {cfg : SemCfg} {m : Module} (call : CallTarget → M Ret) {f : FnId}
    {fn : Func} {args : List Val} {tys : List Ty} {site : FnAttrs} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr cfg fn args site = true) {A : St → Prop}
    (hA : ∀ s, A s → NorecOK m f s ∧ ArgsOKr s.mem (argPairs fn.paramAttrs args) ∧
      FrameRoom cfg f s.mem)
    {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBody cfg m call f fn)
        (0, (enterR cfg f fn site args s₀).1.toArray))
      (fun _ s _ r => s = (enterR cfg f fn site args s₀).2 ∧ F r) Q QE D) :
    LTriple stL ((sem cfg m).init ⟨.fn f, args, tys, site⟩ >>= iter (bigStep (sem cfg m) call))
      (fun _ s _ r => A s ∧ F r) Q QE D := by
  rw [init_iter_fn cfg m call hf args tys site]
  refine (ltripleL_enterFn_enterR hf hok hA F QE D).bind fun ρ => ?_
  refine (LTriple.exists (A := St) (P := fun s₀ _ s _ r =>
    (A s₀ ∧ ρ = (enterR cfg f fn site args s₀).1.toArray) ∧
      s = (enterR cfg f fn site args s₀).2 ∧ F r) fun s₀ => ?_).pre
    fun _ _ _ _ ⟨⟨s₀, ha, hρ, hs⟩, hF⟩ => ⟨s₀, ⟨ha, hρ⟩, hs, hF⟩
  by_cases h : A s₀ ∧ ρ = (enterR cfg f fn site args s₀).1.toArray
  · obtain ⟨ha, rfl⟩ := h
    exact (hbody s₀ ha).pre fun _ _ _ _ h => h.2
  · exact LTriple.of_false fun _ _ _ _ h' => h h'.1

/-- **A call contract from a body proved over owned memory** (`Module.call_of_body_argsR` with
local triples): from a caller state of `A` with owned memory `F`, the call of the defined function
`f` meets the body's postcondition, provided the body, from the state entering it from any `s₀` of
`A` (`enterR`, the frame pushed, the arguments rooted), meets it with `F` still owned. The
activation's form at any meaning of calls is `ltripleL_init_of_body`, of which this is the case
`Module.call cfg m` (`callBig_unfold`). -/
theorem ltripleL_call_of_body {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {tys : List Ty} {site : FnAttrs} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr cfg fn args site = true) {A : St → Prop}
    (hA : ∀ s, A s → NorecOK m f s ∧ ArgsOKr s.mem (argPairs fn.paramAttrs args) ∧
      FrameRoom cfg f s.mem)
    {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBody cfg m (Module.call cfg m) f fn)
        (0, (enterR cfg f fn site args s₀).1.toArray))
      (fun _ s _ r => s = (enterR cfg f fn site args s₀).2 ∧ F r) Q QE D) :
    LTriple stL (Module.call cfg m ⟨.fn f, args, tys, site⟩ : M Ret)
      (fun _ s _ r => A s ∧ F r) Q QE D := by
  rw [Module.call, callBig_unfold]
  exact ltripleL_init_of_body _ hf hok hA hbody

/-! ## A call without arguments -/

/-- **The entry facts of a call without arguments of a function that is not active**: no
`norecurse` cycle (`NorecOK.of_not_mem`), no argument to check (`ArgsOKr.nil`), and the room for the
frame given. -/
theorem entryFacts_nil {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {s : St}
    (hn : f ∉ s.active) (hr : FrameRoom cfg f s.mem) :
    NorecOK m f s ∧ ArgsOKr s.mem (argPairs fn.paramAttrs []) ∧ FrameRoom cfg f s.mem :=
  ⟨NorecOK.of_not_mem hn, ArgsOKr.nil _ _, hr⟩

/-- **An activation without arguments from a body proved over owned memory, at any meaning of
calls** (`ltripleL_init_of_body` with no argument, none rooted): from a caller state of `A`, in
which `f` is not active and its frame has room, with owned memory `F`, the activation meets the
body's postcondition, provided the body, entered from any `s₀` of `A` (`enterSt`: the frame
pushed, `f` activated, nothing rooted), meets it with `F` still owned. The entry call of a program
(nothing active yet) is the case this serves. -/
theorem ltripleL_init_of_body_nil {cfg : SemCfg} {m : Module} (call : CallTarget → M Ret)
    {f : FnId} {fn : Func} {tys : List Ty} {site : FnAttrs} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr cfg fn [] site = true) (hr : rootsNeeded cfg fn site [] = false)
    {A : St → Prop} (hA : ∀ s, A s → f ∉ s.active ∧ FrameRoom cfg f s.mem)
    {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBody cfg m call f fn) (0, #[]))
      (fun _ s _ r => s = enterSt cfg f (fn.attrs.meet site) s₀ ∧ F r) Q QE D) :
    LTriple stL ((sem cfg m).init ⟨.fn f, [], tys, site⟩ >>= iter (bigStep (sem cfg m) call))
      (fun _ s _ r => A s ∧ F r) Q QE D :=
  ltripleL_init_of_body call hf hok (fun s hs => entryFacts_nil (hA s hs).1 (hA s hs).2)
    fun s₀ hs₀ => by rw [enterR_of_unrooted s₀ hr]; exact hbody s₀ hs₀

/-- **A call without arguments from a body proved over owned memory** (`ltripleL_init_of_body_nil`
at `Module.call`): the call of `f`, not active in the caller's state, meets the body's
postcondition, provided the body, entered from any caller state `s₀` of `A` (`enterSt`), meets it. -/
theorem ltripleL_call_of_body_nil {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func}
    {tys : List Ty} {site : FnAttrs} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr cfg fn [] site = true) (hr : rootsNeeded cfg fn site [] = false)
    {A : St → Prop} (hA : ∀ s, A s → f ∉ s.active ∧ FrameRoom cfg f s.mem)
    {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBody cfg m (Module.call cfg m) f fn) (0, #[]))
      (fun _ s _ r => s = enterSt cfg f (fn.attrs.meet site) s₀ ∧ F r) Q QE D) :
    LTriple stL (Module.call cfg m ⟨.fn f, [], tys, site⟩ : M Ret)
      (fun _ s _ r => A s ∧ F r) Q QE D := by
  rw [Module.call, callBig_unfold]
  exact ltripleL_init_of_body_nil _ hf hok hr hA hbody

end

end LLVM2Lean.IR.Own
