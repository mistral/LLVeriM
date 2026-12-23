import LLVM2Lean.IR.Own.CallOfBody

/-!
# The call of a function whose entry roots nothing

A defined function whose entry roots none of its arguments (`rootsNeeded` false: integers, null
pointers) enters with its arguments as given and its frame pushed (`enterR_of_unrooted`). Its call
contract then follows from its body proved from the state inside the call from the caller's state
`s₀` (`InCall s₀`), the innermost frame owning no block: the precondition from which the body's
`ret` gives the caller its state back (`ltripleL_popFrame_keptU`, `IR/Own/Bridge.lean`).

* `ltripleL_call_unrooted`: any configuration and call-site attributes, the caller's side of the
  entry (no `norecurse` cycle, the arguments' boundary checks, room for the frame) given by the
  caller's precondition `A`.
* `ltripleL_call_of_unrooted_body`: its form at the default configuration and no call-site
  attributes, for arguments whose boundary checks hold at every memory, where `A` need only keep
  the callee inactive. This is the native form of the whole-state rule `call_of_unrooted_body`.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-- **The call contract of a function whose entry roots nothing** (`ltripleL_call_of_body`): from
a caller state of `A` (no `norecurse` cycle, the arguments' boundary checks, room for the frame)
with owned memory `F`, the call meets the body's postcondition, provided the body meets it from
inside the call from any `s₀` of `A`, its innermost frame owning no block, with `F` still owned. -/
theorem ltripleL_call_unrooted {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func}
    {args : List Val} {tys : List Ty} {site : FnAttrs} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr cfg fn args site = true) (hr : rootsNeeded cfg fn site args = false)
    {A : St → Prop}
    (hA : ∀ s, A s → NorecOK m f s ∧ ArgsOKr s.mem (argPairs fn.paramAttrs args) ∧
      FrameRoom cfg f s.mem)
    {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBody cfg m (Module.call cfg m) f fn)
        (0, args.toArray))
      (fun _ s _ r => (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ F r) Q QE D) :
    LTriple stL (Module.call cfg m ⟨.fn f, args, tys, site⟩ : M Ret)
      (fun _ s _ r => A s ∧ F r) Q QE D :=
  ltripleL_call_of_body hf hok hA fun s₀ h₀ => by
    rw [enterR_of_unrooted s₀ hr]
    exact (hbody s₀ h₀).pre fun _ _ _ _ ⟨hs, hF⟩ =>
      ⟨hs ▸ ⟨InCall.enter .., enterSt_topFrameEmpty ..⟩, hF⟩

/-- **A call contract from a body whose arguments need no root**, at the default configuration and
no call-site attributes (`ltripleL_call_unrooted`): from a caller state of `A`, in which the callee
is not active, with owned memory `F`, the call of the defined function `f` meets the body's
postcondition, provided the body meets it from inside the call from every caller state `s₀` of `A`,
its innermost frame owning no block and `F` still owned. -/
theorem ltripleL_call_of_unrooted_body {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {tys : List Ty} (hf : m.funcs[f]? = some fn) (hok : entryOKr {} fn args {} = true)
    (hnr : rootsNeeded {} fn {} args = false)
    (hargs : ∀ mem, ArgsOKr mem (argPairs fn.paramAttrs args)) {A : St → Prop}
    (hA : ∀ s, A s → f ∉ s.active) {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBody {} m (Module.call {} m) f fn)
        (0, args.toArray))
      (fun _ s _ r => (InCall s₀ s ∧ TopFrameEmpty s.mem) ∧ F r) Q QE D) :
    LTriple stL (Module.call {} m ⟨.fn f, args, tys, {}⟩ : M Ret)
      (fun _ s _ r => A s ∧ F r) Q QE D :=
  ltripleL_call_unrooted hf hok hnr
    (fun s hs => ⟨NorecOK.of_not_mem (hA s hs), hargs s.mem, trivial⟩) hbody

end

end LLVM2Lean.IR.Own
