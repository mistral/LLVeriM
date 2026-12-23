import LLVM2Lean.IR.Own.CallOfBody
import LLVM2Lean.IR.Own.BodyAlloca
import LLVM2Lean.IR.Own.BodyCalls
import LLVM2Lean.IR.Own.WriterCall

/-!
# The call-level entry of a function with an `initializes` out-parameter

A callee whose parameter `i` is `initializes(R)` is entered with roots (`enterR`, `rootsNeeded`):
its activation holds a shadow of parameter `i` over `R`, nothing marked, and the body receives the
caller's pointer `q` with a new root on top. The body's proofs start from the state inside the call
with that out-parameter (`OutInv f s₀ i p R []`, `IR/Own/Initializes.lean`); the call's contract
starts from the caller's state. `ltripleL_call_outParam` joins them for any such callee: the entry
(`ltripleL_call_of_body`: the frame push, the arguments' boundary checks, the activation), the
received pointer and the shadow read off the entry (`OutInv.ofEntered`: `EnteredR.enter`, the
caller's verdict on a write through `q`), and the body from there. What it asks per callee is what
`root_simp` computes on a literal function: the arguments the body receives (`rootVals`), the
received pointer's roots and block, the activation's marking of parameter `i`, and its shadow.

The body may be proved in body mode (`llvm_bwalk`, `LLVM2Lean/Tests/IR/Own/Body/OutParam.lean`) or by
`llvm_lvcgen`; the contract is the same local triple. In body mode a caller takes it through
`LTriple.bodySpecCallAt` and `body_call_keepE` (`IR/Own/BodyCalls.lean`), with the relation the
callee leaves its caller (`KeptG`, a writer's), and keeps its facts across the call when `KeptG`
keeps them (`KeptGStable`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable {w : Who}

/-- **The call of a function with an `initializes` out-parameter, from its body**: in the module
`m` whose function `f` is `fn`, entered with roots on the arguments `args` (`hroot`), parameter `i`
the out-parameter over the ranges `R`. From a caller state of `A` (no `norecurse` cycle, the
arguments' boundary checks, room for the frame, a write through the caller's pointer `q` passing
the caller's activations), with owned memory `F`, the call meets the body's postcondition, provided
the body, from the state inside the call with the out-parameter (`OutInv f s₀ i (pe s₀) R []`) and
the arguments the entry gives (`rootVals`), meets it with `F` still owned. `pe s₀` is the pointer
the body receives (the caller's `q` with the new root on top, `hpt`, `hpb`); the activation marks
parameter `i` (`hpa`) and holds its shadow over `R`, nothing marked (`hsh`). `hk`: the
`memory(...)` roots the arguments whether or not one points to the `errno` object
(`enterR_of_rooted`). -/
theorem ltripleL_call_outParam {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func}
    {args : List Val} {tys : List Ty} {site : FnAttrs} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr cfg fn args site = true) (hroot : rootsNeeded cfg fn site args = true)
    {A : St → Prop}
    (hA : ∀ s, A s → NorecOK m f s ∧ ArgsOKr s.mem (argPairs fn.paramAttrs args) ∧
      FrameRoom cfg f s.mem)
    {i : Nat} {q : Ptr} {R : List (Nat × Nat)} (pe : St → Ptr) (keep : Keep)
    (acts : St → List Act)
    (hc : ∀ s₀, A s₀ → s₀.CallerPasses q true)
    (hacts : ∀ s₀, A s₀ → ∀ c ∈ s₀.acts, c ∈ acts s₀)
    (hpt : ∀ s₀, A s₀ → (pe s₀).tags = .arg s₀.nextAct i keep :: (q.pruneRoots (acts s₀)).tags)
    (hpb : ∀ s₀, (pe s₀).blk = q.blk)
    (hpa : ∀ s₀, A s₀ → (rootAct cfg fn site args s₀).marksArg i = true)
    (hsh : ∀ s₀, A s₀ → ∀ pr ∈ (rootAct cfg fn site args s₀).params, pr.idx = i →
      pr.blk = (pe s₀).blk ∧ pr.inits = R ∧ pr.marked = [])
    {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : ∀ s₀, A s₀ → LTriple stL (runBM (fnBody cfg m (Module.call cfg m) f fn)
        (0, (rootVals cfg fn site args s₀).toArray))
      (fun _ s _ r => OutInv f s₀ i (pe s₀) R [] s ∧ F r) Q QE D)
    (hk : (fn.attrs.meet site).mem.rootKinds false = (fn.attrs.meet site).mem.argKinds := by rfl) :
    LTriple stL (Module.call cfg m ⟨.fn f, args, tys, site⟩ : M Ret)
      (fun _ s _ r => A s ∧ F r) Q QE D := by
  refine ltripleL_call_of_body hf hok hA fun s₀ ha => ?_
  have he := EnteredR.enter (f := f) s₀ hroot hk
  have hv : (enterR cfg f fn site args s₀).1 = rootVals cfg fn site args s₀ := by
    rw [enterR_of_rooted s₀ hroot hk]
  rw [hv]
  refine (hbody s₀ ha).pre fun _ s _ _ ⟨hs, hF⟩ => ⟨?_, hF⟩
  subst hs
  exact OutInv.ofEntered he (by rw [enterR_mem]; rfl) (hc s₀ ha) (hacts s₀ ha) (hpt s₀ ha)
    (hpb s₀) (hpa s₀ ha) (hsh s₀ ha)

/-- **`ltripleL_call_outParam` for a caller state fixed in advance** (`s = s₀`, the shape a call
contract relative to its caller has, `body_call_keepE`'s), the rest of the caller's facts `C`: the
body's entry state from `s₀` only. -/
theorem ltripleL_call_outParam_at {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func}
    {args : List Val} {tys : List Ty} {site : FnAttrs} (hf : m.funcs[f]? = some fn)
    (hok : entryOKr cfg fn args site = true) (hroot : rootsNeeded cfg fn site args = true)
    (s₀ : St) {C : St → Prop}
    (hA : C s₀ → NorecOK m f s₀ ∧ ArgsOKr s₀.mem (argPairs fn.paramAttrs args) ∧
      FrameRoom cfg f s₀.mem)
    {i : Nat} {q : Ptr} {R : List (Nat × Nat)} (p : Ptr) (keep : Keep) (acts : List Act)
    (hc : C s₀ → s₀.CallerPasses q true) (hacts : ∀ c ∈ s₀.acts, c ∈ acts)
    (hpt : p.tags = .arg s₀.nextAct i keep :: (q.pruneRoots acts).tags) (hpb : p.blk = q.blk)
    (hpa : (rootAct cfg fn site args s₀).marksArg i = true)
    (hsh : ∀ pr ∈ (rootAct cfg fn site args s₀).params, pr.idx = i →
      pr.blk = p.blk ∧ pr.inits = R ∧ pr.marked = [])
    {F : MProp BlockId (BlockId × Nat) (Option Byte) Live}
    {Q : Ret → SAssn BlockId (BlockId × Nat) (Option Byte) Live St Event}
    {QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event} {D : DivPost Event}
    (hbody : C s₀ → LTriple stL (runBM (fnBody cfg m (Module.call cfg m) f fn)
        (0, (rootVals cfg fn site args s₀).toArray))
      (fun _ s _ r => OutInv f s₀ i p R [] s ∧ F r) Q QE D)
    (hk : (fn.attrs.meet site).mem.rootKinds false = (fn.attrs.meet site).mem.argKinds := by rfl) :
    LTriple stL (Module.call cfg m ⟨.fn f, args, tys, site⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ C s) ∧ F r) Q QE D :=
  ltripleL_call_outParam (A := fun s => s = s₀ ∧ C s) hf hok hroot
    (fun _ ⟨hs, hC⟩ => hs ▸ hA (hs ▸ hC)) (fun _ => p) keep (fun _ => acts)
    (fun _ ⟨hs, hC⟩ => hs ▸ hc (hs ▸ hC)) (fun _ ⟨hs, _⟩ => hs ▸ hacts)
    (fun _ ⟨hs, _⟩ => hs ▸ hpt) (fun _ => hpb) (fun _ ⟨hs, _⟩ => hs ▸ hpa)
    (fun _ ⟨hs, _⟩ => hs ▸ hsh) (fun _ ⟨hs, hC⟩ => hs ▸ hbody (hs ▸ hC)) hk

end

end LLVM2Lean.IR.Own
