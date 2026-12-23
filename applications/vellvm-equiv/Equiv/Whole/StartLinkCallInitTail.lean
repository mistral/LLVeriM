import Equiv.Whole.StartLinkRelCtlArms

/-!
# A2 of `stepSim_stmt .call`: the tail of `initFn` (statement only)

`initFn` (Frame.lean:1463), after its
argument checks and `enterActive`, runs `pushAct`, `bindRoots`, the frame push and returns the entry
environment. `initTail` is that tail, literally (`enterFn0`, Spec/Block.lean:573). `InitTail_stmt`
relates the unlinked tail with the linked tail on the renamed arguments, at `StRen`-related states.

Split of A2:
* this file, the statement;
* `StartLinkCallInitTailProof.lean`, `theorem rr_initTail : InitTail_stmt`;
* `StartLinkCallInitFn.lean`, the rest of `initFn` and `init`, and `initFnArm`.

The premises are what the arm derives at the call: no unchecked attribute (`hun`), a `memory(...)`
that does not tell `argmem` apart (`hak`, F4's inert attributes), default parameter attributes
(`hps`, `paramAttrs_of_InF4L`), and the unlinked block count at least `initU` (`hge`, `sizeGeU`),
which `pushAct`'s `StRen.mark_ge` needs. They are lemma premises, not hypotheses of any statement.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel

namespace Equiv.Whole.StartLinkCallInitTail
set_option autoImplicit false

section
variable [Who]

/-- `initFn`'s tail after `enterActive`: `pushAct`, `bindRoots`, the frame push, the entry
environment (`enterFn0`, Spec/Block.lean:573; `LHeap.access _ (.pushFrame cfg f)` is
`memWrite (·.pushFrameB cfg f)` by `rfl`). -/
def initTail (cfg : SemCfg) (f : FnId) (a : FnAttrs) (ps : List ParamAttrs) (args : List Val) :
    M Env := do
  pushAct a
  let args ← bindRoots cfg a.mem ps args
  memWrite (·.pushFrameB cfg f)
  return Env.jump #[] 0 args

end

/-- **The tail of `initFn` under the renaming**: from `StRen`-related states, the unlinked tail on
`args` and the linked tail on the renamed `args` give renamed environments and `StRen`-related
states (`SInv.top`). -/
def InitTail_stmt : Prop :=
  ∀ (c : Cut) (k : Off) (δ : Nat) (startFn : FnId) (oU oL : Orc) (Z : List (BlockId × Nat))
    (tU tL : St) (f : FnId) (a : FnAttrs) (ps : List ParamAttrs) (args : List Val),
    a.unchecked = none → a.mem.argKinds = false → (∀ x ∈ ps, x = {}) →
    StRen c k δ Z startFn tU tL → c.initU ≤ tU.mem.blocks.size →
    (letI : Who := Who.main
     RRAt SInv.top c k δ startFn oU oL (fun ρ ρ' : Env => ρ' = ρ.map (renVal c.ren))
       (initTail {} f a ps args) (initTail {} f a ps (args.map (renVal c.ren))) Z tU tL)

end Equiv.Whole.StartLinkCallInitTail
