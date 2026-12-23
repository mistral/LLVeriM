import Equiv.Whole.StartLinkRoomUDecl
import Equiv.Whole.ArgvStrChainPinDeclTie

/-!
# Case 6: the `malloc` block-step tie

`MallocTie4`: the last conjunct of `MallocRunPin4` (`StartLinkRoomUDeclMalloc`), closed by
`mallocRunPin4_of (hT : MallocTie4)` in `StartLinkRoomUDeclMallocPin`. It is the `malloc` copy of
`FreeTie4` (`StartLinkRoomUDeclFree`), with the returned value `w` bound.
Model: `ArgvStrEq.declCallTie_heap` at `malloc`.

Axioms: the standard three. No `sorry`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.StartLinkRoomUDecl

open Equiv.Bridge (MemMap)
open Equiv.Corr (FnWit VDef)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (FTab VPos LogExt SegAt)
open Equiv.Whole.StartLinkStepMem (Hyp)
open Vellvm.Syntax.RawIdMaps (rmap)
open Vellvm.Semantics.DynamicValues (dvalue)
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **The block-step tie of a `malloc` declaration call, F4** (F6 `ArgvStrEq.declCallTie_heap` at
`malloc`). In `DeclResumeArm4`'s setting at the chain's oracle `o'`, for a declaration `dc` whose
built-in is `malloc`: if the premise run of `Module.call {} m c` at `s0` returns `.ret w` at `s'` with
no event, the caller's head `.call c'` steps its block to the continuation at `w` and `s'`. -/
def MallocTie4 : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o o' : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file → LibOk m file o' →
    ∀ (ws : List FnWit) (F : FTab) (genv : rmap dvalue)
      (μ : MemMap) (x : VPos) (d : DeclId) (dc : Decl) (c : CallTarget) (c' : Call) (fc : FnFrame)
      (cv : SegV) (cl : SegL) (isp : List Inst) (s0 s' : St) (w : Val),
      Equiv.Corr.CorrWith ws (Equiv.Corr.lower p) m →
      c.code = .decl d → m.decls[d]? = some dc → dc.builtin? = some .malloc →
      cl.f = fc.fn → isp.length = fc.pc →
      Equiv.Whole.ArgvStrEq.headInst m fc = some (.call c') → c'.callee = .external d →
      (haveI : Who := Who.main;
        (beginCall {} m cl.fn fc.env c' : M (CallTarget ⊕ Val)).run o' s0) =
        .ret [] (.ok (.inl c), s0) →
      MidF4RL p ws m F genv o' fc.blk isp fc.env s0 μ x cv cl →
      (haveI : Who := Who.main; Module.call {} m c).run o' s0 = .ret [] (.ok (.ret w), s') →
      ∀ (k : Val → BMl Ret),
        (haveI : Who := Who.main;
          blockStep (stepI {} m (Module.call {} m) cl.f cl.fn fc.blk fc.env k (.call c'))).run o' s0 =
        (haveI : Who := Who.main; blockStep (k w)).run o' s'

end Equiv.Whole.StartLinkRoomUDecl
