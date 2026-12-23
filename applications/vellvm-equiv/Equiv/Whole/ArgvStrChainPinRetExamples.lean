import Equiv.Whole.ArgvStrChain
import Equiv.Whole.WildPairsF6JumpReached

/-!
# Rule 6 for the return clause's pin

`ArgvStrChain.RetF6` is a def by link arm: `RetF6Seg` (`RetF6At` at the returning frame's
segment, with LLVM2Lean's run returning `r` at `s`) at `base`/`fn …`, and `RetF6Decl` (the suspended
caller `fc` resumed with the returned value) at `decl … fc`. `retPin3` proves `RetPin3` through the
intro `retF6_of_retF6At`. Here the statements are read at g8_phi.ll
(`WildPairsF6JumpReached.g8_phiP`/`g8_phiM`, the module of `ArgvStrChainTermExamples`' reached return).

**Instances** (at g8_phi.ll, every `ws`, `F`, `genv`, `o`, `μ`, `x`):
* `retF6_g8_base`/`retF6_g8_fn`: at a function link `RetF6` is `RetF6Seg`, and from `RetPin3`'s
  premises at `.base` the clause is `retPin3 g8_phiP g8_phiM o`'s conclusion.
* `retF6_g8_seg_ret`: a `RetF6` at `.base` returns a value `r = .ret w` related to Vellvm's at an
  extension of `μ` (`retF6_seg_ret`, what case 5's `RetResumeF6` reads).

**Mutations** (each premise or arm does work):
* `not_retF6Seg_unwind` (the run tie `∀ X, cl.run X = .ret [] (.ok (.inr r), s)` is read): no
  `RetF6Seg` at an `.unwind` result, at any link, since `RetF6At`'s own run returns `.ret w`.
* `not_retF6_g8_decl_unwind` (the decl arm states `r = .ret w`, `StrShape.noUnwind`): at a concrete
  declaration link of g8_phi.ll, an unwinding return is not `RetF6`.
* `not_linkSeg_decl` (`RetPin3`'s `LinkSeg` premise): no segment agrees with a declaration link, so
  `retPin3` never produces the decl arm (that arm is `retF6_of_callF6_decl`).

A reached `RetF6At` (hence
`RetF6 … .base`/`.fn …` through `retPin3`) at ptr_callee_out.ll's returning frames. It comes from
`atTermF6At_retW` at a reached `AtTermF6At`, whose entry is `ChainF6`'s, so it comes with the full
`ChainF6` instance (as `ArgvStrChainTermExamples` records for case 3).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrChainPinRetExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Bridge (PtrMap MemMap)
open Equiv.Corr (FnWit VDef)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.F6 (Reach6 Rq6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- g8_phi.ll's programs. -/
abbrev gP : Equiv.Fragment.Prog := Equiv.Whole.WildPairsF6JumpReached.g8_phiP
abbrev gM : Module := Equiv.Whole.WildPairsF6JumpReached.g8_phiM

/-- **Instance, base link**: `RetF6` at `.base` is its `RetF6Seg` arm. -/
theorem retF6_g8_base {ws : List FnWit} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {genv : rmap dvalue} {o : Orc} {μ : MemMap} {x : VPos} {r : Ret} {s : St} :
    RetF6 gP ws gM F genv o μ x .base r s ↔ RetF6Seg gP ws gM F genv o μ x .base r s :=
  retF6_iff_seg (fun _ _ _ _ _ _ h => by cases h)

/-- **Instance, fn link**: `RetF6` at `.fn st1 s1 dt'` is its `RetF6Seg` arm. -/
theorem retF6_g8_fn {ws : List FnWit} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {genv : rmap dvalue} {o : Orc} {μ : MemMap} {x : VPos} {st1 : FusedS}
    {s1 : St} {dt' : dtyp} {r : Ret} {s : St} :
    RetF6 gP ws gM F genv o μ x (.fn st1 s1 dt') r s ↔ RetF6Seg gP ws gM F genv o μ x (.fn st1 s1 dt') r s :=
  retF6_iff_seg (fun _ _ _ _ _ _ h => by cases h)

/-- **Instance, `RetPin3` at g8_phi.ll**: from `RetPin3`'s premises at `.base` (`LinkSeg .base` is
trivial), `retPin3` gives `RetF6`'s base arm. -/
theorem retF6_g8_of_pin {ws : List FnWit} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {genv : rmap dvalue} {o : Orc} {μ : MemMap} {x : VPos} {w : FnWit}
    {d : VDef} {cv : SegV} {cl : SegL} {r : Ret} {s : St}
    (hH : HeadF1 (Equiv.Corr.lower gP) ws gM F genv w d cv cl) (hS : SegAt F cv x)
    (hR : Reach6 gP F x) (hRA : RetF6At (Equiv.Corr.lower gP) F o μ x cv cl true Rq6)
    (hrun : ∀ X, cl.run X = .ret [] (.ok (.inr r), s)) :
    RetF6Seg gP ws gM F genv o μ x .base r s :=
  retF6_g8_base.mp (retPin3 gP gM o ws F genv μ x .base w d cv cl r s trivial hH hS hR hRA hrun)

/-- **Instance, the returned value**: a `RetF6` at `.base` at g8_phi.ll returns `.ret w` with `w`
related to Vellvm's returned value at an extension of `μ`. -/
theorem retF6_g8_seg_ret {ws : List FnWit} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {genv : rmap dvalue} {o : Orc} {μ : MemMap} {x : VPos} {r : Ret} {s : St}
    (h : RetF6 gP ws gM F genv o μ x .base r s) :
    ∃ (cv : SegV) (v : dvalue) (w : Val) (μ' : MemMap), r = .ret w ∧ μ.Le μ' ∧
      Equiv.Bridge.ValRel μ'.ι cv.dt v w := by
  obtain ⟨cv, -, v, w, μ', -, hr, hLe, hV⟩ := retF6_seg_ret (retF6_g8_base.mp h)
  exact ⟨cv, v, w, μ', hr, hLe, hV⟩

/-! ## Mutations -/

/-- **Mutation, the run tie**: no `RetF6Seg` at an unwinding result, at any program and link
(`RetF6At`'s own run returns `.ret w`, `retF6At_run_eq`). -/
theorem not_retF6Seg_unwind {p : Equiv.Fragment.Prog} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {o : Orc} {μ : MemMap} {x : VPos} {lk : Link} {e : Val} {s : St} :
    ¬ RetF6Seg p ws m F genv o μ x lk (.unwind e) s := by
  rintro ⟨-, -, _, _, -, -, -, -, hRA, hrun⟩
  obtain ⟨_, _, _, _, h, _⟩ := retF6At_run_eq hRA hrun
  cases h

/-- A concrete pending library call (declaration 0, no arguments) suspended at g8_phi.ll's `@main`
frame (function 0, block 0, instruction 0, no registers), as a declaration link at states `s0`, `sv`,
`sl` and return type `i32`. -/
def declLk (s0 : St) (sv : FusedS) (sl : St) : Link :=
  .decl { code := .decl 0, args := [] } s0 sv sl (DTYPE_I 32)
    { fn := 0, blk := 0, pc := 0, env := default }

/-- **Mutation, the decl arm's value** (`StrShape.noUnwind`): at a `declLk`, an unwinding return of the
library call is not `RetF6`, at every `μ`, `x` and state. -/
theorem not_retF6_g8_decl_unwind {ws : List FnWit} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {genv : rmap dvalue} {o : Orc} {μ : MemMap} {x : VPos} {s0 : St} {sv : FusedS} {sl : St} {s : St} :
    ¬ RetF6 gP ws gM F genv o μ x (declLk s0 sv sl) (.unwind .unit) s :=
  not_retF6_decl_unwind

/-- **Mutation, `LinkSeg`**: no segment agrees with a declaration link, so `RetPin3`'s premises
never hold at a `declLk` and `retPin3` does not reach the decl arm. -/
theorem not_linkSeg_decl (s0 : St) (sv : FusedS) (sl : St) (cv : SegV) (cl : SegL) :
    ¬ LinkSeg (declLk s0 sv sl) cv cl := id

/-- And `RetF6Seg` (the arm `retPin3` produces) is empty at a `declLk`, since its `LinkSeg` fails. -/
theorem not_retF6Seg_g8_decl {ws : List FnWit} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {genv : rmap dvalue} {o : Orc} {μ : MemMap} {x : VPos} {s0 : St} {sv : FusedS} {sl : St} {r : Ret} {s : St} :
    ¬ RetF6Seg gP ws gM F genv o μ x (declLk s0 sv sl) r s := by
  rintro ⟨-, -, cv, cl, hLk, -⟩
  exact not_linkSeg_decl s0 sv sl cv cl hLk

end Equiv.Whole.ArgvStrChainPinRetExamples
