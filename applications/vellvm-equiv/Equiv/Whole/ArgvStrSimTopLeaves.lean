import Equiv.Whole.ArgvStrSimTop
import Equiv.Whole.ArgvStrLinkV
import Equiv.Whole.ArgvStrChainStart
import Equiv.Whole.ArgvStrChainStartCall
import Equiv.Whole.ArgvStrLinkVMallocSite
import Equiv.Whole.ArgvStrChainBlock
import Equiv.Whole.ArgvStrChainTerm
import Equiv.Whole.ArgvStrChainCaller
import Equiv.Whole.ArgvStrChainCallStep
import Equiv.Whole.ArgvStrChainRet
import Equiv.Whole.ArgvStrChainEnv
import Equiv.Whole.ArgvStrChainCover
import Equiv.Whole.ArgvStrLowNewAlloca
import Equiv.Whole.ArgvStrLowKeep
import Equiv.Whole.ArgvStrAccessFreeAsm
import Equiv.Whole.ArgvStrAccEnvSite
import Equiv.Whole.ArgvStrAccEnvArgs
import Equiv.Whole.ArgvStrChainExt
import Equiv.Whole.ArgvStrChainAccCall
import Equiv.Whole.ArgvStrChainRetDeclTail
import Equiv.Whole.ArgvStrChainPinDeclCompose
import Equiv.Whole.ArgvStrLowNewRestDone
import Equiv.Whole.ArgvStrChainPinDeclMallocRun
import Equiv.Whole.ArgvStrChainPinDeclFreePin
import Equiv.Whole.ArgvStrLowDone

/-!
# `equiv_F6F_noArgc_stmt` from the leaves

`ArgvStrSimTop.equiv_F6F_noArgc_of_rows hV hLow` has two open binders, `StrLinkVStmt` and
`StrLowStmt`. This file discharges both through the reductions already proved on the case branches,
so the binders left are the leaves. Nothing is restated: each binder is a `Prop` defined upstream.

## `StrLinkVStmt` (hV)

`strLinkV_of_chain (hCh : ChainStmt) (hMal : MallocCallSiteStmt)`, which is
`strLinkV_of_chain_env hCh (strAccEnv_of_chain hCh) hMal`, with
* `ChainStmt` by `chainStmt_of_cases` from
  * `ChainStart`: `chainStart` (`ArgvStrChainStartCall.lean`), no
    premise (`StartCallStmt` cannot be discharged as stated);
  * `ChainStep2`: `chainStep2_of_stackMove stackMove_todo`; `stackMove_todo` is premise-free, so
    `StackMove` is not a leaf;
  * `ChainStep3`: `chainStep3_of_stackMove stackMove_todo`, the corollary over the premise-free
    `retPin3`;
  * `ChainStep4`: `chainStep4 := chainStep4_of extSuspend4`, with the premise-free `extSuspend4`;
  * `ChainStep5`: `ChainRet.chainStep5_of_retResume` over `stackMove_todo` and the premise-free
    `ChainRet.retResumeF6 := retResumeF6_of_arms retResumeFn retResumeDecl`
    (`ArgvStrChainRetDeclTail`), so `RetResumeF6` is not a leaf;
  * `ChainStep6`: `chainStep6_of'`, whose `CallF6DeclLink` premise is closed by `callF6DeclLink`,
    over `RetF6OfCallDecl`, which is
    `retF6OfCallDecl_of' hM hF := retF6OfCallDecl_of hM hF putsSite_core6`
    (`ArgvStrChainPinDeclCompose`: the `puts` arm and `declResumeArm_or` of the `malloc` and
    `free` arms; `putsSite_core6` is a premise-free pin) at the premise-free
    `MallocRun.mallocRunPin` and `FreeRunPin`, the last leaf (closed below);
  * `ChainCover`: `chainCases_cover`, no premise;
  * `AccessFreeStmt`: `accessFree_stmt`, no premise.
* `StrAccEnvStmt` by `strAccEnv_of_chain hCh := strAccEnv_of_call (strAccCall_onReach hCh)`:
  `strAccEnv_of_call`, premise-free from `envArgs_callSite` and `callArgKeep` at F3's `free`/`puts`
  call heads, whose `OnReach … StrAccCall` premise is `strAccCall_onReach`:
  `strAccCall_of_chainStmt` from a `ChainSetting` to `OnReach`'s `StrCtx` by `chainSetting_of_ctx`.
  So neither `StrAccEnvStmt` nor `StrAccCall` is a leaf.
* `MallocCallSiteStmt`: `mallocCallSite`, no premise.

## `StrLowStmt` (hLow)

`strLowStmt`, which is
`strLowStmt_of_rest newLowRest`, i.e.
`strLowStmt_of strLowStart Keep.strKeepStmt (strNewStmt_of_rest newLowRest)`, all premise-free:
(a) `strLowStart`; (b) `Keep.strKeepStmt`;
(c) `strNewStmt_of_rest` (`newLowAlloca` and `newLowMalloc`) over
`newLowRest := newLowRest_of_arms sizeCallArm sizeTermArm` (`ArgvStrLowNewRestDone`), from
* `newLowRest_of_arms`;
* `sizeTermArm`;
* `sizeCallArm := sizeCallArm_of sizeIntrArm` (`sizeCallArm_of` and `sizeIntrArm`).

`equiv_F6F_noArgc_of_leaves'` keeps `StrAccEnvStmt` whole (via `strLinkV_of_chain_env`), for a
consumer that takes F3.env as one unit.

## The leaf `FreeRunPin`, and the unconditional headline

`FreeRunPin` is proved with no premise: `freeRunPin` (`ArgvStrChainPinDeclFreePin`). So
`equiv_F6F_noArgc := equiv_F6F_noArgc_of_leaves freeRunPin` has no hypothesis.
`equiv_F6F_noArgc_of_leaves` keeps its binder, so that its rule-6 file and consumers stay
stable.

## Rule 6

A composition with nothing new. `ArgvStrSimTopLeavesExamples` applies
`equiv_F6F_noArgc_of_leaves` itself at `oracleOf6` (`mainargs.ll`, and `ptr_callee_out.ll`), with
the mutation `argv0.ll` outside F6.

Standard axioms only.
-/

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole.GlueF6Full (equiv_F6F_noArgc_stmt)
open Equiv.Whole.F6 (oracleOf6)

/-- **`ChainStmt` from the chain leaves** (module docstring): `chainStmt_of_cases` with every case
reduced as far as the case branches go; `ChainCover` and `AccessFreeStmt` are premise-free. -/
theorem chainStmt_of_leaves
    (hF : FreeRunPin) : ChainStmt :=
  chainStmt_of_cases chainStart (chainStep2_of_stackMove stackMove_todo)
    (chainStep3_of_stackMove stackMove_todo) chainStep4
    (ChainRet.chainStep5_of_retResume ChainRet.retResumeF6 stackMove_todo)
    (chainStep6_of' (retF6OfCallDecl_of' MallocRun.mallocRunPin hF))
    chainCases_cover accessFree_stmt

/-- **The headline over the leaves, with F3.env whole** (module docstring): `StrLinkVStmt` from the
chain leaves and `StrAccEnvStmt`, and `StrLowStmt` by the premise-free `strLowStmt`. -/
theorem equiv_F6F_noArgc_of_leaves'
    (hF : FreeRunPin)
    (hEnv : StrAccEnvStmt) :
    equiv_F6F_noArgc_stmt :=
  equiv_F6F_noArgc_of_rows
    (strLinkV_of_chain_env (chainStmt_of_leaves hF) hEnv mallocCallSite)
    strLowStmt

/-- **The headline over the leaves** (module docstring): `StrLinkVStmt` is
`strLinkV_of_chain (chainStmt_of_leaves hF) mallocCallSite`, which takes F3.env from the
chain by `strAccEnv_of_chain`, so `StrAccEnvStmt` and `StrAccCall` are not leaves. -/
theorem equiv_F6F_noArgc_of_leaves
    (hF : FreeRunPin) :
    equiv_F6F_noArgc_stmt :=
  equiv_F6F_noArgc_of_rows
    (strLinkV_of_chain (chainStmt_of_leaves hF) mallocCallSite)
    strLowStmt

/-- **The headline with no hypothesis** (module docstring): `equiv_F6F_noArgc_of_leaves` at
the premise-free `freeRunPin`.
LLVM2Lean 0.4.1 with FVM 0.6.0. -/
theorem equiv_F6F_noArgc : equiv_F6F_noArgc_stmt :=
  equiv_F6F_noArgc_of_leaves freeRunPin

end Equiv.Whole.ArgvStrEq
