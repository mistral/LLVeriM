import Equiv.Whole.StartLinkRel
import Equiv.Whole.StartLinkPrologue

/-!
# R-init under (4): the statement

`rel_init_stmt` restated for the address-free `MemRen`:
* no placement set `X` (neither in the `∃` nor in `Rel`);
* the unlinked oracle is `o` itself (`orcPrime m lm file o` → `o`), in the unlinked set-up's run
  and as `ReachPair`'s `oU`;
* `GlueF3.ArgcFileOk m file` after `NoWrapGep`, so the premises are `stepSim_stmt`'s.

Everything else is unchanged: the linked set-up's events are `[]`, the unlinked set-up returns
`.ret [] (.ok cU, sU)`, and some `N` silent linked steps (the start prologue) reach `xL`, with a
start-suspension frame `sf`, `ReachPair` and `Rel`. The composition
(`startLink_of_pieces`) consumes it.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLink (withStart startOf)

namespace Equiv.Whole.StartLinkRInitAF
set_option autoImplicit false

/-- **R-init, address-free.** -/
def rel_init_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc),
    Equiv.Fragment.InF4 p → Equiv.Corr.scalarParamsD p = true → Equiv.Corr.CorrP p m →
    GlueF4.RunHypF4 p → StartLink.StartFileOk file → UBFreeOracleIndep.NoWrapGep p →
    GlueF3.ArgcFileOk m file →
    Start.refusal? m = none →
    Start.link m = .ok lm → startL m file = some (f, args) → LibOk m file o →
    ∀ (l1 : List Event) (c1 : CallTarget) (s1 : St),
      (mainSetupG lm (Start.startFn lm) (pure [])).run (withStart (startOf m lm file) o) St.init =
        .ret l1 (.ok c1, s1) →
      l1 = [] ∧
      ∃ (cU : CallTarget) (sU : St),
        (mainSetupG m f args).run o St.init = .ret [] (.ok cU, sU) ∧
        ∃ (N : Nat) (xL : MCfg) (δ : Nat) (Z : List (BlockId × Nat)) (sf : FnFrame),
          StartLinkPrologue.Silent lm (withStart (startOf m lm file) o) N
            (.call c1 rootStack, s1) xL ∧
          StartLinkPrologue.IsStartSusp lm sf ∧
          ReachPair m lm f args o (withStart (startOf m lm file) o) (.call cU rootStack, sU) xL ∧
          Rel (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z (Start.startFn lm) sf
            (.call cU rootStack, sU) xL

end Equiv.Whole.StartLinkRInitAF
