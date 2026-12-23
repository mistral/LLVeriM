/-!
# The layout of a ported case-study proof

A ported proof is a new file that proves a case study's headline theorem again, with the proof kit
(`ProofKit`, `LLVMKit`), beside the original, so that the two proofs can be compared. This module
holds no declarations: copy a skeleton below. A port takes one of two layouts:
- **the original layout**: the original stays as it is, and the port imports it for its IR.
  `LLVM2Lean/Tests/CaseStudies/Ported/F1/AbsInt.lean` is a worked instance.
- **the carded layout**: the original, the case study's card, proves its headline theorems from
  the port's, and both import an IR-only module. `LLVM2Lean/Tests/CaseStudies/Ported/F6/FloatToInt.lean` is a
  worked instance, with its card `LLVM2Lean/Tests/CaseStudies/F6/FloatToInt.lean` and its IR module
  `LLVM2Lean/Tests/CaseStudies/F6/FloatToIntIR.lean`.

## Rules

1. **Path and namespace.** `LLVM2Lean/Tests/CaseStudies/Ported/<F>/<Prog>.lean` for the original
   `LLVM2Lean/Tests/CaseStudies/<F>/<Prog>.lean`, in `namespace CaseStudies.Ported.<F>.<Prog>`. The namespace is
   disjoint from the original's, so a definition the port forgets to restate is an error, never a
   silent reuse of the original's.
2. **Take only the IR from the original.** Import the original module and open its `ll_def` module
   and the function literals the proof names, selectively: `open CaseStudies.<F>.<Prog> (mod
   mod.f0)`. Everything else (spec functions, cut maps, invariants, lemmas) is restated in the port:
   it is what a prover writes.
3. **Restate the headline theorem under the same short name.** Its full name is then new
   (`CaseStudies.Ported.<F>.<Prog>.thm`). Keep the binders and the statement the original's; only
   the proof changes.
4. **Check that the statements agree** in a `section PortCheck`, one `example` per headline theorem:
   `example : type_of% @Orig.thm = type_of% @thm := rfl`. The kernel unfolds the restated
   definitions, so the check passes exactly when the port's statement means the original's. This
   block is layout, not proof.
5. **Imports.** The original module, the kit modules the proof uses, and the `Std` modules the
   original imports (`Std.Tactic.Do` for `vcgen`, `Std.Tactic.BVDecide` for `bv_decide`).
6. **`bv_decide`** makes a certificate axiom per call,
   `CaseStudies.Ported.<F>.<Prog>.<thm>._native.bv_decide.ax_…`; the axiom gate accepts it only once
   it is listed in `BV_DECIDE_CERTIFICATES` (`scripts/axioms.sh`). `#print axioms thm` names them.

## The carded layout

The card imports the port to prove its theorems from it, so the port cannot import the card: that
would be an import cycle. Rules 2, 4 and 5 change; the others hold as written. A port that imports
`LLVM2Lean.Tests.CaseStudies.<F>.<Prog>IR` is carded.

2. **Take only the IR from the IR module.** `LLVM2Lean/Tests/CaseStudies/<F>/<Prog>IR.lean`, in the original's
   namespace, holds the `ll_def` module and the definitions the card's statements use. The port
   opens the IR from it selectively, as in rule 2, and restates everything else.
4. **The card's proofs are the agreement check.** The card keeps each headline theorem under its
   name and statement and proves it from the port's: `theorem thm … :=
   CaseStudies.Ported.<F>.<Prog>.thm …`. That proof elaborates only when the port's statement
   means the card's, as the `type_of%` check does. It must use the port's theorem itself: a card
   proof from the card's own lemmas ties nothing. A restated definition that agrees with the IR
   module's on every input, but not by definition, gets an equality, in the port's
   `section PortCheck` or in the card, and the card reads its theorem back through it
   (`rw [← defn_eq]`); an equality that holds by `rfl` may be stated the same way, to name what the
   card relies on.
5. **Imports.** The port imports the IR module in place of the original; the card imports the IR
   module and the port.

## Skeleton

```
import LLVM2Lean.Tests.CaseStudies.<F>.<Prog>
import LLVM2Lean.Kit.<Area>.<Module>
import Std.Tactic.Do

/-! # Ported <F> `<prog>`: `<thm>` (what the kit changed) -/

open Lean.Order Std.WP LLVM2Lean LLVM2Lean.IR   -- the original's `open` line
set_option experimental.vcgen true

namespace CaseStudies.Ported.<F>.<Prog>

open CaseStudies.<F>.<Prog> (<mod> <mod>.f0)

-- the spec, cut map and lemmas, restated
theorem <thm> ... := by
  ...

section PortCheck
example : type_of% @CaseStudies.<F>.<Prog>.<thm> = type_of% @<thm> := rfl
end PortCheck

end CaseStudies.Ported.<F>.<Prog>
```

## Skeleton, carded

```
-- LLVM2Lean/Tests/CaseStudies/<F>/<Prog>IR.lean: the IR and the definitions of the card's statements
namespace CaseStudies.<F>.<Prog>
ll_def <mod> "..."
def <defn> ...
end CaseStudies.<F>.<Prog>

-- LLVM2Lean/Tests/CaseStudies/Ported/<F>/<Prog>.lean: the port
import LLVM2Lean.Tests.CaseStudies.<F>.<Prog>IR
import LLVM2Lean.Kit.<Area>.<Module>

namespace CaseStudies.Ported.<F>.<Prog>
open CaseStudies.<F>.<Prog> (<mod> <mod>.f0)

def <defn> ...   -- restated
theorem <thm> ... := by
  ...

section PortCheck
theorem <defn>_eq : <defn> = CaseStudies.<F>.<Prog>.<defn> := rfl
end PortCheck

end CaseStudies.Ported.<F>.<Prog>

-- LLVM2Lean/Tests/CaseStudies/<F>/<Prog>.lean: the card
import LLVM2Lean.Tests.CaseStudies.<F>.<Prog>IR
import LLVM2Lean.Tests.CaseStudies.Ported.<F>.<Prog>

namespace CaseStudies.<F>.<Prog>

theorem <thm> ... := by
  rw [← CaseStudies.Ported.<F>.<Prog>.<defn>_eq]
  exact CaseStudies.Ported.<F>.<Prog>.<thm> ...

end CaseStudies.<F>.<Prog>
```
-/
