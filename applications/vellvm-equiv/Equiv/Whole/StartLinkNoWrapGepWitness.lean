import Equiv.Whole.StartLinkX1
import Equiv.Whole.UBFreeOracleIndep

/-!
# Rule 6 for startlink's `NoWrapGep` premise

**The premise is needed**: without `UBFreeOracleIndep.NoWrapGep p`, the address-1 corner of
`StartLinkX1` is observable in F4. `x1g.ll` is `x1.ll`
plus a `nusw` round trip off `%c`:

```
%q = getelementptr nusw i8, ptr %c, i64 -5
%p = getelementptr nusw i8, ptr %q, i64 5
%v = load i8, ptr %p, align 1
```

The first `gep` leaves `%c`'s object, so its `nusw` verdict reads the block's address
(`gep`, ../../llvm2lean/LLVM2Lean/IR/Sem/Gep.lean:206-212): `a - 5` must not wrap
below `0`.

* **linked** (`runLinked`'s run at `x1o`): `%c` at **1** (`x1g_linked_placed`, as in x1), so
  `1 - 5` wraps: `%q` is poison, `%p` is poison, and the load through it is **UB**
  (`x1g_linked_ub`);
* **unlinked** (`runL`'s run of `main`) at `o' = orcPrimeFuel … x1o`, startlink's witness, and at
  `x1o` itself: `%c` at **16**, `16 - 5 = 11` does not wrap, the round trip gives `%c` back, and
  `main` **returns 7** with no output (`x1g_unlinked_prime`, `x1g_unlinked`).

So `startLinkCore_stmt` without `NoWrapGep` would have to match a UB run with a run returning 7.
The program is in F4 with `CorrP`, the start link accepts it, `x1o` is `LibOk`, and `NoWrapGep`
fails on it (`x1g_not_noWrapGep`).

At other `LibOk` unlinked oracles: `%c` is never at `1` on the unlinked side here (`StartLinkX1`'s
docstring: `1` is excluded as an answer and the bump candidate 16 is admissible), and a block of
size 1 placed at `x ≥ 5` passes `x - 5`; a placement at `2..4` (an answer `c ∈ {2,3,4}`, admissible
as it is `Static` and free) would wrap too. So the witness is the corner at `o'`, not a claim about
every unlinked oracle; `o'` is the oracle startlink must use.

Checked by evaluation (`#guard`); the fragment facts by `decide +kernel`.
-/

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkOrc Equiv.Whole.StartLinkX1
open Equiv.Whole.StartLink (startOf withStart)

namespace Equiv.Whole.StartLinkNoWrapGepWitness

/-- The witness, Vellvm's parse. -/
def x1gP : Equiv.Fragment.Prog := vellvm_ast% "docs/hypotheses/startlink-nowrapgep/x1g.v.ast"
/-- The witness, LLVM2Lean's module. -/
def x1gM : Module := ll_file% "docs/hypotheses/startlink-nowrapgep/x1g.ll"

theorem x1g_inF4 : Equiv.Fragment.InF4 x1gP := by decide +kernel
#guard (Equiv.Corr.corrP? x1gP x1gM).toBool
#guard (Start.link x1gM).toBool

/-- **`NoWrapGep` fails**: both `gep`s are `nusw` without `inbounds`. -/
theorem x1g_not_noWrapGep : ¬ UBFreeOracleIndep.NoWrapGep x1gP := by
  unfold UBFreeOracleIndep.NoWrapGep; decide +kernel

theorem x1go_libOk (file : String) : LibOk x1gM file x1o :=
  ⟨fun n => by simp only [x1o]; split <;> omega, fun _ => rfl⟩

/-- A fuelled run's end: UB (with its reason), or the returned value with the output. -/
def endOf : Exec.Halt Event MCfg MEnd × Unit → Option (Except String (Array Event × Val))
  | (.done _ (.error (.ub why), _), _) => some (.error why)
  | (.done out (.ok (.ret v), _), _) => some (.ok (out, v))
  | _ => none

/-- The linked run (`runLinked`'s, fuelled). -/
def linkedRun (fuel : Nat) (m lm : Module) (file : String) (o : Orc) :
    Exec.Halt Event MCfg MEnd × Unit :=
  Exec.run {} lm (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure []))
    (withStart (startOf m lm file) o) (fun _ _ _ => ()) fuel ()

/-- The unlinked run (`runL`'s, fuelled). -/
def unlinkedRun (fuel : Nat) (m : Module) (file : String) (o : Orc) :
    Option (Exec.Halt Event MCfg MEnd × Unit) :=
  (Equiv.Whole.startL m file).map fun (f, args) =>
    Exec.run {} m (Equiv.Whole.mainSetupG m f args) o (fun _ _ _ => ()) fuel ()

/-- The linked run places `%c` at **1**, as in x1 (the round trip adds no block). -/
def x1g_linked_placed : Bool :=
  match Start.link x1gM with
  | .ok lm => placedFuel 1000 x1gM lm "x1g" x1o == #[(0, 32), (1, 64), (2, 80), (3, 8), (4, 1)]
  | .error _ => false
#guard x1g_linked_placed

/-- **The linked run is UB**: a load through the poison pointer the wrapping `gep` made. -/
def x1g_linked_ub : Bool :=
  match Start.link x1gM with
  | .ok lm => match endOf (linkedRun 1000 x1gM lm "x1g" x1o) with
    | some (.error why) => why == "memory access through a poison pointer"
    | _ => false
  | .error _ => false
#guard x1g_linked_ub

/-- **The unlinked run at `o'` returns 7** with no output, `%c` at 16. -/
def x1g_unlinked_prime : Bool :=
  match Start.link x1gM with
  | .ok lm =>
    let o' := orcPrimeFuel 1000 x1gM lm "x1g" x1o
    unlinkedPlaced 1000 x1gM "x1g" o' == #[(0, 32), (1, 64), (2, 80), (3, 8), (4, 16)] &&
    match (unlinkedRun 1000 x1gM "x1g" o').bind endOf with
    | some (.ok (out, .int 32 (.val r))) => out.isEmpty && r == 7
    | _ => false
  | .error _ => false
#guard x1g_unlinked_prime

/-- The unlinked run at `x1o` itself returns 7 too. -/
def x1g_unlinked : Bool :=
  match (unlinkedRun 1000 x1gM "x1g" x1o).bind endOf with
  | some (.ok (out, .int 32 (.val r))) => out.isEmpty && r == 7
  | _ => false
#guard x1g_unlinked

end Equiv.Whole.StartLinkNoWrapGepWitness
