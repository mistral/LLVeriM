import Equiv.Whole.ArgvStrSim

/-!
# The L–L simulation on two names, split by step kind

`StepStrSimStmt` (`ArgvStrSim`) is cut into five pieces by one classifier, `strKind m x.1`, on the
machine state. The classifier is a function, so the pieces are disjoint and exhaustive by
construction, and `stepStrSim_of_kinds` puts them back together. The cut is the one the
oracle-independence A route uses (`UBFreeOracleIndepAStepKind`), restated here so that this file
does not depend on that route.

- `.ops` (`ArgvStrStepOps`): a function frame at `bin`/`icmp`/`cast`/`select`/`freeze`/
  `extractValue`/`insertValue`/`extractElement`/`insertElement`/`shuffleVector`/`gep`, or at a
  `br`/`condBr`/`switch`/`unreachable` terminator
- `.mem` (`ArgvStrStepMem`): a function frame at `load`/`store`, or at a call of the intrinsic
  `memcpy`/`memmove`/`memset`
- `.alloc` (`ArgvStrStepAlloc`): a function frame at `alloca`; an environment frame that acts
  (`exit = none`) for a declaration named `malloc` or `free`
- `.call` (`ArgvStrStepCall`): `.call c st`; a function frame at a `call` of a defined or external
  callee or at `ret`; an environment frame in exit processing or acting for any other declaration;
  `.ret r (fr :: st)`
- `.triv` (`ArgvStrStepTriv`): the rest: the floating-point instructions
  `fbin`/`fneg`/`fcmp`/`fcast` (pure steps), a missing function, block or declaration
  (`illFormed`), `.ret r []` (the halt), and instructions and terminators outside the fragment

Each piece `StepStrOn K` is `StepStrSimStmt` with the one extra premise `strKind m x.1 = K` on the
`"todo"` side's configuration, and the same conclusion. `MCfgStrEq` makes the two machine
components equal, so the `file` side's step has the same kind.

**The memory interface**. The `.mem` and `.alloc` pieces are proved from
`Mem`-level lemmas over `h : MemStrEq sb m m'` and `hB : StrBound sb m'`:
* the accessed block is off `sb`, as a resolved `r : Ptr` with `r.blk ≠ sb` (the step resolves the
  operand's `PPtr` to `.val r`; `opdBlk_ne_str6`/`accessBlk_ne_str6` give `r.blk ≠ sb` from
  `ι.blockOf 2 = some (sb, 16)`, `blockOf2_eq_sb`);
* `load`: the same result on both sides (this includes `check`'s `reused`/occupied reads and
  `loadBytes`' reads of other blocks' fixed addresses, where `sb`'s address is equal on both sides);
* `store`: `.ok` on one side gives `.ok` on the other with `MemStrEq sb` and `StrBound sb` after,
  and the same error otherwise;
* `place`: the same answer on both sides under `c + size < argvLow` (`PlaceOk`, F6.lean:216, from
  `AddrAdmissible`), then `MemStrEq.newBlock`;
* `free`/`setLive`: at a block other than `sb`.

These lift to `St` (`ArgvStrEq sb` and `StrBound sb`) through `liftMem`, with equal results.

**The lock facts.** Every piece may use the facts `StrLockFacts m o sb x` (`ArgvStrLock`) at the
`"todo"` side's configuration: values and memory avoid the `argv` blocks, accesses resolve off them,
and placements take the oracle's answer below `argvLow`. `StrLinkStmt` (same file) claims them at
every `ReachL` configuration; until it is proved, each piece states the facts it needs as a bundle
that `StrLockFacts` gives.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)

/-- The five pieces of `StepStrSimStmt` (module docstring). -/
inductive StrKind where
  | ops | mem | alloc | call | triv
  deriving DecidableEq, Repr

/-- The kind of a function frame's step at instruction `i`. -/
def strInstKind : Inst → StrKind
  | .call c =>
    match c.callee with
    | .intrinsic .memcpy | .intrinsic .memmove | .intrinsic .memset => .mem
    | .defined _ | .external _ => .call
    | _ => .triv
  | .alloca .. => .alloc
  | .load .. | .store .. => .mem
  | .bin .. | .icmp .. | .cast .. | .select .. | .freeze .. | .extractValue .. | .insertValue ..
  | .extractElement .. | .insertElement .. | .shuffleVector .. | .gep .. => .ops
  | _ => .triv

/-- The kind of a function frame's step at terminator `t`. -/
def strTermKind : Term → StrKind
  | .br _ | .condBr .. | .switch .. | .unreachable => .ops
  | .ret _ => .call
  | _ => .triv

/-- **The kind of a machine step** of module `m` from machine state `x` (`mstep (sem {} m)`:
`init`, `fnStep`, `envStep`, `fnResume`, `EnvFrame.resume`). -/
def strKind (m : Module) : MState CallTarget CallFrame Ret → StrKind
  | .call _ _ => .call
  | .exec (.fn fr) _ =>
    match m.funcs[fr.fn]? with
    | none => .triv
    | some fn =>
      match fn.blocks[fr.blk]? with
      | none => .triv
      | some b =>
        match b.insts[fr.pc]? with
        | some i => strInstKind i
        | none => strTermKind b.term
  | .exec (.env e) _ =>
    if e.exit.isSome then .call
    else
      match m.decls[e.decl]? with
      | some dc => if dc.name = "malloc" ∨ dc.name = "free" then .alloc else .call
      | none => .triv
  | .ret _ [] => .triv
  | .ret _ (_ :: _) => .call

/-- **The two sides have the same kind**: `MCfgStrEq` makes the machine components equal. -/
theorem strKind_eq {m : Module} {sb : BlockId} {x x' : MCfg} (h : MCfgStrEq sb x x') :
    strKind m x'.1 = strKind m x.1 := by
  rw [h.1]

/-- **One piece of `StepStrSimStmt`**: `StepStrSimStmt` with the premise that the `"todo"` side's
step is of kind `K` (`strKind m x.1 = K`), and the same conclusion. -/
def StepStrOn (K : StrKind) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (f : FnId) (fn : Func),
    Equiv.Fragment.InF6 p → Equiv.Corr.CorrP p m → RunHypF6 p →
    mainIdx m = some f → m.funcs[f]? = some fn → fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ →
    ∀ (l : List Event) (s1 : St),
      (letI : Who := Who.main; (IR.initModule m : M Unit)).run (oracleOf6 p m "todo") St.init =
        .ret l (.ok (), s1) →
      StepStrSim m (oracleOf6 p m "todo") s1.mem.blocks.size
        (fun x => ReachL m f (argcArgsL "todo") (oracleOf6 p m "todo") x ∧ strKind m x.1 = K)

/-- `StepStrSim` is monotone in its guard. -/
theorem StepStrSim.mono {m : Module} {o : Orc} {sb : BlockId} {P Q : MCfg → Prop}
    (h : StepStrSim m o sb P) (hPQ : ∀ x, Q x → P x) : StepStrSim m o sb Q :=
  fun x x' hq hx => h x x' (hPQ x hq) hx

/-- **The dispatcher**: the five pieces give `StepStrSimStmt`. -/
theorem stepStrSim_of_kinds (hO : StepStrOn .ops) (hM : StepStrOn .mem)
    (hA : StepStrOn .alloc) (hC : StepStrOn .call) (hT : StepStrOn .triv) :
    StepStrSimStmt := by
  intro p m f fn hp hc hR hmi hf hty l s1 hi x x' hx hxx
  have hK : ∀ K, StepStrOn K → strKind m x.1 = K → _ := fun K hK hk =>
    hK p m f fn hp hc hR hmi hf hty l s1 hi x x' ⟨hx, hk⟩ hxx
  cases e : strKind m x.1
  · exact hK _ hO e
  · exact hK _ hM e
  · exact hK _ hA e
  · exact hK _ hC e
  · exact hK _ hT e

/-- **`StepStrSimStmt` is the conjunction of its pieces** (`stepStrSim_of_kinds` and the
converse). -/
theorem stepStrSim_iff_kinds : StepStrSimStmt ↔ ∀ K, StepStrOn K := by
  refine ⟨fun h K => ?_, fun h => stepStrSim_of_kinds (h _) (h _) (h _) (h _) (h _)⟩
  intro p m f fn hp hc hR hmi hf hty l s1 hi
  exact (h p m f fn hp hc hR hmi hf hty l s1 hi).mono (fun x hx => hx.1)

end Equiv.Whole.ArgvStrEq
