import Equiv.Whole.F6Full
import Equiv.Whole.AASink
import Equiv.Whole.F6OracleAADefs

/-!
# The full-F6 statement with D-0039's heap arm replaced

`F6Full.equiv_F6F_stmt` (the full-F6 statement of record) assumes `RunHypF6 p`, whose clause 1
`AddrAdmissible p` forbids, among others, a `malloc` that Vellvm places at an address `8 mod 16`
(`BadPlace`'s `malloc` arm; D-0039: Vellvm aligns heap blocks to `mallocAlign = 8`, LLVM2Lean to
`mallocAlignL = 16`). This file states a **new variant beside it**, `equiv_F6F_aa_stmt`, in which
that arm is replaced by an oracle-independence premise of the (A) style. `equiv_F6F` and
`equiv_F6F_stmt` are untouched. D-0026 stays a premise (section "What stays excluded").

**The witness oracle relocates.** `F6OracleAA.oracleOf6AA` answers a `malloc` placement whose
Vellvm address `c` is `8 mod 16` with `c + relocK` (`mallocAnsAA`, `RelocK.relocK`: `8 mod 16`, above
`argv`'s region), so the answer is 16-aligned, and every other read as `oracleOf6` does. The two runs
then place such a block at different addresses. That is invisible unless the program reads the
address, which the new premise forbids.

**The premise `RunHypF6AA p`** is `RunHypF6`'s text with two changes:
1. clause 1 is `AddrAdmissibleAA p` (`F6.RunHypF6X`): `AddrAdmissible`'s initialisation arm word
   for word, and `¬ BadPlaceAA` along the run in place of `¬ BadPlace`. `BadPlaceAA`
   (`F6OracleAA`) keeps `BadPlace`'s `alloca` arm. Its `malloc` arm asks, at a relocated address,
   for `RelocOk` (RelocK.lean): non-negative, `8 mod 16`, no live Vellvm byte in the block, and the
   **capacity `c + n < 2^47 − relocK`**, which is kept as an explicit premise. At any other address
   it asks `PlaceOk` at `mallocAlignL`, as before.
   `addrAdmissibleAA_of` shows `AddrAdmissible p → AddrAdmissibleAA p`.
2. one new conjunct, `NoRelocObs p`: no reached position reads the numeric address of a
   **relocated allocation** (`RelocAid`), through the sink `BadAddrObsAA := AASink.BadAddrObs`,
   whose head arm exempts `icmp p, p`.

So `RunHypF6 p ∧ NoRelocObs p → RunHypF6AA p` (`runHypF6AA_of`): the variant drops D-0039's heap
arm and pays for it with `NoRelocObs`.

## The relocated set `RelocAid`

`RelocAid x aid`: allocation `aid` is logged at `x` with alignment `GlueF4.mallocAlign` and a base
`8 mod 16`. Vellvm's `malloc` logs `⟨base, size, mallocAlign⟩` (`GlueF4.logAfterLib`), and its
base is the `nextAddr … mallocAlign` that `Rq6AA` tests, so every relocated `malloc` block is in
`RelocAid`. `malloc` is the only heap allocator of InF6: `FragX.libDecls` declares `malloc`,
`free`, `puts`, `putchar` and the `llvm.mem*` intrinsics only, so `calloc`, `realloc`,
`aligned_alloc` and every other allocator are outside InF6 (`declOk`).

**The widening.** The set is conservative: an `alloca` with declared alignment 8 (`declAlign`,
which is `8` too) at a base `8 mod 16` is also in it, although `oracleOf6AA` never moves it. The log
cannot tell the two apart (`LogE` has base, size and alignment only).
Its cost, counted against the malloc-only premise b1 (not against `RunHypF6`): 51 targets
(35 ret / 16 poison) that agree at `c + relocK` but observe such an `alloca` on Vellvm's run (the
static per-site count is 37 / 16), and three suite cases that agree but are rejected
(`alloca8_mis16`, `exact_cascade`, `exact_cascade_nomalloc`). Narrowing the set by run history (the
allocation was produced at a reached `malloc` head) gives a weaker hypothesis and so a stronger
theorem: `F6FullAAM` (`MallocAid`, `NoRelocObsM`, `RunHypF6AAM`, `equiv_F6F_aam_stmt`).
`RelocAid` is smaller than `AASink.Mis16Aid` (`relocAid_mis16`): an `alloca` at an `8 mod 16` base
with any other alignment is not a sink (`alloca4_mis16`, align 4 at 56, agrees).

## What stays excluded, and by what

* **D-0039's UB half** (`D-0039.ll`, and `heap_align16.ll`, the same program: an
  `align 16` store into a heap block that Vellvm placed at `8 mod 16`) is **outside InF6**: an
  access annotation is `align` 1, 2, 4 or 8 (`FragX.accessAnnOk`). `F6FullAAExamples.not_inF6_D0039`.
  `RunHypF4At`, with D-0009's `BadAlign`, is unchanged.
* **No alignment arm in the sink.** An alignment check cannot read a relocated base inside InF6:
  every access alignment is at most 8, and both placements of a heap block (Vellvm's `8`-aligned
  `nextAddr` and the relocated `c + relocK`, `8 mod 16` + `8 mod 16`) are multiples of 8, so the
  check passes at both. There is no `llvm.ptrmask`, `llvm.is.constant` or other intrinsic in InF6
  besides `llvm.mem*` (`libDecls`), so no other operation reads the low bits.
* **D-0039's observing half** (`heap_gap.ll`, `q − p`; `heap_low4.ll`, `ptrtoint %q & 15`) fails
  `NoRelocObs` at the Head arm (`not_noRelocObs_heap_gap`, `heap_low4_reach_relocObs`).
* The **poison routes** on an address (`lshr exact`/`udiv exact`/`nuw`/`nsw` on a `ptrtoint`) are
  downstream of the Head arm's `ptrtoint` (`exact`, `exact_udiv` fail there).
* **D-0026 stays a premise**: its 52 `allocsize` corpus rows stay excluded, by `BadPlaceAA`'s
  `alloca` arm (`allocSize ≠ Store_size`), `BadPlaceInit`, and `RunHypF4At`'s allocation-end
  checks (`logG`), none of which this variant touches.
* `BadPlaceAA`'s **`alloca` arm** (D-0026's `allocSize`, D-0050's `prefAlign`) and
  **`BadPlaceInit`** (globals, D-0026, `argvLow`) are `AddrAdmissible`'s, word for word.

**E3's oracle.** The conclusion is at `oracleOf6AA`, LLVM2Lean's own (relocated, 16-aligned) heap
placement. It does not go through `orcFail` or a failing `malloc` (D-0047). `oracleOf6AA` is LibOk
on every InF6 program satisfying `AddrAdmissibleAA`'s placement arm (`F6OracleAA.libOk6StmtAA`).
The `RelocOk` capacity `c + n < 2^47 − relocK` is the named premise for it; `reloc_over` measures it
(0 rows).

## The sink (the four arms of `AASink.BadAddrObs`)

The arms and the readers that consume them on the proof side:
* **Head** (`ptrtoint`, pointer `icmp` against a non-`null` operand): InstrF6Ptr's `ptrtoint`/`icmp`
  steps. `icmp e, e` (the same operand syntactically, `IcmpSelf`) is exempt: both sides compare one
  address with itself (`icmp_ptr_self_agree`/`icmpPtr_step_self`). `icmp` against a pointer that
  compares equal to `null` only on one side stays a sink: `headAddrObs` already drops the syntactic
  `null` operand, and the remaining case is a pointer computed by a flagless `getelementptr` that
  wraps (`icmp_null_wrap`, `icmp_slt_wrap`). Exempting it would need an in-bounds premise.
* **Load** (a non-`ptr` load over a pointer byte): InstrF6Mem's load step.
* **Puts** (`puts` printing a pointer byte): PutsStrF6 / CallLibF6's `puts`.
* **Free** (`free` off the logged block base, containing the address-`0` case `BadAddrObsFree0`,
  D-0043): FreeZeroAddrF6 via FreeSiteF6.

There is no `getelementptr` arm: a flagged `gep` leaving its object is `GepExcused` (excluded by
`¬ Bad6` in `RunHypF4At`), and an `inbounds` `gep` without provenance is `NoInboundsWild`; an
in-object flagged `gep` reads no base on either side (`IR/Sem/Gep.lean`, `Sim/GepF6.lean`).
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap)
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VPos LogE VMainEntry)
open Equiv.Whole.GlueF4 (PinF4)
open Equiv.Whole.F6 (Reach6 RunHypF6 RunHypF6X AddrAdmissible BadPlace BadPlaceInit)
open Equiv.Whole.AASink (BadAddrObs BadAddrObsHead BadAddrObsLoad BadAddrObsPuts BadAddrObsFree
  NoAddrObs Mis16Aid)
open Equiv.Whole.F6OracleAA (BadPlaceAA oracleOf6AA badPlaceAA_imp)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6FullAA

/-! ## Clause 1, relocating form -/

/-- **`AddrAdmissible` with the relocating `malloc` arm**: `AddrAdmissible`'s initialisation arm
(F6.lean) word for word, and no reached position is `BadPlaceAA`. -/
def AddrAdmissibleAA (p : Equiv.Fragment.Prog) : Prop :=
  (∀ F fv a s0 x0, TauTo (Equiv.Whole.runV p)
      (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv a) s0) mainK) →
    VMainEntry (Equiv.Corr.lower p) F fv a s0 x0 → PinF4 (Equiv.Corr.lower p) F s0 a →
    ¬ BadPlaceInit (Equiv.Corr.lower p) s0) ∧
  (∀ F x, Reach6 p F x → ¬ BadPlaceAA F x)

/-- **`AddrAdmissible` gives its relocating form** (`badPlaceAA_imp`): the new clause is weaker. -/
theorem addrAdmissibleAA_of {p : Equiv.Fragment.Prog} (h : AddrAdmissible p) :
    AddrAdmissibleAA p :=
  ⟨h.1, fun F x hR hB => h.2 F x hR (badPlaceAA_imp hB)⟩

/-! ## The new conjunct `NoRelocObs` -/

/-- **A relocated allocation at `x`**: logged at Vellvm's `malloc` alignment `mallocAlign`, at a
base `8 mod 16` (module docstring, decision 1). -/
def RelocAid (x : VPos) (aid : N) : Prop :=
  ∃ le : LogE, x.log aid = some le ∧ le.align = GlueF4.mallocAlign ∧ le.base.toInt % 16 = 8

/-- **`icmp e, e`**: `AASink.HeadICmpSelf`, the head of `x` is an `icmp` of one operand with itself
(syntactically). Its result does not depend on the address. An abbreviation only: the exemption
itself is `AASink.BadAddrObsHead`'s last conjunct. -/
abbrev IcmpSelf (x : VPos) : Prop := AASink.HeadICmpSelf x

/-- **The sink of `NoRelocObs`**: `AASink.BadAddrObs` itself (its four arms, the head arm already
exempting `icmp e, e` through `HeadICmpSelf`). Definitionally equal, so `AASink`'s witness lemmas
apply without a bridge. -/
def BadAddrObsAA (S : N → Prop) (F : FTab) (x : VPos) : Prop :=
  BadAddrObs S F x

/-- **NoRelocObs**: no reached position reads the address of a relocated allocation. -/
def NoRelocObs (p : Equiv.Fragment.Prog) : Prop :=
  ∀ F x, Reach6 p F x → ¬ BadAddrObsAA (RelocAid x) F x

/-- The sink is `AASink.BadAddrObs` (definitional). -/
theorem badAddrObs_of_AA {S : N → Prop} {F : FTab} {x : VPos} (h : BadAddrObsAA S F x) :
    BadAddrObs S F x := h

/-- A relocated allocation is in `AASink.Mis16Aid` (its base is not a multiple of 16). -/
theorem relocAid_mis16 {x : VPos} {aid : N} (h : RelocAid x aid) : Mis16Aid x aid := by
  obtain ⟨le, hl, -, h8⟩ := h
  exact ⟨le, hl, fun ⟨k, hk⟩ => by omega⟩

/-- **`AASink.NoAddrObs` at `RelocAid` gives `NoRelocObs`.** -/
theorem noRelocObs_of_noAddrObs {p : Equiv.Fragment.Prog}
    (h : NoAddrObs p (fun _ x => RelocAid x)) : NoRelocObs p :=
  fun F x hR hB => h F x hR (badAddrObs_of_AA hB)

/-- **`AASink.NoAddrObs` at `Mis16Aid` gives `NoRelocObs`.** -/
theorem noRelocObs_of_mis16 {p : Equiv.Fragment.Prog}
    (h : NoAddrObs p (fun _ x => Mis16Aid x)) : NoRelocObs p :=
  noRelocObs_of_noAddrObs (AASink.noAddrObs_mono (fun _ _ _ => relocAid_mis16) h)

/-! ## The run hypotheses and the statement -/

/-- **F6's run hypotheses, relocating form**: `RunHypF6`'s text with clause 1 `AddrAdmissibleAA`
(`RunHypF6X`), and `NoRelocObs`. -/
def RunHypF6AA (p : Equiv.Fragment.Prog) : Prop :=
  RunHypF6X (AddrAdmissibleAA p) p ∧ NoRelocObs p

/-- **`RunHypF6` and `NoRelocObs` give `RunHypF6AA`.** -/
theorem runHypF6AA_of {p : Equiv.Fragment.Prog} (h : RunHypF6 p) (hN : NoRelocObs p) :
    RunHypF6AA p :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  ⟨⟨h1, addrAdmissibleAA_of h2, h3, h4, h5, h6, h7, h8⟩, hN⟩

/-- **The statement of `equiv_F6F` with D-0039's heap arm replaced**:
`F6Full.equiv_F6F_stmt`'s text with `RunHypF6AA p` for `RunHypF6 p` and the relocating witness
`oracleOf6AA` for `oracleOf6`. A `Prop`; nothing assumes it. -/
def equiv_F6F_aa_stmt : Prop :=
  ∀ (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (file : String),
    Equiv.Fragment.InF6 p → CorrP p m → FileOk file → GlueF3.ArgcFileOk m file → RunHypF6AA p →
    ∃ f args, startL m file = some (f, args) ∧
      ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f args (oracleOf6AA p m file)))

/-- `equiv_F6F_aa_stmt` gives E3 at every pair it covers. -/
theorem equiv_F6F_aa_stmt.E3 (h : equiv_F6F_aa_stmt) {ι : PtrMap} {p : Equiv.Fragment.Prog}
    {m : LLVM2Lean.IR.Module} {file : String} (h1 : Equiv.Fragment.InF6 p)
    (h3 : CorrP p m) (h4 : FileOk file)
    (h5 : GlueF3.ArgcFileOk m file) (h6 : RunHypF6AA p) : E3 ι p m file :=
  let ⟨f, a, hs, oV, hV, hA⟩ := h ι p m file h1 h3 h4 h5 h6
  ⟨f, a, hs, oV, hV, _, hA⟩

end Equiv.Whole.F6FullAA
