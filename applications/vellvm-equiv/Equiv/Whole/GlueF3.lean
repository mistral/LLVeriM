import Equiv.Whole.GlueF1
import Equiv.Ops.MemInv
import Equiv.Ops.LiveBound
import Equiv.Ops.MemF3
import Equiv.Ops.MemInvVOnly
import Equiv.Ops.PtrRun
import Equiv.Bridge.MemLemmas
import Equiv.Whole.RunHypF3
import Equiv.Whole.RunHypF3Align
import Equiv.Ops.MemInvInitMain

/-!
# The cross-side lockstep with stack memory

**Status:** Definitions are complete; the two glue theorems
are `sorry`. `GlueF1` is F1's lockstep through calls at a fixed pointer map `ι`, with no memory
invariant (F1 and F2 have no memory event). F3 adds `alloca`, `load`, `store` and
`getelementptr`, and pointer values in registers and parameters. Three things change in the step:

1. **A growing memory map.** The relation is indexed by a `MemMap` `μ` (`Bridge/Mem.lean`) instead
   of a `PtrMap`: each `alloca` adds an entry. A step may move to any `μ'` with `μ.Le μ'`; values
   are related at `μ'.ι` (`ValRel` is monotone in `ι`, `RelF3.valRel_mono`).
2. **The memory invariant.** Every related pair of states carries `Ops.MemInv μ` between Vellvm's
   memory and LLVM2Lean's `mem`. A return and a resume carry it
   after the callee's frame is popped on both sides (Vellvm: `retSt`; LLVM2Lean: `popFrame`).
   With it, `LiveBound.SizeBound μ` (alive mapped blocks at most twice their Vellvm size), so that
   `RunHypF3.MemBound` transports to LLVM2Lean's alloca bound, and
   `Ops.PtrFragCanon μ` (pointer fragments paired one-to-one, `MemF3`).
3. **Pointer arguments.** `entryOK` (`argOK`) accepts integers only. A call with `ptr`
   arguments enters through `entryOKr` and `ArgsOKr`, with `rootsNeeded = false`
   (`enterR_of_unrooted`: entering is `enterSt`); `InF3L` gives default parameter attributes.

`FrameBack` is **unchanged**: `pushFrame`/`popFrame` restore LLVM2Lean's frame list exactly
(`popFrame` sets `frames := frs`), and a callee's `alloca`s only extend its own frame, so the
caller's frames, with their blocks, are back after a call. Only the block metadata changes
(blocks the callee allocated end dead), which `MemInv` carries.

**Run hypotheses (D-0007, D-0009, D-0045, and `MemBound`).** Inside F3, three differences make
Vellvm and LLVM2Lean disagree on single runs without a decider clause, and LLVM2Lean's `alloca` may run out of memory where Vellvm (infinite pointers) cannot.
`equiv_F3` is stated as E1 under the hypothesis `RunHypF3 p` on Vellvm's run, and the
step may excuse a segment where Vellvm reaches such an instruction (alternative 5, `ExcusedV`). The
glue shows that no excused step is reached under `RunHypF3` (`runHyp_not_bad`, `memBound_not_excused`).
D-0009 keeps F3 at E1: E3 does not help, since LLVM2Lean's
alignment check reads the block's declared alignment (`BlockMeta.alignsAt`, `Mem.lean:611`), which
no oracle changes, so `AlignedRun` is a run hypothesis like the other two.

**Their definitions** are in `Equiv/Whole/RunHypF3.lean`. They cannot read
Vellvm's events only: an `align` annotation leaves no trace in them once the access passes
Vellvm's own check (`assert_alignment`), so they range over the syntactic positions of Vellvm's
run (a run machine whose steps are `StepF3`'s Vellvm halves, with an alloca log of declared
alignments and sizes). `MemBound` states that Vellvm's live bytes plus the request are within
`PlaceOk.B / 2`, transported to LLVM2Lean by `LiveBound.liveBytes_le`
(factor 2: D-0026's padding and argv's 16 vs 8 bytes), so no additive constant is needed.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr
open LLVM2Lean.IR FVM
open Equiv.Bridge (PtrMap ValRel MemMap PtrRel)
open Equiv.Ops (MemInv MemF3)
open Equiv.Ops.LiveBound (SizeBound)
open Equiv.Ops (PtrFragCanon)
open Equiv.Whole.GlueF1 (SegV SegL FrameBack blockL jumpV entryV entryL thenL FunTable entryMainV)
open Equiv.Whole.RunHypF3 (VPos VStep VSteps VStepN VStepsN RunsTo)

namespace Equiv.Whole.GlueF3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Run hypotheses -/

/-- **AccessInRange** (D-0045, D-0026): `RunHypF3.AccessInRange`, every byte that a
`load`/`store` of Vellvm's run of `p` touches lies in `[0, 2^64)` and inside Vellvm's own
allocation when the address is in a logged one (`BadAccess`). -/
abbrev AccessInRange : Equiv.Fragment.Prog → Prop := Equiv.Whole.RunHypF3.AccessInRange

/-- **InboundsInObject** (D-0007, D-0020): `RunHypF3.InboundsInObject`, no flagged
`getelementptr` (`inbounds`, `nusw` or `nuw`) step of Vellvm's run of `p` leaves its object. -/
abbrev InboundsInObject : Equiv.Fragment.Prog → Prop := Equiv.Whole.RunHypF3.InboundsInObject

/-- **AlignedRun** (D-0009), `RunHypF3.AlignedRun`, layout-independent like LLVM2Lean's
`BlockMeta.alignsAt` (`Mem.lean:611`): for every `load`/`store` that Vellvm's run of `p`
executes, with access alignment `k` (its `align` annotation, else the type's ABI alignment,
LLVM2Lean's `alignOr`), into the allocation `a` at offset `off`, `k` divides the declared
alignment of `a` (the `alloca`'s `align`, else its type's preferred alignment) and `k` divides
`off`. It reads the declared alignments, not Vellvm's layout. D-0009.ll (`alloca i32, align 4`,
then `load … align 8`) violates it; the same program with `align 4` satisfies it. -/
abbrev AlignedRun : Equiv.Fragment.Prog → Prop := Equiv.Whole.RunHypF3.AlignedRun

/-- **MemBound** (`RunHypF3.MemBound`, for the `oom` alternative): at each
`alloca` of Vellvm's run, the request is `< 2^63`, Vellvm's live bytes plus the request are at
most `BV = PlaceOk.B / 2`, and the declared alignment is at most `PlaceOk.B`. -/
abbrev MemBound : Equiv.Fragment.Prog → Prop := Equiv.Whole.RunHypF3.MemBound

/-- The run hypotheses of `equiv_F3`. -/
def RunHypF3 (p : Equiv.Fragment.Prog) : Prop :=
  AccessInRange p ∧ InboundsInObject p ∧ AlignedRun p ∧ MemBound p

/-- **An excused segment** (`RunHypF3.ExcusedV q F x cv`): from the position `x` where the segment
`cv` starts, Vellvm's run machine reaches a position inside `cv` whose next instruction violates
one of the run hypotheses: an access out of `[0, 2^64)`, an `inbounds` step out of its object, a
misaligned access, or an `alloca` over `MemBound` (`MemBoundFails`). `x` is the relation's own
position (`R μ x cv cl`), which the glue keeps reachable in `p`'s run (`Reach.steps`). -/
abbrev ExcusedV : mcfg dtyp → Vellvm.Utils.IntMaps.IntMap function_denotation →
    Equiv.Whole.RunHypF3.VPos → SegV → Prop :=
  Equiv.Whole.RunHypF3.ExcusedV

/-- **No position of `p`'s run is `Bad` under `RunHypF3 p`.** -/
theorem runHyp_not_bad {p : Equiv.Fragment.Prog} (h : RunHypF3 p)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {x : Equiv.Whole.RunHypF3.VPos}
    (hx : Equiv.Whole.RunHypF3.Reach p F x) : ¬ Equiv.Whole.RunHypF3.Bad F x := by
  rintro (hb | hb | hb | hb)
  · exact h.1 F x hx hb
  · exact h.2.1 F x hx hb
  · exact h.2.2.1 F x hx hb
  · exact h.2.2.2 F x hx hb

/-- **D-0050 is not reached under `RunHypF3 p`**: at a position of
`p`'s run whose head is a `load`/`store` with explicit `align al` through a pointer `pv` into a
logged allocation, Vellvm's alignment check passes. `AlignedRun` gives `k ∣ le.align` and
`k ∣ addr − le.base`, and `reach_logAligned` gives `le.align ∣ le.base`, so `k ∣ addr`
(`RunHypF3.ptrAligned_of_log`). This is the negation of `InstrF3.VAlignFails`.
Instance: the D-0050 program (`alloca {i8}`, `load align 8`) is `BadAlign`, hence excused
(`RunHypF3Examples.d0050_bad`, `d0050_vfails`); control at `align 1`: `d0050_ctl`. -/
theorem valignFails_not_reach {p : Equiv.Fragment.Prog} (h : RunHypF3 p)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {x : Equiv.Whole.RunHypF3.VPos}
    (hx : Equiv.Whole.RunHypF3.Reach p F x) {t du : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)}
    (hh : Equiv.Whole.RunHypF3.headAccess x = some (t, Equiv.Whole.RunHypF3.accAlign t anns, du, e))
    {v : dvalue} (hv : Equiv.Whole.RunHypF3.EvalTo F (some du) e x.st v) {pv : ptr}
    (hpv : v = DVALUE_Base (DVALUE_Pointer pv)) {aid : N}
    (haid : Equiv.Bridge.VPtr.aid? pv = some aid) {le : Equiv.Whole.RunHypF3.LogE}
    (hl : x.log aid = some le) (hpos : 0 < le.align.toNat) {al : int_syntax}
    (hal : Vellvm.Utils.ListUtil.find_option ann_align anns = some al) :
    ptr_aligned_to pv (Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax al)) = true :=
  Equiv.Whole.RunHypF3.reach_vAligned hx h.2.2.1 hh hv hpv haid hl hpos hal

/-- **`MemBound` excludes `MemBoundFails`** at a segment that reaches a position of `p`'s run. -/
theorem memBound_not_excused {p : Equiv.Fragment.Prog} (h : MemBound p)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {x : Equiv.Whole.RunHypF3.VPos}
    (hx : Equiv.Whole.RunHypF3.Reach p F x) : ¬ Equiv.Whole.RunHypF3.BadBound F x :=
  h F x hx

/-- **Alternative 5 is refuted along `p`'s run**: at a position `x` of `p`'s run, no segment
starting there is excused. This is how the glue uses `RunHypF3 p`. -/
theorem runHyp_not_excused {p : Equiv.Fragment.Prog} (h : RunHypF3 p)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {x : Equiv.Whole.RunHypF3.VPos}
    {cv : SegV} (hx : Equiv.Whole.RunHypF3.Reach p F x) : ¬ ExcusedV (Equiv.Corr.lower p) F x cv :=
  fun ⟨_, hxy, _, hb⟩ => runHyp_not_bad h (hx.steps hxy) hb

/-! ## Log and stack-frame facts carried by returns -/

/-- **The alloca log matches `μ` and LLVM2Lean's blocks** (`RelF3`'s (L2), carried by
`StepF3G` after a return): each logged allocation is mapped to a block at its logged
base, of Vellvm's size, whose alignment is a multiple of every small power of two that divides the
declared one.

Powers of two up to 8 suffice: an F3 `load`/`store` carries an explicit `align`
in `{1, 2, 4, 8}` (`FragmentX.accessAnnOk`/`alignOk`, D-0003/D-0039; `Corr.accessAnnOkD`), so every
`alignsAt` the instruction lemmas need is for such an `al`. An `alloca …, align 16` block is
reached only by accesses aligned to at most 8. -/
def LogMatch (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  ∀ aid le, x.log aid = some le →
    ∃ b k, μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      le.size.toNat = μ.size aid ∧ ∀ al ∈ [1, 2, 4, 8], al ∣ le.align.toNat → al ∣ k.align

/-- **Padding only on existing non-stack blocks** (`Ops.MemF3.padG`'s form): `μ.pad` never changes
(`MemMap.Le.pad`) and no block changes kind. -/
def PadG (μ : MemMap) (mem : Mem) : Prop :=
  ∀ b o, μ.pad b o = true → ∃ k, mem.meta? b = some k ∧ k.kind ≠ .stack

/-- **The caller's stack blocks survive a call**: every alive, unhidden
stack block of a frame of `m` (the caller's memory at the call) still exists in `m'` (after the
callee's return), alive, with the same `hidden` flag and the same fixed fields (size, alignment,
address, kind). F3 has no `free`, a `popFrame` ends only the top frame's blocks, and a `tail` call
hides only the calling function's own frame (`callOkD3`, D-0021), so a callee never changes these
blocks' records; it may write their bytes. It lets the caller's `LocalsLive` (L3) be rebuilt at the
resumed position. -/
def StackKept (m m' : Mem) : Prop :=
  ∀ fr ∈ m.frames, ∀ b ∈ fr.blks, ∀ k, m.meta? b = some k → k.live = .alive → k.hidden = false →
    k.kind = .stack → ∃ k', m'.meta? b = some k' ∧ k'.live = .alive ∧ k'.hidden = false ∧
      k'.fixed = k.fixed

theorem StackKept.refl (m : Mem) : StackKept m m :=
  fun _ _ _ _ k hk hl hh _ => ⟨k, hk, hl, hh, rfl⟩

/-- `StackKept` composes when the middle memory still owns the first memory's frame blocks (a
nested call's resume: `s1.mem.frames` extends `cl.s0.mem.frames`). -/
theorem StackKept.trans {m1 m2 m3 : Mem} (h12 : StackKept m1 m2) (h23 : StackKept m2 m3)
    (hfr : ∀ fr ∈ m1.frames, ∀ b ∈ fr.blks, ∃ fr' ∈ m2.frames, b ∈ fr'.blks) : StackKept m1 m3 := by
  intro fr hfr1 b hb k hk hl hh hs
  obtain ⟨k2, hk2, hl2, hh2, hf2⟩ := h12 fr hfr1 b hb k hk hl hh hs
  obtain ⟨fr', hfr', hb'⟩ := hfr fr hfr1 b hb
  have hs2 : k2.kind = .stack := by
    have : k2.fixed.kind = k.fixed.kind := by rw [hf2]
    exact this.trans hs
  obtain ⟨k3, hk3, hl3, hh3, hf3⟩ := h23 fr' hfr' b hb' k2 hk2 hl2 hh2 hs2
  exact ⟨k3, hk3, hl3, hh3, hf3.trans hf2⟩

/-- A step that keeps every block record (`InstrF3.CodeKeep`'s second conjunct: the code steps)
keeps `StackKept` from any earlier memory. -/
theorem StackKept.of_meta {m0 m m' : Mem} (h : StackKept m0 m)
    (hmeta : ∀ b k, m.meta? b = some k → m'.meta? b = some k) : StackKept m0 m' := by
  intro fr hfr b hb k hk hl hh hs
  obtain ⟨k', hk', hl', hh', hf'⟩ := h fr hfr b hb k hk hl hh hs
  exact ⟨k', hmeta b k' hk', hl', hh', hf'⟩

/-- A step that keeps every block record keeps `StackKept` (from itself). -/
theorem stackKept_of_meta {m m' : Mem} (hmeta : ∀ b k, m.meta? b = some k → m'.meta? b = some k) :
    StackKept m m' :=
  (StackKept.refl m).of_meta hmeta

/-- **The return's pop keeps `StackKept`** (`StepF3G`'s alternative 1): the callee's frame `fr` sits
on top of the segment's entry frames, so by `Wf.unique` none of its blocks belongs to them, and
`popFrame` kills only `fr`'s blocks (`meta?_popFrame`). -/
theorem StackKept.pop {m0 m m' : Mem} {fr : LLVM2Lean.IR.Frame} (h : StackKept m0 m) (hW : m.Wf)
    (hf : m.frames = fr :: m0.frames) (hp : m.popFrame = .ok m') : StackKept m0 m' := by
  intro fr0 hfr0 b hb k hk hl hh hs
  obtain ⟨k', hk', hl', hh', hf'⟩ := h fr0 hfr0 b hb k hk hl hh hs
  have hnd := hW.unique
  simp only [Mem.owned, hf, List.flatMap_cons] at hnd
  have hnot : b ∉ fr.blks := fun hin =>
    (List.nodup_append.1 hnd).2.2 b hin b (List.mem_flatMap.2 ⟨fr0, hfr0, hb⟩) rfl
  refine ⟨k', ?_, hl', hh', hf'⟩
  rw [Mem.meta?_popFrame hf hp, hk']
  simp [hnot]

/-- **Every mapped stack allocation is logged** (`RelF3`'s `LiveF3` conjunct, carried by
`StepF3G`'s return and resume): an allocation that `μ` maps to a
block of kind `stack` is in `x.log`. F3's stack blocks are made only by `alloca` (no `byval` copy,
no `stacksave`), which `RunHypF3.logAfter` logs, and the log is never shrunk (`VStep.ret` keeps it),
so it holds from the entry (no stack block before `@main`'s frame, `Ops.NoStack`) on. A callee's
`alloca`s are mapped by `μ'` and logged in `y.log`; only the callee's own invariant at its `ret`
knows that, so the return gives it and the caller's resume takes it. -/
def StackLogged (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → mem.meta? b = some k → k.kind = .stack →
    (x.log aid).isSome = true

/-- **No block changes its fixed fields** (`FixedKept`): every block of `m`
still exists in `m'` with the same size, alignment, address and kind. LLVM2Lean never deletes a
block record (`popFrame` only sets `live := dead`, `Mem.meta?_popFrame`), and no F3 step rewrites
`Fixed`. With `StackKept`, it rebuilds `LocalsLive`'s (L1) `GlobalAid` arm for `@main`'s `argv`
after a call (a global block stays global). -/
def FixedKept (m m' : Mem) : Prop :=
  ∀ b k, m.meta? b = some k → ∃ k', m'.meta? b = some k' ∧ k'.fixed = k.fixed

/-- **Stack blocks have a positive alignment**: every block of kind `stack` that `μ` maps has
`0 < k.align`. LLVM2Lean's `Mem.alloc` records the requested `align` in the block (it places at
`max align 1`), and F3's `alloca` requests `alignOr t a ≥ 1`, so it holds for every F3 stack block;
`InstrF3.AllocaNew` reports it for a new one. `LogMatch`'s divisibilities do not give it
(every number divides `0`). -/
def StackAlignPos (μ : MemMap) (mem : Mem) : Prop :=
  ∀ aid b base k, μ.ι.blockOf aid = some (b, base) → mem.meta? b = some k → k.kind = .stack →
    0 < k.align

/-- **The log's alignments are positive**: `RunHypF3.declAlign` of an `alloca` that `InF3D` admits
is a power of two `≥ 1` (`Corr.alignOk_pos`), and the log records only those. -/
def LogAlignPos (log : N → Option Equiv.Whole.RunHypF3.LogE) : Prop :=
  ∀ aid le, log aid = some le → 0 < le.align.toNat

/-- **The alignment facts of the walk position**: `StackAlignPos`,
`LogAlignPos` and `RunHypF3.LogAligned` (each logged base is a multiple of its alignment). They are
what `RelF3Excused.excusedI3_bad` needs to turn an `ExcusedI3` access into `Bad` at `x`, and
`walk_step3` has no `Reach` to get `LogAligned` from `reach_logAligned`, so `R_F3` carries them.
At `@main`'s entry the log is empty and no stack block exists (`NoStack`); a callee's entry keeps the
caller's log and blocks (`R_F3_callee_entry`'s `hAI`); a step keeps them by `logAfter_aligned`,
`alignOk_pos` and `AllocaNew`'s `0 < k.align`. `StepF3G`'s return carries the callee's at its `ret`
(the pop changes no kind, alignment or log entry) and the resume takes it:
the caller cannot rebuild it for the callee's new blocks and log entries. -/
def AlignInv (μ : MemMap) (x : VPos) (mem : Mem) : Prop :=
  StackAlignPos μ mem ∧ LogAlignPos x.log ∧ Equiv.Whole.RunHypF3.LogAligned x.log

theorem FixedKept.refl (m : Mem) : FixedKept m m := fun _ k hk => ⟨k, hk, rfl⟩

theorem FixedKept.trans {m1 m2 m3 : Mem} (h12 : FixedKept m1 m2) (h23 : FixedKept m2 m3) :
    FixedKept m1 m3 := by
  intro b k hk
  obtain ⟨k2, hk2, hf2⟩ := h12 b k hk
  obtain ⟨k3, hk3, hf3⟩ := h23 b k2 hk2
  exact ⟨k3, hk3, hf3.trans hf2⟩

/-- A step that keeps every block record keeps `FixedKept` from any earlier memory. -/
theorem FixedKept.of_meta {m0 m m' : Mem} (h : FixedKept m0 m)
    (hmeta : ∀ b k, m.meta? b = some k → m'.meta? b = some k) : FixedKept m0 m' := by
  intro b k hk
  obtain ⟨k', hk', hf'⟩ := h b k hk
  exact ⟨k', hmeta b k' hk', hf'⟩

/-- **The return's pop keeps `FixedKept`**: `popFrame` only kills the top frame's blocks
(`meta?_popFrame`). -/
theorem FixedKept.pop {m0 m m' : Mem} {fr : LLVM2Lean.IR.Frame} {frs : List LLVM2Lean.IR.Frame}
    (h : FixedKept m0 m) (hf : m.frames = fr :: frs) (hp : m.popFrame = .ok m') :
    FixedKept m0 m' := by
  intro b k hk
  obtain ⟨k', hk', hf'⟩ := h b k hk
  refine ⟨if b ∈ fr.blks then { k' with live := .dead } else k', ?_, ?_⟩
  · rw [Mem.meta?_popFrame hf hp, hk']; rfl
  · split <;> exact hf'

/-- **The arguments pass LLVM2Lean's entry checks, with poison pointers**: `ArgsOKr`,
except that an argument may also be the poison pointer
under empty entry attributes. `ArgOK` covers only integers and pointers with provenance, while
`checkAttrs "parameter" {} (.ptr .poison)` returns the poison pointer unchanged
(`checkAttrs_empty_poison`: `PPtr.addr?` of poison is `none`). F3 calls may pass one (`call @f(ptr
poison)`, or a local holding it: `atomD3`, `LocalsLive`'s (L0)).

**Aggregate and vector arguments**: the third alternative admits a value with
no pointer at its top level or among a vector's lanes (`L.Val.ptrFreeTop`, `Sim/EntryA`'s `argOKa`)
under empty entry attributes, which `checkAttrs "parameter" {}` also returns unchanged
(`L.checkAttrs_empty_ptrFree`). Integers and pointers are covered by the first two alternatives. -/
def ArgsOKrP (m : Mem) (ps : List (Val × ParamAttrs)) : Prop :=
  ∀ x ∈ ps, ArgOK m x.1 x.2.forEntry ∨ (x.2.forEntry = {} ∧ x.1 = .ptr .poison) ∨
    (x.2.forEntry = {} ∧ Equiv.Sim.L.Val.ptrFreeTop x.1 = true)

theorem ArgsOKrP.of_argsOKr {m : Mem} {ps : List (Val × ParamAttrs)} (h : ArgsOKr m ps) :
    ArgsOKrP m ps := fun x hx => Or.inl (h _ (List.mem_map_of_mem hx))

/-! ## One step -/

/-- Vellvm's memory after the callee's frame `fm` is popped, in the caller's state `s0`
(`GlueF1`'s `retSt`). -/
abbrev memAfter (s0 st : FusedS) (fm : Vellvm.Semantics.Implementations.Memory.Frame) : state := (retSt s0 st fm).1

/-- **One step of a related pair of segments, F3.** `GlueF1.StepF1` with a `MemMap`-indexed
relation `R μ x`, the memory invariant after returns and resumes, values at the new map, pointer
arguments at calls (`entryOKr`), and the excused alternative 5.

**Positions.** The relation also carries the position `x` of Vellvm's run machine
(`RunHypF3.VPos`, with its alloca log) at which the segment `cv` starts. Every successor pair is at
a position that the run machine reaches from `x` (`VSteps`): a jump's target block, a callee's
entry (after the `call` step), and a caller's resumption (the `ret` step from the callee's
returning position `y`, `VStep.ret`). A return says at which position `y` the segment returns.
So the glue keeps `Reach p F x` along the run, and alternative 5 is `ExcusedV F x cv` at the
relation's own position, which `runHyp_not_excused` refutes.

**Callers**: a jump's successor keeps `x`'s
callers (alternative 3), and the resume of alternative 4 *concludes* a position `x2` with
`S1 y x2` and `x2.callers = x.callers`, instead of taking `x2` as a premise: the glue, generic in
`R`, cannot build the `ret` step, since it needs the caller at the head of `y.callers` and the
rest of its `call` instruction. On F3's machine this is not vacuous and the lock can meet it:
from `y` with `y.callers = x1.callers = c :: x.callers` (`VStep.call`), `y.top.code = []` and the
terminator returning `v` at `st2`, `VStep.ret` gives `x2 = ⟨c.frm, x.callers, s3, y.log⟩` as soon
as the caller's rest `c.kV (.inr v)` runs to some `s3` from `retSt c.st st2 fm`, which is the
Vellvm half of the resumed related pair that `R μ' x2 …` states anyway. With alternative 1's
`y.callers = x.callers`, the glue chains `callers` from a call's `x1` to the callee's return.

**Memory after a return**: the return
alternative and the resume premise carry the whole `Ops.MemF3 μ' σ' s'.mem` (MemInv, SizeBound,
NoCopy, PtrFragCanon, VAddrBound, nofrag, padG) after the pop, the same invariant that
`AtBlockF3`/`MidBlockF3` carry, so the caller's `MidBlockF3` is rebuilt from it directly
(`MemF3.pop`). It is strictly stronger than the former `MemInv ∧ SizeBound ∧ PtrFragCanon`:
`MemF3Examples.padG_only_fails` is a state with those three (and the rest) where `MemF3` fails.

**Logs and the caller's stack** (`blk_call3`): every successor position's alloca log extends `x`'s
(`LogExt`: jump, call entry,
return position `y`, resumed `x2`). A return also gives `LogMatch μ' y s'.mem` after the pop, and
`StackKept cl.s0.mem s'.mem`: the alive, unhidden stack blocks of the frames at the segment's
entry keep their records. The resume takes both (at `s1`, the caller's state at the call) and
the callee's `LogExt x1.log y.log`, which is what the caller's `LocalsLive` (L1)/(L3) and `LogMatch`
need to be rebuilt at `x2`. Mutations in `RelF3Examples` (`dead_stack_not_stackKept`,
`dropped_not_logExt`, `unmapped_not_logMatch`).

**Generic in the run machine**: `Ss` is the machine's
reflexive-transitive step relation, used for successor positions and for alternative 5
(`ExcusedVG Ss`), and `S1` its one step, used for the resume after a callee's `ret`. F3
instantiates them with `VSteps q F` and `VStep q F` (`StepF3`). F4 uses its own machine, which adds
library-call steps (malloc/free/llvm.mem*), without a copy of this definition.

**Oracle transformer `κ`**: the successor segments that
`StepF3G` builds itself (alternative 3's jump target and alternative 4's callee entry) run their
block under `κ X` instead of the raw oracle `X`. F3 and F3fr take the default `κ := id`, which is
the previous statement up to `id`. F4 takes `κ := GlueF4.declFix m`, which pins calls of declared
(library) functions to `Module.call`, so that `R_F4`'s run clauses, which are stated under
`declFix m X`, hold at those segments.

**Returning-position invariant `logK`**: a
level's extra fact about the log and LLVM2Lean's memory at the returning position `y` after the pop,
carried by alternative 1 and required by alternative 4's resume, next to `LogMatch`/`StackLogged`/
`AlignInv`. F3 and F3fr take the default `fun _ _ _ => True`, so their statements are unchanged;
F4 takes `RelF4`'s `HeapLogged` (every heap block of `μ'` is logged in `y.log`, visible, aligned and
large enough), which the caller's `LiveF4` needs back after the call. -/
def StepF3G (Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (κ : (CallTarget → M Ret) → CallTarget → M Ret := id) (keepG : St → St → Prop := fun _ _ => True)
    (logK : MemMap → VPos → Mem → Prop := fun _ _ _ => True) :
    Prop :=
  -- 1. return: the callee's frame popped on both sides, the invariant at some `μ' ≥ μ`
  (∃ (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) ∧
    FrameBack cl.s0 s' ∧ μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧
    (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) ∧
    -- the caller's stack blocks are kept (`StackKept`, from the segment's entry state `cl.s0`), no
    -- block changes its fixed fields (`FixedKept`), and the popped state is access-free
    StackKept cl.s0.mem s'.mem ∧ FixedKept cl.s0.mem s'.mem ∧
    -- what the level requires a callee to keep (`keepG`, `True` at F3; F4's `GlueF4.CalleeKeep4`)
    keepG cl.s0 s' ∧ s'.accessFree = true ∧
    -- the returning position: the run machine is at the `ret` with value `v`, its log extends
    -- `x`'s and matches `μ'` and LLVM2Lean's memory after the pop
    ∃ y : VPos, Ss x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
      Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ LogMatch μ' y s'.mem ∧ StackLogged μ' y s'.mem ∧
      AlignInv μ' y s'.mem ∧ logK μ' y s'.mem) ∨
  -- 2. UB, for runners with the memory-UB law (`MemUbLaw`, `IntrUbLaw`; the glue's runners have them:
  -- `memUbLaw_rK`, `memUbLaw_main`, `intrUbLaw_rK`, `intrUbLaw_main`)
  (∃ (msg : string) (msg' : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
    (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
  -- 3. jump, at some `μ' ≥ μ` (the block's `alloca`s)
  (∃ (tgt : block_id) (b : block dtyp) (st' : FusedS) (j' : Label × Env) (s' : St) (μ' : MemMap),
    RM.find tgt cv.bmap = some b ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) ∧
    (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) ∧ μ.Le μ' ∧
    ∃ (x' : VPos) (n : Nat), Ss x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧
      R μ' x' (jumpV cv tgt b st') { cl with run := fun X => blockL m o cl.f cl.fn j' s' (κ X), fuel := n }) ∨
  -- 4. call of a defined function, at some `μ1 ≥ μ`; arguments may be pointers (`entryOKr`)
  (∃ (dt' : dtyp) (cc : cconv) (fv : dvalue) (args : List (dtyp × dvalue))
      (kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)) (st1 : FusedS)
      (dfg : definition dtyp (cfg dtyp)) (b0 : block dtyp)
      (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St) (μ1 : MemMap)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) ∧
    lookup_defn fv F = some (denote_function dfg) ∧
    Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () ∧
    cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true ∧
    (dc_param_attrs (df_prototype dfg)).1 = [] ∧
    (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true ∧
    (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true ∧
    (df_args dfg).length = args.length ∧
    RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 ∧
    -- LLVM2Lean: pointer arguments enter through `entryOKr`, unrooted
    m.funcs[g]? = some fng ∧ entryOKr {} fng vs {} = true ∧
    rootsNeeded {} fng {} vs = false ∧ ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) ∧
    NorecOK m g s1 ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    μ.Le μ1 ∧
    -- the callee's entries are related at `μ1`, at the position after the `call` step
    ∃ (x1 : VPos), Ss x x1 ∧ x1.callers.length = x.callers.length + 1 ∧
    Equiv.Whole.RunHypF3.LogExt x.log x1.log ∧
    (∃ n, R μ1 x1 (entryV dfg b0 dt' args st1)
      { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (κ X) }) ∧
    -- `call_sim`: every related return, at any `μ' ≥ μ1`, from a returning position `y` of the
    -- callee, resumes to a related pair at a position `x2` after the `ret` step from `y`, back at
    -- `x`'s callers. The lock supplies `x2`: only it knows the caller at the head of `y.callers`
    -- and the rest of its `call` instruction (`VStep.ret`'s `RunsTo F (c.kV (.inr v)) …`).
    (∀ (μ' : MemMap) (v : dvalue) (w : Val) (st2 : FusedS)
        (fm : Vellvm.Semantics.Implementations.Memory.Frame) (s2 : St) (y : VPos),
      μ1.Le μ' → ValRel μ'.ι dt' v w →
      Ss x1 y → y.callers = x1.callers → y.top.code = [] →
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st2 →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      st2.2.1.2 = st1.2.1.1 :: st1.2.1.2 → st2.2.2 = st1.2.2 → FrameBack s1 s2 → s2.accessFree = true →
      MemF3 μ' (memAfter st1 st2 fm) s2.mem →
      StackKept s1.mem s2.mem → FixedKept s1.mem s2.mem → keepG s1 s2 →
      Equiv.Whole.RunHypF3.LogExt x1.log y.log →
      LogMatch μ' y s2.mem → StackLogged μ' y s2.mem → AlignInv μ' y s2.mem → logK μ' y s2.mem →
      ∃ x2 : VPos, S1 y x2 ∧ x2.callers = x.callers ∧ Equiv.Whole.RunHypF3.LogExt y.log x2.log ∧
        ∃ n < cl.fuel, R μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
          { cl with run := fun X => kL X (.ret w) s2, fuel := n })) ∨
  -- 5. excused: from `x`, Vellvm's run reaches an instruction that violates a run hypothesis
  Equiv.Whole.RunHypF3.ExcusedVG Ss F x cv

/-- The glue's runner of a callee body (`GlueF1.rK`: under `run_exc`, then `K`) has the memory-UB
law, so `StepF3G`'s UB alternative adds no premise to `equiv_F3`. -/
theorem memUbLaw_rK (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (K : exc ⊕ dvalue → CFGtop T) : MemUbLaw (Equiv.Whole.GlueF1.rK F K) :=
  MemUbLaw.exc (memUbLaw_VRunner (mcfg_ctx F) T) K

/-- The runner of `@main`'s body (`bindRunner` with `mainK`, under `run_exc`) has the memory-UB law. -/
theorem memUbLaw_main (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {A : Type}
    (K : exc ⊕ A → CFGtop (exc ⊕ dvalue)) :
    MemUbLaw (excRunner (bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK) K) :=
  MemUbLaw.exc (MemUbLaw.bind (memUbLaw_VRunner (mcfg_ctx F) _) mainK) K

/-- The glue's runner of a callee body has the intrinsic-UB law (`VInstr.IntrUbLaw`). -/
theorem intrUbLaw_rK (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {T : Type}
    (K : exc ⊕ dvalue → CFGtop T) : IntrUbLaw (Equiv.Whole.GlueF1.rK F K) :=
  IntrUbLaw.exc (intrUbLaw_VRunner (mcfg_ctx F) T) K

/-- The runner of `@main`'s body has the intrinsic-UB law. -/
theorem intrUbLaw_main (F : Vellvm.Utils.IntMaps.IntMap function_denotation) {A : Type}
    (K : exc ⊕ A → CFGtop (exc ⊕ dvalue)) :
    IntrUbLaw (excRunner (bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK) K) :=
  IntrUbLaw.exc (IntrUbLaw.bind (intrUbLaw_VRunner (mcfg_ctx F) _) mainK) K

/-- **One step of a related pair of segments, F3**: `StepF3G` over F3's run machine
(`VSteps q F`, `VStep q F`). -/
abbrev StepF3 (q : mcfg dtyp) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) :
    Prop :=
  StepF3G (VStepsN q F) (VStepN q F) F m o R μ x cv cl

/-! ## Ends and divergence, F3 (shared by `e1_main0_F3` and `e1_main_argc_F3`)

`GlueF1`'s `Res`/`Ends`/`Sem`/`NoEnd`/`noEnd_step` over `StepF3G`'s relation `R μ x`. Generic in
the run machine (`Ss`, `S1`), like `StepF3G`, so that F4 reuses it. Changes from F1:

* `EndsF3` is indexed by the map `μ` and the position `x` where the segment starts; a return
  carries the map `μ' ≥ μ` it ends at and the returning position `y` (`Ss x y`, same callers), with
  `MemF3` after the pop: exactly what `StepF3G`'s resume clause
  takes, so `noEndF3_step` can feed a callee's ending into the caller's resume.
* Calls enter through `entryOKr`/`rootsNeeded = false`/`ArgsOKr` (pointer arguments), so the
  LLVM2Lean divergence lemmas are restated for that entry (`DivStepLr`, `callL_eqR`, `callL_divR`,
  `runBM_divR`): `Spec.enterFnR` with `enterR_of_unrooted` makes the entry `enterSt`, as in F1.
* `NoEndF3` carries a predicate `P` on positions (`Reach p F` in the glue), closed under `Ss`,
  which refutes alternative 5 (`runHyp_not_excused`). -/

section EndsF3
open Equiv.Whole.GlueF1 (tv tv_eq rK rK_ret rK_jump rK_call rK_resume restL restL_blockL callee_enter DivV
  le_bot_of_le_bot thenL_le_bot ocfgK cfgK)
open Lean.Order

/-- **A quiet step of LLVM2Lean segments that never ends**, F3: `GlueF1.DivStepL` with calls entering
through `entryOKr` (pointer arguments, unrooted). The successor segments run their blocks under
`κ X`, as in `StepF3G` (route C; `κ := id` is F3's, `κ := GlueF4.declFix m` is F4's). -/
def DivStepLr (m : Module) (o : Orc) (D : SegL → Prop) (cl : SegL)
    (κ : (CallTarget → M Ret) → CallTarget → M Ret := id) : Prop :=
  (∃ j' s', (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) ∧
      ∃ n, D { cl with run := fun X => blockL m o cl.f cl.fn j' s' (κ X), fuel := n }) ∨
  (∃ (g : FnId) (fng : Func) (vs : List Val) (tys : List Ty) (s1 : St)
      (kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)),
    m.funcs[g]? = some fng ∧ entryOKr {} fng vs {} = true ∧ rootsNeeded {} fng {} vs = false ∧
    ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) ∧ NorecOK m g s1 ∧
    (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) ∧
    ((∃ n, D { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (κ X) }) ∨
     (∃ w s2, Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret [] (.ok (.ret w), s2) ∧
        ∃ n < cl.fuel, D { cl with run := fun X => kL X (.ret w) s2, fuel := n })))

open Std.WP FVM.SemM in
/-- **Entering through `entryOKr`, unrooted**: `enterFn` returns the arguments in `enterSt`
(`Spec.enterFnR` with `enterR_of_unrooted`; `FrameRoom` is `True` without a stack budget). -/
theorem enterFn_run_r [Who] {m : Module} {g : FnId} {fng : Func} {vs : List Val} {s1 : St} {o : Orc}
    (hg : m.funcs[g]? = some fng) (hok : entryOKr {} fng vs {} = true)
    (hrn : rootsNeeded {} fng {} vs = false) (hA : ArgsOKr s1.mem (argPairs fng.paramAttrs vs))
    (hnr : NorecOK m g s1) :
    (LLVM2Lean.IR.enterFn {} m g vs {}).run o s1 =
      .ret [] (.ok vs.toArray, enterSt {} g (fng.attrs.meet {}) s1) := by
  apply Equiv.Sim.L.run_of_wp'
  have hR := enterR_of_unrooted (f := g) s1 hrn
  refine (Spec.enterFnR hg hok _ ET).le_wp o s1 [] ⟨hnr, hA, by simp [FrameRoom], ?_⟩
  rw [hR]; exact ⟨rfl, rfl, rfl⟩

/-- `checkAttrs` of the empty attributes on the poison pointer returns it unchanged
(`PPtr.addr?_poison`: `applyLeaf` maps a pointer without address to poison). -/
theorem checkAttrs_empty_poison {w : Who} (what : String) :
    (checkAttrs what ({} : ParamAttrs) (.ptr .poison) : M Val) = pure (.ptr .poison) := by
  simp only [checkAttrs, show ParamAttrs.unchecked {} = none from rfl]
  simp only [Option.map_none, Val.noFPClass_none, Bool.false_eq_true, ↓reduceIte]
  simp [ValMd.applyPoison, ValMd.applyLeaf_ptr_mem, getMem_mem]
  rfl

open Std.WP FVM.SemM in
/-- **The entry checks under `ArgsOKrP`** (`Spec.mapM_checkAttrsR` with poison pointers under empty
attributes): the arguments, the state unchanged. -/
theorem Spec_mapM_checkAttrsRP {w : Who} (Q : List Val → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    ∀ ps : List (Val × ParamAttrs),
    Triple (ps.mapM fun (v, a) => checkAttrs "parameter" a.forEntry v)
      (fun o s h => ArgsOKrP s.mem ps ∧ Q (ps.map (·.1)) o s h) Q E
  | [] => ⟨fun o s h hp => by simp only [List.mapM_nil]; rw [M.wp_pure]; exact hp.2⟩
  | (v, a) :: ps => by
    simp only [List.mapM_cons]
    refine Triple.bind _ _ (fun b o s h => b = v ∧ ArgsOKrP s.mem ps ∧ Q (v :: ps.map (·.1)) o s h)
      ⟨fun o s h ⟨hargs, hq⟩ => ?_⟩ fun b => ?_
    · have hrest : ArgsOKrP s.mem ps := fun x hx => hargs x (List.mem_cons_of_mem _ hx)
      rcases hargs _ (List.mem_cons_self ..) with hok | ⟨ha, hv⟩ | ⟨ha, hf⟩
      · rcases hok with hint | ⟨hp, p, rfl, hpa⟩
        · rw [checkAttrs_of_argOK _ hint, M.wp_pure]; exact ⟨rfl, hrest, hq⟩
        · exact wp_checkAttrs_ptr _ hp p _ E o s h hpa ⟨rfl, hrest, hq⟩
      · simp only at ha hv
        subst hv
        rw [ha, checkAttrs_empty_poison, M.wp_pure]; exact ⟨rfl, hrest, hq⟩
      · simp only at ha hf
        rw [ha, Equiv.Sim.L.checkAttrs_empty_ptrFree _ hf, M.wp_pure]; exact ⟨rfl, hrest, hq⟩
    · refine Triple.bind _ _ (fun bs o s h => b = v ∧ bs = ps.map (·.1) ∧ Q (v :: ps.map (·.1)) o s h)
        ⟨fun o s h ⟨hb, hrest, hq⟩ => (Spec_mapM_checkAttrsRP _ E ps).le_wp o s h ⟨hrest, hb, rfl, hq⟩⟩
        fun bs => ⟨fun o s h ⟨hb, hbs, hq⟩ => ?_⟩
      subst hb hbs; rw [M.wp_pure]; exact hq

open Std.WP FVM.SemM in
/-- **`Spec.enterFnR` under `ArgsOKrP`**: its proof with `Spec_mapM_checkAttrsRP`. -/
theorem Spec_enterFnRP {w : Who} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {args : List Val}
    {site : FnAttrs} (hf : m.funcs[f]? = some fn) (hok : entryOKr cfg fn args site = true)
    (Q : Env → SemM.Assn St Event) (E : SemM.EPost Outcome St Event) :
    Triple (LLVM2Lean.IR.enterFn cfg m f args site)
      (fun o s h => NorecOK m f s ∧ ArgsOKrP s.mem (argPairs fn.paramAttrs args) ∧
        FrameRoom cfg f s.mem ∧
        Q (enterR cfg f fn site args s).1.toArray o (enterR cfg f fn site args s).2 h) Q E := by
  simp only [entryOKr, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    Option.isNone_iff_eq_none] at hok
  obtain ⟨⟨⟨hsite, hun⟩, hlen⟩, hva⟩ := hok
  have hc : (args.length = fn.ty.params.length) ↔ True := iff_true_intro hlen
  let a := fn.attrs.meet site
  have heq : LLVM2Lean.IR.enterFn cfg m f args site =
      ((argPairs fn.paramAttrs args).mapM
        (fun (v, a) => checkAttrs "parameter" a.forEntry v) >>= fun args' =>
        LLVM2Lean.IR.enterActive m f >>= fun _ => LLVM2Lean.IR.pushAct a >>= fun _ =>
        LLVM2Lean.IR.bindRoots cfg a.mem fn.paramAttrs args' >>= fun args' =>
        memWrite (·.pushFrameB cfg f) >>= fun _ =>
        pure (Env.jump #[] 0 args')) := by
    simp only [LLVM2Lean.IR.enterFn, LLVM2Lean.IR.enterFn0, func?_of hf, pure_bind, hsite,
      Bool.false_eq_true, ↓reduceIte, hc, hva]
    rfl
  rw [heq]
  refine Triple.bind _ _ (fun args' o s h => args' = args ∧ NorecOK m f s ∧ FrameRoom cfg f s.mem ∧
      Q (enterR cfg f fn site args s).1.toArray o (enterR cfg f fn site args s).2 h)
    ⟨fun o s h ⟨hn, hargs, hb, hq⟩ => (Spec_mapM_checkAttrsRP _ E _).le_wp o s h
      ⟨hargs, map_fst_zip_append args fn.paramAttrs, hn, hb, hq⟩⟩
    fun args' => ⟨fun o s h ⟨hargs', hn, hb, hq⟩ => ?_⟩
  subst args'
  let R3 : List Val → SemM.Assn St Event := fun l o s h =>
    FrameRoom cfg f s.mem ∧ Q (Env.jump #[] 0 l) o (s.setMem (pushMem cfg f s.mem)) h
  have t3 : ∀ l, Triple (memWrite (·.pushFrameB cfg f) >>= fun _ =>
      (pure (Env.jump #[] 0 l) : M Env)) (R3 l) Q E := fun l =>
    ⟨fun o s h ⟨hb, hq⟩ => (M.wp_of_run (run_pushFrameB_pure hb _ o) Q E h).symm ▸ hq⟩
  have t2 := Triple.bind _ _ R3
    (Spec.bindRoots (cfg := cfg) (eff := a.mem) (ps := fn.paramAttrs) (args := args) R3 E) t3
  have t1 := Triple.bind _ _ _ (Spec.pushAct (w := w) hun _ E) fun _ => t2
  have t0 := Triple.bind _ _ _ (Spec.enterActiveR (m := m) f _ E) fun _ => t1
  refine t0.le_wp o s h ⟨hn, ?_⟩
  have he : enterR cfg f fn site args s =
      ((bindRootsSt cfg a.mem fn.paramAttrs args
          ((s.setActive (f :: s.active)).setActs (a.act s.mem.blocks.size :: s.acts))).1,
        (bindRootsSt cfg a.mem fn.paramAttrs args
          ((s.setActive (f :: s.active)).setActs (a.act s.mem.blocks.size :: s.acts))).2.setMem
          (pushMem cfg f s.mem)) :=
    bindRootsSt_setMem ..
  have hj : ∀ l : List Val, Env.jump #[] 0 l = l.toArray := fun l => by simp [Env.jump]
  rw [he] at hq
  simp only [R3, bindRootsSt_mem, St.mem_setActs, St.mem_setActive, hj, St.acts_setActive]
  exact ⟨hb, hq⟩

open Std.WP FVM.SemM in
/-- **Entering through `entryOKr`, unrooted, with poison pointer arguments** (`enterFn_run_r` under
`ArgsOKrP`): an argument that is the poison pointer under empty entry attributes passes
`checkAttrs` unchanged (`checkAttrs_empty_poison`), so the entry is still
`enterSt` with the arguments unchanged (`Spec_enterFnRP`). -/
theorem enterFn_run_rP [Who] {m : Module} {g : FnId} {fng : Func} {vs : List Val} {s1 : St} {o : Orc}
    (hg : m.funcs[g]? = some fng) (hok : entryOKr {} fng vs {} = true)
    (hrn : rootsNeeded {} fng {} vs = false) (hA : ArgsOKrP s1.mem (argPairs fng.paramAttrs vs))
    (hnr : NorecOK m g s1) :
    (LLVM2Lean.IR.enterFn {} m g vs {}).run o s1 =
      .ret [] (.ok vs.toArray, enterSt {} g (fng.attrs.meet {}) s1) := by
  apply Equiv.Sim.L.run_of_wp'
  have hR := enterR_of_unrooted (f := g) s1 hrn
  refine (Spec_enterFnRP hg hok _ ET).le_wp o s1 [] ⟨hnr, hA, by simp [FrameRoom], ?_⟩
  rw [hR]; exact ⟨rfl, rfl, rfl⟩

/-- **LLVM2Lean's call through `entryOKr`** is its entry segment's rest (`GlueF1.callL_eq` for an
unrooted entry with pointer arguments). -/
theorem callL_eqR (m : Module) (o : Orc) {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty}
    {s1 : St} (n : Nat) (hg : m.funcs[g]? = some fng) (hok : entryOKr {} fng vs {} = true)
    (hrn : rootsNeeded {} fng {} vs = false) (hA : ArgsOKrP s1.mem (argPairs fng.paramAttrs vs))
    (hnr : NorecOK m g s1) :
    Equiv.Whole.GlueF1.callL m o g vs tys s1 = restL m o (entryL m o g fng vs s1 n) := by
  letI : Who := Who.main
  have he := enterFn_run_rP (o := o) hg hok hrn hA hnr
  unfold Equiv.Whole.GlueF1.callL
  rw [Module.call_fn {} m hg, run_bind_ret he]
  exact Equiv.Whole.GlueF1.runBM_run_eq m o g fng _ _

/-- The entries of LLVM2Lean calls whose segment (run under `κ`) is in `D` (for `callL_div`). -/
def GoodLr (m : Module) (o : Orc) (D : SegL → Prop) (e : CallTarget × St)
    (κ : (CallTarget → M Ret) → CallTarget → M Ret := id) : Prop :=
  ∃ g fng vs tys n, e.1 = ⟨.fn g, vs, tys, {}⟩ ∧ m.funcs[g]? = some fng ∧
    entryOKr {} fng vs {} = true ∧ rootsNeeded {} fng {} vs = false ∧
    ArgsOKrP e.2.mem (argPairs fng.paramAttrs vs) ∧ NorecOK m g e.2 ∧
    D { entryL m o g fng vs e.2 n with run := fun X => (entryL m o g fng vs e.2 n).run (κ X) }

/-- **Fixpoint induction for LLVM2Lean's calls through `κ`** (route C): an admissible `P` holds of
`Module.call` when it passes from an approximant `X ⊑ Module.call` to the frame loop whose calls
mean `κ X`. At `κ := id` this is `callBig_induct_le` (`callInduct_id`); at `κ := GlueF4.declFix m`
it is `GlueF4.callBig_induct_declFix`. -/
def CallInduct (m : Module) (κ : (CallTarget → M Ret) → CallTarget → M Ret) : Prop :=
  ∀ P : (CallTarget → M Ret) → Prop, admissible P →
    (∀ X, X ⊑ (haveI : Who := Who.main; Module.call {} m) → P X →
      P (haveI : Who := Who.main;
        fun c => (sem {} m).init c >>= iter (bigStep (sem {} m) (κ X)))) →
    P (haveI : Who := Who.main; Module.call {} m)

/-- F3's calls: `CallInduct` at `κ := id` is `callBig_induct_le`. -/
theorem callInduct_id (m : Module) : CallInduct m id := by
  intro P hadm h
  letI : Who := Who.main
  show P (callBig (sem {} m))
  exact callBig_induct_le (sem {} m) P hadm fun X hX hPX => h X hX hPX

/-- The block loop of `f`, whose calls mean `κ X` at an approximant `X` of the calls, diverges from
every segment in `D` (run under `κ`), when `X` diverges at every `GoodLr` entry. -/
theorem loopL_divR (m : Module) (o : Orc) (D : SegL → Prop) {κ : (CallTarget → M Ret) → CallTarget → M Ret}
    (hD : ∀ cl, D cl → DivStepLr m o D cl κ) (X : CallTarget → M Ret)
    (hXle : X ⊑ (haveI : Who := Who.main; callBig (sem {} m)))
    (hPX : ∀ e, GoodLr m o D e κ → (haveI : Who := Who.main; (X e.1).run o e.2) ⊑ .div Str.empty)
    (g : FnId) (fng : Func) :
    ∀ p : (Label × Env) × St,
      (∃ cl, D cl ∧ cl.f = g ∧ cl.fn = fng ∧ cl.run = fun Y => blockL m o g fng p.1 p.2 (κ Y)) →
      (haveI : Who := Who.main;
        iter (SemM.cstep (fun j => blockStep (fnBody {} m (κ X) g fng j)) o) p) ⊑ .div Str.empty := by
  letI : Who := Who.main
  let BS : ((Label × Env) × St) → Prop := fun p =>
    ∃ cl, D cl ∧ cl.f = g ∧ cl.fn = fng ∧ cl.run = fun Y => blockL m o g fng p.1 p.2 (κ Y)
  show ∀ p, BS p → _
  refine iter.fixpoint_induct _ (fun Y => ∀ p, BS p → Y p ⊑ (T.div Str.empty : T Event (Except Outcome Ret × St)))
    (admissible_pi _ fun p =>
      adm_at p (P := fun x : T Event _ => BS p → x ⊑ .div Str.empty)
        fun c hc h hs => csup_le hc fun y hy => h y hy hs) ?_
  intro Y hY p ⟨cl, hcl, hf, hfn, hrun⟩
  show (SemM.cstep _ o p >>= kont Y) ⊑ _
  have hstep : (blockStep (fnBody {} m (κ X) g fng p.1)).run o p.2 = cl.run X := by
    rw [hrun]; rfl
  simp only [SemM.cstep, hstep]
  clear hstep hrun
  -- strong induction on the fuel of the segment
  induction hfu : cl.fuel using Nat.strongRecOn generalizing cl with
  | _ k ih =>
  rcases hD cl hcl with ⟨j', s', hr, n', hD'⟩ | ⟨g', fng', vs', tys', s1', kL, hg', hok', hrn', hA', hnr', hr, hcall⟩
  · rw [hr X]
    simp only [T.map_ret, route, T.ret_bind, kont_inl, T.prepend_nil]
    exact hY _ ⟨_, hD', hf, hfn, by simp only [hf, hfn]⟩
  · rw [hr X]
    rcases hcall with ⟨n', hent'⟩ | ⟨w, s2, hcl2, n', hn', hD'⟩
    · have h1 := hPX (⟨.fn g', vs', tys', {}⟩, s1') ⟨g', fng', vs', tys', n', rfl, hg', hok', hrn', hA', hnr', hent'⟩
      obtain ⟨s, hs, hsle⟩ := le_bot_of_le_bot (thenL_le_bot (kL := kL X) h1)
      rw [hs]; exact T.div_le_div.mpr hsle
    · have hle := SemM.run_le (hXle ⟨.fn g', vs', tys', {}⟩) o s1'
      have hmc : (callBig (sem {} m) ⟨.fn g', vs', tys', {}⟩).run o s1' =
          .ret [] (.ok (.ret w), s2) := hcl2
      rw [hmc] at hle
      cases hx : (X ⟨.fn g', vs', tys', {}⟩).run o s1' with
      | div s =>
        rw [hx] at hle
        have : s ⊑ Str.empty := T.div_le_ret.mp hle
        simp only [thenL, T.div_bind]
        exact T.div_le_div.mpr this
      | ret l a =>
        rw [hx] at hle
        have := T.eq_of_ret_le hle
        cases this
        simp only [thenL, T.ret_bind, T.prepend_nil]
        exact ih n' (hfu ▸ hn') { cl with run := fun X => kL X (.ret w) s2, fuel := n' } hD' hf hfn rfl

/-- LLVM2Lean's calls diverge at every `GoodLr` entry, when `D` only steps quietly. -/
theorem callL_good_divR (m : Module) (o : Orc) (D : SegL → Prop)
    {κ : (CallTarget → M Ret) → CallTarget → M Ret} (hind : CallInduct m κ)
    (hD : ∀ cl, D cl → DivStepLr m o D cl κ) :
    ∀ e, GoodLr m o D e κ → (haveI : Who := Who.main; (Module.call {} m e.1).run o e.2) ⊑ .div Str.empty := by
  letI : Who := Who.main
  let P : (CallTarget → M Ret) → Prop := fun X =>
    ∀ e : CallTarget × St, GoodLr m o D e κ → (X e.1).run o e.2 ⊑ .div Str.empty
  show P (Module.call {} m)
  refine hind P ?_ ?_
  · refine admissible_pi _ fun e => ?_
    exact adm_at e.1 (P := fun x : M Ret => GoodLr m o D e κ → x.run o e.2 ⊑ .div Str.empty)
      fun c hc h hge => SemM.adm_run (Q := fun y => y ⊑ .div Str.empty)
        (fun c' hc' h' => csup_le hc' h') o e.2 c hc (fun x hx => h x hx hge)
  · intro X hXle hPX e ⟨g, fng, vs, tys, n, he, hg, hok, hrn, hA, hnr, hent⟩
    obtain ⟨c, s1⟩ := e
    simp only at he hA hnr hent ⊢
    subst he
    rw [init_iter_fn {} m (κ X) hg vs tys {}, run_bind_ret (enterFn_run_rP hg hok hrn hA hnr), runBM,
      SemM.run_iter]
    exact loopL_divR m o D hD X hXle hPX g fng _ ⟨_, hent, rfl, rfl, rfl⟩

/-- **LLVM2Lean's call diverges silently** from an `entryOKr` entry in `D`, when `D` only steps
quietly (`GlueF1.callL_div`), for calls through `κ` with the fixpoint induction `CallInduct m κ`. -/
theorem callL_divR_gen (m : Module) (o : Orc) (D : SegL → Prop)
    {κ : (CallTarget → M Ret) → CallTarget → M Ret} (hind : CallInduct m κ)
    (hD : ∀ cl, D cl → DivStepLr m o D cl κ)
    {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St} {n : Nat}
    (hg : m.funcs[g]? = some fng) (hok : entryOKr {} fng vs {} = true)
    (hrn : rootsNeeded {} fng {} vs = false) (hA : ArgsOKrP s1.mem (argPairs fng.paramAttrs vs))
    (hnr : NorecOK m g s1)
    (hent : D { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (κ X) }) :
    Equiv.Whole.GlueF1.callL m o g vs tys s1 = .div Str.empty :=
  PartialOrder.rel_antisymm
    (callL_good_divR m o D hind hD (⟨.fn g, vs, tys, {}⟩, s1) ⟨g, fng, vs, tys, n, rfl, hg, hok, hrn, hA, hnr, hent⟩)
    (T.bot_le _)

/-- `callL_divR_gen` at F3's `κ := id` (`callInduct_id`). -/
theorem callL_divR (m : Module) (o : Orc) (D : SegL → Prop)
    (hD : ∀ cl, D cl → DivStepLr m o D cl)
    {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St} {n : Nat}
    (hg : m.funcs[g]? = some fng) (hok : entryOKr {} fng vs {} = true)
    (hrn : rootsNeeded {} fng {} vs = false) (hA : ArgsOKrP s1.mem (argPairs fng.paramAttrs vs))
    (hnr : NorecOK m g s1) (hent : D (entryL m o g fng vs s1 n)) :
    Equiv.Whole.GlueF1.callL m o g vs tys s1 = .div Str.empty :=
  callL_divR_gen m o D (callInduct_id m) hD hg hok hrn hA hnr hent

/-- **LLVM2Lean's block loop diverges silently** from a segment in `D` (`GlueF1.runBM_div`, for
`main`'s entry), for segments run under `κ`, with `κ` fixing `Module.call` (`hκ`) and the fixpoint
induction `CallInduct m κ`. -/
theorem runBM_divR_gen (m : Module) (o : Orc) (D : SegL → Prop)
    {κ : (CallTarget → M Ret) → CallTarget → M Ret} (hind : CallInduct m κ)
    (hκ : κ (haveI : Who := Who.main; Module.call {} m) = (haveI : Who := Who.main; Module.call {} m))
    (hD : ∀ cl, D cl → DivStepLr m o D cl κ) {f : FnId} {fn : Func} {j : Label × Env} {s : St}
    {cl : SegL} (hcl : D cl) (hf : cl.f = f) (hfn : cl.fn = fn)
    (hrun : cl.run = fun X => blockL m o f fn j s (κ X)) :
    (haveI : Who := Who.main; (runBM (fnBody {} m (Module.call {} m) f fn) j).run o s) = .div Str.empty := by
  letI : Who := Who.main
  refine PartialOrder.rel_antisymm ?_ (T.bot_le _)
  rw [runBM, SemM.run_iter]
  have h := loopL_divR m o D hD (Module.call {} m) (PartialOrder.rel_refl)
    (callL_good_divR m o D hind hD) f fn (j, s) ⟨cl, hcl, hf, hfn, hrun⟩
  rwa [hκ] at h

/-- `runBM_divR_gen` at F3's `κ := id` (`callInduct_id`). -/
theorem runBM_divR (m : Module) (o : Orc) (D : SegL → Prop)
    (hD : ∀ cl, D cl → DivStepLr m o D cl) {f : FnId} {fn : Func} {j : Label × Env} {s : St}
    {cl : SegL} (hcl : D cl) (hf : cl.f = f) (hfn : cl.fn = fn) (hrun : cl.run = blockL m o f fn j s) :
    (haveI : Who := Who.main; (runBM (fnBody {} m (Module.call {} m) f fn) j).run o s) = .div Str.empty :=
  runBM_divR_gen m o D (callInduct_id m) rfl hD hcl hf hfn hrun

/-- The finite outcomes of a related pair, F3: a return also says at which map `μ'` and from which
position `y` it returns. Which fields are read:
- the top-level glue (E1 here, and E2 for F3fr, whose observation is the same at `Orc.zero`) reads
  only `v`, `w` and `μ'`: `RetRel` of the `i32` result;
- `st'`, `s'` and `y` are read inside `EndsF3.sem`, at `callRet`'s resume: the caller continues
  from the callee's final states, and `y` carries the log and invariants (`LogExt`, `LogMatch`,
  `StackLogged`, `AlignInv`) back to the caller. -/
inductive ResF3 where
  | ret (v : dvalue) (w : Val) (st' : FusedS) (s' : St) (μ' : MemMap) (y : VPos)
  | ub (msg : string) (msg' : String) (s' : St)

/-- **A related pair that ends**, F3 (`GlueF1.Ends`), by a finite derivation through its jumps and
calls, following `StepF3G`'s alternatives 1 to 4. -/
inductive EndsF3 (Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (κ : (CallTarget → M Ret) → CallTarget → M Ret) (keepG : St → St → Prop)
    (logK : MemMap → VPos → Mem → Prop) :
    MemMap → VPos → SegV → SegL → ResF3 → Prop
  | ret {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {v : dvalue} {w : Val} {st' : FusedS}
      {s' : St} {μ' : MemMap} {y : VPos} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inr v)) st')) →
      Glue.RetFrame cv.s0 st' → st'.2.2 = cv.s0.2.2 →
      (∀ X, cl.run X = .ret [] (.ok (.inr (.ret w)), s')) →
      FrameBack cl.s0 s' → μ.Le μ' → ValRel μ'.ι cv.dt v w →
      (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
          .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
        MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) →
      StackKept cl.s0.mem s'.mem → FixedKept cl.s0.mem s'.mem → keepG cl.s0 s' →
      s'.accessFree = true → Ss x y → y.callers = x.callers → y.top.code = [] →
      RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' →
      Equiv.Whole.RunHypF3.LogExt x.log y.log → LogMatch μ' y s'.mem → StackLogged μ' y s'.mem →
      AlignInv μ' y s'.mem → logK μ' y s'.mem → EndsF3 Ss S1 F m o κ keepG logK μ x cv cl (.ret v w st' s' μ' y)
  | ub {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {msg : string} {msg' : String} {s' : St} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) →
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s')) →
      EndsF3 Ss S1 F m o κ keepG logK μ x cv cl (.ub msg msg' s')
  | jump {μ μ' : MemMap} {x x' : VPos} {cv : SegV} {cl : SegL} {tgt : block_id} {b : block dtyp}
      {st' : FusedS} {j' : Label × Env} {s' : St} {n : Nat} {res : ResF3} :
      RM.find tgt cv.bmap = some b →
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (r.run (k (.inl tgt)) st')) →
      (∀ X, cl.run X = .ret [] (.ok (.inl j'), s')) → μ.Le μ' →
      Ss x x' → x'.callers = x.callers → Equiv.Whole.RunHypF3.LogExt x.log x'.log →
      EndsF3 Ss S1 F m o κ keepG logK μ' x' (jumpV cv tgt b st')
        { cl with run := fun X => blockL m o cl.f cl.fn j' s' (κ X), fuel := n } res →
      EndsF3 Ss S1 F m o κ keepG logK μ x cv cl res
  | callRet {μ μ1 μ' : MemMap} {x x1 y x2 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv}
      {fv : dvalue} {args : List (dtyp × dvalue)}
      {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS}
      {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
      {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n n' : Nat} {v : dvalue} {w : Val} {st2 : FusedS} {s2 : St}
      {fm : Vellvm.Semantics.Implementations.Memory.Frame} {res : ResF3} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) →
      lookup_defn fv F = some (denote_function dfg) →
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () →
      cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true →
      (dc_param_attrs (df_prototype dfg)).1 = [] →
      (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true →
      (dc_attrs (df_prototype dfg)).all Equiv.Fragment.inertFnAttr = true →
      (df_args dfg).length = args.length →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      m.funcs[g]? = some fng → entryOKr {} fng vs {} = true →
      rootsNeeded {} fng {} vs = false → ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) →
      NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      μ.Le μ1 → Ss x x1 → x1.callers.length = x.callers.length + 1 →
      Equiv.Whole.RunHypF3.LogExt x.log x1.log →
      EndsF3 Ss S1 F m o κ keepG logK μ1 x1 (entryV dfg b0 dt' args st1)
        { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (κ X) }
        (.ret v w st2 s2 μ' y) →
      st2.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc st1.1.state_memory_stack.Memory_stack_frame_stack fm →
      S1 y x2 → x2.callers = x.callers → Equiv.Whole.RunHypF3.LogExt y.log x2.log →
      EndsF3 Ss S1 F m o κ keepG logK μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
        { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res →
      EndsF3 Ss S1 F m o κ keepG logK μ x cv cl res
  | callUB {μ μ1 : MemMap} {x x1 : VPos} {cv : SegV} {cl : SegL} {dt' : dtyp} {cc : cconv}
      {fv : dvalue} {args : List (dtyp × dvalue)}
      {kV : exc ⊕ dvalue → CFGtop (block_id ⊕ dvalue)} {st1 : FusedS}
      {dfg : definition dtyp (cfg dtyp)} {b0 : block dtyp}
      {g : FnId} {fng : Func} {vs : List Val} {tys : List Ty} {s1 : St}
      {kL : (CallTarget → M Ret) → Ret → St → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)}
      {n : Nat} {msg : string} {msg' : String} {s2 : St} :
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st)
          (r.run (Vis (.inl1 (Call dt' cc fv args)) (fun y => ITree.bind (kV y) k)) st1)) →
      lookup_defn fv F = some (denote_function dfg) →
      Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret () →
      cconv_eqb cc (anns_cconv (dc_annotations (df_prototype dfg))) = true →
      (dc_param_attrs (df_prototype dfg)).2.all List.isEmpty = true →
      (df_args dfg).length = args.length →
      RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0 →
      m.funcs[g]? = some fng → entryOKr {} fng vs {} = true →
      rootsNeeded {} fng {} vs = false → ArgsOKrP s1.mem (argPairs fng.paramAttrs vs) →
      NorecOK m g s1 →
      (∀ X, cl.run X = thenL ((X ⟨.fn g, vs, tys, {}⟩).run o s1) (kL X)) →
      μ.Le μ1 → Ss x x1 →
      EndsF3 Ss S1 F m o κ keepG logK μ1 x1 (entryV dfg b0 dt' args st1)
        { entryL m o g fng vs s1 n with run := fun X => (entryL m o g fng vs s1 n).run (κ X) }
        (.ub msg msg' s2) →
      EndsF3 Ss S1 F m o κ keepG logK μ x cv cl (.ub msg msg' s2)

/-- What an ending pair means on both sides, F3 (`GlueF1.Sem`), with the map, the invariants after
the pop and the returning position. -/
def SemF3 (Ss : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL)
    (keepG : St → St → Prop := fun _ _ => True)
    (logK : MemMap → VPos → Mem → Prop := fun _ _ _ => True) : ResF3 → Prop
  | .ret v w st' s' μ' y =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), TauTo (tv F cv K) (VRun (mcfg_ctx F) (K (.inr v)) st')) ∧
    Glue.RetFrame cv.s0 st' ∧ st'.2.2 = cv.s0.2.2 ∧
    restL m o cl = .ret [] (.ok (.ret w), s') ∧ FrameBack cl.s0 s' ∧
    μ.Le μ' ∧ ValRel μ'.ι cv.dt v w ∧
    (∀ fm, st'.1.state_memory_stack.Memory_stack_frame_stack =
        .Snoc cv.s0.1.state_memory_stack.Memory_stack_frame_stack fm →
      MemF3 μ' (memAfter cv.s0 st' fm) s'.mem) ∧ StackKept cl.s0.mem s'.mem ∧
    FixedKept cl.s0.mem s'.mem ∧ keepG cl.s0 s' ∧ s'.accessFree = true ∧
    Ss x y ∧ y.callers = x.callers ∧ y.top.code = [] ∧
    RunsTo F (denote_terminator y.top.term) y.st (.inr v) st' ∧
    Equiv.Whole.RunHypF3.LogExt x.log y.log ∧ LogMatch μ' y s'.mem ∧ StackLogged μ' y s'.mem ∧
    AlignInv μ' y s'.mem ∧ logK μ' y s'.mem
  | .ub msg msg' s' =>
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), TauTo (tv F cv K) (raiseUB msg)) ∧
    restL m o cl = .ret [] (.error (.ub msg'), s')

/-- A segment run under `κ` has the rest of the plain one, when `κ` fixes the real meaning of calls
(`rfl` at `κ := id`, `GlueF4.declFix_call` at `κ := GlueF4.declFix m`). -/
theorem restL_kappa {m : Module} {o : Orc} {κ : (CallTarget → M Ret) → CallTarget → M Ret}
    (hκ : κ (haveI : Who := Who.main; Module.call {} m) = (haveI : Who := Who.main; Module.call {} m))
    (cl : SegL) (r : (CallTarget → M Ret) → FVM.T Event (Except Outcome ((Label × Env) ⊕ Ret) × St)) :
    restL m o { cl with run := fun X => r (κ X) } = restL m o { cl with run := r } := by
  unfold restL; simp only; rw [hκ]

/-- **Soundness of `EndsF3`** (`GlueF1.Ends.sem`). The machine's `Ss` must be transitive and
contain `S1` (true of `VSteps`/`VStep`: `VSteps.trans`, `VSteps.step`), and `κ` must fix the real
meaning of calls (`hκ`: `rfl` at `κ := id`, `GlueF4.declFix_call` at `κ := GlueF4.declFix m`). -/
theorem EndsF3.sem {Ss S1 : VPos → VPos → Prop}
    (hT : ∀ {a b c}, Ss a b → Ss b c → Ss a c) (h1 : ∀ {a b}, S1 a b → Ss a b)
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {κ : (CallTarget → M Ret) → CallTarget → M Ret} {keepG : St → St → Prop}
    {logK : MemMap → VPos → Mem → Prop}
    (hκ : κ (haveI : Who := Who.main; Module.call {} m) = (haveI : Who := Who.main; Module.call {} m))
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} {res : ResF3}
    (h : EndsF3 Ss S1 F m o κ keepG logK μ x cv cl res) : SemF3 Ss F m o μ x cv cl keepG logK res := by
  induction h with
  | ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI hLK =>
    refine ⟨fun K => ?_, hRF, hgl, ?_, hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM, hSL,
      hAI, hLK⟩
    · rw [tv_eq]; refine (hV (rK F K) rfl _).trans (.of_eq ?_); exact rK_ret F K _ _ _ _ _
    · unfold restL; rw [hL]; rfl
  | ub hV hL =>
    refine ⟨fun K => ?_, ?_⟩
    · rw [tv_eq]; exact hV (rK F K) rfl (memUbLaw_rK F K) (intrUbLaw_rK F K) _
    · unfold restL; rw [hL]; rfl
  | @jump μ μ' x x' cv cl tgt b st' j' s' n res hb hV hL hle hxx hxc hxl _ ih =>
    have hrest : restL m o cl =
        restL m o { cl with run := fun X => blockL m o cl.f cl.fn j' s' (κ X), fuel := n } := by
      rw [restL_kappa hκ { cl with fuel := n } (blockL m o cl.f cl.fn j' s')]
      rw [restL_blockL]; unfold restL; rw [hL]; simp only [T.ret_bind, T.prepend_nil]; rfl
    have hVj : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T) (t : MCFGbot (FusedS × T)),
        TauTo (tv F (jumpV cv tgt b st') K) t → TauTo (tv F cv K) t := by
      intro T K t ht
      rw [tv_eq]
      refine (hV (rK F K) rfl _).trans ?_
      rw [rK_jump F K cv tgt b st' hb]
      exact .tau ht
    cases res with
    | ret v w st2 s2 μ2 y =>
      obtain ⟨hV', hRF, hgl, hL', hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI, hLK⟩ := ih
      exact ⟨fun K => hVj K _ (hV' K), hRF, hgl, hrest ▸ hL', hFB, hle.trans hle', hval, hMI, hSK,
        hFK, hKG, hAF, hT hxx hxy, hyc.trans hxc, hyt, hrt, hxl.trans hLE, hLM, hSL, hAI, hLK⟩
    | ub msg msg' s2 =>
      obtain ⟨hV', hL'⟩ := ih
      exact ⟨fun K => hVj K _ (hV' K), hrest ▸ hL'⟩
  | @callRet μ μ1 μ' x x1 y x2 cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n n' v w st2 s2
      fm res hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 _ hxl1 _ hfm hyx2 hx2c
      hyl2 _ ihc ih =>
    obtain ⟨hVc, hRFc, hglc, hLc, hFBc, hlec, hvalc, -, -, -, -, -, hx1y, -, -, -, hl1y, -, -, -, -⟩ := ihc
    have hspec : CallSpec (mcfg_ctx F) (Call dt' cc fv args) st1 (.inr v) (retSt st1 st2 fm) :=
      fun {T} k => Equiv.Whole.GlueF1.callee_spec μ'.ι F m o hfv hchk hcc hra hpa hfa hlen hb0
        ⟨hVc, hRFc, hglc, hLc, hFBc, hvalc⟩ hfm k
    have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret [] (.ok (.ret w), s2) := by
      rw [callL_eqR m o n hg hok hrn hA hnr, ← restL_kappa hκ]; exact hLc
    have hrest : restL m o cl = restL m o { cl with run := fun X => kL X (.ret w) s2, fuel := n' } := by
      unfold restL; rw [hL]
      unfold Equiv.Whole.GlueF1.callL at hcall
      simp only [hcall, thenL, T.ret_bind, T.prepend_nil]
    have hVc' : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T),
        TauTo (tv F cv K) (ITree.Tau (ITree.Tau (tv F { cv with seg := kV (.inr v), st := retSt st1 st2 fm } K))) := by
      intro T K
      rw [tv_eq]
      refine (hV (rK F K) rfl _).trans ?_
      rw [rK_call]
      refine Equiv.Whole.GlueF1.TauTo.tau_both ((hspec _).trans (.of_eq ?_))
      exact rK_resume F K cv kV (.inr v) _
    have hxx2 : Ss x x2 := hT hxx1 (hT hx1y (h1 hyx2))
    cases res with
    | ret v' w' st' s' μ2 y' =>
      obtain ⟨hV', hRF, hgl, hL', hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hxy, hyc, hyt, hrt, hLE, hLM,
        hSL, hAI, hLK⟩ := ih
      exact ⟨fun K => (hVc' K).trans (.tau (.tau (hV' K))), hRF, hgl, hrest ▸ hL', hFB,
        hle1.trans (hlec.trans hle'), hval, hMI, hSK, hFK, hKG, hAF, hT hxx2 hxy, hyc.trans hx2c, hyt, hrt,
        (hxl1.trans (hl1y.trans hyl2)).trans hLE, hLM, hSL, hAI, hLK⟩
    | ub msg msg' s' =>
      obtain ⟨hV', hL'⟩ := ih
      exact ⟨fun K => (hVc' K).trans (.tau (.tau (hV' K))), hrest ▸ hL'⟩
  | @callUB μ μ1 x x1 cv cl dt' cc fv args kV st1 dfg b0 g fng vs tys s1 kL n msg msg' s2
      hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL _ _ _ ihc =>
    refine ⟨fun K => ?_, ?_⟩
    · rw [tv_eq]
      refine (hV (rK F K) rfl _).trans ?_
      rw [rK_call]
      exact .tau ((callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _).trans (ihc.1 _))
    · have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret [] (.error (.ub msg'), s2) := by
        rw [callL_eqR m o n hg hok hrn hA hnr, ← restL_kappa hκ]; exact ihc.2
      unfold restL; rw [hL]
      unfold Equiv.Whole.GlueF1.callL at hcall
      simp only [hcall, thenL, T.ret_bind, T.prepend_nil]
      rfl

/-- **A related pair that does not end**, at a position satisfying `P` (`Reach p F` in the glue). -/
def NoEndF3 (Ss S1 : VPos → VPos → Prop) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (m : Module) (o : Orc) (R : MemMap → VPos → SegV → SegL → Prop) (P : VPos → Prop)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) (κ : (CallTarget → M Ret) → CallTarget → M Ret := id)
    (keepG : St → St → Prop := fun _ _ => True)
    (logK : MemMap → VPos → Mem → Prop := fun _ _ _ => True) : Prop :=
  R μ x cv cl ∧ P x ∧ ¬ ∃ res, EndsF3 Ss S1 F m o κ keepG logK μ x cv cl res

/-- **A related pair that does not end steps** to another, on both sides (`GlueF1.noEnd_step`).
`P` is closed under `Ss` and refutes alternative 5 (`runHyp_not_excused` with `Reach.steps`). -/
theorem noEndF3_step {Ss S1 : VPos → VPos → Prop}
    (hT : ∀ {a b c}, Ss a b → Ss b c → Ss a c) (h1 : ∀ {a b}, S1 a b → Ss a b)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module) (o : Orc)
    (R : MemMap → VPos → SegV → SegL → Prop) (P : VPos → Prop)
    {κ : (CallTarget → M Ret) → CallTarget → M Ret} {keepG : St → St → Prop}
    {logK : MemMap → VPos → Mem → Prop}
    (hκ : κ (haveI : Who := Who.main; Module.call {} m) = (haveI : Who := Who.main; Module.call {} m))
    (hR : ∀ μ x cv cl, R μ x cv cl → StepF3G Ss S1 F m o R μ x cv cl κ keepG logK)
    (hPs : ∀ {a b}, P a → Ss a b → P b)
    (hPx : ∀ {a} (cv : SegV), P a → ¬ Equiv.Whole.RunHypF3.ExcusedVG Ss F a cv)
    {μ : MemMap} {x : VPos} {cv : SegV} {cl : SegL} (h : NoEndF3 Ss S1 F m o R P μ x cv cl κ keepG logK) :
    (∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ μ' x' cv' cl' K',
      NoEndF3 Ss S1 F m o R P μ' x' cv' cl' κ keepG logK ∧ TauTo (tv F cv K) (ITree.Tau (tv F cv' K'))) ∧
    DivStepLr m o (fun cl => ∃ μ x cv, NoEndF3 Ss S1 F m o R P μ x cv cl κ keepG logK) cl κ := by
  obtain ⟨hRc, hPx0, hne⟩ := h
  rcases hR μ x cv cl hRc with
    ⟨v, w, st', s', μ', hV, hRF, hgl, hL, hFB, hle, hval, hMI, hSK, hFK, hKG, hAF, y, hxy, hyc, hyt, hrt,
      hLE, hLM, hSL, hAI, hLK⟩ |
    ⟨msg, msg', s', hV, hL⟩ |
    ⟨tgt, b, st', j', s', μ', hb, hV, hL, hle, x', n, hxx, hxc, hxl, hRt⟩ |
    ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, hV, hfv, hchk, hcc, hra, hpa,
      hfa, hlen, hb0, hg, hok, hrn, hA, hnr, hL, hle1, x1, hxx1, hx1c, hxl1, ⟨n0, hent⟩, hres⟩ |
    hex
  · exact absurd ⟨_, EndsF3.ret hV hRF hgl hL hFB hle hval hMI hSK hFK hKG hAF hxy hyc hyt hrt hLE hLM hSL hAI hLK⟩
      hne
  · exact absurd ⟨_, EndsF3.ub hV hL⟩ hne
  · have hne' : ¬ ∃ res, EndsF3 Ss S1 F m o κ keepG logK μ' x' (jumpV cv tgt b st')
        { cl with run := fun X => blockL m o cl.f cl.fn j' s' (κ X), fuel := n } res :=
      fun ⟨res, he⟩ => hne ⟨res, EndsF3.jump hb hV hL hle hxx hxc hxl he⟩
    have hN : NoEndF3 Ss S1 F m o R P μ' x' (jumpV cv tgt b st')
        { cl with run := fun X => blockL m o cl.f cl.fn j' s' (κ X), fuel := n } κ keepG logK := ⟨hRt, hPs hPx0 hxx, hne'⟩
    refine ⟨fun K => ⟨_, _, _, _, K, hN, ?_⟩, .inl ⟨j', s', hL, n, _, _, _, hN⟩⟩
    rw [tv_eq]
    refine (hV (rK F K) rfl _).trans ?_
    rw [rK_jump F K cv tgt b st' hb]
    exact .refl _
  · have hVc : ∀ {T : Type} (K : exc ⊕ dvalue → CFGtop T), ∃ K', TauTo (tv F cv K)
        (ITree.Tau (tv F (entryV dfg b0 dt' args st1) K')) := by
      intro T K
      have h1 := hV (rK F K) rfl (fun x => ITree.bind (ocfgK cv.bmap cv.va cv.cur x) cfgK)
      rw [rK_call, ← tv_eq] at h1
      exact ⟨_, h1.trans (Equiv.Whole.GlueF1.TauTo.tau_both
        (callee_enter F dt' cc fv args st1 dfg b0 hfv hchk hcc hpa hlen hb0 _))⟩
    have hPx1 : P x1 := hPs hPx0 hxx1
    by_cases hE : ∃ res, EndsF3 Ss S1 F m o κ keepG logK μ1 x1 (entryV dfg b0 dt' args st1)
        { entryL m o g fng vs s1 n0 with run := fun X => (entryL m o g fng vs s1 n0).run (κ X) } res
    · obtain ⟨res, hE⟩ := hE
      cases res with
      | ub msg msg' s2 =>
        exact absurd ⟨_, EndsF3.callUB hV hfv hchk hcc hpa hlen hb0 hg hok hrn hA hnr hL hle1 hxx1 hE⟩ hne
      | ret v w st2 s2 μ' y =>
        have hS := EndsF3.sem (Ss := Ss) (S1 := S1) hT h1 hκ hE
        obtain ⟨hV', ⟨⟨fm, hfm⟩, hls⟩, hgl, hLr, hFB, hle', hval, hMI, hSK, hFK, hKG, hAF, hx1y, hyc, hyt,
          hrt, hLE, hLM, hSL, hAI, hLK⟩ := hS
        obtain ⟨x2, hyx2, hx2c, hyl2, n', hn', hR'⟩ :=
          hres μ' v w st2 fm s2 y hle' hval hx1y hyc hyt hrt hfm hls hgl hFB hAF (hMI fm hfm) hSK hFK hKG
            hLE hLM hSL hAI hLK
        have hne' : ¬ ∃ res, EndsF3 Ss S1 F m o κ keepG logK μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
            { cl with run := fun X => kL X (.ret w) s2, fuel := n' } res :=
          fun ⟨res, he⟩ => hne ⟨res, EndsF3.callRet hV hfv hchk hcc hra hpa hfa hlen hb0 hg hok hrn hA hnr
            hL hle1 hxx1 hx1c hxl1 hE hfm hyx2 hx2c hyl2 he⟩
        have hN : NoEndF3 Ss S1 F m o R P μ' x2 { cv with seg := kV (.inr v), st := retSt st1 st2 fm }
            { cl with run := fun X => kL X (.ret w) s2, fuel := n' } κ keepG logK :=
          ⟨hR', hPs hPx1 (hT hx1y (h1 hyx2)), hne'⟩
        have hspec : CallSpec (mcfg_ctx F) (Call dt' cc fv args) st1 (.inr v) (retSt st1 st2 fm) :=
          fun {T} k => Equiv.Whole.GlueF1.callee_spec μ'.ι F m o hfv hchk hcc hra hpa hfa hlen hb0
            ⟨hV', ⟨⟨fm, hfm⟩, hls⟩, hgl, hLr, hFB, hval⟩ hfm k
        have hcall : Equiv.Whole.GlueF1.callL m o g vs tys s1 = .ret [] (.ok (.ret w), s2) := by
          rw [callL_eqR m o n0 hg hok hrn hA hnr, ← restL_kappa hκ]; exact hLr
        refine ⟨fun K => ⟨_, _, _, _, K, hN, ?_⟩,
          .inr ⟨g, fng, vs, tys, s1, kL, hg, hok, hrn, hA, hnr, hL, .inr ⟨w, s2, hcall, n', hn', _, _, _, hN⟩⟩⟩
        rw [tv_eq]
        refine (hV (rK F K) rfl _).trans ?_
        rw [rK_call]
        refine TauTo.tau_left (Equiv.Whole.GlueF1.TauTo.tau_both ((hspec _).trans (.of_eq ?_)))
        exact rK_resume F K cv kV (.inr v) _
    · have hN : NoEndF3 Ss S1 F m o R P μ1 x1 (entryV dfg b0 dt' args st1)
        { entryL m o g fng vs s1 n0 with run := fun X => (entryL m o g fng vs s1 n0).run (κ X) } κ keepG logK :=
        ⟨hent, hPx1, hE⟩
      refine ⟨fun K => ?_, .inr ⟨g, fng, vs, tys, s1, kL, hg, hok, hrn, hA, hnr, hL, .inl ⟨n0, _, _, _, hN⟩⟩⟩
      obtain ⟨K', h⟩ := hVc K
      exact ⟨_, _, _, _, K', hN, h⟩
  · exact absurd hex (hPx cv hPx0)

end EndsF3

/-! ## The glue -/

/-- `@main`'s entry position for `i32 main()`: `@main`'s entry block after `Run_function_va`'s
varargs allocation (`σ2`, `va`), no caller, an empty alloca log (`RunHypF3.VMainEntry`). -/
def mainPos0 (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS) (σ2 : state)
    (va : ptr) : VPos :=
  ⟨Equiv.Whole.RunHypF3.entryFrm df b0 (some va), [], callStV s0 σ2 [], fun _ => none⟩

/-- `@main`'s entry position for `i32 main(i32, ptr)`, at `entryV`'s state (`argv` is not in the
log: `ArgvUnused` keeps it unused). -/
def mainPosArgc (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS) (pv : ptr) : VPos :=
  ⟨Equiv.Whole.RunHypF3.entryFrm df b0 (some (callVa s0)), [], callSt s0 df (mainArgs pv),
    fun _ => none⟩

/-- **E1 by lockstep with stack memory, `i32 main()`.** `GlueF1.e1_main0_F1` with `StepF3`, under
the run hypotheses. The lock receives the entry memory map `μ0` with `MemInv μ0` between Vellvm's
memory after `@main`'s varargs allocation (`σ2`, frames `Snoc (Singleton f0) f'`) and LLVM2Lean's
memory after `initModule` with `@main`'s frame pushed (`s1.mem.pushFrame`, so the frame counts
match: `MemRel` needs `|framesV| = |m.frames| + 1`). The varargs block is Vellvm-only (`VOnly`).
The lock takes the whole F3 memory invariant `MemF3 μ0 σ2 s1.mem.pushFrame`
(`Ops/MemF3.lean`); the glue gets it from
`MemInvInitMain.memF3_init_main0_pushed` (`memInv_init_main0` at `s0.1`/`s1.mem` composed with
`main_varargs_F3`, then `memF3_of_init`). `entryL` runs `enterSt`, whose memory is
`pushMem`, i.e. `pushFrame` with LLVM2Lean's `used`/`peak` counters bumped.
Proved: `accessFree` from `initModule` (`QT.initModule_of_globals`), the start
position `mainPos0` reached through the pinned `VMainEntry` (with `EntryPin`/`ArgsPin`), then
`EndsF3.sem` / `noEndF3_step` as in `e1_main_argc_F3`. -/
theorem e1_main0_F3 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hq : Equiv.Corr.lower p = q)
    (hg : q.m_globals = []) (hd : q.m_declarations = []) (hmain : df ∈ q.m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hnd : (q.m_definitions.map fun d => dc_name (df_prototype d)).Nodup)
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (f : FnId) (fn : Func) (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[], .int 32, false⟩) (hok : entryOK m fn [] {} = true)
    (hgl : m.globals = #[]) (hk : m.kernels = [])
    (hrun : RunHypF3 p)
    (hlock : ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
      (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] →
      σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f' →
      MemF3 μ0 σ2 s1.mem.pushFrame → s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → PadG μ0 s1.mem →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va) (entryL m o f fn [] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF3 q F m o R μ x cv cl) :
    E1 ι p m file := by
  open Equiv.Whole.GlueF1 (tv DivV DivV_of_closed restL) in
  letI : Who := Who.main
  have key : ∀ o : Orc, ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV (ObsL (runL m f (pure []) o)) := by
    intro o
    obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hfs0, hls0, -, hnull, htab, ⟨μ, hV⟩, hprov⟩ :=
      Equiv.Ops.MemInvInitMain.interpreter_main_entry_F3 (link_all [p] []) q q.m_definitions df hq hg hd rfl
        hba hni hnd hmain hn
    obtain ⟨σ1, va, hal, σ2, hst, f', hf'⟩ := va_ok
      (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
      s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
    -- `initModule` sets the `errno` address (LLVM2Lean `IR/Sem/Run.lean`), and
    -- `accessFree` reads it through each activation's `errnomem` (`IR/Sem/State.lean`,
    -- `St.accessFree_setAddrs` `:1326`): there is no activation before `main`.
    obtain ⟨_, s1, hi, ⟨hh1, ha1, hAF⟩, -⟩ := Equiv.Sim.L.QT.initModule_of_globals
      (I := fun s : St => (s.atexit.handlers = [] ∧ s.active = [] ∧ s.accessFree = true) ∧ s.acts = [])
      hgl hk (fun s _ h => h) (fun s _ h => h)
      (fun s _ h => ⟨⟨h.1.1, h.1.2.1, by
        have h2 := h.1.2.2
        simp only [StG.accessFree, HeapReg.quiet_mem, Bool.true_and, Bool.and_eq_true] at h2
        simp [h.2, h2.1.1]⟩, h.2⟩) o St.init ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    obtain ⟨-, -, -, -, -, -, hNS, -⟩ := Equiv.Ops.MemInvInitMain.memInv_init_main0 hgl hk hV o s1 hi
    obtain ⟨μ0, hM1, hSB, hNC, hPC, hVA, hNSp, hNP⟩ :=
      Equiv.Ops.MemInvInitMain.memInv_init_main0_pushed hgl hk hV o s1 hi mainVaT 1 none
        (by decide +kernel) (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hal) _
        (Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hst)
    have hM := Equiv.Ops.MemInvInitMain.memF3_of_init hM1 hSB hNC hPC hVA hNSp hNP
    have hFT : FunTable q F s0.2.2 :=
      ⟨hnull, fun d hdm => let ⟨fv', h1', h2'⟩ := htab d hdm; ⟨fv', h1', h2'⟩⟩
    obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ := hlock o F s0 σ2 va f' s1 μ0 hFT hfs0 hls0 hh1 ha1 hf' hM hAF hNS (hNP.padG s1.mem)
    let r0 := bindRunner (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) mainK
    let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
    have hcomb : combine_lists_varargs (df_args df) (mainArgs pa) =
        Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by rw [hargs]; rfl
    have hK := Run_function_va_enter' r0 df CC_Ccc (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 [] (mainArgs pa)
      σ1 σ2 va hcc hpa hcomb hal hst Ret
    have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
      congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
    let cvM := entryMainV df b0 s0 σ2 va
    let x0 := mainPos0 df b0 s0 σ2 va
    let clM := entryL m o f fn [] s1 n0
    have hReach : Equiv.Whole.RunHypF3.Reach p F x0 := by
      refine ⟨fv, mainArgs pa, s0, x0, hrv ▸ h1, ?_, .refl _, ⟨⟨μ, hV⟩, ?_⟩, ⟨pa, rfl⟩⟩
      · rw [hq]
        exact ⟨df, b0, [], mainArgs pa, σ1, σ2, va, hmain, hn, hfv, hb0, hcomb, hal, hst, rfl⟩
      · rw [hq, hprov]; omega
    have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
        VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
      rw [bind_ret_r]; rfl
    rw [he, mcfg_ctx_internal _ _ _ _ _ _ hfv, bind_bind, hchk] at h1
    simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l] at h1
    have h0 : TauTo (runV p) (ITree.bind (tv F cvM K) mainK) := by
      rw [hrv]
      refine (h1.trans hK).trans (.of_eq ?_)
      simp only [r0, bindRunner, VRunner, tv, cvM, entryMainV, Equiv.Whole.GlueF1.cfg_eq,
        Equiv.Whole.GlueF1.ocfg_some_eq _ _ _ _ _ hb0, bind_bind]
      rfl
    have hnr : NorecOK m f s1 := NorecOK.of_not_mem (by simp [ha1])
    have hcall : (Module.call {} m ⟨.fn f, [], [], {}⟩).run o s1 = restL m o clM :=
      Equiv.Whole.GlueF1.callL_eq m o n0 hf hok hnr
    rw [Glue.runL_nil]
    have hT : ∀ {a b c}, VStepsN q F a b → VStepsN q F b c → VStepsN q F a c := fun a b => a.trans b
    have h1s : ∀ {a b}, VStepN q F a b → VStepsN q F a b := fun h => .step h (.refl _)
    by_cases hE : ∃ res, EndsF3 (VStepsN q F) (VStepN q F) F m o id (fun _ _ => True) (fun _ _ _ => True) μ0 x0 cvM clM res
    · obtain ⟨res, hE⟩ := hE
      cases res with
      | ret v w st' s' μ' y =>
        obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, hL, hFB, -, hval, -⟩ := EndsF3.sem (Ss := VStepsN q F) (S1 := VStepN q F) hT h1s rfl hE
        refine ⟨.fin {} (.ret v), ?_, ?_⟩
        · rw [ObsV_TauTo (h0.trans (TauTo.bind_left (hV K) mainK))]
          refine (ObsV_TauTo (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
            (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfm hls Ret) mainK) _ _).mpr ?_
          show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
          rw [VRun_ret, bind_ret_l]
          simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_ret, interp_state_ret, ObsV_Ret,
            and_self]
        · have hh : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh1
          rw [Equiv.Sim.L.runAt_of_call hi (hcall.trans hL) hh]
          simp only [Equiv.ObsL, List.nil_append, L.events, L.finish, Agree, End.Agree, true_and]
          exact RetRel_indep μ'.ι ι v w hval
      | ub msg msg' s' =>
        obtain ⟨hV, hL⟩ := EndsF3.sem (Ss := VStepsN q F) (S1 := VStepN q F) hT h1s rfl hE
        refine ⟨.fin {} .ub, ?_, ?_⟩
        · rw [ObsV_TauTo (h0.trans (TauTo.bind_left (hV K) mainK))]
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact ObsV_raiseUB msg
        · rw [Glue.runAt_of_call_err hi (hcall.trans hL)]
          simp only [Equiv.ObsL, List.nil_append, L.events, L.finish, Agree, End.Agree, and_self]
    · let P := Equiv.Whole.RunHypF3.Reach p F
      have hPs : ∀ {a b}, P a → VStepsN q F a b → P b := fun ha hab => ha.steps (hq ▸ hab)
      have hPx : ∀ {a} (cv : SegV), P a → ¬ Equiv.Whole.RunHypF3.ExcusedVG (VStepsN q F) F a cv :=
        fun cv ha hx => runHyp_not_excused hrun ha (hq ▸ hx)
      have hN0 : NoEndF3 (VStepsN q F) (VStepN q F) F m o R P μ0 x0 cvM clM := ⟨hR0, hReach, hE⟩
      refine ⟨.div fun _ => .ok {}, ?_, ?_⟩
      · have hD : DivV (tv F cvM K) := by
          refine DivV_of_closed (fun t => ∃ μ x cv cl K', NoEndF3 (VStepsN q F) (VStepN q F) F m o R P μ x cv cl ∧
            t = tv F cv K') ?_ ⟨_, _, _, _, K, hN0, rfl⟩
          rintro t ⟨μ, x, cv, cl, K1, hN, rfl⟩
          obtain ⟨μ', x', cv', cl', K', hN', h⟩ := (noEndF3_step (Ss := VStepsN q F) (S1 := VStepN q F) hT h1s F m o R P rfl hRs hPs hPx hN).1 K1
          exact ⟨_, ⟨μ', x', cv', cl', K', hN', rfl⟩, h⟩
        obtain ⟨Y, hY0, hY⟩ := hD
        refine ObsV_div_of_TauTo _ (fun i => ITree.bind (Y i) mainK) (h0.trans (TauTo.bind_left hY0 mainK)) ?_
        intro i
        have := TauTo.bind_left (hY i) mainK
        rwa [bind_tau] at this
      · have hdiv : (Module.call {} m ⟨.fn f, [], [], {}⟩).run o s1 = .div Str.empty := by
          rw [Module.call_fn {} m hf,
            run_bind_ret (Equiv.Sim.L.run_enterFn_norec hf hok hnr (by simp [FrameRoom]))]
          exact runBM_divR m o (fun cl => ∃ μ x cv, NoEndF3 (VStepsN q F) (VStepN q F) F m o R P μ x cv cl)
            (fun cl ⟨μ, x, cv, hN⟩ => (noEndF3_step (Ss := VStepsN q F) (S1 := VStepN q F) hT h1s F m o R P rfl hRs hPs hPx hN).2)
            ⟨_, _, _, hN0⟩ rfl rfl rfl
        rw [Equiv.Sim.L.ObsL_div (Equiv.Sim.L.runAt_of_call_div hi hdiv)]
        exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => Iff.rfl⟩
  obtain ⟨oV, hV, -⟩ := key Orc.zero
  refine ⟨f, pure [], Glue.startL_main0 hmi hf hty, oV, hV, fun o => ?_⟩
  obtain ⟨oV', hV', hA⟩ := key o
  rwa [ObsV.unique hV hV']

/-- **`argv[0]` is Vellvm's**: when LLVM2Lean's `@main` is `i32 main(i32, ptr)`, the file name
LLVM2Lean passes as
`argv[0]` is `"todo"`, the one Vellvm's `build_main_args` uses. Both sides allocate `argv`: the
array maps to LLVM2Lean's `argvSetup` array, and its pointer bytes force the string to map to
LLVM2Lean's string block, whose bytes agree only at `"todo"`. For `i32 main()` it says nothing
(`argcFileOk_of_main0`).

The premise states what Vellvm models; it is not a narrowing chosen here. Vellvm fixes
`argv = ["todo"]` in its own entry: `VellvmDriver/Main.lean:31` (`| [] => .ok (files, ["todo"], src)`),
passed to `TopLevel.interpreter` (`Whole/Defs.lean:49`) and built by `build_main_args`
(`Vellvm/Semantics/TopLevel.lean:210`). It is a separate premise of `equiv_F3` and `equiv_F3fr`
not part of `FileOk` or `RunHypF3`. Instance: `argcFileOk_todo`, e.g.
`stage0/fidelity/mainargs.ll` (`i32 @main(i32 %argc, ptr %argv)`) run with file `"todo"`.
Mutation: `not_argcFileOk_x`, the same `@main` with file `"x"`. -/
def ArgcFileOk (m : Module) (file : String) : Prop :=
  ∀ f fn, mainIdx m = some f → m.funcs[f]? = some fn →
    fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩ → file = "todo"

theorem argcFileOk_of_main0 {m : Module} {f : FnId} {fn : Func} (file : String)
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn) (hty : fn.ty = ⟨[], .int 32, false⟩) :
    ArgcFileOk m file := by
  intro f' fn' hmi' hf' hty'
  rw [hmi] at hmi'; cases hmi'; rw [hf] at hf'; cases hf'; rw [hty] at hty'; cases hty'

theorem argcFileOk_todo (m : Module) : ArgcFileOk m "todo" := fun _ _ _ _ _ => rfl

/-- **Mutation**: at an argc `@main`, any other file name breaks `ArgcFileOk`. -/
theorem not_argcFileOk {m : Module} {f : FnId} {fn : Func} {file : String} (hne : file ≠ "todo")
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) : ¬ ArgcFileOk m file :=
  fun h => hne (h f fn hmi hf hty)

/-- **Mutation** (rule 6): file `"x"` at an argc `@main` (e.g. `mainargs.ll`) breaks `ArgcFileOk`. -/
theorem not_argcFileOk_x {m : Module} {f : FnId} {fn : Func}
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) : ¬ ArgcFileOk m "x" :=
  not_argcFileOk (by decide) hmi hf hty

open Equiv.Whole.GlueF1 (tv DivV DivV_of_closed restL runBM_run_eq callee_enter)

/-- `mainPosArgc` is `@main`'s `VMainEntry` position when `@main` takes exactly `(argc, argv)`:
the varargs struct is empty (`Run_function_va`'s alloca/store of `{}` are `callSt`'s). -/
theorem vMainEntry_argc (q : mcfg dtyp) (F : Vellvm.Utils.IntMaps.IntMap function_denotation)
    (fv : dvalue) (s0 : FusedS) (pv : ptr) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hmain : df ∈ q.m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hfv : lookup_defn fv F = some (denote_function df))
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hlen : (df_args df).length = 2) :
    Equiv.Whole.RunHypF3.VMainEntry q F fv (mainArgs pv) s0 (mainPosArgc df b0 s0 pv) := by
  refine ⟨df, b0, List.zip (df_args df) (mainArgs pv), [], _, _, _, hmain, hn, hfv, hb0,
    combine_lists_varargs_eq _ _ (by simp [mainArgs, hlen]), alloca_ok _, store_ok _ _, ?_⟩
  rfl

/-- **E1 by lockstep with stack memory, `i32 main(i32, ptr)`** (`GlueF1.e1_main_argc_F1` with
`StepF3`). The lock receives `μ0` with the invariant `MemF3` at Vellvm's entry state `s0` and
LLVM2Lean's `s1.mem` (from `MemInvInitMain.memF3_init_argc`), and `argv` related at `μ0` (`PtrRel μ0.ι pv (.val pl)`): with the memory invariant the
map is the glue's, not the lock's. `hargv : file = "todo"`
(`ArgcFileOk`, H13): `memInv_init` relates `argv`'s string block only there. -/
theorem e1_main_argc_F3 (ι : PtrMap) (p : Equiv.Fragment.Prog) (m : Module) (file : String)
    (q : mcfg dtyp) (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hq : Equiv.Corr.lower p = q)
    (hg : q.m_globals = []) (hd : q.m_declarations = []) (hmain : df ∈ q.m_definitions)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main")) (hba : mcfg_block_addresses q = [])
    (hni : ∀ d ∈ q.m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hnd : (q.m_definitions.map fun d => dc_name (df_prototype d)).Nodup)
    (hcc : cconv_eqb CC_Ccc (anns_cconv (dc_annotations (df_prototype df))) = true)
    (hra : (dc_param_attrs (df_prototype df)).1 = [])
    (hpa : (dc_param_attrs (df_prototype df)).2.all List.isEmpty = true)
    (hfa : (dc_attrs (df_prototype df)).all Equiv.Fragment.inertFnAttr = true)
    (hlen : (df_args df).length = 2)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (f : FnId) (fn : Func) (hfile : FileOk file) (hargv : file = "todo")
    (hmi : mainIdx m = some f) (hf : m.funcs[f]? = some fn)
    (hty : fn.ty = ⟨[.int 32, .ptr], .int 32, false⟩) (hlpa : fn.paramAttrs.all (· == {}) = true)
    (hnr : m.funcs.toList.all (fun g => !g.attrs.norecurse) = true)
    (hsp : (fn.attrs.meet {}).speculatable = false)
    (hmem : (fn.attrs.meet {}).mem.argKinds = false)
    (hgl : m.globals = #[]) (hk : m.kernels = [])
    (hrun : RunHypF3 p)
    (hlock : ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (pv : ptr) (pl : Ptr) (s1 : St) (μ0 : MemMap),
      FunTable q F s0.2.2 →
      (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) → s0.2.1.2 = [] →
      s1.atexit.handlers = [] → s1.active = [] → (s1.mem.meta? pl.blk).isSome = true →
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) →
      (∃ a aid, pv = (a, some [aid])) → pl.tags = [] →
      MemF3 μ0 s0.1 s1.mem →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → PadG μ0 s1.mem →
      PtrRel μ0.ι pv (.val pl) →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (mainPosArgc df b0 s0 pv) (entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pv) s0)
          (entryL m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF3 q F m o R μ x cv cl) :
    E1 ι p m file := by
  letI : Who := Who.main
  have key : ∀ o : Orc, ∃ oV, ObsV (runV p) oV ∧ Agree (RetRel ι) oV
      (ObsL (runL m f (do return [.int 32 (.val 1), ← Equiv.Sim.L.argvSetupL file]) o)) := by
    intro o
    obtain ⟨F, fv, pa, s0, h1, hfv, hchk, hfs0, hls0, hpp, hnull, htab, ⟨μ, hV⟩, hprov⟩ :=
      Equiv.Ops.MemInvInitMain.interpreter_main_entry_F3 (link_all [p] []) q q.m_definitions df hq hg hd rfl
        hba hni hnd hmain hn
    obtain ⟨pl, s1, hs1, hh1, ha1, hm1, htg⟩ := Equiv.Sim.L.mainSetupL_argc1 f file hfile hgl hk o
    obtain ⟨hAF, hkind⟩ := Equiv.Sim.L.mainSetupL_argc1_af f file hfile hgl hk o hs1
    obtain ⟨μ0, hM1, hSB, hNC, hpr, hPC, hVA, hNS, hNP⟩ :=
      Equiv.Ops.MemInvInitMain.memInv_init_argc hgl hk hV f file hargv o pl s1 hs1
    have hM := Equiv.Ops.MemInvInitMain.memF3_of_init hM1 hSB hNC hPC hVA hNS hNP
    rw [← hpp] at hpr
    have hFT : FunTable q F s0.2.2 :=
      ⟨hnull, fun d hdm => let ⟨fv', h1', h2'⟩ := htab d hdm; ⟨fv', h1', h2'⟩⟩
    obtain ⟨R, ⟨n0, hR0⟩, hRs⟩ := hlock o F s0 pa pl s1 μ0 hFT hfs0 hls0 hh1 ha1 hm1 hkind
      ⟨_, _, hpp⟩ htg hM hAF hNS (hNP.padG s1.mem) hpr
    let cvM := entryV df b0 (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0
    let x0 := mainPosArgc df b0 s0 pa
    let clM := entryL m o f fn [.int 32 (.val 1), .ptr (.val pl)] s1 n0
    let K := retK df (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) Ret
    have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
      congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
    have hReach : Equiv.Whole.RunHypF3.Reach p F x0 := by
      refine ⟨fv, mainArgs pa, s0, x0, hrv ▸ h1, ?_, .refl _, ⟨⟨μ, hV⟩, ?_⟩, ⟨pa, rfl⟩⟩
      · rw [hq]; exact vMainEntry_argc q F fv s0 pa df b0 hmain hn hfv hb0 hlen
      · rw [hq, hprov]; omega
    have he : interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv (mainArgs pa)) s0 =
        VRun (mcfg_ctx F) (ITree.bind (mcfg_ctx F (Call (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa))) Ret) s0 := by
      rw [bind_ret_r]; rfl
    rw [he] at h1
    have h0 : TauTo (runV p) (ITree.bind (tv F cvM K) mainK) := by
      rw [hrv]
      exact h1.trans (TauTo.bind_left (callee_enter F (DTYPE_Base (DTYPE_I 32)) CC_Ccc fv (mainArgs pa) s0
        df b0 hfv hchk hcc hpa (by simp [mainArgs, hlen]) hb0 Ret) mainK)
    have hcall : (Module.call {} m ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩).run o s1 =
        restL m o clM :=
      (Equiv.Sim.L.run_call_main_argv hf hty hlpa hnr hsp hmem ha1 (by simp [FrameRoom]) hm1).trans
        (runBM_run_eq m o f fn _ _)
    rw [Glue.runL_argv]
    have hT : ∀ {a b c}, VStepsN q F a b → VStepsN q F b c → VStepsN q F a c := fun a b => a.trans b
    have h1s : ∀ {a b}, VStepN q F a b → VStepsN q F a b := fun h => .step h (.refl _)
    by_cases hE : ∃ res, EndsF3 (VStepsN q F) (VStepN q F) F m o id (fun _ _ => True) (fun _ _ _ => True) μ0 x0 cvM clM res
    · obtain ⟨res, hE⟩ := hE
      cases res with
      | ret v w st' s' μ' y =>
        obtain ⟨hV, ⟨⟨fm, hfm⟩, hls⟩, -, hL, hFB, -, hval, -⟩ := EndsF3.sem (Ss := VStepsN q F) (S1 := VStepN q F) hT h1s rfl hE
        refine ⟨.fin {} (.ret v), ?_, ?_⟩
        · rw [ObsV_TauTo (h0.trans (TauTo.bind_left (hV K) mainK))]
          refine (ObsV_TauTo (TauTo.bind_left (Run_retK (VRunner (mcfg_ctx F) (exc ⊕ dvalue)) df
            (DTYPE_Base (DTYPE_I 32)) (mainArgs pa) s0 st' v fm hra hfa hfm hls Ret) mainK) _ _).mpr ?_
          show ObsV (ITree.bind (VRun (mcfg_ctx F) (Ret (Sum.inr v)) _) mainK) _
          rw [VRun_ret, bind_ret_l]
          simp only [mainK, ITree.pure_eq, interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_ret, interp_state_ret, ObsV_Ret,
            and_self]
        · have hh : s'.atexit.handlers = [] := by rw [hFB.2.2.1]; exact hh1
          rw [Equiv.Sim.L.runMainL_of_call hs1 (hcall.trans hL) hh]
          simp only [Equiv.ObsL, L.events, L.finish, Agree, End.Agree, true_and]
          exact RetRel_indep μ'.ι ι v w hval
      | ub msg msg' s' =>
        obtain ⟨hV, hL⟩ := EndsF3.sem (Ss := VStepsN q F) (S1 := VStepN q F) hT h1s rfl hE
        refine ⟨.fin {} .ub, ?_, ?_⟩
        · rw [ObsV_TauTo (h0.trans (TauTo.bind_left (hV K) mainK))]
          have : ITree.bind (raiseUB msg : MCFGbot (FusedS × (exc ⊕ dvalue))) mainK = raiseUB msg :=
            bind_void _ _
          rw [this]; exact ObsV_raiseUB msg
        · rw [Glue.runMainL_of_call_err hs1 (hcall.trans hL)]
          simp only [Equiv.ObsL, L.events, L.finish, Agree, End.Agree, and_self]
    · let P := Equiv.Whole.RunHypF3.Reach p F
      have hPs : ∀ {a b}, P a → VStepsN q F a b → P b := fun ha hab => ha.steps (hq ▸ hab)
      have hPx : ∀ {a} (cv : SegV), P a → ¬ Equiv.Whole.RunHypF3.ExcusedVG (VStepsN q F) F a cv :=
        fun cv ha hx => runHyp_not_excused hrun ha (hq ▸ hx)
      have hN0 : NoEndF3 (VStepsN q F) (VStepN q F) F m o R P μ0 x0 cvM clM := ⟨hR0, hReach, hE⟩
      refine ⟨.div fun _ => .ok {}, ?_, ?_⟩
      · have hD : DivV (tv F cvM K) := by
          refine DivV_of_closed (fun t => ∃ μ x cv cl K', NoEndF3 (VStepsN q F) (VStepN q F) F m o R P μ x cv cl ∧
            t = tv F cv K') ?_ ⟨_, _, _, _, K, hN0, rfl⟩
          rintro t ⟨μ, x, cv, cl, K1, hN, rfl⟩
          obtain ⟨μ', x', cv', cl', K', hN', h⟩ := (noEndF3_step (Ss := VStepsN q F) (S1 := VStepN q F) hT h1s F m o R P rfl hRs hPs hPx hN).1 K1
          exact ⟨_, ⟨μ', x', cv', cl', K', hN', rfl⟩, h⟩
        obtain ⟨Y, hY0, hY⟩ := hD
        refine ObsV_div_of_TauTo _ (fun i => ITree.bind (Y i) mainK) (h0.trans (TauTo.bind_left hY0 mainK)) ?_
        intro i
        have := TauTo.bind_left (hY i) mainK
        rwa [bind_tau] at this
      · have hdiv : (Module.call {} m ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩).run o s1 =
            .div Str.empty :=
          (Equiv.Sim.L.run_call_main_argv hf hty hlpa hnr hsp hmem ha1 (by simp [FrameRoom]) hm1).trans
            (runBM_divR m o (fun cl => ∃ μ x cv, NoEndF3 (VStepsN q F) (VStepN q F) F m o R P μ x cv cl)
              (fun cl ⟨μ, x, cv, hN⟩ => (noEndF3_step (Ss := VStepsN q F) (S1 := VStepN q F) hT h1s F m o R P rfl hRs hPs hPx hN).2)
              ⟨_, _, _, hN0⟩ rfl rfl rfl)
        rw [Equiv.Sim.L.ObsL_div (Equiv.Sim.L.runMainL_of_call_div hs1 hdiv)]
        exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun _ => Iff.rfl⟩
  obtain ⟨oV, hV, -⟩ := key Orc.zero
  refine ⟨f, _, Glue.startL_argv hmi hf hty, oV, hV, fun o => ?_⟩
  obtain ⟨oV', hV', hA⟩ := key o
  rwa [ObsV.unique hV hV']

end Equiv.Whole.GlueF3
