import Equiv.Whole.RelF2
import Equiv.Whole.GlueF3
import Equiv.Corr.FragmentF3
import Equiv.Sim.IotaMono
import Equiv.Ops.LiveBound
import Equiv.Whole.RunHypF3Align
import Equiv.Ops.MemF3
import Equiv.Sim.AtomF3

/-!
# The relation `R_F3` closed under `StepF3`

Definitions are complete. Proved:
`valRel_mono`/`envRel_mono`/`argsRel_mono` (from `Equiv.Sim.IotaMono`), `memInv_pushMem`,
`memInv_callSt`, `ptrFragCanon_callSt`, `accAlign_of_align` (D-0050; checked by
`GlueF3.valignFails_not_reach`), and `lock_main0_F3`; the other theorems are
`sorry`. `R_F3_callee_entry` and `R_F3_main_entry0` are proved,
with `LogMatch`/`ArgsLive` premises (`argsLive_of_localsLive`). `R_F3` is `RelF2.R_F2` with
three changes:

* **Indexed by a `MemMap` `μ`.** Values and environments are related at `μ.ι`; a step moves to
  any `μ' ≥ μ` (`MemMap.Le`), so the relations must be monotone in the map: `valRel_mono`,
  `envRel_mono`, `argsRel_mono` (needed for `MidBlockF3`'s environment after a call, Vellvm's saved
  caller locals, and the arguments at a callee's entry).
* **The memory invariant.** Both block states carry `Ops.MemInv μ`
  between Vellvm's memory and LLVM2Lean's `mem`, at the state that the next step starts from.
* **`SizeBound μ s.mem`** (`Ops.LiveBound`): every alive
  mapped LLVM2Lean block is at most twice its Vellvm allocation. With `NoCopy` (a lemma premise)
  and `MemRel` it gives `liveBytes ≤ 2·VLive`, which turns `RunHypF3.MemBound` (stated on
  Vellvm's side, `VLive + request ≤ BV = B/2`) into the absence of LLVM2Lean's alloca OOM
  (`alloca_ne_oom_of_V`). It is preserved by `SizeBound.push/pop/store/alloca`.
* **`PtrFragCanon μ σ s.mem`** (`Ops.PtrRun`, `MemF3`): the fragments of one
  LLVM2Lean pointer are paired with fragments of one Vellvm pointer, which `load_sim3` needs to
  rebuild a loaded pointer. `NoCopy` is not carried: the glue derives it from the decider (no
  `byval` in F3).
* **`MemF3 μ σ s.mem`** (`Equiv/Ops/MemF3.lean`):
  `AtBlockF3`/`MidBlockF3` carry the whole invariant of F3's code step (`InstrF3.prefix_sim3`)
  in place of `MemInv ∧ SizeBound ∧ PtrFragCanon`: those three plus `NoCopy`, `VAddrBound`
  (Vellvm's mapped bases in `(0, 2^63)`, no byte at `0`), `nofrag` (no stack byte is a pointer
  fragment) and `padG` (`μ.pad` names only existing non-stack blocks). So a block's state is handed
  to `prefix_sim3` as is. Function entry and exit keep every field (`MemF3.push`, `MemF3.pop`).
  The entries (`R_F3_callee_entry`, `R_F3_main_entry0`) and the F3 locks take `MemF3` itself in
  place of `MemInv ∧ SizeBound ∧ PtrFragCanon`: the callee
  entry pushes it (`NoCopy.push`, `VAddrBound.pushFrame`, `MemF3.nofrag_pushFrame`; `padG` reads
  only block records), the caller's `MemF3` coming from its `AtBlockF3`/`MidBlockF3`. At `@main`
  the glue gets it from `MemInvInitMain.memF3_init_main0_pushed` / `memF3_init_argc`. Mutations of
  the new fields: `Equiv/Ops/MemF3Examples.lean`.
* **`FramesF3`** is `RelF1.FramesF1` without `TopFrameEmpty`: an `alloca` adds a block to the
  callee's top frame. F1 uses `TopFrameEmpty` for `tail` calls; F3 admits `tail` only in a
  function without `alloca` (D-0021, `InF3D` docstring), where the top frame is still empty. That
  last fact is `FramesF3`'s final conjunct: in a function with no
  `alloca` (`hasAllocaL fn = false`) the top frame is `TopFrameEmpty`.

`R_F3`'s parts `HeadF1`, `FramesV` are `RelF1`'s, `AtBlockF3` reads φ-values with
`AtomF3.phiVals3` (F2's `phiVals2` with `null`, at any depth: F3's φs admit `ptr`/`null`).
The code step covers `load`/`store`/`alloca`/`gep`.

Duplication: `AtBlockF3`/`MidBlockF3` copy `AtBlockF2`/`MidBlockF1` with the map and the
invariant.
-/

namespace Equiv.Whole.RelF3

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock findBlock phiIds codeSlots CodeRel InF3D InF3L)
open Equiv.Ops (MemInv)
open Equiv.Ops.LiveBound (SizeBound)
open Equiv.Ops (PtrFragCanon MemF3)

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF3 (StepF3 mainPos0 mainPosArgc)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.Scope (vblockOf)
open Equiv.Whole.RelF1 (HeadF1 FramesV nCalls)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Sim.InstrF2 (phiVals2)
open Equiv.Sim.AtomF3 (phiVals3)
open Equiv.Whole.GlueF3 (StackKept FixedKept)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## Monotonicity in the pointer map -/

/-- The pointer-map part of `MemMap.Le` (`Bridge.PtrLe`). -/
abbrev PtrLe (ι ι' : PtrMap) : Prop := Equiv.Bridge.PtrLe ι ι'

theorem valRel_mono {ι ι' : PtrMap} (h : PtrLe ι ι') {dt : dtyp} {v : dvalue} {w : Val}
    (hv : ValRel ι dt v w) : ValRel ι' dt v w :=
  Equiv.Sim.IotaMono.valRel_mono h hv

theorem envRel_mono {ι ι' : PtrMap} (h : PtrLe ι ι') {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : rmap dvalue} {ρ : Env} (he : EnvRel ι sc Γ l ρ) : EnvRel ι' sc Γ l ρ :=
  Equiv.Sim.IotaMono.envRel_mono h he

theorem argsRel_mono {ι ι' : PtrMap} (h : PtrLe ι ι') {args : List (dtyp × dvalue)}
    {tys : List Ty} {vs : List Val} (ha : ArgsRel ι args tys vs) : ArgsRel ι' args tys vs :=
  Equiv.Sim.IotaMono.argsRel_mono h ha

/-! ## The relation -/

/-- **LLVM2Lean's frame invariants, F3**: `RelF1.FramesF1` without `TopFrameEmpty`, and
LLVM2Lean's effect check skipped (`s.accessFree`, `InstrF3` premise `hA`).
Dropping `TopFrameEmpty` is sound because of D-0021's clause: `tail` only in a function without
`alloca`. That is `FragmentX.callX`'s `ANN_tail Tail => !hasAlloca`, which `InF3` inherits from
`FragX`, and `lower_F3` carries it to `Corr.callOkD3`'s `ANN_tail Tail => !ha` on Vellvm's AST.
It excludes one corpus program, c01-tail-hide.dse.ll. The last conjunct
keeps the fact that clause relies on: a function with no `alloca` keeps its top frame empty
(`RelF3Examples.not_framesF3_top`). -/
def FramesF3 (m : Module) (g : FnId) (s0 s : St) : Prop :=
  (∃ fr, s.mem.frames = fr :: s0.mem.frames) ∧ s.active = g :: s0.active ∧
    (∃ x, s.acts = x :: s0.acts) ∧ s.atexit = s0.atexit ∧ activeOK m s ∧ s.accessFree = true ∧
    (∀ fn, m.funcs[g]? = some fn → Equiv.Corr.hasAllocaL fn = false → TopFrameEmpty s.mem)

/-! ## Locals and the alloca log (`LocalsLive`, ExcusedRest) -/

/-- The allocation ids of the pointers in a Vellvm value, at any depth of an aggregate. -/
def dvAids : dvalue → List N
  | DVALUE_Base (DVALUE_Pointer a) => (Equiv.Bridge.VPtr.aid? a).toList
  | DVALUE_Base _ => []
  | DVALUE_Struct _ fs => dvAidsL fs
  | DVALUE_Array _ es => dvAidsL es
where
  dvAidsL : List dvalue → List N
    | [] => []
    | v :: vs => dvAids v ++ dvAidsL vs

/-- The pointer leaves of a Vellvm value, at any depth of an aggregate. -/
def dvPtrs : dvalue → List Equiv.Bridge.VPtr
  | DVALUE_Base (DVALUE_Pointer a) => [a]
  | DVALUE_Base _ => []
  | DVALUE_Struct _ fs => dvPtrsL fs
  | DVALUE_Array _ es => dvPtrsL es
where
  dvPtrsL : List dvalue → List Equiv.Bridge.VPtr
    | [] => []
    | v :: vs => dvPtrs v ++ dvPtrsL vs

/-- An LLVM2Lean value has a pointer leaf without provenance (`PPtr.noprov`), at any depth. -/
def valNoprov : Val → Bool
  | .ptr (.noprov ..) => true
  | .vec ls => valNoprovL ls
  | .agg es => valNoprovL es
  | _ => false
where
  valNoprovL : List Val → Bool
    | [] => false
    | v :: vs => valNoprov v || valNoprovL vs

/-- `aid` is mapped to a block of kind `global`: in F3 (no globals) only `argv`'s array, which
LLVM2Lean's driver allocates with `allocGlobal` (`Interp.lean:504-513`, `argvSetup`); `ArgvUnused`
keeps it unused. It is broad (any block of kind `global`): in F3 these are
`argv`'s array and string only. F4, which has globals, must split it into `argv`'s and the
module's globals. -/
def GlobalAid (μ : MemMap) (mem : Mem) (aid : N) : Prop :=
  ∃ b r k, μ.ι.blockOf aid = some (b, r) ∧ mem.meta? b = some k ∧ k.kind = .global

/-- **The alloca log matches `μ` and LLVM2Lean's blocks** (L2): `GlueF3.LogMatch`, carried by
`StepF3G`'s return and resume. -/
abbrev LogMatch : MemMap → VPos → Mem → Prop := Equiv.Whole.GlueF3.LogMatch

/-- **The top frame's pointers are to live logged stack blocks** (for
`load_sim3`/`gep_sim3`/`store_sim3`), at the position `x`, LLVM2Lean's block
environment `ρ` and memory `mem`:
* (L0) every pointer leaf of a local of `x`'s state has a single allocation (`(a, some [aid])`) or
  the empty provenance `(a, some [])`: `null` (`EXP_Null`) or a `gep` off it (Vellvm's
  `handle_gep_ptr` keeps the provenance, `Operations/Gep.lean:219`; LLVM2Lean's `⟨0, a, []⟩`,
  `PtrRel.nullBlock a`). No wildcard provenance (`none`);
* (L4) no value of `ρ` has a provenance-free pointer leaf (`PPtr.noprov`). With `EnvRel`'s
  `PtrRel`, a related pointer is then `PtrRel.alloc` or `PtrRel.nullBlock` (case (a));
* (L1) every allocation a pointer in a local points to (at any depth) is in the log, or is `argv`'s
  (`GlobalAid`);
* (L3) the block of each such logged allocation is alive, not hidden by a `tail` call, writable,
  a stack block owned by a frame of `mem` (`∃ fr ∈ mem.frames, b ∈ fr.blks`), and carries no
  initialiser padding (`∀ o, μ.pad b o = false`; `μ.pad` is only on global blocks, case (d)). These
  last two are `InstrF3.LiveStackPtr`'s, so (L0)+(L1)+(L3) give
  `InstrF3.LocalsLive μ mem argv l` at the locals once `argv`'s aid is only in `argv` (ArgvUnused);
* (L2) `LogMatch`.

These hold in F3: no `inttoptr` (no provenance-free pointer is made), memory holds no pointer
(`memTyD`), returns carry none (`protoX`), `tail` is used only in a function without `alloca`
(`callOkD3`, D-0021) and there are no globals, so a local pointer is `null`, an `alloca` of the
current frame or a pointer argument from a live caller frame. -/
def LocalsLive (μ : MemMap) (x : VPos) (ρ : Env) (mem : Mem) : Prop :=
  (∀ i v, Maps.lookup i (locals x.st) = some v → ∀ p ∈ dvPtrs v,
    (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧
  (∀ w ∈ ρ.toList, valNoprov w = false) ∧
  (∀ i v, Maps.lookup i (locals x.st) = some v → ∀ aid ∈ dvAids v,
    GlobalAid μ mem aid ∨
    ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧
      (∃ fr ∈ mem.frames, b ∈ fr.blks) ∧ ∀ o, μ.pad b o = false) ∧
  LogMatch μ x mem

/-- **A call's pointer arguments are live** (gap (B) on `R_F3_callee_entry`): the
L0/L1/L3 clauses of `LocalsLive` for the argument values `args` against the log `x.log` (the
caller's, which `VStep.call` keeps) and LLVM2Lean's memory `mem` before `enterSt`, and no
provenance-free pointer among LLVM2Lean's arguments `vs` (L4). At a call site the caller's
`LocalsLive` gives it when the pointer operands are locals or `null` (F3 has no other constant
pointer). -/
def ArgsLive (μ : MemMap) (x : VPos) (mem : Mem) (args : List (dtyp × dvalue)) (vs : List Val) :
    Prop :=
  (∀ a ∈ args, ∀ p ∈ dvPtrs a.2, (∃ aid, p.2 = some [aid]) ∨ p.2 = some []) ∧
  (∀ w ∈ vs, valNoprov w = false) ∧
  (∀ a ∈ args, ∀ aid ∈ dvAids a.2,
    GlobalAid μ mem aid ∨
    ∃ le b k, x.log aid = some le ∧ μ.ι.blockOf aid = some (b, le.base) ∧ mem.meta? b = some k ∧
      k.live = .alive ∧ k.hidden = false ∧ k.readOnly = false ∧ k.kind = .stack ∧
      (∃ fr ∈ mem.frames, b ∈ fr.blks) ∧ ∀ o, μ.pad b o = false)

/-- Instance: no arguments. -/
theorem argsLive_nil (μ : MemMap) (x : VPos) (mem : Mem) : ArgsLive μ x mem [] [] := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- Mutation: an argument pointing to an allocation that is neither logged nor `argv`'s. -/
theorem not_argsLive_unlogged (μ : MemMap) (x : VPos) (mem : Mem) (a : Z) (aid : N)
    (hlog : x.log aid = none) (hg : ¬ GlobalAid μ mem aid) :
    ¬ ArgsLive μ x mem [(DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer (a, some [aid])))] [] := by
  intro ⟨_, _, h1⟩
  rcases h1 _ (List.mem_singleton_self _) aid (by simp [dvAids, Equiv.Bridge.VPtr.aid?]) with
    h | ⟨le, _, _, hle, _⟩
  · exact hg h
  · rw [hlog] at hle; cases hle

/-- Instance: at an entry position with an empty log (`mainPos0`, `mainPosArgc`) and no pointer
local, `LocalsLive` holds for every map and memory. -/
theorem localsLive_of_noPtr (μ : MemMap) (x : VPos) (mem : Mem) (hlog : ∀ aid, x.log aid = none)
    (hl : ∀ i v, Maps.lookup i (locals x.st) = some v → dvPtrs v = [] ∧ dvAids v = []) :
    LocalsLive μ x #[] mem := by
  refine ⟨fun i v hv p hp => ?_, fun w hw => ?_, fun i v hv aid ha => ?_, fun aid le h => ?_⟩
  · rw [(hl i v hv).1] at hp; cases hp
  · simp at hw
  · rw [(hl i v hv).2] at ha; cases ha
  · rw [hlog aid] at h; cases h

/-- Mutation: a pointer local whose allocation is neither logged nor `argv`'s breaks
`LocalsLive` (L1). -/
theorem not_localsLive_unlogged (μ : MemMap) (x : VPos) (ρ : Env) (mem : Mem) (i : raw_id) (a : Z)
    (aid : N) (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))))
    (hlog : x.log aid = none) (hg : ¬ GlobalAid μ mem aid) : ¬ LocalsLive μ x ρ mem := by
  intro ⟨_, _, h1, _⟩
  rcases h1 i _ hv aid (by simp [dvAids, Equiv.Bridge.VPtr.aid?]) with h | ⟨le, _, _, hle, _⟩
  · exact hg h
  · rw [hlog] at hle; cases hle

/-- Mutation (L4): a provenance-free pointer in LLVM2Lean's environment (what `inttoptr` would
make; F3 has none) breaks `LocalsLive`. -/
theorem not_localsLive_noprov (μ : MemMap) (x : VPos) (mem : Mem) (a : BitVec 64) :
    ¬ LocalsLive μ x #[.ptr (.noprov a)] mem := by
  intro ⟨_, h4, _⟩
  have := h4 (.ptr (.noprov a)) (List.mem_singleton_self _)
  simp [valNoprov] at this

/-- Instance (L0): a local holding `getelementptr i8, ptr null, i64 4`, i.e.
Vellvm's `(a, some [])` (`a = 4`), at an empty log satisfies `LocalsLive`. -/
theorem localsLive_nullOff (μ : MemMap) (x : VPos) (mem : Mem) (a : Z) (hlog : ∀ aid, x.log aid = none)
    (hl : ∀ i v, Maps.lookup i (locals x.st) = some v → v = DVALUE_Base (DVALUE_Pointer (a, some []))) :
    LocalsLive μ x #[] mem := by
  refine ⟨fun i v hv p hp => ?_, fun w hw => ?_, fun i v hv aid ha => ?_, fun aid le h => ?_⟩
  · rw [hl i v hv] at hp; simp [dvPtrs] at hp; subst hp; exact Or.inr rfl
  · simp at hw
  · rw [hl i v hv] at ha; simp [dvAids, Equiv.Bridge.VPtr.aid?] at ha
  · rw [hlog aid] at h; cases h

/-- Mutation (L0): a wildcard-provenance pointer local (`(a, none)`) breaks `LocalsLive`. -/
theorem not_localsLive_wild (μ : MemMap) (x : VPos) (ρ : Env) (mem : Mem) (i : raw_id) (a : Z)
    (hv : Maps.lookup i (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a, none)))) :
    ¬ LocalsLive μ x ρ mem := by
  intro ⟨h0, _⟩
  rcases h0 i _ hv (a, none) (by simp [dvPtrs]) with ⟨_, h⟩ | h <;> simp at h

/-! ## The frame invariants next to `LocalsLive` (the LocalsLive bridge) -/

/-- **Every mapped stack allocation is logged**: `GlueF3.StackLogged`, so that
`StepF3G`'s return and resume carry it. -/
abbrev StackLogged : MemMap → VPos → Mem → Prop := Equiv.Whole.GlueF3.StackLogged

/-- **Only `argv` points to a global block** (`R_F3`'s form of D-0020): no allocation of a pointer
in a local other than `ex` (`Corr.argvOf d`, `@main`'s `argv`; `none` elsewhere) is `GlobalAid`. F3
has no globals, so only `argvSetup`'s blocks are global, and `FragX.argvUnused` keeps `argv` out of
every operand. With it, `LocalsLive`'s (L1) gives `InstrF3.LocalsLive`'s `LiveStackPtr` outside
`ex` (`LiveBridgeF3.instrLive_of_relLive`). -/
def ArgvOnly (μ : MemMap) (ex : Option local_id) (x : VPos) (mem : Mem) : Prop :=
  ∀ i v, Maps.lookup i (locals x.st) = some v → ex ≠ some i → ∀ aid ∈ dvAids v, ¬ GlobalAid μ mem aid

/-- **Padding only on existing non-stack blocks** (`InstrF3.MemF3.padG`): `μ.pad` never changes
(`MemMap.Le.pad`) and no block changes kind, so it holds from the entry
on (F3's entry map has no padding: no globals). `GlueF3.PadG`. -/
abbrev PadG : MemMap → Mem → Prop := Equiv.Whole.GlueF3.PadG

/-- `GlueF3.StackAlignPos`, so that `StepF3G`'s return and resume carry `AlignInv`. -/
abbrev StackAlignPos : MemMap → Mem → Prop := Equiv.Whole.GlueF3.StackAlignPos

/-- `GlueF3.LogAlignPos` (moved with `AlignInv`). -/
abbrev LogAlignPos : (N → Option Equiv.Whole.RunHypF3.LogE) → Prop := Equiv.Whole.GlueF3.LogAlignPos

/-- **The alignment facts of the walk position**: `GlueF3.AlignInv`, so that `StepF3G`'s
return gives the callee's and the caller's resume takes it. -/
abbrev AlignInv : MemMap → VPos → Mem → Prop := Equiv.Whole.GlueF3.AlignInv

/-- **`R_F3`'s invariant at the block's environment and memory**: `LocalsLive`, `StackLogged`,
`ArgvOnly` at `ex`, `PadG` and `AlignInv`. -/
def LiveF3 (μ : MemMap) (ex : Option local_id) (x : VPos) (ρ : Env) (mem : Mem) : Prop :=
  LocalsLive μ x ρ mem ∧ StackLogged μ x mem ∧ ArgvOnly μ ex x mem ∧ PadG μ mem ∧ AlignInv μ x mem

/-- **`R_F3`'s invariant at the block's environment and memory, with the caller's stack**:
`LiveF3`, and `StackKept cl.s0.mem mem`: the alive, unhidden stack blocks of the frames of the
caller's memory at the call (the segment's entry state `cl.s0`) keep their records.
It holds at the entry (`enterSt` changes no record), code steps keep block records,
and a nested call's resume composes (`StackKept s1.mem s2.mem`, with `s1.mem.frames` extending
`cl.s0.mem.frames`). The terminator's return needs it for `StepF3G`'s `StackKept cl.s0.mem s'.mem`:
without it nothing links `cl.s0.mem` to the callee's memory (`RelF3Examples.not_invF3_dead`).
`FixedKept cl.s0.mem mem` likewise gives the return's `FixedKept`: no block
changes its fixed fields (`RelF3Examples.not_invF3_fixed`). -/
def InvF3 (μ : MemMap) (ex : Option local_id) (x : VPos) (cl : SegL) (ρ : Env) (mem : Mem) : Prop :=
  LiveF3 μ ex x ρ mem ∧ StackKept cl.s0.mem mem ∧ FixedKept cl.s0.mem mem

/-- `InvF3`'s `StackKept` at a function entry: `enterSt` pushes a frame and changes no block record. -/
theorem stackKept_enterSt (cfg : SemCfg) (g : FnId) (a : FnAttrs) (s : St) :
    StackKept s.mem (haveI : Who := Who.main; enterSt cfg g a s).mem :=
  fun _ _ _ _ k hk hl hh _ =>
    ⟨k, by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk, hl, hh, rfl⟩

/-- `InvF3`'s `FixedKept` at a function entry: `enterSt` changes no block record. -/
theorem fixedKept_enterSt (cfg : SemCfg) (g : FnId) (a : FnAttrs) (s : St) :
    FixedKept s.mem (haveI : Who := Who.main; enterSt cfg g a s).mem :=
  fun _ k hk => ⟨k, by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk, rfl⟩

/-! ### `InvF3`'s `StackKept ∧ FixedKept` across a segment

The shared helpers for the pieces of the preservation proof: entry (`stackKept_enterSt`,
`fixedKept_enterSt`), code steps (`keepF3_of_meta`, from `InstrF3.CodeKeep`'s block-record
conjunct `hK.2.1`), a nested call's resume (`keepF3_resume`), and `ret` (`StackKept.pop`/
`FixedKept.pop` in `atTerm_step3`). -/

/-- `InvF3`'s memory part: the caller's stack blocks and every block's fixed fields are kept
from the segment's entry memory `m0`. -/
abbrev KeepF3 (m0 m : Mem) : Prop := StackKept m0 m ∧ FixedKept m0 m

theorem KeepF3.refl (m : Mem) : KeepF3 m m := ⟨StackKept.refl m, FixedKept.refl m⟩

/-- **A code step keeps `KeepF3`**: a step that keeps every block record (`InstrF3.CodeKeep`'s
second conjunct, pass it as `hK.2.1`) keeps it from any earlier memory. -/
theorem keepF3_of_meta {m0 m m' : Mem} (h : KeepF3 m0 m)
    (hmeta : ∀ b k, m.meta? b = some k → m'.meta? b = some k) : KeepF3 m0 m' :=
  ⟨h.1.of_meta hmeta, h.2.of_meta hmeta⟩

/-- **A nested call's resume keeps `KeepF3`**: the caller's `KeepF3 m0 m1` at the call (`m1`'s
frames extend `m0`'s, `FramesF3`), composed with the resume's `StackKept m1 m2`/`FixedKept m1 m2`
(`StepF3G`'s alternative 4). -/
theorem keepF3_resume {m0 m1 m2 : Mem} (h01 : KeepF3 m0 m1) (hS : StackKept m1 m2)
    (hF : FixedKept m1 m2) (hfr : ∃ fr, m1.frames = fr :: m0.frames) : KeepF3 m0 m2 := by
  obtain ⟨fr, hfr⟩ := hfr
  refine ⟨h01.1.trans hS fun f hf b hb => ⟨f, ?_, hb⟩, h01.2.trans hF⟩
  rw [hfr]; exact List.mem_cons_of_mem _ hf

/-- `InvF3` from its `LiveF3` part and `KeepF3` (and back: `InvF3` is `LiveF3 ∧ KeepF3`). -/
theorem invF3_of_keep {μ : MemMap} {ex : Option local_id} {x : VPos} {cl : SegL} {ρ : Env}
    {mem : Mem} (hL : LiveF3 μ ex x ρ mem) (hK : KeepF3 cl.s0.mem mem) : InvF3 μ ex x cl ρ mem :=
  ⟨hL, hK.1, hK.2⟩

theorem InvF3.keep {μ : MemMap} {ex : Option local_id} {x : VPos} {cl : SegL} {ρ : Env}
    {mem : Mem} (h : InvF3 μ ex x cl ρ mem) : KeepF3 cl.s0.mem mem := ⟨h.2.1, h.2.2⟩

/-- **`ArgsLive` at a call site**: when every argument is the value of a local of the caller's
position `x` or empty-provenance only (`null` or a gep off it: pointer leaves `(a, some [])`, no
allocation; N19), and every LLVM2Lean
argument value is in the caller's environment `ρ` or provenance-free-pointer free, the caller's
`LocalsLive` gives `ArgsLive` at any position `x'` with `x`'s log (the callee's entry position). -/
theorem argsLive_of_localsLive {μ : MemMap} {x x' : VPos} {ρ : Env} {mem : Mem}
    {args : List (dtyp × dvalue)} {vs : List Val} (hL : LocalsLive μ x ρ mem)
    (hlog : x'.log = x.log)
    (ha : ∀ a ∈ args, (∃ i, Maps.lookup i (locals x.st) = some a.2) ∨
      ((∀ p ∈ dvPtrs a.2, p.2 = some []) ∧ dvAids a.2 = []))
    (hv : ∀ w ∈ vs, w ∈ ρ.toList ∨ valNoprov w = false) :
    ArgsLive μ x' mem args vs := by
  obtain ⟨h0, h4, h1, _⟩ := hL
  refine ⟨fun a hm p hp => ?_, fun w hw => ?_, fun a hm aid hai => ?_⟩
  · rcases ha a hm with ⟨i, hi⟩ | ⟨hn, _⟩
    · exact h0 i _ hi p hp
    · exact Or.inr (hn p hp)
  · rcases hv w hw with h | h
    · exact h4 w h
    · exact h
  · rcases ha a hm with ⟨i, hi⟩ | ⟨_, hn⟩
    · rw [hlog]; exact h1 i _ hi aid hai
    · rw [hn] at hai; cases hai

/-- **The run machine's position is the block's** (the link between `R_F3`'s position `x` and the
block state named inside `AtBlockF3`/`MidBlockF3`): `x`'s top frame is at block `cur`, with code
`c` and terminator `t` left, in state `st`. `none` (RelF4's use) asks nothing. Without it the
per-case lemmas of `blockLockF3_of_sim` cannot step `x` (`VStep.instr` reads `x.top.code`). -/
def PosAt (x? : Option VPos) (cur : block_id) (c : code dtyp)
    (t : Equiv.Whole.RunHypF3.VTermT) (st : FusedS) : Prop :=
  ∀ x, x? = some x → x.top.cur = cur ∧ x.top.code = c ∧ x.top.term = t ∧ x.st = st

/-- **At a block's entry, F3**: `RelF2.AtBlockF2` at `μ.ι`, with `FramesF3` and the memory
invariant between the two states. -/
def AtBlockF3 (μ : MemMap) (m : Module) (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef)
    (cv : SegV) (cl : SegL) (inv : Env → Mem → Prop := fun _ _ => True)
    (x? : Option VPos := none) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (vs : List (local_id × dvalue))
      (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    cv.seg = denote_block vb cv.fr cv.va ∧
    w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    phiVals3 (locals cv.st) cv.fr vb.blk_phis = some vs ∧
    EnvRel μ.ι sc0 (cl.fn.inCtx lb ++ b.params.toArray) (addAll (locals cv.st) vs) ρ ∧
    FramesV genv cv.s0 cv.st ∧ FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ cv.st.1 s.mem ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = blockL m o cl.f cl.fn (lb, ρ) s X) ∧
    nCalls vb.blk_code ≤ cl.fuel ∧
    PosAt x? vb.blk_id vb.blk_code vb.blk_term (withLocals cv.st (addAll (locals cv.st) vs))

/-- **In a block, after a call, F3**: `RelF1.MidBlockF1` at `μ.ι`, with `FramesF3` and the memory
invariant at the resumed states. -/
def MidBlockF3 (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (cv : SegV) (cl : SegL)
    (inv : Env → Mem → Prop := fun _ _ => True) (x? : Option VPos := none) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (pre rest : code dtyp)
      (isp isr : List Inst) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    vb.blk_code = pre ++ rest ∧ b.insts = isp ++ isr ∧
    CodeRel m (sc0 ++ codeSlots pre) rest isr ∧
    EnvRel μ.ι (sc0 ++ codeSlots pre)
      (cl.fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (ITree.bind (denote_code rest cv.va) (fun _ => denote_terminator vb.blk_term)) k)
          st)) ∧
    FramesV genv cv.s0 st ∧ FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ inv ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (instsB {} m X cl.f cl.fn lb b.term ρ isr)).run o s) ∧
    nCalls rest ≤ cl.fuel ∧ PosAt x? vb.blk_id rest vb.blk_term st

/-- **The F3 block relation** (module docstring). The position `x` of Vellvm's run machine is
where the segment `cv` starts (`RunHypF3.SegAt`: `cv` runs, for every runner of `F`, to `x`'s code
and terminator in `x`'s state), so that `StepF3`'s alternative 5 is read at the relation's own
position. The invariants that link `x`'s callers and alloca log to the
frames and to `μ` are added with the proof bodies (`blockLockF3_of_sim`), except `LocalsLive`
(the top frame's pointers and the log against LLVM2Lean's environment and memory, at the block's `ρ` and `s.mem`),
which `load_sim3`/`gep_sim3` consume. -/
def R_F3 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  SegAt F cv x ∧
  ∃ (d : VDef) (w : FnWit), HeadF1 q ws m F genv w d cv cl ∧
    (AtBlockF3 μ m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x) ∨
      MidBlockF3 μ F m o genv w d cv cl (InvF3 μ (Equiv.Corr.argvOf d) x cl) (some x))

/-! ## LLVM2Lean's effect check at a function entry -/

/-- An F3 function carries only inert attributes (`funcL3`'s `inertAttrsL fn.attrs`), so its
entry pushes the `readwrite` act and `enterSt` keeps `accessFree` (`R_F3_callee_entry`). -/
theorem inF3L_attrs {m : Module} (hL : InF3L m) {g : FnId} {fn : Func}
    (hg : m.funcs[g]? = some fn) : Equiv.Corr.inertAttrsL fn.attrs = true := by
  obtain ⟨hb, -⟩ := hL
  simp only [Equiv.Corr.bodyF3L, Equiv.Corr.bodyL3?, Bool.and_eq_true] at hb
  have := Array.all_eq_true.mp hb.2 g (Array.getElem?_eq_some_iff.mp hg).1
  rw [(Array.getElem?_eq_some_iff.mp hg).2] at this
  simp only [Equiv.Corr.funcL3, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1.1.1.1

/-- Inert attributes (`inertAttrsL`) met with the call site's `{}` have no `memory(...)` attribute;
so the entry activation is `readwrite` on both rights, the `errno` object's included
(`FnAttrs.act_rw`; LLVM2Lean `IR/Sem/State.lean`). -/
theorem inertAttrsL_meet_mem {a : FnAttrs} (ha : Equiv.Corr.inertAttrsL a = true) :
    (a.meet {}).mem = {} := by
  obtain ⟨x, y, z, n, o, rfl⟩ := (Equiv.Corr.inertAttrsL_iff _).1 ha
  cases x <;> cases y <;> cases z <;> cases n <;> cases o <;> decide

/-- `enterSt` at a function with inert attributes keeps `accessFree`: its act is `readwrite`, and it
neither tags nor touches the heap region. -/
theorem accessFree_enterSt_empty (g : FnId) (fn : Func) (s : St)
    (ha : Equiv.Corr.inertAttrsL fn.attrs = true) (h : s.accessFree = true) :
    (haveI : Who := Who.main; enterSt {} g (fn.attrs.meet {}) s).accessFree = true := by
  have hm := inertAttrsL_meet_mem ha
  simp [enterSt, StG.accessFree, FnAttrs.act, HeapReg.quiet, hm, MemEffects.uniform?] at h ⊢
  exact h

/-! ## Entries -/

/-- `MemInv` ignores LLVM2Lean's stack counters `used`/`peak` (what `pushMem` changes on top of
`pushFrame`). -/
theorem memInv_setUsed {μ : MemMap} {σ : state} {mem : Mem} (u p : Nat) (h : MemInv μ σ mem) :
    MemInv μ σ {mem with used := u, peak := p} where
  rel := h.rel.congr_L rfl rfl rfl
  prov := h.prov
  vframes := h.vframes
  vheap := h.vheap
  wf := { nonnull := h.wf.nonnull, contents := h.wf.contents, owned := h.wf.owned,
          unique := h.wf.unique, placed := h.wf.placed.of_blocks rfl }
  heapNotDead := h.heapNotDead
  globs := h.globs
  copyStack := h.copyStack

/-- `MemInv` survives LLVM2Lean's frame push (`MemInv.push` with `pushMem`'s fields). -/
theorem memInv_pushMem {μ : MemMap} {s : Equiv.Bridge.VState} {m : Mem} (h : MemInv μ s m)
    (cfg : SemCfg) (g : FnId) : MemInv μ s.push (pushMem cfg g m) := by
  have h' := h.push
  refine ⟨h'.rel.congr_L rfl rfl rfl, h'.prov, h'.vframes, h'.vheap, ?_, h'.heapNotDead.of_meta fun _ => rfl, h'.globs,
    h'.copyStack.of_meta fun _ => rfl⟩
  have hw := h'.wf
  have hp := hw.placed
  exact ⟨hw.nonnull, hw.contents, hw.owned, hw.unique,
    ⟨hp.null, hp.base, hp.disjoint, hp.marked⟩⟩

/-- `MemInv` at the callee's entry: Vellvm's `callSt` also bumps the provenance counter. -/
theorem memInv_callSt {μ : MemMap} {st1 : FusedS} {m : Mem} (h : MemInv μ st1.1 m)
    (dfg : definition dtyp (cfg dtyp)) (args : List (dtyp × dvalue)) (cfg : SemCfg) (g : FnId) :
    MemInv μ (callSt st1 dfg args).1 (pushMem cfg g m) := by
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7⟩, hp, ⟨v1, v2⟩, ⟨w1, w2, w3⟩, hw, hn, hg, hcs⟩ := memInv_pushMem h cfg g
  refine ⟨⟨r1, r2, r3, r4, r5, r6, r7⟩, hp.of_counter ?_, ⟨v1, v2⟩, ⟨w1, w2, w3⟩, hw, hn, hg, hcs⟩
  show st1.1.state_provenance.toNat ≤ (N.succ st1.1.state_provenance).toNat
  rw [Equiv.Bridge.Num.N_succ_toNat]; exact Nat.le_succ _

/-- `SizeBound` ignores `used`/`peak`. -/
theorem sizeBound_setUsed {μ : MemMap} {mem : Mem} (u p : Nat) (h : SizeBound μ mem) :
    SizeBound μ {mem with used := u, peak := p} := h

/-- `PtrFragCanon` ignores `used`/`peak`. -/
theorem ptrFragCanon_setUsed {μ : MemMap} {σ : state} {mem : Mem} (u p : Nat)
    (h : PtrFragCanon μ σ mem) : PtrFragCanon μ σ {mem with used := u, peak := p} := h

/-- `MemF3` ignores `used`/`peak`: `MemInv`'s `MemRel` and `Wf.placed` read only the block
records and contents, and the other fields read `meta?`/`byteAt`, which `used`/`peak` do not
change. -/
theorem memF3_setUsed {μ : MemMap} {σ : state} {mem : Mem} (u p : Nat) (h : MemF3 μ σ mem) :
    MemF3 μ σ {mem with used := u, peak := p} where
  inv := memInv_setUsed u p h.inv
  sb := h.sb
  nc := h.nc
  canon := h.canon
  vab := ⟨h.vab.base, h.vab.zero⟩
  nofrag := h.nofrag
  padG := h.padG

/-- `PtrFragCanon` at the callee's entry: Vellvm's `callSt` pushes a frame and allocates the 0-byte
varargs block (no byte changes), and LLVM2Lean's `pushMem` keeps blocks and contents. -/
theorem ptrFragCanon_callSt {μ : MemMap} {st1 : FusedS} {m : Mem} (h : PtrFragCanon μ st1.1 m)
    (dfg : definition dtyp (cfg dtyp)) (args : List (dtyp × dvalue)) (cfg : SemCfg) (g : FnId) :
    PtrFragCanon μ (callSt st1 dfg args).1 (pushMem cfg g m) := h

/-- A local of a call's argument frame is one of the arguments' values. -/
theorem lookup_argFrame (df : VDef) (args : List (dtyp × dvalue)) (i : raw_id) (v : dvalue)
    (h : Maps.lookup i (argFrame df args).stack_vars = some v) : ∃ a ∈ args, a.2 = v := by
  simp only [argFrame] at h
  generalize df.df_args = xs at h
  induction xs generalizing args with
  | nil => 
    have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
      unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
    simp only [List.zip_nil_left, List.map_nil, List.foldr_nil] at h
    rw [Equiv.Sim.rmap_lookup_eq] at h; exact absurd (h0.symm.trans h) (by simp)
  | cons x xs ih =>
    cases args with
    | nil =>
      have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
        unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
      simp only [List.zip_nil_right, List.map_nil, List.foldr_nil] at h
      rw [Equiv.Sim.rmap_lookup_eq] at h; exact absurd (h0.symm.trans h) (by simp)
    | cons a as =>
      simp only [List.zip_cons_cons, List.map_cons, List.foldr_cons] at h
      rw [Equiv.Sim.RMLaw.lookup_add] at h
      split at h
      · cases h; exact ⟨a, List.mem_cons_self .., rfl⟩
      · obtain ⟨b, hb, e⟩ := ih as h
        exact ⟨b, List.mem_cons_of_mem _ hb, e⟩

/-- **The callee's entries are related, F3** (`RelF2.R_F2_callee_entry` at `μ`): arguments may be
pointers, related at `μ.ι`, and the invariant holds at the caller's states with LLVM2Lean's new
frame pushed (`MemInv.push`). It takes no fragment premise (`InF3D`/`InF3L`;
`R_F2_callee_entry`'s proof uses none either), so that `RelF4.R_F4_callee_entry` (F4 modules have globals
and declarations, so are not `InF3D`) reuses it as is.

Premises (both are needed: without them the statement
is false, kernel counterexamples in `RelF3Examples`): `hAF`, the caller's state is access-free
(`FramesF3`'s `accessFree` at the callee's entry state is the caller's, plus the callee's
activation); `hLM` and `hAL`, the alloca log of `x` matches `μ` and the arguments' pointers are
live (the callee's `LocalsLive`). `blockLockF3_of_sim`'s call case supplies them from the caller's
`FramesF3` and `LocalsLive` (`argsLive_of_localsLive`). -/
theorem R_F3_callee_entry (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    (μ : MemMap) (hC : CorrWith ws q m) (hT : FunTable q F genv)
    {g : FnId} {fng : Func} {dfg : VDef} {b0 : VBlock}
    (hg : m.funcs[g]? = some fng) (hd : q.m_definitions[g]? = some dfg)
    (hb0 : RM.find (init (df_instrs dfg)) (ocfg_map (blks (df_instrs dfg))) = some b0)
    (dt : dtyp) (hty : TyRel dt fng.ty.ret)
    (args : List (dtyp × dvalue)) (vs : List Val) (hA : ArgsRel μ.ι args fng.ty.params vs)
    (st1 : FusedS) (hgl : globals st1 = genv) (s1 : St) (ha : activeOK m s1)
    (hMF : MemF3 μ st1.1 s1.mem)
    (hfa : Equiv.Corr.inertAttrsL fng.attrs = true) (hAF : s1.accessFree = true)
    (x : VPos) (hx : x.top = Equiv.Whole.RunHypF3.entryFrm dfg b0 (some (callVa st1)))
    (hxs : x.st = callSt st1 dfg args)
    (hLM : LogMatch μ x s1.mem) (hAL : ArgsLive μ x s1.mem args vs)
    (hSL : StackLogged μ x s1.mem)
    (hAO : ArgvOnly μ (Equiv.Corr.argvOf dfg) x s1.mem) (hPG : PadG μ s1.mem)
    (hAI : AlignInv μ x s1.mem) :
    ∃ n, R_F3 q ws m F genv o μ x (entryV dfg b0 dt args st1) (entryL m o g fng vs s1 n) := by
  letI : Who := Who.main
  obtain ⟨d, w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hg
  rw [hd] at hd'; cases hd'
  obtain ⟨b, vb, sc0, hb, hvb, hid, hsc, hE⟩ := Equiv.Whole.RelEntry.R_callee_entry μ.ι hR hW st1 hA
  have hphi : vb.blk_phis = [] := by
    obtain ⟨b', vb', hb', hvb', -, -, hp, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'; exact hp
  have hfind : findBlock dfg.df_instrs.init dfg.df_instrs.blks = some vb := by
    have h := hvb
    simp only [vblockOf, hR.label0, Option.bind_some] at h
    exact h
  have hvb0 : vb = b0 := by
    have := Equiv.Whole.Rel.find_ocfg_map hfind
    rw [hb0] at this; cases this; rfl
  subst hvb0
  refine ⟨nCalls vb.blk_code, ⟨by rw [hx]; rfl, by rw [hx]; rfl, ?_⟩, dfg, w,
    ⟨hg, hd, hw, hR, rfl, hty, hT⟩, Or.inl ?_⟩
  · intro T O r hr k
    rw [hx, hxs]
    simp only [entryV, Equiv.Whole.RunHypF3.entryFrm, denote_block_eq, hphi]
    simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l,
      Vellvm.Utils.ListUtil.map_monad]
    exact TauTo.refl _
  have hp := hMF.inv.push
  refine ⟨0, b, vb, sc0, [], vs.toArray,
    (haveI : Who := Who.main; enterSt {} g (fng.attrs.meet {}) s1),
    hb, hvb, hid, rfl, hsc, by simp [hphi, phiVals3], ?_, ?_, ?_, ?_, ?_, fun _ => rfl,
    Nat.le_refl _, ?_⟩
  · simpa [addAll, entryL, entryV] using hE
  · exact ⟨⟨⟨_, rfl⟩, rfl⟩, hgl, hgl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp only [enterSt_active, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (Array.getElem?_eq_some_iff.1 hg).1
      · exact ha x hx
    · exact accessFree_enterSt_empty _ _ _ hfa hAF
    · exact fun _ _ _ => Equiv.Whole.CallGlue.topFrameEmpty_enterSt {} _ _ _
  · -- `MemF3` across the callee's frame push (`MemF3.push`'s fields, with `pushMem`'s counters).
    refine ⟨memInv_setUsed _ _ ⟨Equiv.Bridge.MemRel.of_memory_stack (s := Equiv.Bridge.VState.push st1.1) rfl hp.rel,
      hp.prov.of_counter (Nat.le_of_lt (Equiv.Ops.next_provenance_toNat_gt _)),
      ⟨hp.vframes.bytes, hp.vframes.disj⟩, ⟨hp.vheap.nonempty, hp.vheap.bytes, hp.vheap.cover⟩,
      hp.wf, hp.heapNotDead, hp.globs, hp.copyStack⟩, sizeBound_setUsed _ _ (SizeBound.push hMF.sb),
      Equiv.Ops.LiveBound.NoCopy.push hMF.nc, ptrFragCanon_setUsed _ _ hMF.canon,
      ⟨hMF.vab.pushFrame.base, hMF.vab.zero⟩, MemF3.nofrag_pushFrame hMF.nofrag,
      fun b o hp => by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hMF.padG b o hp⟩
  · obtain ⟨h0, h4, h1⟩ := hAL
    have hloc : ∀ i v, Maps.lookup i (locals x.st) = some v → ∃ a ∈ args, a.2 = v := by
      intro i v hv
      rw [hxs] at hv
      exact lookup_argFrame dfg args i v hv
    refine ⟨⟨⟨fun i v hv p hp => ?_, fun w hw => ?_, fun i v hv aid ha => ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
      stackKept_enterSt _ _ _ _, fixedKept_enterSt _ _ _ _⟩
    · obtain ⟨a, ha, rfl⟩ := hloc i v hv; exact h0 a ha p hp
    · exact h4 w (by simpa using hw)
    · obtain ⟨a, ha', rfl⟩ := hloc i v hv
      rcases h1 a ha' aid ha with h | ⟨le, b, k, h1, h2, h3, h4, h5, h6, h7, ⟨fr, hfr, hb⟩, h8⟩
      · exact Or.inl h
      · exact Or.inr ⟨le, b, k, h1, h2, h3, h4, h5, h6, h7,
          ⟨fr, by simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, hfr], hb⟩, h8⟩
    · exact hLM
    · intro aid b base k hb hk hs
      exact hSL aid b base k hb (by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk) hs
    · intro i v hv hex aid ha hG
      obtain ⟨b, r, k, hb, hk, hg⟩ := hG
      exact hAO i v hv hex aid ha ⟨b, r, k, hb, by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk, hg⟩
    · intro b o hp
      obtain ⟨k, hk, hs⟩ := hPG b o hp
      exact ⟨k, by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk, hs⟩
    · refine ⟨fun aid b base k hb hk hs => hAI.1 aid b base k hb ?_ hs, hAI.2⟩
      simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk
  · rintro _ ⟨⟩
    refine ⟨?_, by rw [hx]; rfl, by rw [hx]; rfl, ?_⟩
    · rw [hx, hid]; rfl
    · rw [hxs]; rfl

/-- **`@main`'s entry pair is in `R_F3`** (`RelF2.R_F2_main_entry0` at `μ0`, with the invariant
after `@main`'s varargs allocation `σ2`). `hAF`: LLVM2Lean's state before `@main`'s call is
access-free (`FramesF3`). -/
theorem R_F3_main_entry0 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hargs : df_args df = []) (hty : fn.ty = ⟨[], .int 32, false⟩)
    (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
    (σ2 : state) (va : ptr) (f' : Vellvm.Semantics.Implementations.Memory.Frame) (s1 : St)
    (μ0 : MemMap) (hT : FunTable q F s0.2.2) (hact : s1.active = [])
    (hσ : σ2.state_memory_stack.Memory_stack_frame_stack =
        .Snoc s0.1.state_memory_stack.Memory_stack_frame_stack f')
    (hMF : MemF3 μ0 σ2 s1.mem.pushFrame) (hfa : Equiv.Corr.inertAttrsL fn.attrs = true) (hAF : s1.accessFree = true)
    (hNS : Equiv.Ops.MemInvInitMain.NoStack s1.mem) (hPG : PadG μ0 s1.mem) :
    ∃ n, R_F3 q ws m F s0.2.2 o μ0 (mainPos0 df b0 s0 σ2 va) (entryMainV df b0 s0 σ2 va)
      (entryL m o f fn [] s1 n) := by
  letI : Who := Who.main
  obtain ⟨d, w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hC hf
  rw [hdf] at hd'; cases hd'
  obtain ⟨b, vb, sc0, hb, hvb, hid, hsc, hE⟩ :=
    Equiv.Whole.RelInit.R_init0 μ0.ι hR hW hargs (by rw [hty]) s0 σ2
  have hphi : vb.blk_phis = [] := by
    obtain ⟨b', vb', hb', hvb', -, -, hp, -⟩ := Equiv.Whole.RelInit.entry_block hR hW
    rw [hb] at hb'; cases hb'; rw [hvb] at hvb'; cases hvb'; exact hp
  have hfind : findBlock df.df_instrs.init df.df_instrs.blks = some vb := by
    have h := hvb
    simp only [vblockOf, hR.label0, Option.bind_some] at h
    exact h
  have hvb0 : vb = b0 := by
    have := Equiv.Whole.Rel.find_ocfg_map hfind
    rw [hb0] at this; cases this; rfl
  subst hvb0
  have hty' : TyRel (DTYPE_Base (DTYPE_I 32)) fn.ty.ret := by
    rw [hty]; exact TyRel.int 32
  refine ⟨nCalls vb.blk_code, ⟨rfl, rfl, ?_⟩, df, w, ⟨hf, hdf, hw, hR, rfl, hty', hT⟩, Or.inl ?_⟩
  · intro T O r hr k
    simp only [entryMainV, mainPos0, Equiv.Whole.RunHypF3.entryFrm, denote_block_eq, hphi]
    simp only [denote_phis, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l,
      Vellvm.Utils.ListUtil.map_monad]
    exact TauTo.refl _
  refine ⟨0, b, vb, sc0, [], (([] : List Val).toArray),
    (haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1),
    hb, hvb, hid, rfl, hsc, by simp [hphi, phiVals3], ?_, ?_, ?_, ?_, ?_, fun _ => rfl, Nat.le_refl _, ?_⟩
  · simpa [addAll, entryMainV, entryL] using hE
  · exact ⟨⟨⟨f', hσ⟩, rfl⟩, rfl, rfl⟩
  · refine ⟨⟨_, rfl⟩, rfl, ⟨_, rfl⟩, rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp only [enterSt_active, List.mem_cons, hact] at hx
      rcases hx with rfl | hx
      · exact (Array.getElem?_eq_some_iff.1 hf).1
      · exact absurd hx List.not_mem_nil
    · exact accessFree_enterSt_empty _ _ _ hfa hAF
    · exact fun _ _ _ => Equiv.Whole.CallGlue.topFrameEmpty_enterSt {} _ _ _
  · -- the premise, up to `enterSt`'s `used`/`peak` counters.
    exact memF3_setUsed _ _ hMF
  · have hnl : ∀ i v, Maps.lookup i (locals (mainPos0 df vb s0 σ2 va).st) ≠ some v := by
      intro i v hv
      have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
        unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
      simp only [mainPos0, Equiv.Sim.VInstr.callStV, locals, List.map_nil, List.foldr_nil] at hv
      rw [Equiv.Sim.rmap_lookup_eq] at hv; exact absurd (h0.symm.trans hv) (by simp)
    refine ⟨⟨localsLive_of_noPtr _ _ _ (fun _ => rfl) (fun i v hv => (hnl i v hv).elim), ?_, ?_, ?_, ?_⟩,
      stackKept_enterSt _ _ _ _, fixedKept_enterSt _ _ _ _⟩
    · intro aid b base k _ hk hs
      exact (hNS b k (by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk) hs).elim
    · intro i v hv; exact (hnl i v hv).elim
    · intro b o hp
      obtain ⟨k, hk, hs⟩ := hPG b o hp
      exact ⟨k, by simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk, hs⟩
    · refine ⟨fun aid b base k _ hk hs => (hNS b k (by
          simpa [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?] using hk) hs).elim,
        fun aid le h => by simp [mainPos0] at h, fun aid le h => by simp [mainPos0] at h⟩
  · rintro _ ⟨⟩
    refine ⟨?_, rfl, rfl, rfl⟩
    rw [hid]; rfl


section VAlign
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Whole.RunHypF3 (accAlign)
attribute [local instance] IPZ IPZTheory

/-! ## D-0050: the alignment `VAlignFails` checks

That Vellvm's alignment check passes along `p`'s run under `AlignedRun` is
`GlueF3.valignFails_not_reach` (through `RunHypF3.reach_vAligned`/`ptrAligned_of_log`).
`InstrF3.VAlignFails a anns` checks the access's explicit `align al`, which
is `accAlign`'s value then: -/

/-- With an explicit `align al`, `accAlign` is Vellvm's `Z.to_N al` (the value `VAlignFails` checks). -/
theorem accAlign_of_align {t : dtyp} {anns : List (annotation dtyp)} {al : int_syntax}
    (h : Vellvm.Utils.ListUtil.find_option ann_align anns = some al) :
    accAlign t anns = Z.to_N (Vellvm.Semantics.Attributes.denote_int_syntax al) := by
  simp [accAlign, Vellvm.Semantics.Attributes.explicit_alignment, h, Vellvm.Numeric.Rocqlib.option_map]

end VAlign
/-! ## `LiveF3` at `@main(i32, ptr)`'s entry (`hLL` of `RelF3Lock.lock_main_argc_F3`) -/

/-- The locals of `@main(i32 %c, ptr %v)`'s argument frame: `%v` holds `argv`'s pointer `pv`, `%c`
holds `argc = 1` (an integer); nothing else. -/
theorem lookup_argFrame_main (df : VDef) (c v : raw_id) (hargs : df_args df = [c, v]) (pv : ptr)
    (i : raw_id) (w : dvalue) (h : Maps.lookup i (argFrame df (mainArgs pv)).stack_vars = some w) :
    (i = c ∧ w = DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1))) ∨
      (i = v ∧ i ≠ c ∧ w = DVALUE_Base (DVALUE_Pointer pv)) := by
  simp only [argFrame, hargs, mainArgs, List.zip_cons_cons, List.zip_nil_left, List.map_cons,
    List.map_nil, List.foldr_cons, List.foldr_nil] at h
  rw [Equiv.Sim.RMLaw.lookup_add] at h
  split at h
  · rename_i he; cases h; exact .inl ⟨he.symm, rfl⟩
  · rename_i hne
    rw [Equiv.Sim.RMLaw.lookup_add] at h
    split at h
    · cases h; rename_i he; exact .inr ⟨he.symm, fun h' => hne h'.symm, rfl⟩
    · have h0 : RM.find i (RM.empty : RM.t dvalue) = none := by
        unfold RM.find RM.empty; simp [Std.TreeMap.get?_eq_getElem?]
      rw [Equiv.Sim.rmap_lookup_eq] at h; exact absurd (h0.symm.trans h) (by simp)

/-- **`LiveF3` at `@main(i32, ptr)`'s entry** (`hLL` of
`RelF3Lock.lock_main_argc_F3`), at any LLVM2Lean memory `mem` without stack blocks
(`NoStack`, `memInv_init`'s) whose padding is on non-stack blocks (`PadG`), with `argv`'s pointer
related at `μ0` to a block of kind `global` (`argvSetup`'s `allocGlobal`, `hkind`):
* `LocalsLive`: `%argc` holds an integer, `%argv` the pointer `pv = (a, some [aid])`, whose `aid`
  is `GlobalAid` (L1's first disjunct); the log is empty (L3);
* `StackLogged` and `AlignInv`'s `StackAlignPos`: no stack block (`NoStack`);
* `ArgvOnly`: the only pointer local is `argv` itself, `argvOf df` (`df` is `@main` with two
  parameters);
* `PadG`: the premise; the log facts: the log is empty. -/
theorem liveF3_main_argc (μ0 : MemMap) (df : VDef) (b0 : VBlock) (s0 : FusedS) (pv : ptr) (pl : Ptr)
    (mem : Mem) (v : raw_id) (hav : Equiv.Corr.argvOf df = some v)
    (hpv : ∃ a aid, pv = (a, some [aid])) (hP : PtrRel μ0.ι pv (.val pl))
    (hkind : ∀ k, mem.meta? pl.blk = some k → k.kind = .global) (hmeta : (mem.meta? pl.blk).isSome = true)
    (hNS : Equiv.Ops.MemInvInitMain.NoStack mem) (hPG : PadG μ0 mem) :
    LiveF3 μ0 (Equiv.Corr.argvOf df) (mainPosArgc df b0 s0 pv) #[.int 32 (.val 1), .ptr (.val pl)] mem := by
  obtain ⟨c, hargs⟩ : ∃ c, df_args df = [c, v] := by
    unfold Equiv.Corr.argvOf at hav
    split at hav
    · split at hav
      · rename_i a h; cases hav; exact ⟨_, h⟩
      · cases hav
    · cases hav
  obtain ⟨a, aid, rfl⟩ := hpv
  have hG : GlobalAid μ0 mem aid := by
    cases hP with
    | alloc _ _ b base hb =>
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hmeta
      exact ⟨b, base, k, hb, hk, hkind k hk⟩
  have hloc : ∀ i w, Maps.lookup i (locals (mainPosArgc df b0 s0 (a, some [aid])).st) = some w →
      (i = c ∧ w = DVALUE_Base (DVALUE_I 32 (Vellvm.Numeric.Integers.repr 32 1))) ∨
        (i = v ∧ i ≠ c ∧ w = DVALUE_Base (DVALUE_Pointer (a, some [aid]))) :=
    fun i w h => lookup_argFrame_main df c v hargs _ i w h
  have hlog : ∀ aid', (mainPosArgc df b0 s0 (a, some [aid])).log aid' = none := fun _ => rfl
  refine ⟨⟨fun i w hw p hp => ?_, fun w hw => ?_, fun i w hw aid' ha => ?_, fun aid' le h => ?_⟩,
    fun aid' b base k _ hk hs => (hNS b k hk hs).elim, fun i w hw hne aid' ha => ?_, hPG,
    fun aid' b base k _ hk hs => (hNS b k hk hs).elim, fun aid' le h => ?_, fun aid' le h => ?_⟩
  · rcases hloc i w hw with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    · simp [dvPtrs] at hp
    · simp [dvPtrs] at hp; subst hp; exact .inl ⟨aid, rfl⟩
  · simp at hw
    rcases hw with rfl | rfl <;> rfl
  · rcases hloc i w hw with ⟨-, rfl⟩ | ⟨-, -, rfl⟩
    · simp [dvAids] at ha
    · simp [dvAids, Equiv.Bridge.VPtr.aid?] at ha; subst ha; exact .inl hG
  · rw [hlog] at h; cases h
  · rcases hloc i w hw with ⟨-, rfl⟩ | ⟨rfl, -, rfl⟩
    · simp [dvAids] at ha
    · exact absurd hav hne
  · rw [hlog] at h; cases h
  · rw [hlog] at h; cases h

/-- `@main` with two parameters has an `argv` local (`argvOf`), from the glue's `hn`/`hlen`. -/
theorem argvOf_main (df : VDef) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hlen : (df_args df).length = 2) : ∃ v, Equiv.Corr.argvOf df = some v := by
  match h : df_args df, hlen with
  | [_, v], _ =>
    refine ⟨v, ?_⟩
    have hm : Equiv.Fragment.isMain df.df_prototype.dc_name = true := by
      show Equiv.Fragment.isMain (dc_name (df_prototype df)) = true
      rw [hn, Equiv.Sim.VMainF1.main_str]; rfl
    simp only [Equiv.Corr.argvOf, hm, ite_true, h]

/-- **`hLL` at `@main(i32, ptr)`'s entry state**: `liveF3_main_argc` at LLVM2Lean's memory after
`enterSt` (`pushMem` changes no block record), from `NoStack`/`PadG`/`argv`'s block at `s1.mem`. -/
theorem liveF3_main_argc_entry (μ0 : MemMap) (df : VDef) (b0 : VBlock) (s0 : FusedS) (pv : ptr) (pl : Ptr)
    (f : FnId) (fn : Func) (s1 : St) (v : raw_id) (hav : Equiv.Corr.argvOf df = some v)
    (hpv : ∃ a aid, pv = (a, some [aid])) (hP : PtrRel μ0.ι pv (.val pl))
    (hkind : ∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global)
    (hmeta : (s1.mem.meta? pl.blk).isSome = true)
    (hNS : Equiv.Ops.MemInvInitMain.NoStack s1.mem) (hPG : PadG μ0 s1.mem) :
    LiveF3 μ0 (Equiv.Corr.argvOf df) (mainPosArgc df b0 s0 pv) #[.int 32 (.val 1), .ptr (.val pl)]
      (haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1).mem := by
  have hmt : ∀ b, (haveI : Who := Who.main; enterSt {} f (fn.attrs.meet {}) s1).mem.meta? b =
      s1.mem.meta? b := fun b => by
    simp [enterSt, pushMem, Mem.pushFrame, StG.setMem, Mem.meta?]
  refine liveF3_main_argc μ0 df b0 s0 pv pl _ v hav hpv hP (fun k hk => hkind k (by rwa [hmt] at hk))
    (by rw [hmt]; exact hmeta) (fun b k hk => hNS b k (by rwa [hmt] at hk)) (fun b o hp => ?_)
  obtain ⟨k, hk, hs⟩ := hPG b o hp
  exact ⟨k, by rw [hmt]; exact hk, hs⟩

/-! ## The block lock -/

/-! The skeleton of `blockLockF3_of_sim` (RelF2's `atBlock_mid2`/`mid_step2`/`atTerm_step2`, with the
run machine's position `x` threaded through). The cases, each a named lemma:
- (a) `atBlock_mid3`: a block's entry is its middle with nothing before (the φs; proved);
- (b) `blk_prefix3`: a call-free stretch of code, by `InstrF3`'s code steps, to the terminator
  (`AtTermF3`), UB, or an excused instruction; `x` takes one `VStep.instr` per instruction;
- (c)+(d) `blk_call3`: the stretch up to a call, the call (`R_F3_callee_entry` with
  `argsLive_of_localsLive`) and the resume after the callee's `ret` (`call_sim`'s premise);
- (e) `atTerm_step3`: the terminator: return, jump (`VStep.jump`) or UB.
`stepF3_pre` moves a step from a later position `x'` of the same frame back to `x` (proved). -/

/-- **At the terminator, F3**: `RelF1.AtTermF1` at `μ.ι`, with `FramesF3`, the memory invariants
(`MemF3`), `InvF3` (as `AtBlockF3`/`MidBlockF3`) and the run machine at the terminator (`x.top.code = []`). -/
def AtTermF3 (μ : MemMap) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (m : Module)
    (o : Orc) (genv : rmap dvalue) (w : FnWit) (d : VDef) (x : VPos) (cv : SegV) (cl : SegL) : Prop :=
  ∃ (lb : Label) (b : Block) (vb : VBlock) (sc0 : Equiv.Corr.Scope) (st : FusedS) (ρ : Env) (s : St),
    cl.fn.blocks[lb]? = some b ∧ vblockOf w d lb = some vb ∧ vb.blk_id = cv.cur ∧
    w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code) ∧
    EnvRel μ.ι (sc0 ++ codeSlots vb.blk_code) (cl.fn.endCtx lb) (locals st) ρ ∧
    (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) →
      ∀ k : block_id ⊕ dvalue → CFGtop T,
      TauTo (r.run (ITree.bind cv.seg k) cv.st)
        (r.run (ITree.bind (denote_terminator vb.blk_term) k) st)) ∧
    FramesV genv cv.s0 st ∧ FramesF3 m cl.f cl.s0 s ∧
    MemF3 μ st.1 s.mem ∧ InvF3 μ (Equiv.Corr.argvOf d) x cl ρ s.mem ∧
    (∀ X, cl.run X = (haveI : Who := Who.main; blockStep (termB {} m X cl.f cl.fn ρ b.term)).run o s) ∧
    SegAt F cv x ∧ PosAt (some x) vb.blk_id [] vb.blk_term st

/-- **A step from a later position of the same frame is a step from `x`**: `StepF3`'s alternatives
read `x` only through `VStepsN q F x _`, `x.callers` and `LogExt x.log _`, and its memory maps only through `μ.Le _`. -/
theorem stepF3_pre {q : mcfg dtyp} {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module}
    {o : Orc} {R : MemMap → VPos → SegV → SegL → Prop} {μ μ' : MemMap} {x x' : VPos} {cv : SegV}
    {cl : SegL} (hxx : Equiv.Whole.RunHypF3.VStepsN q F x x') (hc : x'.callers = x.callers)
    (hlx : Equiv.Whole.RunHypF3.LogExt x.log x'.log)
    (hμ : μ.Le μ') (h : StepF3 q F m o R μ' x' cv cl) : StepF3 q F m o R μ x cv cl := by
  rcases h with ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hle, hval, hmem, hSK, hFK, hKG, hAF', y, hy,
      hyc, hcode, hruns, hly, hLM, hSL, hAI⟩ |
    hub |
    ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hle, x'', n, hs, hcc, hlj, hR⟩ |
    ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL, h1, h2, h3, h4, h5, h6, h7, h8,
      h9, h10, h11, h12, h13, h14, h15, hle, x1, hs, hlen, hl1, hent, hres⟩ |
    ⟨y, hy, hs, hb⟩
  · exact .inl ⟨v, w, st', s', μ'', hV, hRF, hg, hrun, hFB, hμ.trans hle, hval, hmem, hSK, hFK, hKG, hAF',
      y, hxx.trans hy, hyc.trans hc, hcode, hruns, hlx.trans hly, hLM, hSL, hAI⟩
  · exact .inr (.inl hub)
  · exact .inr (.inr (.inl ⟨tgt, b, st', j', s', μ'', hf, hV, hrun, hμ.trans hle, x'', n,
      hxx.trans hs, hcc.trans hc, hlx.trans hlj, hR⟩))
  · exact .inr (.inr (.inr (.inl ⟨dt', cc, fv, args, kV, st1, dfg, b0, g, fng, vs, tys, s1, μ1, kL,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hμ.trans hle, x1,
      hxx.trans hs, by rw [hlen, hc], hlx.trans hl1, hent,
      fun μ' v w st2 fm s2 y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 => by
          obtain ⟨x2, hx2, hcx2, hr⟩ :=
            hres μ' v w st2 fm s2 y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
          exact ⟨x2, hx2, hcx2.trans hc, hr⟩⟩)))
  · exact .inr (.inr (.inr (.inr ⟨y, hxx.trans hy, hs, hb⟩)))

/-- **(a) A block entry is the middle of the block with nothing before, F3** (`RelF2.atBlock_mid2`;
`x` is already past the φs: `PosAt`'s state is the one after them). -/
theorem atBlock_mid3 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)
    {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL} {inv : Env → Mem → Prop}
    (hH : HeadF1 q ws m F genv w d cv cl) (hA : AtBlockF3 μ m o genv w d cv cl inv (some x)) :
    MidBlockF3 μ F m o genv w d cv cl inv (some x) := by
  letI : Who := Who.main
  obtain ⟨-, -, -, hR, -⟩ := hH
  obtain ⟨lb, b, vb, sc0, vs, ρ, s, hb, hvb, hcur, hseg, hsc, hφ, hE, hFV, hFL, hMF, hinv,
    hrun, hfuel, hpos⟩ := hA
  obtain ⟨vb', hvb', sc0', -, -, -, hcode, hsc', -⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  rw [hsc] at hsc'
  have e0 : sc0' = sc0 := (List.append_cancel_right (Option.some.inj hsc')).symm
  subst e0
  refine ⟨lb, b, vb, sc0', [], vb.blk_code, [], b.insts, withLocals cv.st (addAll (locals cv.st) vs),
    ρ, s, hb, hvb, hcur, hsc, rfl, rfl, by simpa [codeSlots] using hcode, by simpa [codeSlots] using hE,
    fun r _ k => ?_, ?_, hFL, hMF, hinv, fun X => ?_, hfuel, hpos⟩
  · rw [hseg, denote_block_eq, bind_bind]
    refine (Equiv.Sim.AtomF3.VRun_phis3 r cv.fr _ _ cv.st vs hφ).trans ?_
    simp only [bind_bind]; exact .refl _
  · obtain ⟨⟨hf1, hf2⟩, hg1, hg2⟩ := hFV
    exact ⟨⟨hf1, hf2⟩, hg1, hg2⟩
  · rw [hrun]; simp only [blockL]; rw [Equiv.Sim.L.fnBody_insts hb]

end Equiv.Whole.RelF3
