import Equiv.Whole.UBFreeF4ConverseWalkXE
import Equiv.Whole.UBFreeF4Converse4E
import Equiv.Whole.UBFreeF4AidFreshInv
import Equiv.Whole.UBFreeF4VecPadOnlyMem
import Equiv.Whole.UBFreeF4VecPadOnlyOther
import Equiv.Whole.UBFreeF4VecPadOnlyRet
import Equiv.Whole.UBFreeF4VecPadOnlyCall
import Equiv.Whole.UBFreeF4VecPadOnlyLib
import Equiv.Whole.PrefixLockRetLeg
import Equiv.Whole.PrefixLockGen
import Equiv.Whole.PrefixLockKeptE
import Equiv.Whole.UBFreeF4VPOCtxReach
import Equiv.Whole.PrefixLockGenTop
import Equiv.Whole.PrefixLockCtxELock

/-!
# The top of the E-track

`prefixLockE_of`: `prefixLockE_stmt` (the prefix lock under `KeptE`) from the E-track's pieces, with
every leaf not already available taken as a **named hypothesis**, so that closing it from the
leaves and the lock layer's step 2 is substitution only.

What is proved here (standard axioms, no `sorry`):
- `leaves_of`: the six `VecPadOnly` leaves (`Leaves`) from the proved ones (`vecPadOnly_mem/other/
  jump/call/ret`) and `vecPadOnly_lib_of`, so the only open leaf is `libIoTop_stmt`.
- `freshCtx_of_mid`: `walkStep4XE_ctx`'s `FreshCtx` at a `MidBlockF4`/`InvXE` position, from
  `VPOCtx` and `UBFreeF4AidFresh.FreshInv` (`CallersMapped ∧ GlobalsBound`), via `aidFresh_of_inv`.
  `ProvBound` and `LocalsLiveF4`
  come from `MidBlockF4`'s `MemF3` and `InvXE`'s `InvF4`.
- `walkStep4XE_lock`: `walkStep4XE_lock_stmt`, the walk step in the form the lock layer consumes:
  `walkStep4XE_ctx_stmt` with `FreshCtx` replaced by `FreshInv`, which the lock carries.
- `walkStep4XE_lock_os`, `walkJE_os`: the same at
  `MidBlockF4Os`; `prefixLock_gen_stmt` takes `WalkJOs_stmt`, so `prefixLockE_of` uses `walkJE_os`.
- `walkJE`, `convJE`, `keptBad4E`: the three `J`-specific inputs of
  `prefixLock_gen_stmt` at the E instance: `Kp := KeptE`,
  `J := JE = Exact3E ∧ FreshInv`, `Ctx := CtxE`. The `ExactThread` is `exactThread_E`.
- `prefixLockE_of`: the reduction, with named hypotheses `prefixLock_gen_stmt` (step 2),
  `libIoTop_stmt`, `ctxE_lock_stmt` and `RetResumeN5`.
- `prefixLockE_of_io`: **the top**, `prefixLockE_of` with `prefixLock_gen` and
  `ctxE_lock`. Its only open hypotheses are `hio` (`libIoTop_stmt`) and
  `RetResumeN5`.
-/

namespace Equiv.Whole.PrefixLockTopE

open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef InF4D InF4L)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Sim.VInstr
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF4 (MidBlockF4 MidBlockF4Os)
open Equiv.Whole.UBFreePrefixLockProofF4 (LUb)
open Equiv.Whole.GlueF1 (SegV SegL)
open Equiv.Whole.UBFreeF4AllocEndVecE (AllocSzOkE InvXE VecPadOnly converse4E_stmt prefixLockE_stmt)
open Equiv.Whole.UBFreeF4VecPadOnly (VPOCtx)
open Equiv.Whole.UBFreeF4ConverseWalkXE (FreshCtx walkStep4XE_ctx_stmt walkStep4XE_ctx walkStep4XE_ctx_os_stmt
  walkStep4XE_ctx_os)
open Equiv.Whole.UBFreeF4AidFresh (FreshInv aidFresh_of_inv)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## The `VecPadOnly` leaves -/

/-- **The six leaves**, with `libIoTop_stmt` the only open one. -/
theorem leaves_of (hio : Equiv.Whole.UBFreeF4VecPadOnly.libIoTop_stmt) : Equiv.Whole.UBFreeF4VecPadOnly.Leaves where
  mem := Equiv.Whole.UBFreeF4VecPadOnly.vecPadOnly_mem
  other := Equiv.Whole.UBFreeF4VecPadOnly.vecPadOnly_other
  jump := Equiv.Whole.UBFreeF4VecPadOnly.vecPadOnly_jump
  lib := Equiv.Whole.UBFreeF4VecPadOnly.vecPadOnly_lib_of hio
  call := Equiv.Whole.UBFreeF4VecPadOnly.vecPadOnly_call
  ret := Equiv.Whole.UBFreeF4VecPadOnly.vecPadOnly_ret

/-! ## `FreshCtx` from the carried `FreshInv` -/

/-- **`FreshCtx` at a `MidBlockF4`/`InvXE` position**, from `VPOCtx` and `FreshInv`. -/
theorem freshCtx_of_mid {q : mcfg dtyp} {μ : MemMap}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {genv : rmap dvalue} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL} {x : VPos}
    (hM : MidBlockF4 q μ F m o genv w d (Equiv.Corr.deadF4 q d) cv cl (InvXE q genv μ d x cl) (some x))
    (hC : VPOCtx q x) (hFI : FreshInv μ x) : FreshCtx q F x := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, hb, hvb, hcur, hsc, hcodeV, hins, hCR, hE,
    hrunV, hFV, hFL, hMF, hGL, hAd, hPd, hinvX, hrunL, hfuel, hpos, hRt, hAc, hLG, hCG⟩ := hM
  have hst : x.st = st := (hpos x rfl).2.2.2
  have hPB : Equiv.Ops.ProvBound μ x.st.1 := hst ▸ hMF.inv.prov
  have hLL : Equiv.Whole.RelF4.LocalsLiveF4 μ x ρ s.mem := hinvX.1.1.1
  intro V hVP y hS aid haid
  refine aidFresh_of_inv hC hPB hLL hFI.1 hFI.2 (fun a ha => ?_) hS aid haid
  obtain ⟨le, he, -⟩ := hVP a ha
  simp [he]

/-! ## The walk step in the lock's form -/

/-- **The E-walk step at a lock position** (statement): `walkStep4XE_ctx_stmt` with `FreshCtx`
replaced by the carried `FreshInv μ x`. -/
def walkStep4XE_lock_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    CorrWith ws (Equiv.Corr.lower p) m → InF4D (Equiv.Corr.lower p) → InF4L m →
    Equiv.FragX.f4? p = true → Equiv.Whole.UBFreeF4.AllocEndVecElem p →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    VPOCtx (Equiv.Corr.lower p) x → FreshInv μ x →
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem →
    LibTable (Equiv.Corr.lower p) F genv → AllocSzOkE (Equiv.Corr.lower p) →
    MidBlockF4 (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXE (Equiv.Corr.lower p) genv μ d x cl) (some x) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
    Equiv.Whole.RelF4.isUCall i = false → (∀ n, o.int n ≠ 1) →
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4 (Equiv.Corr.lower p) μ' F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        cv cl (InvXE (Equiv.Corr.lower p) genv μ' d x' cl) (some x')) ∨
    LUb cl ∨ GlueF4.Bad4 (Equiv.Corr.lower p) F x

/-- **`walkStep4XE_lock_stmt`**, from the leaves: `walkStep4XE_ctx` with `freshCtx_of_mid`. -/
theorem walkStep4XE_lock (L : Equiv.Whole.UBFreeF4VecPadOnly.Leaves) : walkStep4XE_lock_stmt := by
  intro p ws m F genv o hC hD hL hf4 hElem μ x w d cv cl hCtx hFI hH hS hG hGLog hLib hAS hM
  exact walkStep4XE_ctx L p ws m F genv o hC hD hL hf4 hElem hCtx (freshCtx_of_mid hM hCtx hFI) hH hS
    hG hGLog hLib hAS hM

/-- **The E-walk step at a lock position, at `MidBlockF4Os`** (statement):
`walkStep4XE_lock_stmt` with `MidBlockF4Os` in and out. -/
def walkStep4XE_lock_os_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
    (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc),
    CorrWith ws (Equiv.Corr.lower p) m → InF4D (Equiv.Corr.lower p) → InF4L m →
    Equiv.FragX.f4? p = true → Equiv.Whole.UBFreeF4.AllocEndVecElem p →
    ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    VPOCtx (Equiv.Corr.lower p) x → FreshInv μ x →
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    Equiv.Whole.GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem →
    LibTable (Equiv.Corr.lower p) F genv → AllocSzOkE (Equiv.Corr.lower p) →
    MidBlockF4Os (Equiv.Corr.lower p) μ F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d) cv cl
      (InvXE (Equiv.Corr.lower p) genv μ d x cl) (some x) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
    Equiv.Whole.RelF4.isUCall i = false → (∀ n, o.int n ≠ 1) →
    (∃ μ' x', μ.Le μ' ∧ GlueF4.VStep4 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      MidBlockF4Os (Equiv.Corr.lower p) μ' F m o genv w d (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        cv cl (InvXE (Equiv.Corr.lower p) genv μ' d x' cl) (some x')) ∨
    LUb cl ∨ GlueF4.Bad4 (Equiv.Corr.lower p) F x

/-- **`walkStep4XE_lock_os_stmt`**, from the leaves: `walkStep4XE_ctx_os` with `freshCtx_of_mid`. -/
theorem walkStep4XE_lock_os (L : Equiv.Whole.UBFreeF4VecPadOnly.Leaves) : walkStep4XE_lock_os_stmt := by
  intro p ws m F genv o hC hD hL hf4 hElem μ x w d cv cl hCtx hFI hH hS hG hGLog hLib hAS hM
  exact walkStep4XE_ctx_os L p ws m F genv o hC hD hL hf4 hElem hCtx (freshCtx_of_mid hM.toMid hCtx hFI)
    hH hS hG hGLog hLib hAS hM

/-! ## The E instance of the lock layer -/

open Equiv.Whole.PrefixLockGen (InvXJ KeptBad4 CtxLock WalkJ_stmt WalkJOs_stmt ConvJ_stmt prefixLock_gen_stmt)
open Equiv.Whole.PrefixLockExactThread (JE CtxE exactThread_E ctxE_lock_stmt)

/-- `MidBlockF4` at `InvXJ JE` is `MidBlockF4` at `InvXE`. -/
theorem midE_of_midJ {q : mcfg dtyp} {μ : MemMap}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {x : VPos} (h : MidBlockF4 q μ F m o genv w d dead cv cl (InvXJ JE q genv μ d x cl) (some x)) :
    MidBlockF4 q μ F m o genv w d dead cv cl (InvXE q genv μ d x cl) (some x) :=
  h.mono_inv fun _ _ hi => ⟨hi.1, hi.2.1.1, hi.2.2⟩

/-- `FreshInv` at a `MidBlockF4`/`InvXJ JE` position. -/
theorem freshInv_of_midJ {q : mcfg dtyp} {μ : MemMap}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {m : Module} {o : Orc}
    {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id} {cv : SegV} {cl : SegL}
    {x : VPos} (h : MidBlockF4 q μ F m o genv w d dead cv cl (InvXJ JE q genv μ d x cl) (some x)) :
    FreshInv μ x := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, hinv, h16, h17, h18, h19, h20, h21, h22⟩ := h
  exact hinv.2.1.2

/-- **`WalkJ_stmt` at the E instance**: `walkStep4XE_lock` on the `InvXE` part, `FreshInv` across
the step by `CallersMapped.keep` (the step keeps the callers) and `GlobalsBound.mono` (it keeps the
globals). -/
theorem walkJE (L : Equiv.Whole.UBFreeF4VecPadOnly.Leaves) :
    WalkJ_stmt Equiv.Whole.UBFreeF4.KeptE JE CtxE := by
  intro p m file ws F genv o hS hK hC μ x w d cv cl hCtx hH hSeg hG hGLog hLib hM i c hc hnu ho
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hS.1
  have hL : InF4L m := Equiv.Corr.inF4L_of_corrP hD hS.1 hS.2.1 hS.2.2.1
  have hFI := freshInv_of_midJ hM
  rcases walkStep4XE_lock L p ws m F genv o hC hD hL hS.1 hK.2.2.2.2.2.1 hCtx.1 hFI hH hSeg hG hGLog
    hLib (Equiv.Whole.PrefixLockKeptE.allocSzOkE_of_setting hS) (midE_of_midJ hM) i c hc hnu ho with
    ⟨μ', x', hle, hS4, hcs, hlog, hc', hSeg', hM'⟩ | h | h
  · refine .inl ⟨μ', x', hle, hS4, hcs, hlog, hc', hSeg', ?_⟩
    have hFI' : FreshInv μ' x' := by
      refine ⟨Equiv.Whole.UBFreeF4AidFresh.CallersMapped.keep hle hcs hFI.1, ?_⟩
      show Equiv.Whole.UBFreeF4AidFresh.GlobalsBound μ' x'.st.2.2
      rw [hS4.2]
      exact Equiv.Whole.UBFreeF4AidFresh.GlobalsBound.mono hle hFI.2
    exact hM'.mono_inv fun _ _ hi => ⟨hi.1, ⟨hi.2.1, hFI'⟩, hi.2.2⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **`WalkJOs_stmt` at the E instance**: `walkJE` at
`MidBlockF4Os`, through `walkStep4XE_lock_os`. -/
theorem walkJE_os (L : Equiv.Whole.UBFreeF4VecPadOnly.Leaves) :
    WalkJOs_stmt Equiv.Whole.UBFreeF4.KeptE JE CtxE := by
  intro p m file ws F genv o hS hK hC μ x w d cv cl hCtx hH hSeg hG hGLog hLib hM i c hc hnu ho
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hS.1
  have hL : InF4L m := Equiv.Corr.inF4L_of_corrP hD hS.1 hS.2.1 hS.2.2.1
  have hFI := freshInv_of_midJ hM.toMid
  rcases walkStep4XE_lock_os L p ws m F genv o hC hD hL hS.1 hK.2.2.2.2.2.1 hCtx.1 hFI hH hSeg hG hGLog
    hLib (Equiv.Whole.PrefixLockKeptE.allocSzOkE_of_setting hS)
    (Equiv.Whole.PrefixLockGenLegEntry.midBlockF4Os_inv_imp (fun _ _ hi => ⟨hi.1, hi.2.1.1, hi.2.2⟩) hM)
    i c hc hnu ho with
    ⟨μ', x', hle, hS4, hcs, hlog, hc', hSeg', hM'⟩ | h | h
  · refine .inl ⟨μ', x', hle, hS4, hcs, hlog, hc', hSeg', ?_⟩
    have hFI' : FreshInv μ' x' := by
      refine ⟨Equiv.Whole.UBFreeF4AidFresh.CallersMapped.keep hle hcs hFI.1, ?_⟩
      show Equiv.Whole.UBFreeF4AidFresh.GlobalsBound μ' x'.st.2.2
      rw [hS4.2]
      exact Equiv.Whole.UBFreeF4AidFresh.GlobalsBound.mono hle hFI.2
    exact Equiv.Whole.PrefixLockGenLegEntry.midBlockF4Os_inv_imp
      (fun _ _ hi => ⟨hi.1, ⟨hi.2.1, hFI'⟩, hi.2.2⟩) hM'
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- **`ConvJ_stmt` at the E instance**: `converse4E`, dropping `FreshInv`. -/
theorem convJE : ConvJ_stmt Equiv.Whole.UBFreeF4.KeptE JE := by
  intro p m file ws F genv o hS hK hC μ x w d cv cl hH hSeg hG hGLog hLib hM hB hR hIR
  have hD : InF4D (Equiv.Corr.lower p) := Equiv.Corr.lower_F4 p hS.1
  have hL : InF4L m := Equiv.Corr.inF4L_of_corrP hD hS.1 hS.2.1 hS.2.2.1
  exact Equiv.Whole.UBFreeF4AllocEndVecE.converse4E p ws m F genv o hC hD hL hS.1 hK.2.2.2.2.2.1
    hH hSeg hG hGLog hLib (midE_of_midJ hM) hB hR hIR

/-- **`KeptBad4 KeptE`**: `kept_bad4E`. -/
theorem keptBad4E : KeptBad4 Equiv.Whole.UBFreeF4.KeptE :=
  fun _ hK _ _ hx hb => Equiv.Whole.PrefixLockKeptE.kept_bad4E hK hx hb

/-! ## The reduction -/

/-- **`prefixLockE_stmt`** from the open leaves, through `prefixLock_gen_stmt` at the
E instance `Kp := KeptE`, `J := JE`, `Ctx := CtxE`:
- `hGen`: the lock layer over `J` (step 2);
- `hio`: `libIoTop_stmt`, the one open `VecPadOnly` leaf;
- `hCL`: `ctxE_lock_stmt` (`PrefixLockCtxELock.ctxE_lock`);
- `hN5`: `RetResumeN5` at every program in the setting.
Proved here: `ExactThread` (`exactThread_E`), `KeptBad4` (`keptBad4E`), `WalkJOs_stmt` (`walkJE_os`),
`ConvJ_stmt` (`convJE`). `GlobalsBound` at entry is the `ExactThread.entry` premise, supplied by the
entry leg (`globalsBound_entry`). -/
theorem prefixLockE_of (hGen : prefixLock_gen_stmt) (hio : Equiv.Whole.UBFreeF4VecPadOnly.libIoTop_stmt)
    (hCL : ctxE_lock_stmt)
    (hN5 : ∀ p m file, Equiv.Whole.UBFreeF4.Setting p m file → ∀ F,
      Equiv.Whole.PrefixLockRetLeg.RetResumeN5 p F) : prefixLockE_stmt :=
  hGen Equiv.Whole.UBFreeF4.KeptE JE CtxE (fun p F => exactThread_E (leaves_of hio) p F) keptBad4E
    hCL (walkJE_os (leaves_of hio)) convJE hN5

/-! ## `ctxE_lock` -/

/-- **`VPOCtx` at the lock's positions** (the first conjunct of `CtxE`; the
`VPOCtx` half of `ctxE_lock`: `vpoCtx_reach4` at `x`, moved to `z` across `SimPos`). -/
def vpoCtxLock_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String) (F : Equiv.Whole.RunHypF3.FTab) (x z : VPos),
    Equiv.Whole.UBFreeF4.Setting p m file → Equiv.Whole.UBFreeF4.KeptE p →
    Equiv.Whole.GlueF4.Reach4 p F x → Equiv.Whole.UBFreePrefixLockProofF4.SimPos F x z →
    VPOCtx (Equiv.Corr.lower p) z

/-- **`prefixLockE_stmt` with `ctxE_lock`** (`hCL := PrefixLockCtxELock.ctxE_lock`). Open:
`hGen` (closed by `prefixLock_gen` in `prefixLockE_of_io` below), `hio` and `RetResumeN5`.
-/
theorem prefixLockE_of_parts (hGen : prefixLock_gen_stmt)
    (hio : Equiv.Whole.UBFreeF4VecPadOnly.libIoTop_stmt)
    (hN5 : ∀ p m file, Equiv.Whole.UBFreeF4.Setting p m file → ∀ F,
      Equiv.Whole.PrefixLockRetLeg.RetResumeN5 p F) : prefixLockE_stmt :=
  prefixLockE_of hGen hio Equiv.Whole.PrefixLockCtxELock.ctxE_lock hN5

/-! ## The lock layer (`prefixLock_gen`) and `ctxE_lock` -/

/-- **`vpoCtxLock_stmt`** (the `VPOCtx` half of `ctxE_lock`), from `vpoCtx_simPos`
at `vpoCtx_reach4`. Not consumed: the top below uses `ctxE_lock`, which
covers it. Kept as a standalone statement of the `VPOCtx` half. -/
theorem vpoCtxLock : vpoCtxLock_stmt := fun _ _ _ _ _ _ hs hK hx hsim =>
  Equiv.Whole.PrefixLockCtxELock.vpoCtx_simPos
    (Equiv.Whole.UBFreeF4VecPadOnly.vpoCtx_reach4 hs hK.2.2.2.2.2.1 hx) hsim

/-- **`prefixLockE_stmt` with the lock layer and the context lock proved**: `hGen :=
PrefixLockGen.prefixLock_gen` and `hCL := PrefixLockCtxELock.ctxE_lock`. Open: `hio` and `RetResumeN5`. -/
theorem prefixLockE_of_io (hio : Equiv.Whole.UBFreeF4VecPadOnly.libIoTop_stmt)
    (hN5 : ∀ p m file, Equiv.Whole.UBFreeF4.Setting p m file → ∀ F,
      Equiv.Whole.PrefixLockRetLeg.RetResumeN5 p F) : prefixLockE_stmt :=
  prefixLockE_of_parts Equiv.Whole.PrefixLockGen.prefixLock_gen hio hN5

end Equiv.Whole.PrefixLockTopE
