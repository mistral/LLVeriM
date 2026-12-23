import Equiv.Whole.F6
import Equiv.Whole.ArgvSealedOpDeep
import Equiv.Whole.MemPtrsF6Defs

/-!
# The F6a discharge of `F6.NoInboundsWild`

(`BadInboundsWild`/`NoInboundsWild` are
`F6`'s clause 7, the text of `F6Full`'s, and `RunHypF6 = RunHypF6₇ ∧ NoInboundsWild`.)

`NoInboundsWild` folds into
`F6.RunHypF6` only together with a proved theorem `noInboundsWild_of_F6a` (F6a's hypotheses →
`NoInboundsWild p`, no `sorry`, no new premise, the 3 std axioms). This file states it and reduces it
to one run invariant.

**No `RunHypF6` premise.** The discharge and
the invariant take no `RunHypF6` at all: no arm uses it (the entry arm reads `CorrWith`, the step arms
`InF6a`, `Reach6` and the invariant), so it is dropped from `NWHyps`, `noWildProv6_entry_stmt`,
`noWildProv6_reach6_stmt` and `noInboundsWild_of_F6a_stmt`. For the fold, with
`RunHypF6 := RunHypF6₇ ∧ NoInboundsWild`, the discharge cannot assume its own conclusion, since it
mentions neither `RunHypF6` nor `RunHypF6₇`. `CorrWith` stays (the entry arm needs it for
`GlobInitPtr6`, `EntryF6PtrInit.globInitPtr6_of_corrWith`).

**The open induction:**
* the op arm (`%id = op`, the only `none` source being `inttoptr`):
  `F6FullNoInbF6aOp`; the final assembly into
  `noWildProv6_reach6`: this file;
* the entry arm (`NoWildProv6` at `VMainEntry`'s initial position), call/ret, `puts`/`putchar`,
  intrinsics, `alloca`, comments, globals, `nw_atom5`, and the memory clause across every step
  given the stored value (`memNW_step` from `StoreNW`):
  `F6FullNoInbF6aFrames`;
* `StoreNW` at a `store` head and the locals clause across `load`/`store`:
  `F6FullNoInbF6aMem`.

**Why the F6a lock does not give it.** `NoInboundsWild` quantifies over
every `Reach6` position. The lock `R_F6 … false`, whose locals satisfy `LeafProv6 false` (no
provenance `none`), is paired with `Reach6` only inside `GlueF6Step.R_F6R`, and only along a run
where `BlockLock6` holds; `BlockLock6` is the step parts being proved, not a fact about every
position. Reading the invariant off the lock would therefore add `BlockLock6`/`StepParts6` as a
premise.

**A `Reach6` invariant** (`NoWildProv6`): at a reached position no pointer that Vellvm holds
has provenance `none`, at any depth (a `DVALUE_B` payload's `BYTE_Pointer`/`Bit_ptr` included):
* in the locals of every frame (`UBFreeF4VecPadOnly.frames`);
* in a memory byte (`MemPtrsF6Defs.mbPtrs`);
* in a global's value.
Its sources in Vellvm: `wildcard_prov` (`= none`, `Implementations/Provenance.lean:52`) is used only
by `inttoptr` (`Implementations/Memory.lean:165`); `null` is `(0, some [])`; a `load ptr` of integer
bytes gives `nil_prov = some []` (`MemoryBytes.lean:395`); `gep` keeps its base's provenance
(`Operations/Gep.lean:219`); `alloca`/`malloc`/globals give `some [aid]`.

* `NoWildProv6`, `dvPtrsDeep`: the invariant.
* `noWildProv6_reach6_stmt`: the invariant at every `Reach6` position of an F6a program (proved:
  `F6FullNoInbF6aEntry.noWildProv6_reach6_proof`, std-3, the induction of
  `ArgvSealedRunF6.argvSealed_reach6`'s shape in `F6FullNoInbF6aRun`).
* `not_badInboundsWild_of_noWildProv6` (proved): at a reached position satisfying the invariant,
  no gep is `BadInboundsWild`. The base operand is an F5 atom (`opd_atomD5`), so its pointer leaf is
  `null`'s, a global's or a local's (`WalkCallF5.ptrOrigin_atomVal5`); none of them is `none`.
* `noInboundsWild_of_F6a_stmt`, `noInboundsWild_of_F6a_of_inv` (proved): the target, from the
  invariant; proved as `F6FullNoInbF6aEntry.noInboundsWild_of_F6a_proof` (std-3).

Rule 6: the invariant holds at an empty position (`noWildProv6_empty`), and fails at a reached
position of `wild_inbounds.ll`, which has an `inttoptr` (`not_noWildProv6_wild_inbounds`,
`noIntToPtr_wild_inbounds`), so it is not vacuous. `noWildProv6_reach6_stmt` has no `RunHypF6`
premise (only `CorrWith`, `InF6a` and `Reach6`), and `wild_inbounds.ll` is `InF6` and `CorrP`
(`F6Corpus.inF6_wild_inbounds`/`corrP_wild_inbounds`), so the mutation drops exactly `noIntToPtr`.
That the program also fails `NoWildAccess` does not
matter here, since no statement in this file assumes it.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps
open Equiv.Corr (CorrP CorrWith lower)
open Equiv.Whole.RunHypF3 (FTab VPos VFrm EvalTo)
open Equiv.Whole.F6 (Reach6 InF6a noIntToPtr vmem BadInboundsWild NoInboundsWild)
open Equiv.Bridge (VPtr)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.F6FullNoInbF6a

/-! ## The invariant -/

/-- The pointers of a `dvalue_bv` payload: a `BYTE_Pointer` chunk's, and each `Bit_ptr` of a
`BYTE_Mixed` (`AidsDeep.bvAids`' pointer analogue). -/
def bvPtrs {sz : positive} : dvalue_bv sz → List VPtr
  | BYTE_Pointer p _ => [p]
  | BYTE_I _ => []
  | BYTE_Mixed bits => Equiv.Whole.MemPtrsF6Defs.mbitPtrs bits

/-- **The deep pointers of a Vellvm value**: `RelF3.dvPtrs`, plus `bvPtrs` at each `DVALUE_B` leaf
(`AidsDeep.dvAidsDeep`'s pointer analogue). -/
def dvPtrsDeep : dvalue → List VPtr
  | DVALUE_Base (DVALUE_Pointer a) => [a]
  | DVALUE_Base (DVALUE_B _ bv) => bvPtrs bv
  | DVALUE_Base _ => []
  | DVALUE_Struct _ fs => dvPtrsDeepL fs
  | DVALUE_Array _ es => dvPtrsDeepL es
where
  dvPtrsDeepL : List dvalue → List VPtr
    | [] => []
    | v :: vs => dvPtrsDeep v ++ dvPtrsDeepL vs

mutual
/-- Every `dvPtrs` leaf is a deep pointer. -/
theorem dvPtrs_sub_deep : ∀ (v : dvalue), ∀ q ∈ Equiv.Whole.RelF3.dvPtrs v, q ∈ dvPtrsDeep v
  | DVALUE_Base b, q, hq => by
    cases b <;> simp_all [Equiv.Whole.RelF3.dvPtrs, dvPtrsDeep]
  | DVALUE_Struct _ fs, q, hq => by
    simp only [Equiv.Whole.RelF3.dvPtrs, dvPtrsDeep] at hq ⊢
    exact dvPtrsL_sub_deep fs q hq
  | DVALUE_Array _ es, q, hq => by
    simp only [Equiv.Whole.RelF3.dvPtrs, dvPtrsDeep] at hq ⊢
    exact dvPtrsL_sub_deep es q hq
theorem dvPtrsL_sub_deep : ∀ (vs : List dvalue), ∀ q ∈ Equiv.Whole.RelF3.dvPtrs.dvPtrsL vs,
    q ∈ dvPtrsDeep.dvPtrsDeepL vs
  | [], q, hq => by simp [Equiv.Whole.RelF3.dvPtrs.dvPtrsL] at hq
  | v :: vs, q, hq => by
    simp only [Equiv.Whole.RelF3.dvPtrs.dvPtrsL, dvPtrsDeep.dvPtrsDeepL, List.mem_append] at hq ⊢
    rcases hq with hq | hq
    · exact .inl (dvPtrs_sub_deep v q hq)
    · exact .inr (dvPtrsL_sub_deep vs q hq)
end

/-- **No wildcard provenance at `x`**: no pointer in a local of any frame, in a memory byte or in a
global's value, at any depth, has Vellvm's wildcard provenance `none`. -/
def NoWildProv6 (x : VPos) : Prop :=
  (∀ fs ∈ Equiv.Whole.UBFreeF4VecPadOnly.frames x, ∀ (y : raw_id) (v : dvalue),
    Maps.lookup y (Equiv.Sim.VInstr.locals fs.2) = some v → ∀ q ∈ dvPtrsDeep v, q.2 ≠ none) ∧
  (∀ (a : Z) (mb : Vellvm.Semantics.MemoryBytes.memory_byte) (aid : Option N),
    read_byte_raw_mem (vmem x.st.1) a = some (mb, aid) →
    ∀ q ∈ Equiv.Whole.MemPtrsF6Defs.mbPtrs mb, q.2 ≠ none) ∧
  (∀ (g : raw_id) (v : dvalue), Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some v →
    ∀ q ∈ dvPtrsDeep v, q.2 ≠ none)

/-- **The invariant along F6a's run** (proved by
`F6FullNoInbF6aEntry.noWildProv6_reach6_proof`):
every `Reach6` position of an F6a program satisfies `NoWildProv6`. Its premises are among F6a's
headline hypotheses (`InF6a`, `CorrWith` from `CorrP`), so its proof adds no premise to the
headline. No `RunHypF6` (no arm uses it); `CorrWith` is the entry arm's. -/
def noWildProv6_reach6_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : LLVM2Lean.IR.Module) (F : FTab)
    (x : VPos), CorrWith ws (lower p) m → InF6a p → Reach6 p F x → NoWildProv6 x

/-- **The target**: F6a's hypotheses give `NoInboundsWild`. With it, `NoInboundsWild` can become
`RunHypF6`'s eighth conjunct without F6a's headline gaining a premise. It takes no `RunHypF6`, so the
fold cannot make it circular. -/
def noInboundsWild_of_F6a_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module), InF6a p → CorrP p m → NoInboundsWild p

/-! ## From the invariant to `NoInboundsWild` -/

/-- **No `BadInboundsWild` where the invariant holds**: a reached gep's base operand is an F5 atom
(`opd_atomD5`), so a pointer leaf of its value is `null`'s (`some []`), a global's or a local's
(`WalkCallF5.ptrOrigin_atomVal5`); under `NoWildProv6` none of these is `none`. -/
theorem not_badInboundsWild_of_noWildProv6 {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    (hp : Equiv.Fragment.InF6 p) (hx : Reach6 p F x) (hN : NoWildProv6 x) : ¬ BadInboundsWild F x := by
  rintro ⟨id, fl, t, du, e, idxs, md, c, a, vs, steps, hc, -, hev, -⟩
  have ho : (du, e) ∈ Equiv.Corr.opOpdsD (OP_GetElementPtr fl t (du, e) idxs) := List.mem_cons_self
  have ha := Equiv.Whole.ArgvSealedF6.opd_atomD5 hp hx hc ho
  have hv := Equiv.Whole.ArgvSealedF6.atomVal5_of_run _ _ du e ha _ _ _
    (Equiv.Whole.RunHypF3Reach.RunsTo.vrun hev)
  have hq : ((a, none) : VPtr) ∈ Equiv.Whole.RelF3.dvPtrs (Equiv.Ops.vptr (a, none)) := by
    simp [Equiv.Whole.RelF3.dvPtrs]
  rcases Equiv.Whole.WalkCallF5.ptrOrigin_atomVal5 _ _ _ e _ ha hv _ hq with h | ⟨g, gv, -, hg, hgq⟩ |
      ⟨y, v', -, hy, hyq⟩
  · cases h
  · exact hN.2.2 g gv hg _ (dvPtrs_sub_deep _ _ hgq) rfl
  · exact hN.1 _ List.mem_cons_self y v' hy _ (dvPtrs_sub_deep _ _ hyq) rfl

/-- **`noInboundsWild_of_F6a` from the invariant**: the only open part of the target is
`noWildProv6_reach6_stmt`. -/
theorem noInboundsWild_of_F6a_of_inv (hI : noWildProv6_reach6_stmt) : noInboundsWild_of_F6a_stmt := by
  intro p m hp hc F x hx
  obtain ⟨ws, hw⟩ := hc.1
  exact not_badInboundsWild_of_noWildProv6 hp.1 hx (hI p ws m F x hw hp hx)

/-! ## Rule 6 -/

section Examples
open Equiv.Whole.ArgvSealedF6.Examples (posAt stL lookup_empty)

/-- **Instance**: an empty state (no binding, no byte, no global) has no wildcard pointer. -/
theorem noWildProv6_empty (fr : VFrm) : NoWildProv6 (posAt fr (stL Maps.empty)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fs hfs y v hv
    simp only [Equiv.Whole.UBFreeF4VecPadOnly.frames, posAt, List.map_nil, List.mem_singleton] at hfs
    subst hfs
    simp [stL, Equiv.Sim.VInstr.locals, lookup_empty] at hv
  · intro a mb aid hr
    have : read_byte_raw_mem (vmem (stL Maps.empty).1) a = none := Std.TreeMap.getElem?_emptyc
    change read_byte_raw_mem (vmem (stL Maps.empty).1) a = _ at hr
    rw [this] at hr; cases hr
  · intro g v hv
    change Maps.lookup g (Maps.empty : rmap dvalue) = some v at hv
    rw [lookup_empty] at hv; cases hv

/-- `wild_inbounds.ll` has an `inttoptr`, so it is not F6a. -/
theorem noIntToPtr_wild_inbounds : noIntToPtr Equiv.Whole.F6Corpus.wild_inboundsP = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **Mutation** (out of F6a): `wild_inbounds.ll`'s `inttoptr` puts the wildcard pointer
`(A, none)` in a local at a reached position, so `NoWildProv6` fails there. It is `InF6` and
`CorrP`, and `noWildProv6_reach6_stmt` has no `RunHypF6` premise, so it drops exactly
`noIntToPtr`. -/
theorem not_noWildProv6_wild_inbounds :
    ∃ F x, Reach6 Equiv.Whole.F6Corpus.wild_inboundsP F x ∧ ¬ NoWildProv6 x := by
  open Equiv.Whole.F6Mutations Equiv.Whole.F6Corpus in
  obtain ⟨hg, hdf, hfind, hargs, aId, bId, pId, vId, anns, md1, md2, md3, md4, c, hcode⟩ := wib_facts
  open Equiv.Whole.F6Mutations Equiv.Whole.F6Corpus in
  obtain ⟨F, x, -, -, A, hR, -, hev, -⟩ :=
    wild_g_reach wild_inboundsP wild_inboundsM wibDf wibB0 modF4_wib
    (by rw [lower_wild_inbounds]; decide +kernel) (by rw [lower_wild_inbounds]; decide +kernel)
    (by rw [lower_wild_inbounds]; decide +kernel) (by rw [lower_wild_inbounds]; decide +kernel)
    (by rw [lower_wild_inbounds, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold wibDf wild_inboundsV; rfl) hargs hfind
    wibG (by rw [lower_wild_inbounds]; exact hg) aId bId pId vId _ _ anns md1 md2 md3 md4 c hcode
  refine ⟨F, x, hR, fun hN => ?_⟩
  have hr := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hev
  rw [Equiv.Sim.VInstr.denote_exp'_local] at hr
  have hl := Equiv.Whole.RelF4.vrun_lread_ret hr
  exact hN.1 _ List.mem_cons_self pId _ hl (A, none) (by simp [dvPtrsDeep]) rfl

end Examples

end Equiv.Whole.F6FullNoInbF6a
