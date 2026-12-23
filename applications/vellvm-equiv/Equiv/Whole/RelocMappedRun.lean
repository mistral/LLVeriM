import Equiv.Whole.AARelocSinkHead
import Equiv.Whole.OtherIntrMallocAA
import Equiv.Whole.F6TypingLocalsFitProof
import Equiv.Whole.RunHypF3Align

/-!
# `RelocLogged` at every reached position

`AARelocSink.RelocLogged R x` (`AARelocSinkHead`): an id of the run's relocated set `R` that is
logged at `x` is `RelocAid x`, i.e. its log entry has alignment `GlueF4.mallocAlign` and a base
`8 mod 16`. This file proves it at every `Reach6` position, on Vellvm's run only (no `MemF6`, no
`μ`), from two premises on `R`:

* `OtherIntrMallocAA.RelocTest p F R` (`hRc`): at a reached `malloc` head, `R` contains
  Vellvm's next id exactly when Vellvm's address `nextAddr … 8` is `8 mod 16`;
* `AllocaNotR p F R`: no reached `alloca` head allocates an `R` id. Its text is `hnR` of
  `AllocaF6AA.allocaStep6W_AA`, so one lemma (`relocR_not_alloca`) discharges both.

## The shared core

* `reach6_log_induct`: induction over `Reach6` along `VStep6` from `VMainEntry`'s empty log.
* `reach6_log_cases`: what one `VStep6` does to the log (`LogCase`). It is kept; or an `alloca` head logs
  Vellvm's next id (with its result local's pointer); or a `malloc` head logs Vellvm's next id at
  `next_key_with_alignment … 8` with alignment `mallocAlign`. The library half of this (the
  `malloc` case) is the premise `LibLogStep p F`.

## The instance

* `relocLogged_of_logCase`: one step keeps `RelocLogged R`, given the step's `LogCase` and the two
  premises at its source only (the form the rule-6 examples use).
* `relocLogged_step`: the same at a reached step, from `RelocTest` and `AllocaNotR`.
* `relocLogged_reach6`: `RelocLogged R x` at every reached `x`.

Rule 6 is in `RelocMappedRunExamples`. All proofs use the three standard axioms.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr
open Equiv.Whole.RunHypF3 (FTab VPos LogE VStep VInstrT)
open Equiv.Whole.F6 (Reach6 VStep6 VSteps6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.RelocMappedRun

/-- Vellvm's next allocation id at `x`. -/
abbrev nextAid (x : VPos) : N :=
  Vellvm.Semantics.Interfaces.Provenance.next_provenance x.st.1.state_provenance

/-- Vellvm's `malloc` address at `x` (`handle_malloc args 8` places the block at
`next_key_with_alignment mem 8`). Its integer is `RunHypF3.nextAddr x.st.1 8`
(`mallocKey_toInt`). -/
abbrev mallocKey (x : VPos) : Z :=
  Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    (Memory_stack_memory (state_memory_stack x.st.1)) 8

theorem mallocKey_toInt (x : VPos) : (mallocKey x).toInt = Equiv.Whole.RunHypF3.nextAddr x.st.1 8 :=
  rfl

/-- The log after `x` with Vellvm's next id logged at `le`. -/
def logAt (x : VPos) (le : LogE) : N → Option LogE :=
  fun b => if b = nextAid x then some le else x.log b

section
variable (p : Equiv.Fragment.Prog)
  (F : FTab)

/-- **No reached `alloca` allocates an `R` id** (the `hnR` of `AllocaF6AA.allocaStep6W_AA`,
verbatim). -/
def AllocaNotR (R : N → Prop) : Prop :=
  ∀ (x : VPos) (id : raw_id) (dt : dtyp) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (c : code dtyp),
    Reach6 p F x → x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c →
    ¬ R (nextAid x)

/-- **The log at a reached library step**: a library
step keeps the log, or it is a `malloc` head and logs Vellvm's next id at `mallocKey x`, with
alignment `mallocAlign`. -/
def LibLogStep : Prop :=
  ∀ x y : VPos, Reach6 p F x → GlueF4.LibCallStep F x y →
    y.log = x.log ∨
    ((GlueF4.headMalloc x).isSome = true ∧
      ∃ n : N, y.log = logAt x ⟨mallocKey x, n, GlueF4.mallocAlign⟩)

end

variable {p : Equiv.Fragment.Prog} {F : FTab}

/-! ## The shared core -/

/-- **Induction over the reached positions** along `VStep6`, from `VMainEntry`'s empty log. -/
theorem reach6_log_induct {P : VPos → Prop}
    (hinit : ∀ x : VPos, Reach6 p F x → x.log = (fun _ => none) → P x)
    (hstep : ∀ x y : VPos, Reach6 p F x → VStep6 (Equiv.Corr.lower p) F x y → P x → P y) :
    ∀ x, Reach6 p F x → P x := by
  intro x hx
  obtain ⟨fv, a, s0, x0, ht, he, hs, h1, h2, h3, h4⟩ := hx
  have hx0 : Reach6 p F x0 := ⟨fv, a, s0, x0, ht, he, .refl _, h1, h2, h3, h4⟩
  have hP0 : P x0 := by
    refine hinit x0 hx0 ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := he
    rfl
  clear ht he h1 h2 h3 h4
  induction hs with
  | refl => exact hP0
  | step hxy _ ih =>
      exact ih (Equiv.Whole.F6Typing.reach6_step hx0 hxy) (hstep _ _ hx0 hxy hP0)

/-- **What one step does to the log** (the three cases of `reach6_log_cases`). It is kept; or the
head is an `alloca` of result `id`, whose new pointer `(base, [nextAid x])` is `id`'s local after
the step, and the log gains `nextAid x` at an entry of base `base`; or the head is a `malloc` and
the log gains `nextAid x` at `⟨mallocKey x, n, mallocAlign⟩`. -/
def LogCase (x y : VPos) : Prop :=
  y.log = x.log ∨
  (∃ (id : raw_id) (dt : dtyp) (anns : List (annotation dtyp)) (md : List (metadata dtyp))
      (c : code dtyp) (base : Z) (le : LogE),
    x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c ∧
    Maps.lookup id (locals y.st) =
      some (DVALUE_Base (DVALUE_Pointer (base, some [nextAid x]))) ∧
    le.base = base ∧ y.log = logAt x le) ∨
  ((GlueF4.headMalloc x).isSome = true ∧
    ∃ n : N, y.log = logAt x ⟨mallocKey x, n, GlueF4.mallocAlign⟩)

/-- **A Vellvm machine step's log** (`LogCase`): `RunHypF3.logAfter_cases` at `VStep.instr`; the
call, jump and return steps keep the log. -/
theorem logCase_of_vstep {q : mcfg dtyp} {x y : VPos} (hs : VStep q F x y) : LogCase x y := by
  cases hs with
    | instr fr i c cs s s' log log' hc _ hr hla =>
        rcases Equiv.Whole.RunHypF3.logAfter_cases F i fr.va s s' log log' hr hla with
          ⟨-, rfl⟩ | ⟨id, t, anns, n, base, aid, rfl, hi, -, hloc, rfl⟩
        · exact .inl rfl
        · refine .inr (.inl ⟨id, t, anns, i.2, c, base, _, ?_, hloc, rfl, rfl⟩)
          show fr.code = _
          rw [hc, ← hi]
    | call => exact .inl rfl
    | jump => exact .inl rfl
    | ret => exact .inl rfl

/-- **What one reached step does to the log** (`LogCase`). The non-library steps are
`logCase_of_vstep`; the library steps are `LibLogStep`. -/
theorem reach6_log_cases (hLib : LibLogStep p F) {x y : VPos} (hx : Reach6 p F x)
    (h : VStep6 (Equiv.Corr.lower p) F x y) : LogCase x y := by
  rcases h with ⟨⟨hs, -, -⟩ | ⟨hl, -⟩, -⟩
  · exact logCase_of_vstep hs
  · rcases hLib x y hx hl with h | h
    · exact .inl h
    · exact .inr (.inr h)

/-! ## The instance: `RelocLogged` -/

/-- `RelocAid` reads only the log. -/
theorem relocAid_congr {x y : VPos} {aid : N} (h : y.log aid = x.log aid)
    (hA : F6FullAA.RelocAid x aid) : F6FullAA.RelocAid y aid := by
  obtain ⟨le, h1, h2⟩ := hA
  exact ⟨le, h.trans h1, h2⟩

/-- **One step keeps `RelocLogged R`, pointwise.** An id already logged keeps its entry (the log
changes only at `nextAid x`, Vellvm's fresh id). The fresh id is not in `R` at an `alloca` head
(`hnR`); at a `malloc` head it is in `R` only if `mallocKey x` is `8 mod 16` (`hRc`, `RelocTest`'s
direction at `x`), and its entry has alignment `mallocAlign`. -/
theorem relocLogged_of_logCase {R : N → Prop} {x y : VPos} (hC : LogCase x y)
    (hRc : (GlueF4.headMalloc x).isSome = true → R (nextAid x) →
      Equiv.Whole.RunHypF3.nextAddr x.st.1 8 % 16 = 8)
    (hnR : ∀ (id : raw_id) (dt : dtyp) (anns : List (annotation dtyp))
      (md : List (metadata dtyp)) (c : code dtyp),
      x.top.code = ((IId id, INSTR_Alloca dt anns), md) :: c → ¬ R (nextAid x))
    (hL : AARelocSink.RelocLogged R x) : AARelocSink.RelocLogged R y := by
  intro aid hR hs
  rcases hC with he | ⟨id, dt, anns, md, c, -, le, hc, -, -, he⟩ | ⟨hm, n, he⟩
  · rw [he] at hs
    exact relocAid_congr (congrFun he aid) (hL aid hR hs)
  · have hne : aid ≠ nextAid x := fun e => hnR id dt anns md c hc (e ▸ hR)
    have hy : y.log aid = x.log aid := by rw [he]; simp [logAt, hne]
    rw [hy] at hs
    exact relocAid_congr hy (hL aid hR hs)
  · by_cases hne : aid = nextAid x
    · subst hne
      refine ⟨⟨mallocKey x, n, GlueF4.mallocAlign⟩, by rw [he]; simp [logAt], rfl, ?_⟩
      rw [mallocKey_toInt]
      exact hRc hm hR
    · have hy : y.log aid = x.log aid := by rw [he]; simp [logAt, hne]
      rw [hy] at hs
      exact relocAid_congr hy (hL aid hR hs)

/-- **One reached step keeps `RelocLogged R`** (`relocLogged_of_logCase` at `reach6_log_cases`,
with `RelocTest` and `AllocaNotR` at `x`). -/
theorem relocLogged_step {R : N → Prop} (hLib : LibLogStep p F)
    (hRc : OtherIntrMallocAA.RelocTest p F R) (hnR : AllocaNotR p F R) {x y : VPos}
    (hx : Reach6 p F x) (h : VStep6 (Equiv.Corr.lower p) F x y)
    (hL : AARelocSink.RelocLogged R x) : AARelocSink.RelocLogged R y :=
  relocLogged_of_logCase (reach6_log_cases hLib hx h) (fun hm hR => (hRc x hx hm).1 hR)
    (fun id dt anns md c hc => hnR x id dt anns md c hx hc) hL

/-- **`RelocLogged R` at every reached position**. At the
entry nothing is logged; each step keeps it (`relocLogged_step`). -/
theorem relocLogged_reach6 {R : N → Prop} (hLib : LibLogStep p F)
    (hRc : OtherIntrMallocAA.RelocTest p F R) (hnR : AllocaNotR p F R) :
    ∀ x, Reach6 p F x → AARelocSink.RelocLogged R x :=
  reach6_log_induct
    (fun x _ h0 aid _ hs => by rw [h0] at hs; cases hs)
    (fun _ _ hx h hL => relocLogged_step hLib hRc hnR hx h hL)

end Equiv.Whole.RelocMappedRun
