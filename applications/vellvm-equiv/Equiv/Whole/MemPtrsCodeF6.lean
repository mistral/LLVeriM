import Equiv.Whole.RelF6

/-!
# `MemPtrsLive6` across a code step (named premises)

`MemPtrsF6Defs.MemPtrsLive6` is the 7th conjunct of `RelF6.LiveF6`.
So `WalkOkF6.walk_ok6` must produce it at the next position. Its preservation is
`MemPtrsStepF6.memPtrsLive6_step'`. The code step takes it as **named premises** here, and glue
discharges them:

* `MemPtrsCode6 p F`: `memPtrsLive6_step'`'s statement with `InF6 p` fixed, quantified over its other
  binders. Glue proves it as `fun .. => memPtrsLive6_step' hp ..`, so it is not vacuous.
* `StoreNoBVR6 p ws m F genv o`: at every position `R_F6` relates, the stored value of a `store` head
  has no `DVALUE_B` leaf. Glue proves it with `InstrF6StoreNoBV.storeNoBVAt_of_rel`.

Non-vacuity is witnessed by typechecking the two lemmas:
`example : MemPtrsCode6 p F := fun .. => memPtrsLive6_step' hp ..` and
`example : StoreNoBVR6 p ws m F genv o := fun hR .. =>`
`storeNoBVAt_of_rel p ws m F genv o hC hp hR ..`.
In each, the local `noBV` is rewritten to the lemma's by a mutual `noBV_eq` (the definitions are
token-identical). So `MemPtrsCode6` holds given `InF6 p`, and `StoreNoBVR6` given
`CorrWith ws (lower p) m` and `InF6 p`. `walkStep6On_of_sim` has both in hand.

`StoreNoBVAt`, `noBV`/`noBVL`, `ArgvFrame` and `AidMetaKept` are token-identical copies of
`F6Typing` and `MemPtrsStepF6`. They are deduplicated in glue, as `InstrF6StoreNoBV`'s local
`StoreNoBVAt` is.

`noBV` holds for a poison and a struct of poisons, and fails for a `DVALUE_B` leaf, also inside a
struct. `ArgvFrame p x none` holds, and `ArgvFrame` with `some i` fails when `p` has no definition.
-/

namespace Equiv.Whole.MemPtrsCodeF6

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Equiv.Sim.VInstr
open Equiv.Bridge (MemMap)
open Equiv.Whole.RunHypF3 (FTab VPos EvalTo LogExt)
open Equiv.Whole.MemPtrsF6Defs (MemPtrsLive6)
open LLVM2Lean.IR (Mem Module)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-! ## 1. Copies (deduplicated in glue) -/

mutual
/-- **No `DVALUE_B` leaf** (the byte type's carrier), through structs and arrays as `ptrLeaves`. -/
def noBV : dvalue → Bool
  | DVALUE_Base (DVALUE_B _ _) => false
  | DVALUE_Base _ => true
  | DVALUE_Struct _ fs => noBVL fs
  | DVALUE_Array _ es => noBVL es
def noBVL : List dvalue → Bool
  | [] => true
  | v :: vs => noBV v && noBVL vs
end

/-- **The value a `store` at the head of `x` writes has no `DVALUE_B` leaf**: `StoreNoBV p` at one
position. A `DVALUE_B` leaf holding a `BYTE_Pointer` would serialize to pointer bytes that
`ptrLeaves`/`dvAids` do not see (`MemoryBytes.lean:136-140`). Per-position, so that an F6 step can
supply it from its own operand relation (a `ValRel`-related value is `noBV`). -/
def StoreNoBVAt (F : FTab) (x : VPos) : Prop :=
  ∀ (id : instr_id) (t : dtyp) (ev : exp dtyp) (pa : dtyp × exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (c : code dtyp) (v : dvalue),
    x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c → EvalTo F (some t) ev x.st v →
    noBV v = true

/-- **Every old block keeps its fixed fields and its `hidden` flag** (what `AidOk` reads). -/
def AidMetaKept (mem mem' : Mem) : Prop :=
  ∀ b k, mem.meta? b = some k → ∃ k', mem'.meta? b = some k' ∧ k'.fixed = k.fixed ∧ k'.hidden = k.hidden

/-- The frame of `x` runs a definition whose `argv` parameter is `ex`'s local (when `ex` names one):
how `R_F6` ties `ArgvOnly4`'s exception `argvOf d` to the top frame. -/
def ArgvFrame (p : Equiv.Fragment.Prog) (x : VPos) (ex : Option local_id) : Prop :=
  ∀ i, ex = some i → ∃ d ∈ (Equiv.Corr.lower p).m_definitions,
    x.top.bmap = ocfg_map (blks (df_instrs d)) ∧ Equiv.Corr.argvOf d = some i

/-! ## 2. The named premises -/

/-- **`MemPtrsLive6` is kept by one `VStep6` from a reached position** (`memPtrsLive6_step'`'s
statement, `InF6 p` fixed). Discharged in glue by `MemPtrsStepF6.memPtrsLive6_step'` at the default
`wild := false`. At `wild := true` the locals invariant and `MemPtrsLive6` are their F6 forms (a local
or a stored pointer may have the wildcard provenance); the `true` form is the walk's premise at full
F6, and its instance is owed by the F6 store/load classes with the byte layer. -/
def MemPtrsCode6 (p : Equiv.Fragment.Prog) (F : FTab) (wild : Bool := false) : Prop :=
  ∀ {x y : VPos} {μ μ' : MemMap} {mem mem' : Mem} {ρ : LLVM2Lean.IR.Env} {ex : Option local_id},
    Equiv.Whole.F6.Reach6 p F x → Equiv.Whole.F6.VStep6 (Equiv.Corr.lower p) F x y →
    StoreNoBVAt F x → Equiv.Whole.RelF6.LocalsLiveF6 μ x ρ mem wild →
    Equiv.Whole.RelF4.ArgvOnly4 μ ex x mem → ArgvFrame p x ex →
    (∀ g ∈ Equiv.Corr.globNamesD (Equiv.Corr.lower p), ∀ gv,
      Maps.lookup g (Equiv.Sim.VInstr.globals x.st) = some gv →
      ∃ pv, gv = DVALUE_Base (DVALUE_Pointer pv) ∧ Equiv.Sim.LocalsLive4.GlobalPtr μ mem pv) →
    μ.Le μ' → AidMetaKept mem mem' → Equiv.Whole.GlueF4.GlobsKept mem mem' →
    LogExt x.log y.log → MemPtrsLive6 μ x mem wild → MemPtrsLive6 μ' y mem' wild

/-- **At every position `R_F6` relates, a `store` head writes a value with no `DVALUE_B` leaf.**
Discharged in glue by `InstrF6StoreNoBV.storeNoBVAt_of_rel`. -/
def StoreNoBVR6 (p : Equiv.Fragment.Prog) (ws : List Equiv.Corr.FnWit) (m : Module) (F : FTab)
    (genv : rmap dvalue) (o : FVM.Orc) (wild : Bool := false)
    (Rq : VPos → List Equiv.Whole.F6.Req6 := Equiv.Whole.F6.Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := Equiv.Whole.RelF6.AddrAgreeNoArgv) : Prop :=
  ∀ {μ : MemMap} {x : VPos} {cv : Equiv.Whole.GlueF1.SegV} {cl : Equiv.Whole.GlueF1.SegL},
    Equiv.Whole.RelF6.R_F6 (Equiv.Corr.lower p) ws m F genv o μ x cv cl wild (Rq := Rq) (Ad := Ad) →
      StoreNoBVAt F x

/-! ## 3. Rule 6 -/

namespace Examples

/-- Instance: poison has no `DVALUE_B` leaf. -/
example : noBV (DVALUE_Base DVALUE_Poison) = true := rfl

/-- Instance: a struct of poisons has none. -/
example : noBV (DVALUE_Struct false [DVALUE_Base DVALUE_Poison, DVALUE_Base DVALUE_Poison]) = true :=
  rfl

/-- Mutation: a `DVALUE_B` leaf fails. -/
example (bv : dvalue_bv 8) : noBV (DVALUE_Base (DVALUE_B 8 bv)) = false := rfl

/-- Mutation: a `DVALUE_B` leaf inside a struct fails. -/
example (bv : dvalue_bv 8) :
    noBV (DVALUE_Struct false [DVALUE_Base DVALUE_Poison, DVALUE_Base (DVALUE_B 8 bv)]) = false := rfl

/-- Instance: with no `argv` local, `ArgvFrame` holds at every position. -/
example (p : Equiv.Fragment.Prog) (x : VPos) : ArgvFrame p x none := fun _ h => nomatch h

/-- Mutation: an `argv` local with no definition of `p` to run fails `ArgvFrame`. -/
example (p : Equiv.Fragment.Prog) (x : VPos) (i : local_id)
    (hp : (Equiv.Corr.lower p).m_definitions = []) : ¬ ArgvFrame p x (some i) := by
  intro h
  obtain ⟨d, hd, -⟩ := h i rfl
  rw [hp] at hd
  cases hd

end Examples

end Equiv.Whole.MemPtrsCodeF6
