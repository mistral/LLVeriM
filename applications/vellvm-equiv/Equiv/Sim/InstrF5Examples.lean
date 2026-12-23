import Equiv.Sim.InstrF5
import Equiv.Sim.InstrF5MemExamples

/-!
# Rule-6 instances and mutations of `InstrF5`

**Instances** (`instr_sim5A`, each premise discharged):
* `snan.ll`'s `%2 = fadd double %0, %1` at `sNaN(1)`, `3.14` (`InstrF5Op.Examples`' locals `lN`,
  LLVM2Lean's `ρN`), at the oracle of its one read (`oracleOf`, from a state at internal counter
  0): `fadd_snan_sim5A`. The count is one (`reqI5_fadd`), so the step consumes one answer.
* `double_mem_call.ll`'s `alloca double, align 8` (`InstrF5MemExamples`), at `Orc.zero`, which
  answers its `.free` read (`allocaD_sim5A`, count one);
* `load double, ptr null` and `store double 2.0, ptr null` (`InstrF5MemExamples`), at `Orc.zero`,
  with no read (`loadNull_sim5A`, `storeNull_sim5A`, count zero);
* `%2 = select i1 true, double 2.0, double %1` on `lN`/`ρN`, at `Orc.zero`, with no read
  (`selD_sim5A`): `op_sim5` at an F5 atom (`2.0`) and register type (`double`), which `opOkD4`
  rejects (`not_opOkD4_sel`), so it is not an instance of `RelF4.op_sim4`.

**Mutations** (one token each):
* the oracle: `Orc.zero` does not answer the `fadd`'s read (`not_oracleAt_zero_fadd`), so `hO`
  fails there and `instr_sim5A` claims nothing; nor does `Orc.zero` answer it with Vellvm's index;
* `instrOkD5` rejects `fadd nnan` (`not_instrOkD5_nnan`), `frem` (`not_instrOkD5_frem`) and
  `alloca x86_fp80` (`InstrF5MemExamples.not_instrOkD5_fp80Alloca`);
* the dispatch: `isFOpD` takes `fadd` and not `add` (`isFOpD_fadd`, `not_isFOpD_add`);
* the count: `alloca` reads (`reqI5_alloca`: `[.free]`), `load`/`store` do not.

Every proof is `decide +kernel`, `rfl` or an application, with the 3 standard axioms (the
`instr_sim5A` instances inherit its proof status).
-/

namespace Equiv.Sim.InstrF5Examples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open Equiv.Bridge (TyRel ValRel)
open Equiv.Sim.InstrF3.AllocaSimExamples (σE sE μE mE fnE cfgE hM hL hA hVf hfr)
open Equiv.Sim.InstrF5MemExamples (xp xv dblT ptrT al8 two iA iL iS hIA hIL hIS hwA hwL hwS hL4
  hG hF_allocaD)
open Equiv.Sim.InstrFloatEx (x0 x1 l2 dD vD env2 eL eAdd iAdd ρN)
open Equiv.Sim.InstrF5Op.Examples (gE lN csN reqF_snan not_oracleAt_zero eAddN)
open Equiv.Sim.InstrF5 (CodeSim5A instr_sim5A reqI5 isFOpD)
open Equiv.Ops.FOps (dtD)
open Equiv.Ops.FOracle (Req ansList OracleAt oracleOf)
open LLVM2Lean.IR (Inst Who)
open FVM (Orc)

set_option autoImplicit false

attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

local instance : Who := Who.main

/-! ## Shared premises -/

/-- `GlobalOpd` for the operands of an instruction none of which is a global name. -/
theorem hgo_of {ins : instr dtyp}
    (h : (Equiv.Corr.instrOpdsD ins).all (fun y => !Equiv.Sim.LocalsLive4.isGlobalD y.2) = true) :
    ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Sim.InstrF4Mem.GlobalOpd mE y.2 := by
  intro y hy hg
  have := List.all_eq_true.mp h y hy
  rw [hg] at this
  cases this

theorem hP_of {ins : instr dtyp} (h : (Equiv.Corr.instrOpdsD ins).all Equiv.Corr.opdPtrOkD = true) :
    ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Corr.opdPtrOkD y = true :=
  List.all_eq_true.mp h

/-- `sE`'s memory has no byte, so no fragment byte, whatever the locals. -/
theorem hNF_of (l : local_env) : Equiv.Sim.InstrF4Mem.NoFrag4 μE sE none l := by
  intro b o q j as h
  exact absurd h (by simp [sE, LLVM2Lean.IR.Mem.byteAt, LLVM2Lean.IR.Mem.pushFrame,
    LLVM2Lean.IR.Mem.empty]; intro h; cases h)

/-- `Orc.zero` answers a `.free` read. -/
theorem oracleAt_zero_free {H : Type} (s : LLVM2Lean.IR.StG H) :
    OracleAt Orc.zero s (ansList [.free]) := by
  intro j hj
  have : j = 0 := by simpa [ansList] using hj
  subst this
  rfl

theorem tick_sE : FVM.HasTicks.tick sE .int = 0 := rfl

/-! ## Memory instructions (no float operation) -/

theorem reqI5_alloca : reqI5 {} Maps.empty Maps.empty (.IId xp, .INSTR_Alloca dblT [al8]) =
    [.free] := rfl

/-- **`instr_sim5A` on `alloca double, align 8`**, at `Orc.zero`: one read, the `.free` one. -/
theorem allocaD_sim5A :
    CodeSim5A 1 cfgE mE 0 fnE 0 Orc.zero Maps.empty μE [] #[] none Maps.empty #[] σE sE
      [((.IId xp, .INSTR_Alloca dblT [al8]), [])] [iA] :=
  instr_sim5A (names := []) (libs := []) (gl := []) (ha := true) cfgE 0 fnE 0 Orc.zero Maps.empty
    rfl rfl (Equiv.Sim.Instr.EnvRel.nil _ _) hIA (fun _ _ _ _ _ h => by cases h)
    (by decide +kernel) (by decide +kernel) hwA hL4 (fun _ h => by cases h) hG
    (hgo_of (by decide +kernel)) (hP_of (by decide +kernel)) hM (hNF_of _) hA hVf hfr
    (oracleAt_zero_free sE)

/-- **`instr_sim5A` on `load double, ptr null, align 8`**, at `Orc.zero`: no read. -/
theorem loadNull_sim5A :
    CodeSim5A 0 cfgE mE 0 fnE 0 Orc.zero Maps.empty μE [] #[] none Maps.empty #[] σE sE
      [((.IId xv, .INSTR_Load dblT (ptrT, .EXP_Null) [al8]), [])] [iL] :=
  instr_sim5A (names := []) (libs := []) (gl := []) (ha := true) cfgE 0 fnE 0 Orc.zero Maps.empty
    rfl rfl (Equiv.Sim.Instr.EnvRel.nil _ _) hIL (fun _ _ _ _ _ h => by cases h)
    (by decide +kernel) (by decide +kernel) hwL hL4 (fun _ h => by cases h) hG
    (hgo_of (by decide +kernel)) (hP_of (by decide +kernel)) hM (hNF_of _) hA hVf hfr
    (fun _ hj => absurd hj (Nat.not_lt_zero _))

/-- **`instr_sim5A` on `store double 2.0, ptr null, align 8`**, at `Orc.zero`: no read. -/
theorem storeNull_sim5A :
    CodeSim5A 0 cfgE mE 0 fnE 0 Orc.zero Maps.empty μE [] #[] none Maps.empty #[] σE sE
      [((.IVoid 0, .INSTR_Store (dblT, .EXP_Float two) (ptrT, .EXP_Null) [al8]), [])] [iS] :=
  instr_sim5A (names := []) (libs := []) (gl := []) (ha := true) cfgE 0 fnE 0 Orc.zero Maps.empty
    rfl rfl (Equiv.Sim.Instr.EnvRel.nil _ _) hIS (fun _ _ _ _ _ h => by cases h)
    (by decide +kernel) (by decide +kernel) hwS hL4 (fun _ h => by cases h) hG
    (hgo_of (by decide +kernel)) (hP_of (by decide +kernel)) hM (hNF_of _) hA hVf hfr
    (fun _ hj => absurd hj (Nat.not_lt_zero _))

/-! ## `snan.ll`'s `fadd` (one NaN read) -/

/-- The result's name, `%2`. -/
def x2 : raw_id := .Anon 2

def dblL : LLVM2Lean.IR.Ty := .fp .double

/-- `%2 = fadd double %0, %1`. -/
def faddI : instr_id × instr dtyp := (.IId x2, .INSTR_Op eAdd)

theorem hIF : Equiv.Corr.InstRel mE [some x0, some x1] (.IId x2) (.INSTR_Op eAdd) [] iAdd :=
  Equiv.Corr.inst?_sound (by decide +kernel)

theorem hEF : Equiv.Sim.Instr.EnvRel μE.ι [some x0, some x1] #[dblL, dblL] lN ρN :=
  env2 (TyRel.fp _ _ rfl) (ValRel.double (Equiv.Bridge.Float.ofBits64 0x7FF0000000000001#64))
    (ValRel.double (Equiv.Bridge.Float.ofBits64 0x40091EB851EB851F#64))

theorem hwF : LLVM2Lean.IR.Inst.wf mE #[dblL, dblL] iAdd = .ok () := by decide +kernel

/-- `lN`'s two locals are doubles: no pointer leaf; `ρN` has no `noprov` pointer. -/
theorem hLF : Equiv.Sim.LocalsLive4.LocalsLive4 μE sE.mem none lN ρN := by
  refine ⟨?_, ?_⟩
  · intro x v hx _ p hp
    rw [lN, l2, Equiv.Sim.RMLaw.lookup_add] at hx
    split at hx
    · cases hx; cases hp
    · rw [Equiv.Sim.RMLaw.lookup_add] at hx
      split at hx
      · cases hx; cases hp
      · exact absurd hx (by simp [Maps.lookup, Maps.empty, Vellvm.Syntax.RawIdMaps.RM.find,
          Vellvm.Syntax.RawIdMaps.RM.empty])
  · intro w hw
    simp [ρN] at hw
    rcases hw with rfl | rfl <;> rfl

theorem instrOk_fadd : Equiv.Corr.instrOkD5 false [] [] [] true faddI = true := by decide +kernel

theorem reqI5_fadd : reqI5 {} lN gE faddI = [.nan csN 4] := reqF_snan

/-- **`instr_sim5A` on `snan.ll`'s `fadd`**, at the oracle of its one read (`oracleOf`), from the
entry state (internal counter 0): the ok, UB or excused alternative, with the counter advanced by
one on the ok one. -/
theorem fadd_snan_sim5A :
    CodeSim5A 1 cfgE mE 0 fnE 0 (oracleOf (reqI5 {} lN gE faddI)) gE μE [some x0, some x1]
      #[dblL, dblL] none lN ρN σE sE [(faddI, [])] [iAdd] := by
  have h := instr_sim5A (names := []) (libs := []) (gl := []) (ha := true) cfgE 0 fnE 0
    (oracleOf (reqI5 {} lN gE faddI)) gE
    rfl rfl hEF hIF (fun _ _ _ _ _ h => by cases h)
    instrOk_fadd (by decide +kernel) hwF hLF (fun _ h => by cases h) hG
    (hgo_of (by decide +kernel)) (hP_of (by decide +kernel)) hM (hNF_of _) hA hVf hfr
    (Equiv.Ops.FOracle.oracleAt_oracleOf _ sE tick_sE)
  have h1 : (reqI5 cfgE.fp lN gE (.IId x2, .INSTR_Op eAdd)).length = 1 :=
    congrArg List.length reqI5_fadd
  rw [h1] at h
  exact h

/-! ## A `select` at `double` with a float literal (`op_sim5`, no read) -/

/-- `%2 = select i1 true, double 2.0, double %1`: an F5 operation that is not floating-point, with
an F5 atom (`2.0`) at an F5 register type (`double`), so `op_sim5`'s `select_sim5`, not `op_sim4`. -/
def eSel : exp dtyp :=
  .OP_Select [] (.DTYPE_Base (.DTYPE_I 1), .EXP_Bool true) (dtD, .EXP_Float two) (dtD, eL x1)

/-- LLVM2Lean's `select i1 true, double 2.0, double %1`. -/
def iSel : Inst := .select (.int 1) (.fp .double) (.const (.int 1 1))
  (.const (.cast .bitcast {} (.int 64) (.fp .double) (.int 64 0x4000000000000000#64))) (.loc 1)

def selI : instr_id × instr dtyp := (.IId x2, .INSTR_Op eSel)

theorem hISel : Equiv.Corr.InstRel mE [some x0, some x1] (.IId x2) (.INSTR_Op eSel) [] iSel :=
  Equiv.Corr.inst?_sound (by decide +kernel)

theorem hwSel : LLVM2Lean.IR.Inst.wf mE #[dblL, dblL] iSel = .ok () := by decide +kernel

theorem instrOk_sel : Equiv.Corr.instrOkD5 false [] [] [] true selI = true := by decide +kernel

/-- `opOkD4` rejects it: `2.0` is not an F4 atom, so `op_sim4` does not apply. -/
theorem not_opOkD4_sel : Equiv.Corr.opOkD4 false [] eSel = false := by decide +kernel

theorem not_isFOpD_sel : isFOpD eSel = false := rfl

theorem reqI5_sel : reqI5 {} lN gE selI = [] := rfl

/-- **`instr_sim5A` on `select i1 true, double 2.0, double %1`**, at `Orc.zero`: no read. -/
theorem selD_sim5A :
    CodeSim5A 0 cfgE mE 0 fnE 0 Orc.zero gE μE [some x0, some x1]
      #[dblL, dblL] none lN ρN σE sE [(selI, [])] [iSel] :=
  instr_sim5A (names := []) (libs := []) (gl := []) (ha := true) cfgE 0 fnE 0 Orc.zero gE
    rfl rfl hEF hISel (fun _ _ _ _ _ h => by cases h)
    instrOk_sel (by decide +kernel) hwSel hLF (fun _ h => by cases h) hG
    (hgo_of (by decide +kernel)) (hP_of (by decide +kernel)) hM (hNF_of _) hA hVf hfr
    (fun _ hj => absurd hj (Nat.not_lt_zero _))

/-! ## Mutations -/

/-- **The oracle**: `Orc.zero` does not answer the `fadd`'s read, so `hO` fails. -/
theorem not_oracleAt_zero_fadd : ¬ OracleAt Orc.zero sE (ansList (reqI5 {} lN gE faddI)) :=
  fun h => not_oracleAt_zero sE (by rw [List.append_nil]; exact h)

theorem not_instrOkD5_nnan :
    Equiv.Corr.instrOkD5 false [] [] [] true (.IId x2, .INSTR_Op eAddN) = false := by decide +kernel

theorem not_instrOkD5_frem : Equiv.Corr.instrOkD5 false [] [] [] true
    (.IId x2, .INSTR_Op (.OP_FBinop .FRem [] dtD (eL x0) (eL x1))) = false := by decide +kernel

theorem isFOpD_fadd : isFOpD eAdd = true := rfl

/-- `add i64 %0, %1`: not a float operation, so `op_sim5` (no read) takes it. -/
theorem not_isFOpD_add :
    isFOpD (.OP_IBinop (.Add false false) (.DTYPE_Base (.DTYPE_I 64)) (eL x0) (eL x1)) = false :=
  rfl

theorem reqI5_load : reqI5 {} Maps.empty Maps.empty
    (.IId xv, .INSTR_Load dblT (ptrT, .EXP_Null) [al8]) = [] := rfl

end Equiv.Sim.InstrF5Examples
