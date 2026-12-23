import Equiv.Sim.CodeSim
import Equiv.Sim.InstrFloatEx
import Equiv.Whole.GlueExamples

/-!
# An instance and a mutation of `codeF_sim`

A straight-line block of two float instructions, the second reading the first's result:

```llvm
%a = fadd double %x, %y      ; 1.0 + 2.0
%b = fmul double %a, %z      ; 3.0 * 4.0
```

in scope `[%x, %y, %z]` (levels 0, 1, 2), so `%a` is level 3 and `%b` level 4. Both instructions go
through `CodeRelF.float`; `CodeE1` holds along the code in the locals that reach each instruction
(`instrLocalsF`: `%a = 3.0` is in the locals of the `fmul`).

* `codeF_sim_fmul`: `codeF_sim`'s undefined-behaviour disjunct is refuted (Vellvm's `codeLocalsF`
  is defined, so its code reaches its continuation and not `raiseUB`); the value disjunct gives an
  environment `ρ'` holding `%b = 12.0` (`0x4028000000000000`) at level 4, and at every oracle and
  state LLVM2Lean's run of the block is its terminator's run in `ρ'`, at a state that differs in
  the counters only (the two `TicksOnly` steps composed).
* **Mutation** `not_codeE1_snan`: the same block with the second instruction `fadd double %z, %a`
  and `%z` the signalling NaN `0x7FF0000000000001` (`snan.ll`): Vellvm's result is a NaN, so
  `CodeE1` fails at the second instruction in the reaching locals (D-0011: E3 only).
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.EOU Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr
open Equiv.Sim.VInstrFloat (opValF)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Bridge.Float (toBits64 ofBits64)
open Equiv.Ops.FOps (dtD)
open Equiv.Corr (OpdRel)
open Equiv.Sim.InstrFloat (FExpInstRel FmfOk E1Ok)
open Equiv.Sim.InstrFloatEx (x0 x1 eL dD vD)
open Equiv.Sim.CodeSim
open LLVM2Lean.IR (Env Ctx Val Inst Term Func FnId Label Module Who SemCfg CallTarget M Ret St
  instsB termB)
open FVM (Orc blockStep)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Equiv.Sim.CodeSimEx

def x2 : raw_id := .Anon 2
def x3 : raw_id := .Anon 3
def x4 : raw_id := .Anon 4

/-- `%x = 1.0`, `%y = 2.0`, `%z = 4.0`. -/
def l3 (z : BitVec 64) : local_env :=
  Maps.add x2 (dD z) (Maps.add x1 (dD 0x4000000000000000#64) (Maps.add x0 (dD 0x3FF0000000000000#64) Maps.empty))
def ρ3 (z : BitVec 64) : Env := #[vD 0x3FF0000000000000#64, vD 0x4000000000000000#64, vD z]
def sc3 : Equiv.Corr.Scope := [some x0, some x1, some x2]
def Γ3 : Ctx := #[.fp .double, .fp .double, .fp .double]

/-- `%a = fadd double %x, %y; %b = fmul double %a, %z`. -/
def cV : code dtyp :=
  [((IId x3, INSTR_Op (.OP_FBinop .FAdd [] dtD (eL x0) (eL x1))), []),
   ((IId x4, INSTR_Op (.OP_FBinop .FMul [] dtD (eL x3) (eL x2))), [])]
def cL : List Inst :=
  [.fbin .fadd {} .double (.loc 0) (.loc 1) [], .fbin .fmul {} .double (.loc 3) (.loc 2) []]

theorem hE (z : BitVec 64) : EnvRel PtrMap.empty sc3 Γ3 (l3 z) (ρ3 z) := by
  refine ⟨rfl, rfl, fun lvl x h => ?_⟩
  rcases lvl with _ | _ | _ | lvl
  · cases h; exact ⟨_, _, _, rfl, rfl, rfl, dtD, TyRel.fp _ _ rfl, ValRel.double _⟩
  · cases h; exact ⟨_, _, _, rfl, rfl, rfl, dtD, TyRel.fp _ _ rfl, ValRel.double _⟩
  · cases h; exact ⟨_, _, _, rfl, rfl, rfl, dtD, TyRel.fp _ _ rfl, ValRel.double _⟩
  · simp [sc3] at h

theorem hC : CodeRelF ({} : Module) sc3 cV cL :=
  .float (FExpInstRel.fbin (op := .add) (dbl := true) (by simp [FmfOk]) (fun _ => rfl)
      (OpdRel.loc rfl) (OpdRel.loc rfl)) rfl <|
  .float (FExpInstRel.fbin (op := .mul) (dbl := true) (by simp [FmfOk]) (fun _ => rfl)
      (OpdRel.loc rfl) (OpdRel.loc rfl)) rfl .nil

theorem hN : ((sc3 ++ Equiv.Corr.codeSlots cV).filterMap id).Nodup := by decide +kernel

theorem hw : LLVM2Lean.IR.Inst.wfList ({} : Module) Γ3 0 cL = .ok () := by decide +kernel

/-- Vellvm's locals after `%a`: `%a = 3.0`. -/
theorem hl1 (z : BitVec 64) :
    instrLocalsF (l3 z) ((IId x3, INSTR_Op (.OP_FBinop .FAdd [] dtD (eL x0) (eL x1))), []) =
      some (Maps.add x3 (dD 0x4008000000000000#64) (l3 z)) := by rfl

/-- `CodeE1` along the code: `fadd 1.0 2.0` and, in the locals that reach it, `fmul 3.0 4.0`
have no NaN result. -/
theorem h1 : CodeE1 (l3 0x4010000000000000#64) cV cL := by
  refine ⟨fun _ => ⟨rfl, rfl, fun v1 v2 h1 h2 => ?_⟩, fun l' hl => ⟨fun _ => ⟨rfl, rfl, fun v1 v2 h1 h2 => ?_⟩, fun _ _ => trivial⟩⟩
  · cases h1; cases h2; intro x hx; cases hx; decide
  · have := (hl1 0x4010000000000000#64).symm.trans hl; cases this
    cases h1; cases h2; intro x hx; cases hx; decide

/-- Vellvm's locals after the block: `%b = 12.0`. -/
theorem hlV : codeLocalsF (l3 0x4010000000000000#64) cV =
    some (Maps.add x4 (dD 0x4028000000000000#64)
      (Maps.add x3 (dD 0x4008000000000000#64) (l3 0x4010000000000000#64))) := by
  simp only [cV, codeLocalsF, hl1, Option.bind_some]
  rfl

/-- A Vellvm state with locals `l` (the rest is initial). -/
def stV (l : local_env) : FusedS :=
  (Vellvm.Semantics.Interfaces.Memory.initial_state, ((⟨l, none, none⟩, []), Vellvm.Syntax.RawIdMaps.RM.empty))

/-- **`codeF_sim` on the two-instruction float block.** The undefined-behaviour disjunct is refuted
(Vellvm's code returns to its continuation, it does not raise UB); in the value disjunct LLVM2Lean's
environment holds `%b = 12.0` at level 4 and its run of the block reaches the terminator at a state
that differs from the initial one in the counters only. -/
theorem codeF_sim_fmul [Who] (cfg : SemCfg) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (lb : Label) (t : Term) :
    ∃ ρ' : Env, ρ'[4]? = some (.int 64 (.val 0x4028000000000000#64)) ∧
      ∀ (o : Orc) (s : St), ∃ s', TicksOnly s s' ∧
        (blockStep (instsB cfg {} call f fn lb t (ρ3 0x4010000000000000#64) cL)).run o s =
          (blockStep (termB cfg {} call f fn ρ' t)).run o s' := by
  rcases codeF_sim (cfg := cfg) (call := call) (f := f) (fn := fn) lb t 0 (hE _) hC hN hw h1 with
    ⟨l', ρ', hl, hE', hb⟩ | ⟨msg, why, hv, -⟩
  · rw [hlV] at hl; cases hl
    obtain ⟨dv, w, ty, hdv, hρ, -, dt, -, hval⟩ := hE'.2.2 4 x4 rfl
    cases hdv
    cases hval
    exact ⟨ρ', by rw [hρ, Equiv.Bridge.Float.toBits64_ofBits64], hb⟩
  · exfalso
    have hU := hv (VRunner Equiv.Whole.GlueExamples.noCtx Unit) none Ret (stV (l3 0x4010000000000000#64)) rfl
    have hR := VRun_codeF (VRunner Equiv.Whole.GlueExamples.noCtx Unit) cV none Ret
      (stV (l3 0x4010000000000000#64)) _ hlV
    simp only [VRunner, VRun_ret] at hR hU
    obtain ⟨X, e, k, hk⟩ := Equiv.Whole.GlueExamples.raiseUB_vis (T := FusedS × Unit) msg
    rw [hk] at hU
    exact Equiv.Whole.GlueExamples.TauTo_ret_vis hR hU

/-! ## Mutation: a signalling NaN in the second instruction (`snan.ll`, D-0011) -/

/-- `%a = fadd double %x, %y; %b = fadd double %z, %a`. -/
def cVM : code dtyp :=
  [((IId x3, INSTR_Op (.OP_FBinop .FAdd [] dtD (eL x0) (eL x1))), []),
   ((IId x4, INSTR_Op (.OP_FBinop .FAdd [] dtD (eL x2) (eL x3))), [])]
def cLM : List Inst :=
  [.fbin .fadd {} .double (.loc 0) (.loc 1) [], .fbin .fadd {} .double (.loc 2) (.loc 3) []]

/-- The mutated block is still under `CodeRelF`: only `CodeE1` rejects it. -/
theorem hCM : CodeRelF ({} : Module) sc3 cVM cLM :=
  .float (FExpInstRel.fbin (op := .add) (dbl := true) (by simp [FmfOk]) (fun _ => rfl)
      (OpdRel.loc rfl) (OpdRel.loc rfl)) rfl <|
  .float (FExpInstRel.fbin (op := .add) (dbl := true) (by simp [FmfOk]) (fun _ => rfl)
      (OpdRel.loc rfl) (OpdRel.loc rfl)) rfl .nil

/-- **Rejected:** with `%z = sNaN(1)`, the second `fadd`'s Vellvm result is the NaN
`0x7FF0000000000001`, so `CodeE1` fails in the locals that reach it (`%a = 3.0`). -/
theorem not_codeE1_snan : ¬ CodeE1 (l3 0x7FF0000000000001#64) cVM cLM := by
  intro h
  have h2 := (h.2 _ (hl1 0x7FF0000000000001#64)).1 rfl
  have := h2.2.2 _ _ rfl rfl _ rfl
  revert this; decide

end Equiv.Sim.CodeSimEx
