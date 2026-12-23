import Equiv.Whole.LibOkExactReachCurL
import Equiv.Sim.InstrF4Mem

/-!
# The pinned walk: a block stretch's machine run, and `CodeOk4A` with it

`CodeOk4A`'s last conjunct relates the stretch `isp` to its post-state only through the block
step's run (`instsB … ρ (isp ++ rest)` against `instsB … ρ' rest`, at every terminator and rest), and
that run is not injective in `(ρ', s')`. The pinned statement (`LibOkExactF4Stmt.CurL`) needs the
machine frame's own `env` and state after the stretch, so this file states the stretch's run
instruction by instruction, as `fnStep` takes it:

* `InstsRunL m fn lb o ρ s isp ρ' s'`: from `ρ`, `s`, the instructions `isp` of block `lb` of `fn`
  run to `ρ'`, `s'`, each pushing its value. The constructors carry exactly the hypotheses of the
  cursor lemmas of `LibOkExactReach`: `inst` is `cursorL_inst`'s (`instRun`), `alloca`
  `cursorL_alloca`'s (`allocaStep`), `callInline` `cursorL_callInline`'s (`beginCall` gives a
  value), `callOut` `cursorL_call`'s (`beginCall` gives a target; the tail hide `hideIf`, the
  return attributes, the callee's run and `resumeI`, at every tail kind `cursorL_call` covers).
  So the pinned cursor follows the stretch by one `LibOkExactReachCurL` lemma per constructor
  (`curL_insts`).
* `InstsRunL.append`: stretches compose; `curL_insts`: `CurL` before the stretch gives `CurL` after.
* `CodeOk4AP`: `CodeOk4A` with `InstsRunL` at the same `ρ'`, `s'` (additive: `CodeOk4A` and its
  proofs are unchanged); `CodeSim4AP`: `CodeSim4A` with `CodeOk4AP` in the ok alternative and
  in the excused alternative's prefix.

**Status:** definitions, the structural lemmas and `curL_insts`, no `sorry`. The pinned sim
lemmas (`CodeSim4AP` for each instruction family) are separate.
-/

namespace Equiv.Whole.WalkPin4

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.LibOkExactReach (instRun)
open Equiv.Whole.LibOkExactF4Stmt (tailB hideIf)

set_option autoImplicit false

/-- **The stretch `isp` of block `lb` of `fn` runs from `ρ`, `s` to `ρ'`, `s'` on the machine**,
one `fnStep` per instruction, each pushing its value (module docstring). `callInline` and `callOut`
both match `.call c`; they are disjoint through `beginCall`'s result (`.inr v` runs in place, `.inl tgt`
leaves the frame). -/
inductive InstsRunL (m : Module) (fn : Func) (lb : Label) (o : Orc) :
    Env → St → List Inst → Env → St → Prop
  | nil {ρ : Env} {s : St} : InstsRunL m fn lb o ρ s [] ρ s
  | inst {ρ ρ' : Env} {s s1 s' : St} {i : Inst} {is : List Inst} {v : Val} {l : List Event}
      (hc : ∀ c, i ≠ .call c) (ha : ∀ t cw count align sd, i ≠ .alloca t cw count align sd)
      (h : (instRun {} m fn lb ρ i).run o s = .ret l (.ok v, s1))
      (hr : InstsRunL m fn lb o (ρ.push v) s1 is ρ' s') :
      InstsRunL m fn lb o ρ s (i :: is) ρ' s'
  | alloca {ρ ρ' : Env} {s s1 s' : St} {ty : Ty} {cw : Nat} {count : Opd} {al : Nat} {sd : Bool}
      {is : List Inst} {v : Val} {l : List Event}
      (h : (haveI : Who := Who.main;
        (allocaStep {} ρ (allocaStatic lb count) sd ty cw count al : M Val)).run o s = .ret l (.ok v, s1))
      (hr : InstsRunL m fn lb o (ρ.push v) s1 is ρ' s') :
      InstsRunL m fn lb o ρ s (.alloca ty cw count al sd :: is) ρ' s'
  | callInline {ρ ρ' : Env} {s s1 s' : St} {c : Call} {is : List Inst} {v : Val} {l : List Event}
      (h : (haveI : Who := Who.main; (beginCall {} m fn ρ c : M _)).run o s = .ret l (.ok (.inr v), s1))
      (hr : InstsRunL m fn lb o (ρ.push v) s1 is ρ' s') :
      InstsRunL m fn lb o ρ s (.call c :: is) ρ' s'
  | callOut {ρ ρ' : Env} {s s1 s1' s2 s3 s4 s' : St} {c : Call} {is : List Inst} {tgt : CallTarget}
      {cra : ParamAttrs} {w v : Val} {l1 lh l2 l3 l4 : List Event}
      (hbc : (haveI : Who := Who.main; (beginCall {} m fn ρ c : M _)).run o s
        = .ret l1 (.ok (.inl tgt), s1))
      (hh : (hideIf fn ρ (tailB c.tail)).run o s1 = .ret lh (.ok (), s1'))
      (hra : (haveI : Who := Who.main; (tgt.retAttrs m : M ParamAttrs)).run o s1' = .ret l2 (.ok cra, s2))
      (hcall : (haveI : Who := Who.main; (Module.call {} m tgt : M Ret)).run o s2
        = .ret l3 (.ok (.ret w), s3))
      (hres : (haveI : Who := Who.main; (resumeI fn ρ c cra tgt.args (CalleeLate.of m tgt.args c.retAttrs.noalias tgt.code)
        (tailB c.tail) (c.copyCharge {}) (.ret w) : M (Val ⊕ Ret))).run o s3 = .ret l4 (.ok (.inl v), s4))
      (hr : InstsRunL m fn lb o (ρ.push v) s4 is ρ' s') :
      InstsRunL m fn lb o ρ s (.call c :: is) ρ' s'

/-- **Stretches compose.** -/
theorem InstsRunL.append {m : Module} {fn : Func} {lb : Label} {o : Orc} {ρ ρ1 ρ' : Env}
    {s s1 s' : St} {is1 is2 : List Inst}
    (h1 : InstsRunL m fn lb o ρ s is1 ρ1 s1) (h2 : InstsRunL m fn lb o ρ1 s1 is2 ρ' s') :
    InstsRunL m fn lb o ρ s (is1 ++ is2) ρ' s' := by
  induction h1 with
  | nil => exact h2
  | inst hc ha h _ ih => exact .inst hc ha h (ih h2)
  | alloca h _ ih => exact .alloca h (ih h2)
  | callInline h _ ih => exact .callInline h (ih h2)
  | callOut hbc hh hra hcall hres _ ih => exact .callOut hbc hh hra hcall hres (ih h2)

/-- One non-call, non-`alloca` instruction. -/
theorem InstsRunL.single_inst {m : Module} {fn : Func} {lb : Label} {o : Orc} {ρ : Env} {s s' : St}
    {i : Inst} {v : Val} {l : List Event}
    (hc : ∀ c, i ≠ .call c) (ha : ∀ t cw count align sd, i ≠ .alloca t cw count align sd)
    (h : (instRun {} m fn lb ρ i).run o s = .ret l (.ok v, s')) :
    InstsRunL m fn lb o ρ s [i] (ρ.push v) s' :=
  .inst hc ha h .nil

/-- **The pinned cursor follows the stretch**: one `LibOkExactReachCurL` cursor lemma per
constructor. -/
theorem curL_insts {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {cl : Equiv.Whole.GlueF1.SegL} {lb : Label} {b : Block} {ρ ρ' : Env} {isp isr : List Inst}
    {s s' : St} (hfn : m.funcs[cl.f]? = some cl.fn)
    (hC : Equiv.Whole.LibOkExactF4Stmt.CurL m f args o cl lb b ρ (isp ++ isr) s)
    (hr : InstsRunL m cl.fn lb o ρ s isp ρ' s') :
    Equiv.Whole.LibOkExactF4Stmt.CurL m f args o cl lb b ρ' isr s' := by
  induction hr with
  | nil => exact hC
  | inst hc ha h _ ih =>
    exact ih (Equiv.Whole.LibOkExactReachCurL.curL_inst hfn hC hc ha h)
  | alloca h _ ih => exact ih (Equiv.Whole.LibOkExactReachCurL.curL_alloca hfn hC h)
  | callInline h _ ih => exact ih (Equiv.Whole.LibOkExactReachCurL.curL_callInline hfn hC h)
  | callOut hbc hh hra hcall hres _ ih =>
    exact ih (Equiv.Whole.LibOkExactReachCurL.curL_call hfn hC hbc hh hra hcall hres)

section Sim
open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Bridge (MemMap VState)
open Equiv.Sim.InstrF4Mem (CodeOk4A CodeSim4A)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`CodeOk4A` with the stretch's machine run** at the same post-environment and post-state
(`InstsRunL`, at the walk's configuration `{}`). Both conjuncts are at `Who.main`, the walk's and
`CurL`'s instance, so they describe the same machine. -/
def CodeOk4AP (m : Module) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst)
    (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St) : Prop :=
  haveI : Who := Who.main
  CodeOk4A {} m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s' ∧
  InstsRunL m fn lb o ρ s isp ρ' s'

theorem CodeOk4AP.ok {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {pre : code dtyp} {isp : List Inst}
    {μ' : MemMap} {l' : local_env} {ρ' : Env} {σ' : VState} {s' : St}
    (h : CodeOk4AP m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s') :
    haveI : Who := Who.main
    CodeOk4A {} m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s' := h.1

/-- **`CodeSim4A` with the stretch's machine run**: the ok alternative, and the prefix of the
excused alternative, carry `InstsRunL`; the UB alternative is `CodeSim4A`'s. -/
def CodeSim4AP (m : Module) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst) : Prop :=
  haveI : Who := Who.main
  (∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
    CodeOk4AP m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s') ∨
  (∃ (msg : string) (why : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), MemUbLaw r → IntrUbLaw r → ∀ (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l → globals st = genv →
      TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (raiseUB msg)) ∧
    ∀ (call : CallTarget → M Ret) (t : Term) (rest : List Inst),
      (blockStep (instsB {} m call f fn lb t ρ (isp ++ rest))).run o s = .ret [] (.error (.ub why), s')) ∨
  (∃ (pre1 post : code dtyp) (vi : (instr_id × instr dtyp) × Equiv.Corr.VMd) (isp1 isp2 : List Inst)
      (μ1 : MemMap) (l1 : local_env) (ρ1 : Env) (σ1 : VState) (s1 : St),
    pre = pre1 ++ vi :: post ∧ isp = isp1 ++ isp2 ∧ isp1.length = pre1.length ∧
    CodeOk4AP m f fn lb o genv μ sc Γ ex l ρ σ s pre1 isp1 μ1 l1 ρ1 σ1 s1 ∧
    (pre1 = [] → μ1 = μ ∧ l1 = l ∧ ρ1 = ρ ∧ σ1 = σ ∧ s1 = s) ∧
    ExcusedI4 genv μ1 σ1 s1.mem l1 vi)

/-- Forgetting the run: `CodeSim4AP` is a `CodeSim4A`. -/
theorem CodeSim4AP.toA {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {pre : code dtyp} {isp : List Inst}
    (h : CodeSim4AP m f fn lb o genv μ sc Γ ex l ρ σ s pre isp) :
    haveI : Who := Who.main
    CodeSim4A {} m f fn lb o genv μ sc Γ ex l ρ σ s pre isp := by
  rcases h with ⟨μ', l', ρ', σ', s', h⟩ | h |
      ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, h1, h2, h3, h4, h5, h6⟩
  · exact .inl ⟨μ', l', ρ', σ', s', h.1⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨pre1, post, vi, isp1, isp2, μ1, l1, ρ1, σ1, s1, h1, h2, h3, h4.1, h5, h6⟩)

end Sim

end Equiv.Whole.WalkPin4
