import Equiv.Sim.InstrF5Mem
import Equiv.Sim.InstrF5Op
import Equiv.Ops.FloatOracleList
import Equiv.Sim.CodeSim
import Equiv.Ops.TickKeepF5
import Equiv.Sim.GepF5

/-!
# F5's instruction dispatcher

**Statements**. `RelF4.instr_sim4A` (`Whole/RelF4Walk.lean`) runs one F4
instruction that is not a call: it picks `alloca_sim4`, `InstrF4Mem.load_sim4A`/`store_sim4A`/
`gep_sim4A` or `op_sim4` by the `InstRel` case, and reads their fragment premises off
`instrOkD4`. This file states F5's twin `instr_sim5A`, for an instruction admitted by
`Corr.instrOkD5 false` (FragmentF5, what `InF5D`'s `blockOkD5` checks). It dispatches:

* `alloca`/`load`/`store` to `InstrF5Mem.alloca_sim5`/`load_sim5A`/`store_sim5A`,
  through `alloca_sim5T`/`load_sim5T`/`store_sim5T` below, which add the tick count;
* `getelementptr` to `gep_sim5A`: `InstrF4Mem.gep_sim4A` at F5's memory types (`memTyD5`);
* a floating-point operation (`isFOpD`: `fadd`…`fdiv`, `fneg`, `fcmp`, `fpext`, `fptrunc`,
  `[su]itofp`, `fpto[su]i`, `bitcast`) to `fop_sim5`, by `InstrF5Op.instrF5_step`
  and `InstrFloatCorr.fexp_of_corr`;
* every other operation to `op_sim5`: `RelF4.op_sim4` at `opOkD5`. Its atoms may be F5's
  (`atomD5`: float literals, e.g. `select i1 %c, double 1.0, double %x`), so it is not an
  instance of `op_sim4`.

**The oracle.** `CodeSim4A` has no handle on the oracle. F5's headline is E3 (D-0011), at the one
oracle the glue builds for the whole run (`FOracle.oracleOf`). So the step must say
how many internal answers it consumes. `reqI5 fp l genv vi` gives **the instruction's internal
reads**, as Vellvm's run decides them: `[.free]` for `alloca` (`allocaStep`'s one `chooseInt`,
`Ops/MemAllocaStep.lean:70`); `InstrF5Op.reqF fp l genv e` for an operation `e` (`[.nan cs i]` at a
reading NaN `pick`, `[]` for every other operation); `[]` for `load`/`store` (vendor
`Sem/Inst.lean:600-611`: no `chooseInt`).

* `CodeSim5A k …` is `CodeSim4A` whose ok alternative also says that the internal counter
  advanced by exactly `k`: `tick s' .int = tick s .int + k`. The UB and excused alternatives are
  unchanged: both end the comparison of the run, so no later read follows. `CodeSim5A.to4A`
  forgets the count.
* `instr_sim5A` concludes `CodeSim5A (reqI5 cfg.fp l genv (id, ins)).length …`, given
  `hO : OracleAt o s (ansList (reqI5 cfg.fp l genv (id, ins)))` (the oracle answers the
  instruction's reads at `s`'s counter) and LLVM2Lean's configuration `cfg.fp.reads = .several`
  (the default `SemCfg`'s, as `instrF5_step`).
* The glue chains it with `oracleAt_prefix` (a premise `OracleAt o s (ansList (rq ++ rest))` gives
  `hO`) and `oracleAt_rest` (the count gives `OracleAt o s' (ansList rest)` after the step),
  which is `FOracle.oracleAt_advance`.

`hO` is used only by the floating-point case. `alloca`'s read places the block: F4's `alloca_sim4`
holds at every oracle, so the `.free` answer is not needed there; it is counted, so that later
reads stay in step.

The other premises are `instr_sim4A`'s, word for word, except `hF : instrOkD5 false …` (for
`instrOkD4 false …`).

**Proofs.** `op_sim5` splits on the `ExpInstRel` case. `select`/`extractvalue`/`insertvalue`, whose
operands may be F5 atoms at any F5 register type, go to section `CaseB5`'s `select_sim5`/
`extractValue_sim5`/`insertValue_sim5`: copies of `RelF4Walk`'s `select_sim4_ptr`/
`extractValue_sim4_ptr`/`insertValue_sim4_ptr` with `OpdF5.opd_sim5` for `opd_sim4` (and
`opd_leaf5` for `opd_leaf4`). Every other non-float case is integer-typed. Section `Atoms5` shows
that its F5 atoms are F4 atoms (`atomD4_of_opd5_int`, `atomD4_of_maskRel`), so `opOkD5` gives
`opOkD4` and the case is `RelF4.op_sim4`. In both, `TickKeepF5.tint_of_instsB_eq` keeps the counter.
`instr_sim5A` is `instr_sim4A`'s dispatch, with `reqI5` reduced per case (`reqF … e = []` off
`isFOpD`).

## Rule 6

`Equiv/Sim/InstrF5Examples.lean`: `instr_sim5A` on `snan.ll`'s `fadd double sNaN(1), 3.14` (one
read, at `oracleOf` of it), on `double_mem_call.ll`'s `alloca double` (one `.free` read, at
`Orc.zero`) and on `load`/`store double` (no read); mutations: `instrOkD5` rejects `frem`,
`fadd nnan` and `alloca x86_fp80`; `Orc.zero` does not answer the `fadd`'s read; `isFOpD`
separates `fadd` from `add`.

Duplication: the opens are `InstrF5Mem`'s; `CodeSim5A` restates `CodeSim4A`'s three alternatives
(InstrF4Mem.lean:719), with the count added to the first. Section `CaseB5` (about 300 lines) is a
textual copy of `RelF4Walk.lean`'s `opd_leaf4` and `CaseB4b` at `opOkD5`/`tatomD5`; generalizing
those over the atom predicate would change F4 statements.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomD4 isGlobalD)
open Equiv.Sim.InstrF4Mem (CodeSim4A CodeOk4A NoFrag4 GlobalOpd)
open Equiv.Sim.InstrF5Op (reqF)
open Equiv.Ops.FOracle (Req ansList OracleAt)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg FpCfg StG)
open FVM (Orc)
set_option autoImplicit false

namespace Equiv.Sim.InstrF5

attribute [local instance] IPZ IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## F5 atoms at integer types are F4 atoms -/

section Atoms5

/-- An F5 constant read at `iN` is an F4 atom: `ConstRel` relates float literals, `null` and `@g`
only at `float`/`double`/`ptr`. -/
theorem atomD4_of_constRel_int5 {m : Module} {gl : List global_id} {dt : dtyp} {e : exp dtyp}
    {c : LLVM2Lean.IR.Const} (h : Equiv.Corr.ConstRel m dt e c) (hd : Equiv.Corr.intTyD dt = true)
    (ha : Equiv.Corr.atomD5 gl e = true) : Equiv.Corr.atomD4 gl e = true := by
  cases h <;> simp_all [Equiv.Corr.intTyD, Equiv.Corr.atomD4, Equiv.Corr.atomD5, Equiv.Corr.atomD]

/-- `atomD4_of_constRel_int5` on the lanes of an integer vector literal. -/
theorem atomD4L_of_constsRel_int5 {m : Module} {gl : List global_id} {de : dtyp}
    (hd : Equiv.Corr.intTyD de = true) :
    ∀ {es : List (dtyp × exp dtyp)} {cs : List LLVM2Lean.IR.Const}, Equiv.Corr.ConstsRel m es cs →
    (∀ x ∈ es, x.1 = de) → Equiv.Corr.atomD5L gl es = true → Equiv.Corr.atomD4L gl es = true
  | _, _, .nil, _, _ => rfl
  | (dt, e) :: es, _, .cons hc hcs, hall, ha => by
    obtain rfl : dt = de := hall (dt, e) (by simp)
    simp only [Equiv.Corr.atomD5L, Equiv.Corr.atomD4L, Bool.and_eq_true] at ha ⊢
    refine ⟨⟨?_, atomD4_of_constRel_int5 hc hd ha.1.2⟩,
      atomD4L_of_constsRel_int5 hd hcs (fun x hx => hall x (by simp [hx])) ha.2⟩
    revert hd; unfold Equiv.Corr.intTyD; split <;> simp [Equiv.Corr.tyD3]

/-- **An F5 operand at `iN` or `<n x iN>` is an F4 atom** (a local, or an integer, `undef`,
`poison`, `zeroinitializer` or integer vector literal). -/
theorem atomD4_of_opd5_int {m : Module} {sc : Equiv.Corr.Scope} {gl : List global_id}
    {dt : dtyp} {e : exp dtyp} {o : LLVM2Lean.IR.Opd} (h : Equiv.Corr.OpdRel m sc dt e o)
    (hd : Equiv.Corr.intTyD dt = true ∨ Equiv.Corr.vecIntD dt = true)
    (ha : Equiv.Corr.atomD5 gl e = true) : Equiv.Corr.atomD4 gl e = true := by
  cases h with
  | loc => simp [Equiv.Corr.atomD4, Equiv.Corr.atomD]
  | const hK =>
    rcases hd with hd | hd
    · exact atomD4_of_constRel_int5 hK hd ha
    · cases hK with
      | @vector n de t es cs ht he hl hcs =>
        have hde : Equiv.Corr.intTyD de = true := by
          revert hd; unfold Equiv.Corr.vecIntD; split
          · rename_i h; cases h; simp [Equiv.Corr.intTyD]
          · simp
        simp only [Equiv.Corr.atomD5, Equiv.Corr.atomD4] at ha ⊢
        exact atomD4L_of_constsRel_int5 hde hcs he ha
      | _ => simp_all [Equiv.Corr.vecIntD, Equiv.Corr.atomD4, Equiv.Corr.atomD5, Equiv.Corr.atomD]

/-- `tyD3` at an integer or integer vector type. -/
theorem tyD3_of_int {dt : dtyp} (hd : Equiv.Corr.intTyD dt = true ∨ Equiv.Corr.vecIntD dt = true) :
    Equiv.Corr.tyD3 dt = true := by
  rcases hd with hd | hd
  · revert hd; unfold Equiv.Corr.intTyD; split <;> simp [Equiv.Corr.tyD3]
  · revert hd; unfold Equiv.Corr.vecIntD; split <;> simp [Equiv.Corr.tyD3]

/-- The element type of an integer vector type is an integer type. -/
theorem intTyD_of_tyRel_vec : ∀ {dt dte : dtyp} {k : Nat} {et : LLVM2Lean.IR.Ty},
    TyRel dt (.vec k et) → TyRel dte et → Equiv.Corr.vecIntD dt = true →
    Equiv.Corr.intTyD dte = true
  | .DTYPE_Array true _ (.DTYPE_Base (.DTYPE_I _)), _, _, _, .vec _ _ _ (.int _), h2, _ => by
    generalize hE : LLVM2Lean.IR.Ty.int _ = et at h2
    cases h2 <;> first | rfl | cases hE

/-- The lanes of a `shufflevector` mask literal are F4 atoms. -/
theorem atomD4L_of_maskLanes {gl : List global_id} :
    ∀ {es : List (dtyp × exp dtyp)} {ks : List (Option Nat)}, Equiv.Corr.MaskLanes es ks →
    Equiv.Corr.atomD4L gl es = true
  | _, _, .nil => rfl
  | _, _, .cons hk hks => by
    have ih := atomD4L_of_maskLanes (gl := gl) hks
    cases hk <;> simp [Equiv.Corr.atomD4L, Equiv.Corr.atomD4, Equiv.Corr.atomD, Equiv.Corr.tyD3, ih]

/-- A `shufflevector` mask that is an F5 atom is an F4 atom (a `splat` mask is neither). -/
theorem atomD4_of_maskRel {gl : List global_id} {dm : dtyp} {em : exp dtyp}
    {mask : List (Option Nat)} (h : Equiv.Corr.MaskRel dm em mask)
    (ha : Equiv.Corr.atomD5 gl em = true) : Equiv.Corr.atomD4 gl em = true := by
  cases h with
  | vector _ hl => simpa [Equiv.Corr.atomD4] using atomD4L_of_maskLanes (gl := gl) hl
  | splat => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at ha
  | _ => simp [Equiv.Corr.atomD4, Equiv.Corr.atomD]

end Atoms5

/-! ## The reads of one instruction -/

/-- **The floating-point operations of F5** (`opF5`'s arms; `FInst` on Vellvm's side): `fadd`,
`fsub`, `fmul`, `fdiv` (and `frem`, which `opOkD5` excludes), `fneg`, `fcmp`, `fptrunc`, `fpext`,
`uitofp`, `sitofp`, `fptoui`, `fptosi` and `bitcast`. -/
def isFOpD : exp dtyp → Bool
  | OP_FBinop .. | OP_Fneg .. | OP_FCmp .. => true
  | OP_Conversion (CONV_Pure (Fptrunc _)) .. | OP_Conversion (CONV_Pure (Fpext _)) .. => true
  | OP_Conversion (CONV_Pure (Uitofp _)) .. | OP_Conversion (CONV_Pure Sitofp) .. => true
  | OP_Conversion (CONV_Pure Fptoui) .. | OP_Conversion (CONV_Pure Fptosi) .. => true
  | OP_Conversion CONV_Bitcast .. => true
  | _ => false

/-- **The internal reads of one F5 instruction** that is not a call, as Vellvm's run decides them,
in the locals `l` and globals `genv` before it: `alloca`'s placement (`.free`), an operation's NaN
`pick` (`InstrF5Op.reqF`; `[]` for an operation that never reads), nothing for the others. -/
def reqI5 (fp : FpCfg) (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env) :
    instr_id × instr dtyp → List Req
  | (_, INSTR_Alloca ..) => [.free]
  | (_, INSTR_Op e) => reqF fp l genv e
  | _ => []

/-! ## The oracle bookkeeping -/

section Oracle
variable {H : Type}

/-- A premise for the reads `rq ++ rest` is one for `rq`. -/
theorem oracleAt_prefix {o : Orc} {s : StG H} {rq rest : List Req}
    (h : OracleAt o s (ansList (rq ++ rest))) : OracleAt o s (ansList rq) := by
  intro j hj
  have hj' : j < (ansList (rq ++ rest)).length := by
    simp only [ansList, List.map_append, List.length_append, List.length_map] at hj ⊢; omega
  rw [h j hj']
  simp only [ansList, List.map_append]
  exact List.getElem_append_left (by simpa [ansList] using hj)

/-- After a step that consumed `rq.length` answers, the rest is answered. -/
theorem oracleAt_rest {o : Orc} {s s' : StG H} {rq rest : List Req}
    (ht : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + rq.length)
    (h : OracleAt o s (ansList (rq ++ rest))) : OracleAt o s' (ansList rest) := by
  have := Equiv.Ops.FOracle.oracleAt_advance rq.length ht h
  simpa [ansList, List.map_append] using this

end Oracle

/-! ## `CodeSim4A` with the internal counter -/

section Block
variable [Who]

/-- **`CodeSim4A` whose ok alternative advanced the internal counter by exactly `k`** (module
docstring). The UB and excused alternatives are `CodeSim4A`'s. -/
def CodeSim5A (k : Nat) (cfg : SemCfg) (m : Module) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (μ : MemMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (ex : Option local_id) (l : local_env) (ρ : Env)
    (σ : VState) (s : St) (pre : code dtyp) (isp : List Inst) : Prop :=
  (∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
    CodeOk4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s' ∧
    FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + k) ∨
  (∃ (msg : string) (why : String) (s' : St),
    (∀ {T O : Type} (r : Runner T O), MemUbLaw r → IntrUbLaw r →
      ∀ (va : Option _) (kv : Unit → CFGtop T) (st : FusedS),
      st.1 = σ → locals st = l → globals st = genv →
      TauTo (r.run (ITree.bind (denote_code pre va) kv) st) (raiseUB msg)) ∧
    ∀ (call : LLVM2Lean.IR.CallTarget → M Ret) (t : LLVM2Lean.IR.Term) (rest : List Inst),
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ (isp ++ rest))).run o s =
        .ret [] (.error (.ub why), s')) ∨
  (∃ (pre1 post : code dtyp) (vi : (instr_id × instr dtyp) × Equiv.Corr.VMd)
      (isp1 isp2 : List Inst)
      (μ1 : MemMap) (l1 : local_env) (ρ1 : Env) (σ1 : VState) (s1 : St),
    pre = pre1 ++ vi :: post ∧ isp = isp1 ++ isp2 ∧ isp1.length = pre1.length ∧
    CodeOk4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre1 isp1 μ1 l1 ρ1 σ1 s1 ∧
    (pre1 = [] → μ1 = μ ∧ l1 = l ∧ ρ1 = ρ ∧ σ1 = σ ∧ s1 = s) ∧
    ExcusedI4 genv μ1 σ1 s1.mem l1 vi)

/-- `CodeSim5A` forgets the count. -/
theorem CodeSim5A.to4A {k : Nat} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {o : Orc} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {pre : code dtyp} {isp : List Inst}
    (h : CodeSim5A k cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp := by
  rcases h with ⟨μ', l', ρ', σ', s', h, -⟩ | h | h
  · exact .inl ⟨μ', l', ρ', σ', s', h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- A `CodeSim4A` whose ok alternatives keep the counter at `s`'s plus `k` is a `CodeSim5A k`. -/
theorem CodeSim5A.of4A {k : Nat} {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {o : Orc} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {pre : code dtyp} {isp : List Inst}
    (h : CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp)
    (hk : ∀ μ' l' ρ' σ' s', CodeOk4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp μ' l' ρ' σ' s' →
      FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + k) :
    CodeSim5A k cfg m f fn lb o genv μ sc Γ ex l ρ σ s pre isp := by
  rcases h with ⟨μ', l', ρ', σ', s', h⟩ | h | h
  · exact .inl ⟨μ', l', ρ', σ', s', h, hk _ _ _ _ _ h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-! ## The memory steps, with the count -/

open LLVM2Lean.IR FVM in
/-- **A one-element `alloca` reads once**: read off a block-step equation at the `unreachable`
terminator (as `TickKeepF5.tint_of_instsB_eq`), its run bumps the internal counter once
(`allocaStep_run`'s `chooseInt`) and keeps it after (the charge, `Mem.alloca`, the terminator's UB). -/
theorem tick_alloca_of_eq {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label}
    {ρ ρ' : Env} {ty : LLVM2Lean.IR.Ty} {a : Nat} {o : Orc} {s s' : St}
    (h : ∀ (call : LLVM2Lean.IR.CallTarget → M Ret) (t : LLVM2Lean.IR.Term) (rest : List Inst),
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ
        ([.alloca ty 32 (.const (.int 32 1)) a false] ++ rest))).run o s =
        (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ' rest)).run o s') :
    FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + 1 := by
  have e := h (fun _ => ub "") .unreachable []
  have hr : (blockStep (instsB cfg m (fun _ => ub "") f fn lb .unreachable ρ' [])).run o s' =
      .ret [] (.error (.ub "unreachable"), s') := by
    simp only [instsB, termB, blockStep_lift]; rfl
  rw [hr] at e
  simp only [List.singleton_append, instsB, LLVM2Lean.IR.stepI, FVM.blockStep_lift_bind] at e
  rw [SemM.run_bind] at e
  have hcount : ((Opd.const (.int 32 1)).eval ρ : M Val).run o s =
      .ret [] (.ok (.int 32 (.val 1#32)), s) := by
    simp only [Opd.eval_const, Const.eval_int]; rfl
  by_cases hmax : (1#32).toNat * ty.allocSize < Mem.maxAlloc
  · rw [Equiv.Ops.allocaStep_run cfg ρ _ ty 32 _ a 1#32 o s hcount hmax] at e
    dsimp only at e
    split at e
    · simp at e
      rw [← e.2]; simp
    · split at e
      · simp only [T.ret_bind, T.prepend_nil, termB, blockStep_lift] at e
        have := (Fixes.bind (Equiv.Ops.TickKeepF5.tkeeps_ub "unreachable")
          fun r => Fixes.pure' (f := Equiv.Ops.TickKeepF5.tint)
            (Sum.inr r : Sum (Label × Env) Ret)).run e
        simp only [Equiv.Ops.TickKeepF5.tint] at this
        show HasTicks.tick s' .int = _
        exact this.trans (show HasTicks.tick (HasTicks.bump s ChoiceKind.int) .int = _ by simp)
      · rw [T.ret_bind, T.prepend_nil] at e
        simp at e
        rw [← e.2]
        exact (show HasTicks.tick (HasTicks.bump s ChoiceKind.int) .int = _ by simp)
  · rw [Equiv.Ops.allocaStep_max cfg ρ _ ty 32 _ a 1#32 o s hcount (by omega)] at e
    simp at e

/-- **`alloca` at F5 reads once**: `InstrF5Mem.alloca_sim5`, and its ok alternative advanced the
internal counter by one (`allocaStep`'s `chooseInt`). -/
theorem alloca_sim5T {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {dt : dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hb : cfg.budget = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc (.IId x) (.INSTR_Alloca dt anns) md i)
    (hF : Equiv.Corr.memTyD5 dt = true ∧ anns.all Equiv.Corr.allocaAnnD = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    (hM : MemF3 μ σ s.mem) {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim5A 1 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Alloca dt anns), md)] [i] := by
  have hI0 := hI
  cases hI with
  | alloca ht hann hcount hal =>
    rw [Equiv.Corr.numElems_none hF.2] at hcount
    cases hcount
    refine CodeSim5A.of4A (InstrF5Mem.alloca_sim5 cfg f fn lb o genv hb hE hI0 hF hx hw hM hL hA
      hVf hfr) fun _ _ _ _ _ h => ?_
    exact tick_alloca_of_eq h.2.2.2.2.2.2.2.2.2.2.1

/-- **`load` at F5 reads nothing**: `InstrF5Mem.load_sim5A`, with the counter unchanged. -/
theorem load_sim5T {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {dt : dtyp} {e : exp dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : InstRel m sc (.IId x) (.INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns) md i)
    (hF : Equiv.Corr.memTyD5 dt = true ∧ atomD4 e = true ∧ Equiv.Corr.accessAnnOkD anns = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF3 μ σ s.mem) (hNF : NoFrag4 μ s ex l) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim5A 0 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Load dt (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] [i] := by
  have hi : Equiv.Ops.TickKeepF5.tickFreeL i = true := by cases hI; rfl
  refine CodeSim5A.of4A (InstrF5Mem.load_sim5A cfg f fn lb o genv hE hI hF hx hw hL hxa hG hgo hM
    hNF hA hVf hfr) fun _ _ _ _ _ h => ?_
  rw [Nat.add_zero]
  exact Equiv.Ops.TickKeepF5.tint_of_instsB_eq hi h.2.2.2.2.2.2.2.2.2.2.1

/-- **`store` at F5 reads nothing**: `InstrF5Mem.store_sim5A`, with the counter unchanged. -/
theorem store_sim5T {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {n : int_ast} {dt : dtyp} {v e : exp dtyp}
    {anns : List (annotation dtyp)} {md : Equiv.Corr.VMd} {i : Inst} {gl : List global_id}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : InstRel m sc (.IVoid n)
      (.INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns) md i)
    (hF : Equiv.Corr.memTyD5 dt = true ∧ Equiv.Corr.atomD5 gl v = true ∧ atomD4 e = true ∧
      Equiv.Corr.accessAnnOkD anns = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ []) :
    CodeSim5A 0 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, .INSTR_Store (dt, v) (.DTYPE_Base .DTYPE_Pointer, e) anns), md)] [i] := by
  have hi : Equiv.Ops.TickKeepF5.tickFreeL i = true := by cases hI; rfl
  refine CodeSim5A.of4A (InstrF5Mem.store_sim5A cfg f fn lb o genv hE hI hF hw hL hxa hG hgo hM
    hA hVf hfr) fun _ _ _ _ _ h => ?_
  rw [Nat.add_zero]
  exact Equiv.Ops.TickKeepF5.tint_of_instsB_eq hi h.2.2.2.2.2.2.2.2.2.2.1

/-- **`getelementptr` at F5**: `InstrF4Mem.gep_sim4A` at F5's memory types (`memTyD5`), with the
counter unchanged. The indices are F3 atoms (`RelF4.gepIdxs_atomD3`: an integer operand). -/
theorem gep_sim5A {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {fl : gep_flags} {dt : dtyp} {e : exp dtyp}
    {idxs : List (dtyp × exp dtyp)} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs) i)
    (hF : Equiv.Corr.memTyD5 dt = true ∧ atomD4 e = true ∧ idxs.isEmpty = false ∧
      idxs.all (fun (ti, j) => Equiv.Corr.intTyD ti && Equiv.Corr.atomD3 j) = true ∧
      Equiv.Corr.gepSizeD dt = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ []) :
    CodeSim5A 0 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Op (.OP_GetElementPtr fl dt (.DTYPE_Base .DTYPE_Pointer, e) idxs)), md)]
      [i] := by
  have hi : Equiv.Ops.TickKeepF5.tickFreeL i = true := by cases hI; rfl
  refine CodeSim5A.of4A (GepF5.gep_sim5A4 cfg f fn lb o genv hE hI hF hx hw hL hxa hG hgo hM hfr)
    fun _ _ _ _ _ h => ?_
  rw [Nat.add_zero]
  exact Equiv.Ops.TickKeepF5.tint_of_instsB_eq hi h.2.2.2.2.2.2.2.2.2.2.1

/-! ## Operations -/

section CaseB5
open Equiv.Corr (mentionsD)

/-- **Where an F5 operand's allocation leaves come from** (`RelF4.opd_leaf4` at `tatomD5`). -/
theorem opd_leaf5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {dt : dtyp} {e : exp dtyp} {oc : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty}
    (o : Orc) {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt e oc)
    (ha : Equiv.Corr.tatomD5 gl (dt, e) = true) (hp : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (ht : TyRel dt t) (hc : LLVM2Lean.IR.Opd.check m Γ oc t = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : GlobalOpd m e)
    {dv : dvalue} (hav : Equiv.Sim.OpdF5.atomVal5 l genv (some dt) e = some dv)
    {addr : Z} {aid : N} (hpi : PtrIn (addr, some [aid]) dv) :
    (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
    (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
      m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
      μ.ι.blockOf aid = some (pl.blk, base)) := by
  obtain ⟨dv', w, hav', -, hr, -, -⟩ := Equiv.Sim.OpdF5.opd_sim5 o hE hO ha hp ht hc hL hxa hG hgo
  rw [hav] at hav'; cases hav'
  have hO0 := hO
  cases hO with
  | loc hx =>
    rename_i x lvl
    refine .inl ⟨x, dv, addr, ?_, fun h => hxa x h rfl, hpi⟩
    simpa [Equiv.Sim.OpdF5.atomVal5, atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal] using hav
  | const hK =>
    simp only [Equiv.Corr.opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with (hp | hp) | ⟨hpf, -⟩
    · obtain rfl : dt = .DTYPE_Base .DTYPE_Pointer := by
        unfold Equiv.Corr.ptrD at hp; split at hp <;> simp_all
      cases ht
      cases hr with
      | ptr _ _ _ =>
        cases hpi
        have ha4 : Equiv.Sim.LocalsLive4.atomD4 e = true := by
          cases hK <;> simp [Equiv.Sim.LocalsLive4.atomD4, Equiv.Sim.LocalsLive4.isGlobalD,
            Equiv.Corr.atomD3, Equiv.Corr.atomD]
        obtain ⟨a4, -, hav4, -⟩ := Equiv.Sim.InstrF4Mem.addr_opd4 o hE hO0 ha4 hL hxa hG hgo hc
        have h45 := Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hav4
        rw [hav] at h45; cases h45
        exact Equiv.Sim.InstrF4Mem.addr_leaf4 hO0 hxa hG hgo hav4
      | poison _ _ _ => cases hpi
    · cases hK <;> simp [Equiv.Corr.isLocalD] at hp
    · exact absurd hpi ((noPtr_of_valRel hr ht (tyNoPtr_of_ptrFree ht hpf)).1 _)

/-- **`select` at F5** (`RelF4.select_sim4_ptr` at `opOkD5`: arms at F5's register types, e.g.
`double`, with F5 atoms). -/
theorem select_sim5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {dc dt : dtyp} {c e1 e2 : exp dtyp}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) i) (hF : Equiv.Corr.opOkD5 false gl (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → mentionsD y (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) = false)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_Select [] (dc, c) (dt, e1) (dt, e2)), Equiv.Corr.opdPtrOkD y = true)
    (hG : GlobalsLive4 μ m genv s) (hgo : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_Select [] (dc, c) (dt, e1) (dt, e2)), GlobalOpd m y.2) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op (.OP_Select [] (dc, c) (dt, e1) (dt, e2))), md)] [i] := by
  have hI0 := hI
  cases hI with
  | @select _ _ _ _ _ ct t c' a b htc ht hc h1 h2 =>
  obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
  have hF' : ((Equiv.Corr.i1TyD dc = true ∨ Equiv.Corr.vecI1D dc = true) ∧ Equiv.Corr.atomD5 gl c = true) ∧
      Equiv.Corr.tatomD5 gl (dt, e1) = true ∧ Equiv.Corr.tatomD5 gl (dt, e2) = true := by
    simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_nil,
      Bool.true_and] at hF
    rcases hF with ⟨⟨⟨hi, hac⟩, hx1⟩, hx2⟩ | ⟨⟨⟨hcty, hac⟩, hx1⟩, hx2⟩
    · exact ⟨⟨.inl hi, Equiv.Corr.LowerF5.atomD5_of_atomD3 gl _
          (Equiv.Corr.atomD3_of_atomD2 _ (Equiv.Corr.atomD2_of_atomD hac))⟩,
        Equiv.Corr.LowerF5.tatomD5_of_tatomD3 gl (Equiv.Corr.LowerF3.tatomD3_of_intAtomD hx1),
        Equiv.Corr.LowerF5.tatomD5_of_tatomD3 gl (Equiv.Corr.LowerF3.tatomD3_of_intAtomD hx2)⟩
    · exact ⟨⟨hcty, hac⟩, hx1, hx2⟩
  obtain ⟨⟨hcty, hac⟩, hx1, hx2⟩ := hF'
  have hpc := hP (dc, c) (by simp [Equiv.Corr.opOpdsD])
  have hgc := hgo (dc, c) (by simp [Equiv.Corr.opOpdsD])
  have hac4 : Equiv.Corr.tatomD5 gl (dc, c) = true := by
    simp only [Equiv.Corr.tatomD5, Bool.and_eq_true]
    refine ⟨?_, hac⟩
    rcases hcty with h | h
    · unfold Equiv.Corr.i1TyD at h; split at h <;> first | (unfold Equiv.Corr.tyD5; rfl) | cases h
    · unfold Equiv.Corr.vecI1D at h; split at h
      · unfold Equiv.Corr.i1TyD at h; split at h <;> first | (unfold Equiv.Corr.tyD5; rfl) | cases h
      · cases h
  have hp1 := hP (dt, e1) (by simp [Equiv.Corr.opOpdsD])
  have hp2 := hP (dt, e2) (by simp [Equiv.Corr.opOpdsD])
  have hcc := hops (c', ct) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hc2 := hops (b, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hna : ∀ e', (e' = c ∨ e' = e1 ∨ e' = e2) → NotArgv ex e' := fun e' he' =>
    NotArgv.of_not_mentions fun y hy => by
      have := hxa y hy; rcases he' with rfl | rfl | rfl <;> simp_all [mentionsD]
  obtain ⟨v1, x1, hv1, he1, hr1, hl1, hn1⟩ := Equiv.Sim.OpdF5.opd_sim5 o hE h1 hx1 hp1 ht hc1 hL (hna _ (.inr (.inl rfl))) hG (hgo (dt, e1) (by simp [Equiv.Corr.opOpdsD]))
  obtain ⟨v2, x2, hv2, he2, hr2, hl2, hn2⟩ := Equiv.Sim.OpdF5.opd_sim5 o hE h2 hx2 hp2 ht hc2 hL (hna _ (.inr (.inr rfl))) hG (hgo (dt, e2) (by simp [Equiv.Corr.opOpdsD]))
  have fin : ∀ (vc : dvalue) (xc : Val), Equiv.Sim.OpdF5.atomVal5 l genv (some dc) c = some vc →
      Equiv.Sim.InstrF4Mem.EvalsTo ρ c' o s xc →
      Equiv.Ops.ResultRel.Strict μ.ι dt (Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2)
        (LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2) →
      (∀ v w, Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = .raise_ret v →
        LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2 = .ok w →
        (∀ p, PtrIn p v → Equiv.Sim.LocalsLive4.LivePtr4 μ s.mem p) ∧
        Equiv.Whole.RelF3.valNoprov w = false) →
      (∀ v w, Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = .raise_ret v →
        LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2 = .ok w →
        ∀ addr aid, PtrIn (addr, some [aid]) v →
        (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
        (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
          m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
          μ.ι.blockOf aid = some (pl.blk, base))) →
      CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s
        [((.IId x, .INSTR_Op (.OP_Select [] (dc, c) (dt, e1) (dt, e2))), md)] [.select ct t c' a b] := by
    intro vc xc hvc hec hrel hprov hfrag
    refine Equiv.Whole.RelF4.op_finish4 cfg f fn lb o genv hE hI0 hx hL hM hfr _ _ dt
      (fun r k st hst hgs => ?_) (fun sl β k => ?_) (by simpa [LLVM2Lean.IR.Inst.resultTy] using ht) hrel
      (Equiv.Sim.InstrF2.NoOom.select _ _ _ _) hprov hfrag
    · rw [Equiv.Sim.VInstr.denote_exp'_select, bind_bind]
      refine (Equiv.Sim.OpdF5.VRun_atom5 r _ c _ st vc (by rw [hst, hgs]; exact hvc)).trans ?_
      rw [bind_bind]
      refine (Equiv.Sim.OpdF5.VRun_atom5 r _ e1 _ st v1 (by rw [hst, hgs]; exact hv1)).trans ?_
      rw [bind_bind]
      refine (Equiv.Sim.OpdF5.VRun_atom5 r _ e2 _ st v2 (by rw [hst, hgs]; exact hv2)).trans ?_
      exact .refl _
    · simp only [LLVM2Lean.IR.Inst.exec, bind_assoc]
      rw [hec, he1, he2, Equiv.Ops.select_MG_all]
  rcases hcty with hi1 | hv1c
  · obtain rfl : dc = .DTYPE_Base (.DTYPE_I 1) := by
      unfold Equiv.Corr.i1TyD at hi1; split at hi1 <;> first | rfl | cases hi1
    obtain ⟨vc, xc, hvc, hec, hrc, -, -⟩ := Equiv.Sim.OpdF5.opd_sim5 o hE hc
      hac4 hpc htc hcc hL (hna _ (.inl rfl)) hG hgc
    refine fin vc xc hvc hec
      (Equiv.Sim.InstrF2.select_agree_all μ.ι dt t ht vc v1 v2 xc x1 x2 hrc hr1 hr2)
      (fun v w hv hw' => ?_) (fun v w hv hw' addr aid hp' => ?_)
    rotate_left
    · rcases (select_i1_prov hrc hv hw').1 with rfl | rfl | hn
      · exact opd_leaf5 o hE h1 hx1 hp1 ht hc1 hL (hna _ (.inr (.inl rfl)))
          hG (hgo (dt, e1) (by simp [Equiv.Corr.opOpdsD])) hv1 hp'
      · exact opd_leaf5 o hE h2 hx2 hp2 ht hc2 hL (hna _ (.inr (.inr rfl)))
          hG (hgo (dt, e2) (by simp [Equiv.Corr.opOpdsD])) hv2 hp'
      · exact absurd hp' (hn _)
    obtain ⟨hpv, hpw⟩ := select_i1_prov hrc hv hw'
    refine ⟨fun p hp' => ?_, ?_⟩
    · rcases hpv with rfl | rfl | hn
      · exact hl1 p hp'
      · exact hl2 p hp'
      · exact absurd hp' (hn p)
    · rcases hpw with rfl | rfl | rfl
      · exact hn1
      · exact hn2
      · exact poisonFill_noprov t
  · obtain ⟨n, rfl⟩ : ∃ n, dc = Equiv.Ops.vecI n 1 := by
      unfold Equiv.Corr.vecI1D at hv1c; split at hv1c
      · rename_i n t0
        unfold Equiv.Corr.i1TyD at hv1c; split at hv1c <;> first | exact ⟨n, rfl⟩ | cases hv1c
      · cases hv1c
    obtain ⟨vc, xc, hvc, hec, hrc, -, -⟩ := Equiv.Sim.OpdF5.opd_sim5 o hE hc
      hac4 hpc htc hcc hL (hna _ (.inl rfl)) hG hgc
    cases htc with | vec _ _ _ htc' => cases htc' with | int _ =>
    have hsh := hshape
    simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hsh
    split at hsh
    case isFalse => cases hsh
    rename_i hsz
    obtain ⟨hsz, hbl | hbl⟩ := hsz
    · cases hbl
    cases ht with
    | vec n' dt0 t0 ht0 => ?_
    | _ => simp [LLVM2Lean.IR.Ty.boolLike] at hbl
    simp only [LLVM2Lean.IR.Ty.boolLike, LLVM2Lean.IR.Ty.vec.injEq] at hbl
    obtain rfl := Equiv.Bridge.Num.N_toNat_inj hbl.1.symm
    have hne : dtyp_is_empty (.DTYPE_Array true n' dt0) = false := by
      simp only [LLVM2Lean.IR.Ty.sized, Bool.and_eq_true, decide_eq_true_eq] at hsz
      obtain ⟨hpos, hsc⟩ := hsz
      have h0 : N.eqb n' 0 = false := by
        cases n' with
        | N0 => simp at hpos
        | Npos => rfl
      cases ht0 <;> simp_all [dtyp_is_empty, LLVM2Lean.IR.Ty.isScalar]
    have hpf : Equiv.Corr.ptrFreeD (.DTYPE_Array true n' dt0) = true := by
      have h := hx1
      simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at h
      cases ht0 <;> simp_all [Equiv.Corr.tyD5, Equiv.Corr.ptrFreeD]
    have hrel := Equiv.Ops.select_agree_vec μ.ι n' dt0 t0 ht0 hne vc v1 v2 xc x1 x2 hrc hr1 hr2
    have hnpv : ∀ v w, Vellvm.Semantics.Operations.Select.eval_select vc (.DTYPE_Array true n' dt0) v1 v2 = .raise_ret v →
        LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) (.vec n'.toNat t0) xc x1 x2 = .ok w →
        (∀ p, ¬ PtrIn p v) ∧ Equiv.Whole.RelF3.valNoprov w = false := by
      intro v w hv hw'
      have hrel' := hrel
      rw [hv, hw'] at hrel'
      cases hrel' with
      | val _ _ hvw =>
        exact noPtr_of_valRel hvw (TyRel.vec n' dt0 t0 ht0)
          (tyNoPtr_of_ptrFree (TyRel.vec n' dt0 t0 ht0) hpf)
    refine fin vc xc hvc hec hrel (fun v w hv hw' => ?_) (fun v w hv hw' _ _ hp' => ?_)
    · have hnp := hnpv v w hv hw'
      exact ⟨fun p hp' => absurd hp' (hnp.1 p), hnp.2⟩
    · exact absurd hp' ((hnpv v w hv hw').1 _)


/-- **`extractvalue` at F5** (`RelF4.extractValue_sim4_ptr` at `opOkD5`). -/
theorem extractValue_sim5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {dt : dtyp} {e : exp dtyp} {idxs : List Vellvm.Syntax.LLVMAst.int_syntax}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_ExtractValue (dt, e) idxs) i) (hF : Equiv.Corr.opOkD5 false gl (.OP_ExtractValue (dt, e) idxs) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → mentionsD y (.OP_ExtractValue (dt, e) idxs) = false)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_ExtractValue (dt, e) idxs), Equiv.Corr.opdPtrOkD y = true)
    (hG : GlobalsLive4 μ m genv s) (hgo : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_ExtractValue (dt, e) idxs), GlobalOpd m y.2) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op (.OP_ExtractValue (dt, e) idxs)), md)] [i] := by
  have hI0 := hI
  cases hI with
  | @extractValue _ _ _ t a is ht h1 hi =>
  obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
  have ha : Equiv.Corr.tatomD5 gl (dt, e) = true := by
    simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] using hF
  have hp := hP (dt, e) (by simp [Equiv.Corr.opOpdsD])
  have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  obtain ⟨v1, x1, hv1, he1, hr1, hl1, hn1⟩ := Equiv.Sim.OpdF5.opd_sim5 o hE h1 ha hp ht hc1 hL
    (NotArgv.of_not_mentions fun y hy => by simpa [mentionsD] using hxa y hy) hG
    (hgo (dt, e) (by simp [Equiv.Corr.opOpdsD]))
  have hsh := hshape
  simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  split at hsh
  case isFalse => cases hsh
  rename_i hsz
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hsz
  obtain ⟨t', htp⟩ := hsz.2
  obtain ⟨dt', hpd, hrt⟩ := Equiv.Sim.InstrF2.pathTy_of_path? is ht htp
  have hrel := Equiv.Ops.extract_agree μ.ι hr1 (Equiv.Corr.idxRel_of_lit hi) hpd
  refine Equiv.Whole.RelF4.op_finish4 cfg f fn lb o genv hE hI0 hx hL hM hfr _ _ dt'
    (fun r k st hst hgs => ?_) (fun sl β k => ?_) (by simpa [LLVM2Lean.IR.Inst.resultTy, htp] using hrt) hrel
    (Equiv.Sim.InstrF2.NoOom.extractValue _ _) (fun v w hv hw' => ⟨fun p hp' => hl1 p
      (extract_ptrIn _ _ _ _ hv hp'), extractValue_noprov _ _ _ hw' hn1⟩)
    (fun v w hv _ addr aid hp' => opd_leaf5 o hE h1 ha hp ht hc1 hL
      (NotArgv.of_not_mentions fun y hy => by simpa [mentionsD] using hxa y hy) hG
      (hgo (dt, e) (by simp [Equiv.Corr.opOpdsD])) hv1 (extract_ptrIn _ _ _ _ hv hp'))
  · rw [Equiv.Sim.InstrF2.denote_exp'_extractvalue, bind_bind]
    refine (Equiv.Sim.OpdF5.VRun_atom5 r _ e _ st v1 (by rw [hst, hgs]; exact hv1)).trans ?_
    exact .refl _
  · simp only [LLVM2Lean.IR.Inst.exec, bind_assoc]
    rw [he1, Equiv.Ops.extractValue_MG]

/-- **`insertvalue` at F5** (`RelF4.insertValue_sim4_ptr` at `opOkD5`). -/
theorem insertValue_sim5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {dt det : dtyp} {e v : exp dtyp} {idxs : List Vellvm.Syntax.LLVMAst.int_syntax}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_InsertValue (dt, e) (det, v) idxs) i) (hF : Equiv.Corr.opOkD5 false gl (.OP_InsertValue (dt, e) (det, v) idxs) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → mentionsD y (.OP_InsertValue (dt, e) (det, v) idxs) = false)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_InsertValue (dt, e) (det, v) idxs), Equiv.Corr.opdPtrOkD y = true)
    (hG : GlobalsLive4 μ m genv s) (hgo : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_InsertValue (dt, e) (det, v) idxs), GlobalOpd m y.2) :
    CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op (.OP_InsertValue (dt, e) (det, v) idxs)), md)] [i] := by
  have hI0 := hI
  cases hI with
  | @insertValue _ _ _ _ _ t et a xo is ht hte h1 h2 hi =>
  obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
  have hF' : Equiv.Corr.tatomD5 gl (dt, e) = true ∧ Equiv.Corr.tatomD5 gl (det, v) = true := by
    simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] using hF
  have hp1 := hP (dt, e) (by simp [Equiv.Corr.opOpdsD])
  have hp2 := hP (det, v) (by simp [Equiv.Corr.opOpdsD])
  have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hc2 := hops (xo, et) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hgv := hgo (det, v) (by simp [Equiv.Corr.opOpdsD])
  have hlf2 := fun {dv : dvalue} => opd_leaf5 (dv := dv) o hE h2 hF'.2 hp2 hte hc2 hL
    (NotArgv.of_not_mentions fun y hy => by have := hxa y hy; simp_all [mentionsD]) hG hgv
  obtain ⟨v1, x1, hv1, he1, hr1, hl1, hn1⟩ := Equiv.Sim.OpdF5.opd_sim5 o hE h1 hF'.1 hp1 ht hc1 hL
    (NotArgv.of_not_mentions fun y hy => by have := hxa y hy; simp_all [mentionsD]) hG
    (hgo (dt, e) (by simp [Equiv.Corr.opOpdsD]))
  obtain ⟨v2, x2, hv2, he2, hr2, hl2, hn2⟩ := Equiv.Sim.OpdF5.opd_sim5 o hE h2 hF'.2 hp2 hte hc2 hL
    (NotArgv.of_not_mentions fun y hy => by have := hxa y hy; simp_all [mentionsD]) hG
    (hgo (det, v) (by simp [Equiv.Corr.opOpdsD]))
  have hsh := hshape
  simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  split at hsh
  case isFalse => cases hsh
  rename_i hsz
  simp only [Bool.and_eq_true, beq_iff_eq] at hsz
  obtain ⟨dt', hpd, hrt⟩ := Equiv.Sim.InstrF2.pathTy_of_path? is ht hsz.2
  obtain rfl := TyRel.inj hrt hte
  have hrel := Equiv.Ops.insert_agree μ.ι hr1 hr2 (Equiv.Corr.idxRel_of_lit hi) hpd
  refine Equiv.Whole.RelF4.op_finish4 cfg f fn lb o genv hE hI0 hx hL hM hfr _ _ dt
    (fun r k st hst hgs => ?_) (fun sl β k => ?_) (by simpa [LLVM2Lean.IR.Inst.resultTy] using ht) hrel
    (Equiv.Sim.InstrF2.NoOom.insertValue _ _ _) (fun r w hv hw' => ⟨fun p hp' =>
      (insert_ptrIn _ _ _ _ _ hv hp').elim (hl1 p) (hl2 p), insertValue_noprov _ _ _ _ hw' hn1 hn2⟩)
    (fun r w hv _ addr aid hp' => (insert_ptrIn _ _ _ _ _ hv hp').elim
      (opd_leaf5 o hE h1 hF'.1 hp1 ht hc1 hL
        (NotArgv.of_not_mentions fun y hy => by have := hxa y hy; simp_all [mentionsD]) hG
        (hgo (dt, e) (by simp [Equiv.Corr.opOpdsD])) hv1)
      (hlf2 hv2))
  · rw [Equiv.Sim.InstrF2.denote_exp'_insertvalue, bind_bind]
    refine (Equiv.Sim.OpdF5.VRun_atom5 r _ e _ st v1 (by rw [hst, hgs]; exact hv1)).trans ?_
    rw [bind_bind]
    refine (Equiv.Sim.OpdF5.VRun_atom5 r _ v _ st v2 (by rw [hst, hgs]; exact hv2)).trans ?_
    exact .refl _
  · simp only [LLVM2Lean.IR.Inst.exec, bind_assoc]
    rw [he1, he2, Equiv.Ops.insertValue_MG]


end CaseB5


/-- **An F5 operation that is neither floating-point nor `getelementptr`**: `RelF4.op_sim4` at
`opOkD5` (F5's atoms and register types: e.g. a `select`, `extractvalue` or `insertvalue` at
`double` with a float literal), with the counter unchanged. -/
theorem op_sim5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {op : exp dtyp}
    {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : ExpInstRel m sc op i)
    (hF : Equiv.Corr.opOkD5 false gl op = true) (hnf : isFOpD op = false)
    (hg : ∀ fl dt pe idxs, op ≠ .OP_GetElementPtr fl dt pe idxs)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → Equiv.Corr.mentionsD y op = false)
    (hG : GlobalsLive4 μ m genv s) (hgo : ∀ y ∈ Equiv.Corr.opOpdsD op, GlobalOpd m y.2)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.opdPtrOkD y = true) :
    CodeSim5A 0 cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op op), md)] [i] := by
  have hi : Equiv.Ops.TickKeepF5.tickFreeL i = true := by
    cases hI with
    | freeze => simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
    | @fptoi c => cases c <;> simp_all [isFOpD, Equiv.Corr.fptoiTr]
    | @itofp c => cases c <;> simp_all [isFOpD, Equiv.Corr.itofpTr]
    | _ => first | rfl | simp_all [isFOpD]
  have hI' := hI
  have X : CodeSim4A cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op op), md)] [i] := by
    cases hI with
    | select => exact select_sim5 cfg f fn lb o genv hE hI' hF hx hw hL hxa hM hfr hP hG hgo
    | extractValue => exact extractValue_sim5 cfg f fn lb o genv hE hI' hF hx hw hL hxa hM hfr hP hG hgo
    | insertValue => exact insertValue_sim5 cfg f fn lb o genv hE hI' hF hx hw hL hxa hM hfr hP hG hgo
    | gep => exact absurd rfl (hg _ _ _ _)
    | freeze => simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
    | @fptoi c => cases c <;> simp_all [isFOpD, Equiv.Corr.fptoiTr]
    | @itofp c => cases c <;> simp_all [isFOpD, Equiv.Corr.itofpTr]
    | fbin | fneg | fcmp | fpext | fptrunc | bitcastF => simp [isFOpD] at hnf
    | bin h1 h2 =>
      refine Equiv.Whole.RelF4.op_sim4 (gl := gl) cfg f fn lb o genv hE hI' ?_ hg hx hw hL hxa hG hgo hM hfr hP
      simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Equiv.Corr.vecIntD] using hF
    | icmp ht h1 h2 =>
      refine Equiv.Whole.RelF4.op_sim4 (gl := gl) cfg f fn lb o genv hE hI' ?_ hg hx hw hL hxa hG hgo hM hfr hP
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Bool.or_eq_true, Bool.and_eq_true] at hF ⊢
      rcases hF with hF | ⟨⟨hv, ha1⟩, ha2⟩
      · exact .inl hF
      · exact .inr ⟨⟨hv, atomD4_of_opd5_int h1 (.inr hv) ha1⟩, atomD4_of_opd5_int h2 (.inr hv) ha2⟩
    | vbin h1 h2 =>
      refine Equiv.Whole.RelF4.op_sim4 (gl := gl) cfg f fn lb o genv hE hI' ?_ hg hx hw hL hxa hG hgo hM hfr hP
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Bool.or_eq_true, Bool.and_eq_true] at hF ⊢
      rcases hF with hF | ⟨⟨hv, ha1⟩, ha2⟩
      · exact .inl hF
      · exact .inr ⟨⟨hv, atomD4_of_opd5_int h1 (.inr hv) ha1⟩, atomD4_of_opd5_int h2 (.inr hv) ha2⟩
    | @cast conv dfrom dto e op' fl src dst a hc ht1 ht2 h1 =>
      refine Equiv.Whole.RelF4.op_sim4 (gl := gl) cfg f fn lb o genv hE hI' ?_ hg hx hw hL hxa hG hgo hM hfr hP
      rcases conv with _ | c | c
      · simp [Equiv.Corr.convTr] at hc
      · cases c
        all_goals first
          | (simp [Equiv.Corr.convTr] at hc; done)
          | (simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Bool.or_eq_true, Bool.and_eq_true] at hF ⊢
             rcases hF with hF | ⟨⟨hv, hv'⟩, ha⟩
             · exact .inl hF
             · exact .inr ⟨⟨hv, hv'⟩, atomD4_of_opd5_int h1 (.inr hv) ha⟩)
      · cases c <;> simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
    | extractElement ht h1 h2 =>
      refine Equiv.Whole.RelF4.op_sim4 (gl := gl) cfg f fn lb o genv hE hI' ?_ hg hx hw hL hxa hG hgo hM hfr hP
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Equiv.Corr.tatomD5, Equiv.Corr.tatomD4,
        Bool.or_eq_true, Bool.and_eq_true] at hF ⊢
      rcases hF with hF | ⟨⟨⟨hv, -, ha1⟩, hit⟩, ha2⟩
      · exact .inl hF
      · exact .inr ⟨⟨⟨hv, tyD3_of_int (.inr hv), atomD4_of_opd5_int h1 (.inr hv) ha1⟩, hit⟩,
          atomD4_of_opd5_int h2 (.inl hit) ha2⟩
    | insertElement ht hte h1 h2 h3 =>
      refine Equiv.Whole.RelF4.op_sim4 (gl := gl) cfg f fn lb o genv hE hI' ?_ hg hx hw hL hxa hG hgo hM hfr hP
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Equiv.Corr.tatomD5, Equiv.Corr.tatomD4,
        Bool.or_eq_true, Bool.and_eq_true] at hF ⊢
      rcases hF with hF | ⟨⟨⟨⟨hv, -, ha1⟩, -, ha2⟩, hit⟩, ha3⟩
      · exact .inl hF
      · have he := intTyD_of_tyRel_vec ht hte hv
        exact .inr ⟨⟨⟨⟨hv, tyD3_of_int (.inr hv), atomD4_of_opd5_int h1 (.inr hv) ha1⟩,
          tyD3_of_int (.inl he), atomD4_of_opd5_int h2 (.inl he) ha2⟩, hit⟩,
          atomD4_of_opd5_int h3 (.inl hit) ha3⟩
    | shuffleVector ht h1 h2 hm =>
      refine Equiv.Whole.RelF4.op_sim4 (gl := gl) cfg f fn lb o genv hE hI' ?_ hg hx hw hL hxa hG hgo hM hfr hP
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Equiv.Corr.tatomD5, Equiv.Corr.tatomD4,
        Bool.or_eq_true, Bool.and_eq_true] at hF ⊢
      rcases hF with hF | ⟨⟨⟨⟨hv, -, ha1⟩, -, ha2⟩, hvm⟩, ham⟩
      · exact .inl hF
      · exact .inr ⟨⟨⟨⟨hv, tyD3_of_int (.inr hv), atomD4_of_opd5_int h1 (.inr hv) ha1⟩,
          tyD3_of_int (.inr hv), atomD4_of_opd5_int h2 (.inr hv) ha2⟩, hvm⟩, atomD4_of_maskRel hm ham⟩
  refine CodeSim5A.of4A X fun _ _ _ _ _ h => ?_
  rw [Nat.add_zero]
  exact Equiv.Ops.TickKeepF5.tint_of_instsB_eq hi h.2.2.2.2.2.2.2.2.2.2.1

/-- **An F5 floating-point operation, at the run's oracle**: by `InstrF5Op.instrF5_step`. From a
state whose oracle answers the operation's reads (`reqF`), `CodeSim5A` with the count of those
reads. The statement is the dispatcher's three-way `CodeSim5A`; the proof always gives its ok
alternative (Vellvm's result is a value, with LLVM2Lean's related value), with the internal
counter advanced by exactly the number of reads. -/
theorem fop_sim5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {op : exp dtyp}
    {md : Equiv.Corr.VMd} {i : Inst}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hfp : cfg.fp.reads = .several)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : ExpInstRel m sc op i)
    (hF : Equiv.Corr.opOkD5 false gl op = true) (hnf : isFOpD op = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hM : MemF3 μ σ s.mem) (hfr : s.mem.frames ≠ [])
    (hO : OracleAt o s (ansList (reqF cfg.fp l genv op))) :
    CodeSim5A (reqF cfg.fp l genv op).length cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Op op), md)] [i] := by
  have hFI : Equiv.Sim.InstrFloat.FInst i := by
    cases hI with
    | @cast conv _ _ _ _ _ _ _ _ hc =>
      cases conv with
      | CONV_Pure c => cases c <;> simp_all [isFOpD, Equiv.Corr.convTr]
      | _ => simp_all [isFOpD, Equiv.Corr.convTr]
    | _ => simp_all [isFOpD, Equiv.Sim.InstrFloat.FInst]
  have hFE := Equiv.Sim.InstrFloat.fexp_of_corr hI hFI
  obtain ⟨sl, hst⟩ := Equiv.Sim.CodeCall.stepI_op' hI cfg f fn lb ρ
  obtain ⟨v, w, dt, hval, hty, hrel, -, hrun⟩ :=
    InstrF5Op.instrF5_step (H := LLVM2Lean.IR.Mem) (genv := genv) cfg.fp hfp sl hE hFE hF hw
  obtain ⟨s', hex, hT, htk, -⟩ := hrun o s [] (by simpa using hO)
  have hNP : Equiv.Sim.InstrF3.tyNoPtr i.resultTy = true := by
    cases hFE <;> first | rfl | (rename_i p _ _ _; cases p <;> rfl)
  obtain ⟨hv1, hv2⟩ := noPtr_of_valRel hrel hty hNP
  have hE2 := EnvRel.push hE hx hty hrel
  have hstep : ∀ (call : LLVM2Lean.IR.CallTarget → M Ret) (t : LLVM2Lean.IR.Term) (rest : List Inst),
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ ([i] ++ rest))).run o s =
        (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t (ρ.push w) rest)).run o s' := by
    intro call t rest
    simp only [List.singleton_append, LLVM2Lean.IR.instsB, hst, LLVM2Lean.IR.execK,
      FVM.blockStep_lift_bind]
    rw [Equiv.Sim.CodeSim.exec_tgt_opF hFE ρ [] cfg.fp sl m.target]
    exact LLVM2Lean.IR.run_bind_ret hex
  obtain ⟨tk, rfl⟩ := hT
  have hLF : LFrameStep s (FVM.HasTicks.setTicks s tk) := by
    cases hfs : s.mem.frames with
    | nil => exact absurd hfs hfr
    | cons fr frs => exact ⟨⟨fr, fr, frs, hfs, hfs⟩, rfl, rfl, rfl, rfl, rfl⟩
  refine .inl ⟨μ, Maps.add x v l, ρ.push w, σ, FVM.HasTicks.setTicks s tk, ⟨MemMap.Le.refl _, ?_, hM,
    hL.add (fun _ p hp => (hv1 p hp).elim) hv2, AllocaNew.refl _ _ _ _,
    AllocaFresh.single (fun _ _ h => by cases h),
    CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩) (fun _ fr h b hb => ⟨fr, h, hb⟩),
    fun fs fr h => ⟨fr, h⟩, hLF, fun r va kv st h1 h2 h3 => ?_, hstep,
    Equiv.Sim.InstrF4Mem.CodeFrag4.add (fun _ _ _ hp => (hv1 _ hp).elim)⟩, htk⟩
  · simpa [codeSlots, slotOf, Inst.resultTy] using hE2
  · rw [denote_code_cons, bind_bind]
    refine (InstrF5Op.VRun_instr_opF5 r x op md va _ st v (by rw [h2, h3]; exact hval)).trans ?_
    rw [denote_code_nil, bind_ret_l, h2]
    have : withLocals st (Maps.add x v l) = withLocals (σ, st.2) (Maps.add x v l) := by
      subst h1; rfl
    rw [this]; exact .refl _

/-! ## The dispatcher -/

/-- **One F5 instruction that is not a call** (module docstring): `RelF4.instr_sim4A` at
`instrOkD5`, at an oracle that answers the instruction's reads (`reqI5`), with the internal
counter advanced by their number. -/
theorem instr_sim5A {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {i : Inst} (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {names libs : List function_id} {gl : List global_id} {ha : Bool}
    (hb : cfg.budget = none) (hfp : cfg.fp.reads = .several)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md i)
    (hnc : ∀ dt fv args anns obs, ins ≠ INSTR_Call (dt, fv) args anns obs)
    (hF : Equiv.Corr.instrOkD5 false names libs gl ha (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y ins = false)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ y ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m y.2)
    (hP : ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Corr.opdPtrOkD y = true)
    (hM : MemF3 μ σ s.mem) (hNF : NoFrag4 μ s ex l) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (hO : OracleAt o s (ansList (reqI5 cfg.fp l genv (id, ins)))) :
    CodeSim5A (reqI5 cfg.fp l genv (id, ins)).length cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((id, ins), md)] [i] := by
  have hx : ∀ x, id = .IId x → x ∉ sc.filterMap _root_.id := by
    intro x hid hm; subst hid
    simp only [List.filterMap_append, slotOf, List.filterMap_cons, List.filterMap_nil] at hN
    exact (List.nodup_append.1 hN).2.2 x hm x (by simp) rfl
  cases hI with
  | call _ => exact absurd rfl (hnc _ _ _ _ _)
  | alloca ht hann hcount hal =>
    exact alloca_sim5T cfg f fn lb o genv hb hE (.alloca ht hann hcount hal)
      (InstrF5Mem.hF_alloca5 hF) (hx _ rfl) hw hM hL hA hVf hfr
  | load ht hann hp hal hmd =>
    exact load_sim5T cfg f fn lb o genv hE (.load ht hann hp hal hmd)
      (InstrF5Mem.hF_load5 hF hp).2 (hx _ rfl) hw hL
      (NotArgv.of_not_mentions (fun y hy => by simpa [Equiv.Corr.instrMentionsD] using hxa y hy))
      hG (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hM hNF hA hVf hfr
  | store ht hann hvo hp hal =>
    exact store_sim5T cfg f fn lb o genv hE (.store ht hann hvo hp hal)
      (InstrF5Mem.hF_store5 hF hp).2 hw hL
      (NotArgv.of_not_mentions (fun y hy => by
        have := hxa y hy
        simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff] at this
        exact this.2))
      hG (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD])) hM hA hVf hfr
  | @op x e _ _ hER =>
    simp only [Equiv.Corr.instrOkD5] at hF
    by_cases hg : ∃ fl dt pe idxs, e = .OP_GetElementPtr fl dt pe idxs
    · obtain ⟨fl, dt, ⟨pt, pe⟩, idxs, rfl⟩ := hg
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.false_or, Bool.and_eq_true] at hF
      obtain ⟨⟨⟨⟨⟨hd, hpt⟩, hat⟩, hne⟩, hall⟩, hsz⟩ := hF
      have hpt' : pt = .DTYPE_Base .DTYPE_Pointer := by
        cases pt <;> simp_all [Equiv.Corr.ptrD]
        rename_i b; cases b <;> simp_all
      subst hpt'
      cases hER with
      | gep ht hO hIs =>
      have hint : idxs.all (fun (ti, _) => Equiv.Corr.intTyD ti) = true := by
        rw [List.all_eq_true] at hall ⊢
        intro y hy
        have := hall y hy
        simp only [Bool.and_eq_true] at this
        exact this.1
      exact gep_sim5A cfg f fn lb o genv hE (.gep ht hO hIs)
        ⟨hd, InstrF5Mem.atomD4_of_opdRel_ptr5 hO hat, by simpa using hne,
          Equiv.Whole.RelF4.gepIdxs_atomD3 hIs hint, hsz⟩
        (hx _ rfl) hw hL
        (NotArgv.of_not_mentions (fun y hy => by
          have := hxa y hy
          simp only [Equiv.Corr.instrMentionsD, Equiv.Corr.mentionsD, Bool.or_eq_false_iff] at this
          exact this.1))
        hG (hgo (.DTYPE_Base .DTYPE_Pointer, _) (by simp [Equiv.Corr.instrOpdsD, Equiv.Corr.opOpdsD]))
        hM hfr
    · cases hnf : isFOpD e
      · have hr : reqF cfg.fp l genv e = [] := by
          cases e
          case OP_Conversion conv _ _ _ =>
            rcases conv with _ | c | c <;> (try cases c) <;> simp_all [reqF, isFOpD]
          all_goals simp_all [reqF, isFOpD]
        show CodeSim5A (reqF cfg.fp l genv e).length _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        rw [hr]
        exact op_sim5 cfg f fn lb o genv hE hER hF hnf
          (fun fl dt pe idxs h => hg ⟨fl, dt, pe, idxs, h⟩) (hx _ rfl) hw hL
          (fun y hy => by simpa [Equiv.Corr.instrMentionsD] using hxa y hy) hG
          (fun y hy => hgo y (by simpa [Equiv.Corr.instrOpdsD] using hy)) hM hfr
          (fun y hy => hP y (by simpa [Equiv.Corr.instrOpdsD] using hy))
      · exact fop_sim5 cfg f fn lb o genv hfp hE hER hF hnf (hx _ rfl) hw hL hM hfr hO

end Block

end Equiv.Sim.InstrF5
