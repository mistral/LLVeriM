import Equiv.Whole.WalkOkF6
import Equiv.Sim.AddrOpdF6
import Equiv.Sim.InstrF5
import Equiv.Whole.StepSideF6
import Equiv.Corr.FactsF6
import Equiv.Whole.AllocaSimGlueF6
import Equiv.Whole.FopSimF6
import Equiv.Whole.GepSimF6
import Equiv.Whole.OpAggF6

/-!
# The `op` and `alloca` classes at F6

`WalkOkF6.opSim6`/`allocaSim6` are the two `CodeStep6` class lemmas. This file
gives them from **named helpers**, one per head shape:

| helper            | heads (`cls6 = op` unless noted)                               |
|-------------------|----------------------------------------------------------------|
| `opd_sim6`        | one operand (`OpdF5.opd_sim5` at `LocalsLive6`)                |
| `op_finish6`      | the end of an op (`RelF4.op_finish4` at `CodeSim6A 0`, `MemF6`) |
| `op_sim6_ptrFree` | not `gep`/`select`/`extractvalue`/`insertvalue`, `isFOpD = false` |
| `select_sim6`     | `select`                                                       |
| `extract_sim6`    | `extractvalue`                                                 |
| `insert_sim6`     | `insertvalue`                                                  |
| `fop_sim6`        | `isFOpD = true` (NaN reads, `Rq6 = opReqs`)                    |
| `gep_sim6`        | `getelementptr`                                                |
| `alloca_sim6`     | `cls6 = alloca`                                                |

The class helpers are stated as `CodeStep6 P` at a refined class `P` (`OpHead6 Q`: an `op` head
`INSTR_Op e` with `Q e`), so each carries exactly `CodeStep6`'s binders, `StepSide6` included, and the
count `(Rq6 x).length`. `opSim6'` is proved from them: intro, then a case split on the op head;
`allocaSim6'` is `alloca_sim6`. `opStep6'`/`allocaStep6'` are `WalkStepF6`'s `OpStep6`/
`AllocaStep6` through `walkStep6On_of_sim`. The helpers close `WalkOkF6.opSim6`/`allocaSim6`
(or this file's names can be used directly).

`opd_sim6` and `op_finish6` are local lemmas (F5-style premises with `LocalsLive6` and `MemF6` for
`LocalsLive4` and `MemF3`), for the proofs of the class helpers.

Status: `opd_sim6` and `op_finish6` are proved (with `LocalsLive6.addW`, `CodeLeaf6.add`); `opd_sim6`'s
`ptr` constant goes through `AddrOpdF6.addr_opd6`.
`op_sim6_ptrFree` is proved: `op_core6` (`RelF4.op_sim4_ptrFree` at `CodeSim6A 0`),
with `op_facts6p` (`opX 6` → `opOkD5`), `opOkD4_of_opOkD5p` (`InstrF5.op_sim5`'s cases),
`ptrFree_of_opOkD4p` (`RelF4.op_sim4`'s), `opReqs_nil6p` (no request) and
`StepSideF6.stepSide6_fresh` (the result has no pointer). `gep_sim6` is proved (`GepSimF6`, up to
`StackSized`). `insert_sim6` is proved: `insertValue_core6`
(`InstrF5.insertValue_sim5` at `CodeSim6A 0`, through `op_finish6`), with `OpAggF6`'s operand facts
(`opd_leaf6`, `stepLeaf_of_atom5` for `stepSide6_fresh`'s `hleaf` via `insert_ptrIn`,
`globalOpd_of_atomD5`). `extract_sim6` is proved: `extractValue_core6`
(`InstrF5.extractValue_sim5` at `CodeSim6A 0`, through `op_finish6`), with `OpAggF6`'s operand facts
(`opd_leaf6`, `stepLeaf_of_atom5` for `stepSide6_fresh`'s `hleaf` via `extract_ptrIn`,
`globalOpd_of_atomD5`). `select_sim6` is proved: `select_core6`
(`InstrF5.select_sim5` at `CodeSim6A 0`), whose side gets the joint arm pick (`select_i1_joint`) and
the arms' local slots (`opd_loc6`); the wrapper's `StepSide6` is `StepSideF6.stepSide6_fresh'`, and a
root `x0` (a `select` of two root locals, `RelF4.rootCode_cases`) copies the picked root's slot
(`llF4_push_copy`) and so its `RootVal`. `alloca_sim6` is proved (`AllocaSimGlueF6.alloca_sim6'`)
modulo one named premise, `AllocaSimGlueF6.provGe2_reach6`.
Every class helper is proved; the dispatch is proved.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap VState)
open Equiv.Corr (CorrWith FnWit VDef VBlock InstRel ExpInstRel)
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkStepF6
open Equiv.Whole.WalkOkF6
open Equiv.Sim.InstrF3 (PtrIn NotArgv)
open Equiv.Sim.LocalsLive4 (GlobalsLive4)
open Equiv.Sim.InstrF5 (isFOpD)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.OpSimF6

/-! ## Local lemmas (F5's, at `LocalsLive6`/`MemF6`) -/

section Block
variable [Who]

omit [Who] in
/-- **A new local whose pointer leaves are `LivePtr6`** keeps `LocalsLive6` (`LocalsLive4.add`). -/
theorem LocalsLive6.add {μ : MemMap} {mem : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {x : local_id} {v : dvalue} {w : Val} (h : LocalsLive6 μ mem ex l ρ)
    (hv : ex ≠ some x → ∀ p, PtrIn p v → LivePtr6 μ mem p)
    (hw : Equiv.Whole.RelF3.valNoprov w = false) :
    LocalsLive6 μ mem ex (Maps.add x v l) (ρ.push w) := by
  refine ⟨fun y u hy hey p hp => ?_, fun u hu => ?_⟩
  · rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; exact hv hey p hp
    · simp only [hxy, ite_false] at hy; exact h.1 y u hy hey p hp
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h.2 u hu
    · exact hw

omit [Who] in
/-- **`LivePtr6` at `false` gives it at any `wild`** (`LivePtr6.weaken` at `true`). -/
theorem LivePtr6.lift {wild : Bool} {μ : MemMap} {mem : LLVM2Lean.IR.Mem} {p : Equiv.Bridge.VPtr}
    (h : LivePtr6 μ mem p) : LivePtr6 μ mem p wild := by
  cases wild
  · exact h
  · exact h.weaken

omit [Who] in
/-- **`LocalsLive6.add` at any `wild`**: the new value's provenance clause is asked only at
`wild := false` (at `true`, `NoprovOk6 true` is `True`). -/
theorem LocalsLive6.addW {wild : Bool} {μ : MemMap} {mem : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {x : local_id} {v : dvalue} {w : Val}
    (h : LocalsLive6 μ mem ex l ρ wild)
    (hv : ex ≠ some x → ∀ p, PtrIn p v → LivePtr6 μ mem p wild)
    (hw : wild = false → Equiv.Whole.RelF3.valNoprov w = false) :
    LocalsLive6 μ mem ex (Maps.add x v l) (ρ.push w) wild := by
  refine ⟨fun y u hy hey p hp => ?_, ?_⟩
  · rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy; simp only [ite_true, Option.some.injEq] at hy; subst hy; exact hv hey p hp
    · simp only [hxy, ite_false] at hy; exact h.1 y u hy hey p hp
  · cases wild
    · intro u hu
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact h.2 u hu
      · exact hw rfl
    · trivial

omit [Who] in
/-- **`CodeLeaf6` of a step that adds one local `x`** (memory and map unchanged), whose leaves are
an old local's or a global's (`InstrF4Mem.CodeFrag4.add`'s third clause). -/
theorem CodeLeaf6.add {m : Module} {μ : MemMap} {s : St} {ex : Option local_id} {l : local_env}
    {x : local_id} {v : dvalue}
    (hv : ex ≠ some x → ∀ addr aid, PtrIn (addr, some [aid]) v →
      (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
      (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
        m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
        μ.ι.blockOf aid = some (pl.blk, base))) :
    CodeLeaf6 m μ μ s s ex l (Maps.add x v l) := by
  intro y u hy hey addr aid hu
  rw [Equiv.Sim.RMLaw.lookup_add] at hy
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true] at hy
    cases hy
    exact (hv hey addr aid hu).elim .inl (fun h => .inr (.inl h))
  · simp only [hxy, ite_false] at hy
    exact .inl ⟨y, u, addr, hy, hey, hu⟩

/-- **An F6 operand** (`OpdF5.opd_sim5` at `LocalsLive6`): its Vellvm value (`atomVal5`),
LLVM2Lean's value (`EvalsTo`), related, with every pointer leaf `LivePtr6` and no provenance-free
pointer. A local's pointer may dangle at F6 (`StackPtr6`); only its access is excluded. -/
theorem opd_sim6 {wild : Bool} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {s : St} {dt : dtyp} {e : exp dtyp} {oc : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty}
    (o : Orc) {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt e oc)
    (ha : Equiv.Corr.tatomD5 gl (dt, e) = true) (hp : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (ht : Equiv.Bridge.TyRel dt t) (hc : LLVM2Lean.IR.Opd.check m Γ oc t = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild) (hxa : NotArgv ex e)
    (hG : GlobalsLive4 μ m genv s) (hgo : Equiv.Sim.InstrF4Mem.GlobalOpd m e) :
    ∃ (dv : dvalue) (w : Val), Equiv.Sim.OpdF5.atomVal5 l genv (some dt) e = some dv ∧
      Equiv.Sim.InstrF4Mem.EvalsTo ρ oc o s w ∧ Equiv.Bridge.ValRel μ.ι dt dv w ∧
      (∀ p, PtrIn p dv → LivePtr6 μ s.mem p wild) ∧
      (wild = false → Equiv.Whole.RelF3.valNoprov w = false) ∧
      (wild = true → WildPairsF6.WildPairV dv w) := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.toEnvRel.2.2 lvl x hx
    have htt : t' = t := by
      simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
      have hc' : t' = t ∧ t.sized = true := by simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := Equiv.Sim.Instr.TyRel.inj ht' ht
    have hex : ex ≠ some x := fun h => hxa x h rfl
    exact ⟨dv, w, by simp [Equiv.Sim.OpdF5.atomVal5, Equiv.Sim.InstrF3.atomVal3,
        Equiv.Sim.InstrF2.atomVal2, Equiv.Sim.VInstr.atomVal, hl],
      Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ), hv,
      fun p hp => hL.1 x dv hl hex p hp,
      fun hw => by subst hw; exact hL.2 _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hρ)),
      fun hw => by subst hw; exact hE.2 lvl x dv w hx hl hρ⟩
  | const hK =>
    simp only [Equiv.Corr.opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hp
    rcases hp with (hp | hp) | ⟨hpf, -⟩
    · obtain rfl : dt = .DTYPE_Base .DTYPE_Pointer := by
        unfold Equiv.Corr.ptrD at hp; split at hp <;> simp_all
      cases ht
      have ha4 : Equiv.Sim.LocalsLive4.atomD4 e = true := by
        cases hK <;> simp [Equiv.Sim.LocalsLive4.atomD4, Equiv.Sim.LocalsLive4.isGlobalD,
          Equiv.Corr.atomD3, Equiv.Corr.atomD]
      -- a constant names no local: `addr_opd6W`'s `hLe` and `hW` are vacuous (at any `wild`)
      obtain ⟨a, w, hav, hev, halt⟩ :=
        Equiv.Sim.AddrOpdF6W.addr_opd6W o hE.toEnvRel (.const hK) ha4
          (fun _ _ he => by subst he; cases hK) (fun _ _ he => by subst he; cases hK) hxa hG hgo hc
      refine ⟨a, .ptr w, Equiv.Sim.OpdF5.atomVal5_of_atomVal4 hav, hev, ?_⟩
      rcases halt with ⟨rfl, rfl⟩ | ⟨addr, rfl, rfl⟩ | ⟨addr, aid, b, base, rfl, hb, rfl, hlv⟩
      · exact ⟨Equiv.Bridge.ValRel.poison _ (.ptr 0) rfl, fun _ h => (by cases h), fun _ => rfl,
          fun _ => by simp [WildPairsF6.WildPairV]⟩
      · exact ⟨.ptr _ _ (.nullBlock addr),
          fun p h => LivePtr6.lift (.inr (.inr (.inr (by cases h; rfl)))), fun _ => rfl,
          fun _ => by simp [WildPairsF6.WildPairV, WildPairsF6.WildPair]⟩
      · exact ⟨.ptr _ _ (.alloc addr aid b base hb),
          fun p h => by cases h; exact LivePtr6.lift (LivePtr6.of4 hlv.live4), fun _ => rfl,
          fun _ => WildPairsF6.wildPair_alloc addr aid _⟩
    · cases hK <;> simp [Equiv.Corr.isLocalD] at hp
    · obtain ⟨dv, w, h1, h2, h3⟩ :=
        Equiv.Sim.OpdF5.opd_sim5_pf (H := LLVM2Lean.IR.Mem) (genv := genv) hE.toEnvRel (.const hK) ha hpf ht hc
      obtain ⟨hn1, hn2⟩ := Equiv.Sim.InstrF3.noPtr_of_valRel h3 ht (Equiv.Sim.InstrF3.tyNoPtr_of_ptrFree ht hpf)
      exact ⟨dv, w, h1, Equiv.Sim.InstrF4Mem.EvalsTo.of_pure h2, h3,
        fun p hp => (hn1 p hp).elim, fun _ => hn2, fun _ => OpWildF6.wildPairV_of_noPtr h3 hn1 hn2⟩

/-- **The end of an F6 operation** (`RelF4.op_finish4` at `CodeSim6A 0`): `LocalsLive6`/`MemF6`
for `LocalsLive4`/`MemF3`, `LivePtr6` for the result's pointer leaves, and the step's side
condition `Side` at the one ok outcome (`μ`, `l[x ↦ v]`, `ρ.push w`, `σ`, `s`), which the caller
proves (for `StepSide6`: no alloca, `argv` kept, `LeafConcl4`, `RootsF4`). -/
theorem op_finish6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {op : exp dtyp}
    {md : Equiv.Corr.VMd} {i : Inst} {Side : MemMap → local_env → Env → VState → St → Prop}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hI : ExpInstRel m sc op i)
    (hx : x ∉ sc.filterMap id)
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hM : MemF6 μ σ s.mem wild Ad) (hfr : s.mem.frames ≠ [])
    (res : Vellvm.Semantics.EOU.EOU dvalue) (y : Except LLVM2Lean.IR.Outcome Val) (dt : dtyp)
    (hV : ∀ {T O : Type} (r : Runner T O) (k : dvalue → CFGtop T) (st : FusedS), locals st = l →
      globals st = genv →
      TauTo (r.run (ITree.bind (denote_exp' none op) k) st) (r.run (ITree.bind (EOU_to_itree res) k) st))
    (hex : ∀ (sl : LLVM2Lean.IR.I2PSlice) {β : Type} (k : Val → M β),
      ((Inst.exec ρ i [] cfg.fp sl : M Val) >>= k).run o s = ((LLVM2Lean.IR.liftExcept y : M Val) >>= k).run o s)
    (hty : Equiv.Bridge.TyRel dt i.resultTy) (hrel : Equiv.Ops.ResultRel.Strict μ.ι dt res y)
    (hoom : y ≠ .error .oom)
    (hprov : ∀ v w, res = .raise_ret v → y = .ok w →
      (∀ p, PtrIn p v → LivePtr6 μ s.mem p wild) ∧
        (wild = false → Equiv.Whole.RelF3.valNoprov w = false) ∧
        (wild = true → WildPairsF6.WildPairV v w))
    (hfrag : ∀ v w, res = .raise_ret v → y = .ok w → ∀ addr aid, PtrIn (addr, some [aid]) v →
      (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
      (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
        m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
        μ.ι.blockOf aid = some (pl.blk, base)))
    (hside : ∀ v w, res = .raise_ret v → y = .ok w → Side μ (Maps.add x v l) (ρ.push w) σ s) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op op), md)] [i] wild Ad := by
  obtain ⟨sl, hst⟩ := Equiv.Sim.CodeCall.stepI_op' hI cfg f fn lb ρ
  have hstep : ∀ (w : Val), y = .ok w → ∀ (call : LLVM2Lean.IR.CallTarget → M Ret)
      (t : LLVM2Lean.IR.Term) (rest : List Inst),
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ ([i] ++ rest))).run o s =
        (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t (ρ.push w) rest)).run o s := by
    intro w hy call t rest; subst hy
    simp only [List.singleton_append, LLVM2Lean.IR.instsB, hst, LLVM2Lean.IR.execK,
      FVM.blockStep_lift_bind]
    rw [Equiv.Sim.Instr.exec_tgt_op hI ρ [] cfg.fp sl m.target, hex sl]; simp
  cases hrel with
  | oom => exact absurd rfl hoom
  | ub msg why =>
    refine .inr ⟨msg, why, s, fun r _ _ va kv st _ h2 h3 => ?_, fun call t rest => ?_⟩
    · rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind]
      refine (hV r _ st h2 h3).trans ?_
      rw [VRun_EOU_ub]; exact .refl _
    · simp only [List.singleton_append, LLVM2Lean.IR.instsB, hst, LLVM2Lean.IR.execK,
        FVM.blockStep_lift_bind]
      rw [Equiv.Sim.Instr.exec_tgt_op hI ρ [] cfg.fp sl m.target, hex sl]; simp
  | val v w hv =>
    obtain ⟨hv1, hv2, hv3⟩ := hprov v w rfl rfl
    have hE2 := Equiv.Whole.WildPairsF6.EnvRel6.push hE hx hty hv hv3
    refine .inl ⟨μ, Maps.add x v l, ρ.push w, σ, s, ⟨Equiv.Bridge.MemMap.Le.refl _, ?_, hM,
      LocalsLive6.addW hL (fun _ => hv1) hv2, Equiv.Sim.InstrF3.AllocaNew.refl _ _ _ _,
      Equiv.Sim.InstrF3.AllocaFresh.single (fun _ _ h => by cases h),
      Equiv.Whole.GlueF6Step.CodeKeep6.of4 (Equiv.Sim.CodeSim4.CodeKeep4.of3
        (Equiv.Sim.InstrF3.CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩)
          (fun _ fr h b hb => ⟨fr, h, hb⟩))),
      fun fs fr h => ⟨fr, h⟩, Equiv.Sim.InstrF3.LFrameStep.refl hfr, fun r va kv st h1 h2 h3 => ?_,
      hstep w rfl, CodeLeaf6.add (fun _ addr aid hp => hfrag v w rfl rfl addr aid hp)⟩,
      (Nat.add_zero _).symm, hside v w rfl rfl⟩
    · simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy] using hE2
    · rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind]
      refine (hV r _ st h2 h3).trans ?_
      rw [VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
      refine (r.write _ _ _ st).trans (.of_eq ?_)
      simp only [bind_ret_l, h2, denote_code_nil]
      have : withLocals st (Maps.add x v l) = withLocals (σ, st.2) (Maps.add x v l) := by
        subst h1; rfl
      rw [this]

omit [Who] in
/-- **`opOkD5` → `opOkD4`** for an operation that is neither floating-point nor
`getelementptr`/`select`/`extractvalue`/`insertvalue` (the per-case steps of `InstrF5.op_sim5`). -/
theorem opOkD4_of_opOkD5p {m : Module} {sc : Equiv.Corr.Scope} {gl : List global_id}
    {op : exp dtyp} {i : Inst} (hI : ExpInstRel m sc op i)
    (hF : Equiv.Corr.opOkD5 false gl op = true) (hnf : isFOpD op = false)
    (hg : ∀ fl dt pe idxs, op ≠ .OP_GetElementPtr fl dt pe idxs)
    (hs : ∀ fm c a b, op ≠ .OP_Select fm c a b)
    (hx : ∀ v idxs, op ≠ .OP_ExtractValue v idxs)
    (hi : ∀ v el idxs, op ≠ .OP_InsertValue v el idxs) :
    Equiv.Corr.opOkD4 false gl op = true := by
  cases hI with
  | select => exact absurd rfl (hs _ _ _ _)
  | extractValue => exact absurd rfl (hx _ _)
  | insertValue => exact absurd rfl (hi _ _ _)
  | gep => exact absurd rfl (hg _ _ _ _)
  | freeze => simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  | @fptoi c => cases c <;> simp_all [isFOpD, Equiv.Corr.fptoiTr]
  | @itofp c => cases c <;> simp_all [isFOpD, Equiv.Corr.itofpTr]
  | fbin | fneg | fcmp | fpext | fptrunc | bitcastF => simp [isFOpD] at hnf
  | bin h1 h2 =>
    simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Equiv.Corr.vecIntD] using hF
  | icmp ht h1 h2 =>
    simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Bool.or_eq_true, Bool.and_eq_true] at hF ⊢
    rcases hF with hF | ⟨⟨hv, ha1⟩, ha2⟩
    · exact .inl hF
    · exact .inr ⟨⟨hv, Equiv.Sim.InstrF5.atomD4_of_opd5_int h1 (.inr hv) ha1⟩,
        Equiv.Sim.InstrF5.atomD4_of_opd5_int h2 (.inr hv) ha2⟩
  | vbin h1 h2 =>
    simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Bool.or_eq_true, Bool.and_eq_true] at hF ⊢
    rcases hF with hF | ⟨⟨hv, ha1⟩, ha2⟩
    · exact .inl hF
    · exact .inr ⟨⟨hv, Equiv.Sim.InstrF5.atomD4_of_opd5_int h1 (.inr hv) ha1⟩,
        Equiv.Sim.InstrF5.atomD4_of_opd5_int h2 (.inr hv) ha2⟩
  | @cast conv dfrom dto e op' fl src dst a hc ht1 ht2 h1 =>
    rcases conv with _ | c | c
    · simp [Equiv.Corr.convTr] at hc
    · cases c
      all_goals first
        | (simp [Equiv.Corr.convTr] at hc; done)
        | (simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Bool.or_eq_true, Bool.and_eq_true] at hF ⊢
           rcases hF with hF | ⟨⟨hv, hv'⟩, ha⟩
           · exact .inl hF
           · exact .inr ⟨⟨hv, hv'⟩, Equiv.Sim.InstrF5.atomD4_of_opd5_int h1 (.inr hv) ha⟩)
    · cases c <;> simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  | extractElement ht h1 h2 =>
    simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Equiv.Corr.tatomD5, Equiv.Corr.tatomD4,
      Bool.or_eq_true, Bool.and_eq_true] at hF ⊢
    rcases hF with hF | ⟨⟨⟨hv, -, ha1⟩, hit⟩, ha2⟩
    · exact .inl hF
    · exact .inr ⟨⟨⟨hv, Equiv.Sim.InstrF5.tyD3_of_int (.inr hv),
        Equiv.Sim.InstrF5.atomD4_of_opd5_int h1 (.inr hv) ha1⟩, hit⟩,
        Equiv.Sim.InstrF5.atomD4_of_opd5_int h2 (.inl hit) ha2⟩
  | insertElement ht hte h1 h2 h3 =>
    simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Equiv.Corr.tatomD5, Equiv.Corr.tatomD4,
      Bool.or_eq_true, Bool.and_eq_true] at hF ⊢
    rcases hF with hF | ⟨⟨⟨⟨hv, -, ha1⟩, -, ha2⟩, hit⟩, ha3⟩
    · exact .inl hF
    · have he := Equiv.Sim.InstrF5.intTyD_of_tyRel_vec ht hte hv
      exact .inr ⟨⟨⟨⟨hv, Equiv.Sim.InstrF5.tyD3_of_int (.inr hv),
        Equiv.Sim.InstrF5.atomD4_of_opd5_int h1 (.inr hv) ha1⟩,
        Equiv.Sim.InstrF5.tyD3_of_int (.inl he), Equiv.Sim.InstrF5.atomD4_of_opd5_int h2 (.inl he) ha2⟩, hit⟩,
        Equiv.Sim.InstrF5.atomD4_of_opd5_int h3 (.inl hit) ha3⟩
  | shuffleVector ht h1 h2 hm =>
    simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD4, Equiv.Corr.tatomD5, Equiv.Corr.tatomD4,
      Bool.or_eq_true, Bool.and_eq_true] at hF ⊢
    rcases hF with hF | ⟨⟨⟨⟨hv, -, ha1⟩, -, ha2⟩, hvm⟩, ham⟩
    · exact .inl hF
    · exact .inr ⟨⟨⟨⟨hv, Equiv.Sim.InstrF5.tyD3_of_int (.inr hv),
        Equiv.Sim.InstrF5.atomD4_of_opd5_int h1 (.inr hv) ha1⟩,
        Equiv.Sim.InstrF5.tyD3_of_int (.inr hv), Equiv.Sim.InstrF5.atomD4_of_opd5_int h2 (.inr hv) ha2⟩, hvm⟩,
        Equiv.Sim.InstrF5.atomD4_of_maskRel hm ham⟩

omit [Who] in
open Equiv.Sim.InstrF3 Equiv.Corr in
/-- **Every operand of such an operation has a pointer-free type** (`RelF4.op_sim4`'s case split:
`opOkD4` gives `intTyD`/`vecIntD` operand types outside `select`/`extractvalue`/`insertvalue`/`gep`). -/
theorem ptrFree_of_opOkD4p {m : Module} {sc : Equiv.Corr.Scope} {gl : List global_id}
    {op : exp dtyp} {i : Inst} (hI : ExpInstRel m sc op i)
    (hF : opOkD4 false gl op = true)
    (hg : ∀ fl dt pe idxs, op ≠ .OP_GetElementPtr fl dt pe idxs)
    (hs : ∀ fm c a b, op ≠ .OP_Select fm c a b)
    (hx : ∀ v idxs, op ≠ .OP_ExtractValue v idxs)
    (hi : ∀ v el idxs, op ≠ .OP_InsertValue v el idxs) :
    ∀ y ∈ opOpdsD op, ptrFreeD y.1 = true := by
  letI : Who := Who.main
  cases hI with
  | select => exact absurd rfl (hs _ _ _ _)
  | extractValue => exact absurd rfl (hx _ _)
  | insertValue => exact absurd rfl (hi _ _ _)
  | gep => exact absurd rfl (hg _ _ _ _)
  | insertElement h1 h2 =>
    simp [opOkD4, opOkD, opOpdsD] at hF ⊢
    exact ⟨ptrFreeD_of_vecIntD hF.1.1.1.1, ptrFreeD_of_tyRel_vec h1 h2 hF.1.1.1.1, rfl⟩
  | @cast conv dfrom dto e _ _ _ _ _ hc =>
    simp only [opOpdsD, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    rcases conv with ⟨c⟩ | ⟨c⟩ <;> try (cases c)
    all_goals simp [opOkD4, opOkD] at hF
    all_goals (try rcases hF with hF | hF) <;> (try rcases hF with hF | hF) <;> simp_all [ptrFreeD_of_intTyD, ptrFreeD_of_vecIntD]
  | _ =>
    simp [opOkD4, opOkD, opOpdsD] at hF ⊢
    all_goals (try rcases hF with hF | hF) <;> (try rcases hF with hF | hF) <;> simp_all [ptrFreeD_of_intTyD, ptrFreeD_of_vecIntD, ptrFreeD]

/-- **An F6 operation on pointer-free operands** (`RelF4.op_sim4_ptrFree` at `CodeSim6A 0`, with
`LocalsLive6`/`MemF6`): F2's `instr_sim2` relates the results; the result has no pointer leaf
(`resultTy_noPtr`), so the step's side condition is asked only for such a value. -/
theorem op_core6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {op : exp dtyp}
    {md : Equiv.Corr.VMd} {i : Inst} {Side : MemMap → local_env → Env → VState → St → Prop}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hI : ExpInstRel m sc op i)
    (hF : Equiv.Corr.opOkD4 false gl op = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hM : MemF6 μ σ s.mem wild Ad) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.opdPtrOkD y = true)
    (hf : ∀ y ∈ Equiv.Corr.opOpdsD op, Equiv.Corr.ptrFreeD y.1 = true)
    (hside : ∀ v w, (∀ p, ¬ PtrIn p v) → Equiv.Whole.RelF3.valNoprov w = false →
      Side μ (Maps.add x v l) (ρ.push w) σ s) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((.IId x, .INSTR_Op op), md)] [i] wild Ad := by
  have hF2 := Equiv.Sim.InstrF3.opOkD2_of_opOkD3 (Equiv.Whole.RelF4.opOkD3_of_opOkD4 hF hP hf) hP hf
  have hNP := Equiv.Sim.InstrF3.resultTy_noPtr hI hF2 hf
  obtain ⟨sl, hst⟩ := Equiv.Sim.CodeCall.stepI_op' hI cfg f fn lb ρ
  obtain ⟨res, y, dt, hop, hex, hty, hrel, hoom⟩ :=
    Equiv.Sim.InstrF2.instr_sim2 (H := LLVM2Lean.IR.Mem) cfg.fp sl hE.toEnvRel hI hF2 hw
  have hstep : ∀ (w : Val), y = .ok w → ∀ (call : LLVM2Lean.IR.CallTarget → M Ret)
      (t : LLVM2Lean.IR.Term) (rest : List Inst),
      (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t ρ ([i] ++ rest))).run o s =
        (FVM.blockStep (LLVM2Lean.IR.instsB cfg m call f fn lb t (ρ.push w) rest)).run o s := by
    intro w hy call t rest; subst hy
    simp only [List.singleton_append, LLVM2Lean.IR.instsB, hst, LLVM2Lean.IR.execK,
      FVM.blockStep_lift_bind]
    rw [Equiv.Sim.Instr.exec_tgt_op hI ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
  cases hrel with
  | oom => exact absurd rfl hoom
  | ub msg why =>
    refine .inr ⟨msg, why, s, fun r _ _ va kv st _ h2 _ => ?_, fun call t rest => ?_⟩
    · rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind]
      refine (Equiv.Sim.InstrF2.VRun_op2 r op _ st _ (h2 ▸ hop)).trans ?_
      rw [VRun_EOU_ub]; exact .refl _
    · simp only [List.singleton_append, LLVM2Lean.IR.instsB, hst, LLVM2Lean.IR.execK,
        FVM.blockStep_lift_bind]
      rw [Equiv.Sim.Instr.exec_tgt_op hI ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
  | val v w hv =>
    obtain ⟨hv1, hv2⟩ := Equiv.Sim.InstrF3.noPtr_of_valRel hv hty hNP
    have hE2 := Equiv.Whole.WildPairsF6.EnvRel6.push hE hx hty hv (fun _ => OpWildF6.wildPairV_of_noPtr hv hv1 hv2)
    refine .inl ⟨μ, Maps.add x v l, ρ.push w, σ, s, ⟨Equiv.Bridge.MemMap.Le.refl _, ?_, hM,
      LocalsLive6.addW hL (fun _ p hp => (hv1 p hp).elim) (fun _ => hv2), Equiv.Sim.InstrF3.AllocaNew.refl _ _ _ _,
      Equiv.Sim.InstrF3.AllocaFresh.single (fun _ _ h => by cases h),
      Equiv.Whole.GlueF6Step.CodeKeep6.of4 (Equiv.Sim.CodeSim4.CodeKeep4.of3
        (Equiv.Sim.InstrF3.CodeKeep.add (fun _ _ h => h) (fun fr h b hb => ⟨fr, h, hb⟩)
          (fun _ fr h b hb => ⟨fr, h, hb⟩))),
      fun fs fr h => ⟨fr, h⟩, Equiv.Sim.InstrF3.LFrameStep.refl hfr, fun r va kv st h1 h2 h3 => ?_,
      hstep w rfl, CodeLeaf6.add (fun _ addr aid hp => (hv1 _ hp).elim)⟩,
      (Nat.add_zero _).symm, hside v w hv1 hv2⟩
    · simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy] using hE2
    · rw [denote_code_cons, bind_bind, denote_instr_op, bind_bind]
      refine (Equiv.Sim.InstrF2.VRun_op2 r op _ st _ (h2 ▸ hop)).trans ?_
      rw [VRun_EOU_ret, bind_bind, lwrite_eq, bind_vis]
      refine (r.write _ _ _ st).trans (.of_eq ?_)
      simp only [bind_ret_l, h2, denote_code_nil]
      have : withLocals st (Maps.add x v l) = withLocals (σ, st.2) (Maps.add x v l) := by
        subst h1; rfl
      rw [this]


/-- **A local operand's value is its slot's** (`EnvRel`'s slot plus `CallF4.evalsTo_inj`): if
the operand is the local `y`, then `y` has a scope level whose `ρ` entry is the evaluated value. -/
theorem opd_loc6 {ι : Equiv.Bridge.PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {dt : dtyp} {e : exp dtyp} {oc : LLVM2Lean.IR.Opd}
    {o : Orc} {w : Val} (hE : EnvRel ι sc Γ l ρ) (hO : Equiv.Corr.OpdRel m sc dt e oc)
    (he : Equiv.Sim.InstrF4Mem.EvalsTo ρ oc o s w) :
    ∀ y, e = .EXP_Ident (.ID_Local y) → ∃ lvl : Nat, sc[lvl]? = some (some y) ∧ ρ[lvl]? = some w := by
  intro y hy; subst hy
  cases hO with
  | loc hx =>
    rename_i lvl
    obtain ⟨-, w0, -, -, hρ, -⟩ := hE.2.2 _ _ hx
    exact ⟨lvl, hx, by rw [Equiv.Sim.CallF4.evalsTo_inj he
      (Equiv.Sim.InstrF4Mem.EvalsTo.of_pure (LLVM2Lean.IR.Opd.eval_loc hρ))]; exact hρ⟩
  | const hK => cases hK

omit [Who] in
private theorem eqb_one6 (c : Vellvm.Numeric.Integers.bit_int 1) :
    Z.eqb (Vellvm.Numeric.Integers.unsigned 1 c) 1 = decide (Equiv.Bridge.Int.toBV 1 c = 1) := by
  rw [Equiv.Bridge.Num.Z_eqb_toInt, Equiv.Bridge.Int.unsigned_toInt]
  rw [Bool.eq_iff_iff]; simp [BitVec.toNat_eq]; omega

/-- **An `i1`-condition `select` picks the same arm on both sides** (`InstrF3.select_i1_prov`,
jointly): `(v, w)` is the first arms' pair, the second arms' pair, or `v` has no pointer (a poison
condition). -/
theorem select_i1_joint {ι : Equiv.Bridge.PtrMap} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {vc v1 v2 v : dvalue} {xc x1 x2 w : Val}
    (hrc : Equiv.Bridge.ValRel ι (.DTYPE_Base (.DTYPE_I 1)) vc xc)
    (hv : Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = .raise_ret v)
    (hw : LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2 = .ok w) :
    (v = v1 ∧ w = x1) ∨ (v = v2 ∧ w = x2) ∨ ∀ p, ¬ PtrIn p v := by
  cases hrc with
  | int _ b =>
    rw [show Vellvm.Semantics.Operations.Select.eval_select _ dt v1 v2 =
      (if Z.eqb (Vellvm.Numeric.Integers.unsigned 1 b) 1 = true then pure v1 else pure v2 :
        Vellvm.Semantics.EOU.EOU dvalue) from rfl, eqb_one6] at hv
    rw [show LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t _ x1 x2 =
      pure (if Equiv.Bridge.Int.toBV 1 b = 1 then x1 else x2) from rfl] at hw
    by_cases hc : Equiv.Bridge.Int.toBV 1 b = 1
    · simp only [hc, decide_true, ite_true] at hv hw
      cases hv; cases hw; exact .inl ⟨rfl, rfl⟩
    · simp only [hc, decide_false, ite_false, Bool.false_eq_true] at hv hw
      cases hv; cases hw; exact .inr (.inl ⟨rfl, rfl⟩)
  | poison _ t' ht =>
    cases hv
    exact .inr (.inr fun _ => Equiv.Sim.InstrF3.ptrIn_poison_of_dtyp)

/-- **`select_i1_joint` with the poison arm's LLVM2Lean value**: `(v, w)` is the first arms' pair,
the second arms' pair, or `v` has no pointer and `w` is `Val.poisonOf t` (a poison condition). -/
theorem select_i1_pair {ι : Equiv.Bridge.PtrMap} {dt : dtyp} {t : LLVM2Lean.IR.Ty}
    {vc v1 v2 v : dvalue} {xc x1 x2 w : Val}
    (hrc : Equiv.Bridge.ValRel ι (.DTYPE_Base (.DTYPE_I 1)) vc xc)
    (hv : Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = .raise_ret v)
    (hw : LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2 = .ok w) :
    (v = v1 ∧ w = x1) ∨ (v = v2 ∧ w = x2) ∨
      ((∀ p, ¬ PtrIn p v) ∧ w = LLVM2Lean.IR.Val.poisonOf t) := by
  cases hrc with
  | int _ b =>
    rw [show Vellvm.Semantics.Operations.Select.eval_select _ dt v1 v2 =
      (if Z.eqb (Vellvm.Numeric.Integers.unsigned 1 b) 1 = true then pure v1 else pure v2 :
        Vellvm.Semantics.EOU.EOU dvalue) from rfl, eqb_one6] at hv
    rw [show LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t _ x1 x2 =
      pure (if Equiv.Bridge.Int.toBV 1 b = 1 then x1 else x2) from rfl] at hw
    by_cases hc : Equiv.Bridge.Int.toBV 1 b = 1
    · simp only [hc, decide_true, ite_true] at hv hw
      cases hv; cases hw; exact .inl ⟨rfl, rfl⟩
    · simp only [hc, decide_false, ite_false, Bool.false_eq_true] at hv hw
      cases hv; cases hw; exact .inr (.inl ⟨rfl, rfl⟩)
  | poison _ t' ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht; subst ht
    cases hv
    rw [show LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t _ x1 x2 =
      pure (LLVM2Lean.IR.Val.poisonOf t) from rfl] at hw
    cases hw
    exact .inr (.inr ⟨fun _ => Equiv.Sim.InstrF3.ptrIn_poison_of_dtyp, rfl⟩)

omit [Who] in
/-- **A `select`'s atoms** (`opOkD5`'s `select` arm, or F0's `opOkD` one through the F3/F5 atom
inclusions): the condition and both arms are F5 atoms. -/
theorem select_atoms5 {gl : List global_id} {dc dt : dtyp} {c e1 e2 : exp dtyp}
    (hF : Equiv.Corr.opOkD5 false gl (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) = true) :
    Equiv.Corr.atomD5 gl c = true ∧ Equiv.Corr.atomD5 gl e1 = true ∧
      Equiv.Corr.atomD5 gl e2 = true := by
  simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_nil,
    Bool.true_and] at hF
  rcases hF with ⟨⟨⟨-, hac⟩, hx1⟩, hx2⟩ | ⟨⟨⟨-, hac⟩, hx1⟩, hx2⟩
  · have h1 := Equiv.Corr.LowerF5.tatomD5_of_tatomD3 gl (Equiv.Corr.LowerF3.tatomD3_of_intAtomD hx1)
    have h2 := Equiv.Corr.LowerF5.tatomD5_of_tatomD3 gl (Equiv.Corr.LowerF3.tatomD3_of_intAtomD hx2)
    simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at h1 h2
    exact ⟨Equiv.Corr.LowerF5.atomD5_of_atomD3 gl _
      (Equiv.Corr.atomD3_of_atomD2 _ (Equiv.Corr.atomD2_of_atomD hac)), h1.2, h2.2⟩
  · simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hx1 hx2
    exact ⟨hac, hx1.2, hx2.2⟩

omit [Who] in
/-- `atomVal5` of a local is its lookup. -/
theorem atomVal5_local {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {t : Option dtyp} {y : local_id} :
    Equiv.Sim.OpdF5.atomVal5 l genv t (.EXP_Ident (.ID_Local y)) = Maps.lookup y l := by
  cases t <;> rfl

omit [Who] in
/-- **The new last slot copies an old slot** (`llF4`): if `x0` is bound last to the value `w` of
`y`'s slot, `x0`'s pointer is `y`'s. -/
theorem llF4_push_copy {sc : Equiv.Corr.Scope} {ρ : Env} {w : Val} {x0 y : local_id} {lvl : Nat}
    (hN : ((sc ++ [some x0]).filterMap _root_.id).Nodup) (hlen : sc.length = ρ.size)
    (hy : sc[lvl]? = some (some y)) (hρ : ρ[lvl]? = some w) :
    Equiv.Whole.RelF4.llF4 (sc ++ [some x0]) (ρ.push w) x0 = Equiv.Whole.RelF4.llF4 sc ρ y := by
  have h1 : (sc ++ [some x0]).idxOf? (some x0) = some sc.length :=
    Equiv.Whole.RelF4.idxOf?_of_slot hN (by simp)
  have hNs : (sc.filterMap _root_.id).Nodup :=
    hN.sublist (by rw [List.filterMap_append]; exact List.sublist_append_left _ _)
  have h2 : sc.idxOf? (some y) = some lvl := Equiv.Whole.RelF4.idxOf?_of_slot hNs hy
  simp only [Equiv.Whole.RelF4.llF4, h1, h2, hρ, hlen, Array.getElem?_push_size]

set_option maxHeartbeats 400000 in
/-- **`select` at F6, the block step** (`InstrF5.select_sim5` at `CodeSim6A 0`, with
`LocalsLive6`/`MemF6`; both the `i1` and the `<n x i1>` condition). The step's side condition is
asked at the one ok outcome, given: the result's pointer leaves are `LivePtr6` and `w` has
provenance; each allocation leaf is an old local's (not `ex`) or a global's (`opd_leaf6`); and the
result is one of the two arms' Vellvm values or has no pointer (`InstrF3.select_i1_prov`), which is
what a `RootsF4` argument for a `select` of two locals reads. -/
theorem select_core6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {dc dt : dtyp} {c e1 e2 : exp dtyp}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {md : Equiv.Corr.VMd} {i : Inst}
    {Side : MemMap → local_env → Env → VState → St → Prop}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) i)
    (hF : Equiv.Corr.opOkD5 false gl (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hxa : ∀ y, ex = some y → Equiv.Corr.mentionsD y (.OP_Select [] (dc, c) (dt, e1) (dt, e2)) = false)
    (hM : MemF6 μ σ s.mem wild Ad) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_Select [] (dc, c) (dt, e1) (dt, e2)), Equiv.Corr.opdPtrOkD y = true)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_Select [] (dc, c) (dt, e1) (dt, e2)),
      Equiv.Sim.InstrF4Mem.GlobalOpd m y.2)
    (hside : ∀ v w, (∀ p, PtrIn p v → LivePtr6 μ s.mem p wild) →
      (wild = false → Equiv.Whole.RelF3.valNoprov w = false) →
      (∀ addr aid, PtrIn (addr, some [aid]) v →
        (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
        (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
          m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
          μ.ι.blockOf aid = some (pl.blk, base))) →
      (∃ v1 v2 x1 x2, Equiv.Sim.OpdF5.atomVal5 l genv (some dt) e1 = some v1 ∧
        Equiv.Sim.OpdF5.atomVal5 l genv (some dt) e2 = some v2 ∧
        (∀ y, e1 = .EXP_Ident (.ID_Local y) → ∃ lvl : Nat, sc[lvl]? = some (some y) ∧ ρ[lvl]? = some x1) ∧
        (∀ y, e2 = .EXP_Ident (.ID_Local y) → ∃ lvl : Nat, sc[lvl]? = some (some y) ∧ ρ[lvl]? = some x2) ∧
        ((v = v1 ∧ w = x1) ∨ (v = v2 ∧ w = x2) ∨ ∀ p, ¬ PtrIn p v)) →
      Side μ (Maps.add x v l) (ρ.push w) σ s) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Op (.OP_Select [] (dc, c) (dt, e1) (dt, e2))), md)] [i] wild Ad := by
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
      have := hxa y hy; rcases he' with rfl | rfl | rfl <;> simp_all [Equiv.Corr.mentionsD]
  obtain ⟨v1, x1, hv1, he1, hr1, hl1, hn1, hw1⟩ := opd_sim6 o hE h1 hx1 hp1 ht hc1 hL (hna _ (.inr (.inl rfl))) hG (hgo (dt, e1) (by simp [Equiv.Corr.opOpdsD]))
  obtain ⟨v2, x2, hv2, he2, hr2, hl2, hn2, hw2⟩ := opd_sim6 o hE h2 hx2 hp2 ht hc2 hL (hna _ (.inr (.inr rfl))) hG (hgo (dt, e2) (by simp [Equiv.Corr.opOpdsD]))
  have hloc1 := opd_loc6 hE.toEnvRel h1 he1
  have hloc2 := opd_loc6 hE.toEnvRel h2 he2
  have fin : ∀ (vc : dvalue) (xc : Val), Equiv.Sim.OpdF5.atomVal5 l genv (some dc) c = some vc →
      Equiv.Sim.InstrF4Mem.EvalsTo ρ c' o s xc →
      Equiv.Ops.ResultRel.Strict μ.ι dt (Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2)
        (LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2) →
      (∀ v w, Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = .raise_ret v →
        LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2 = .ok w →
        (∀ p, PtrIn p v → LivePtr6 μ s.mem p wild) ∧
        (wild = false → Equiv.Whole.RelF3.valNoprov w = false) ∧
        (wild = true → WildPairsF6.WildPairV v w)) →
      (∀ v w, Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = .raise_ret v →
        LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2 = .ok w →
        ∀ addr aid, PtrIn (addr, some [aid]) v →
        (∃ y u a', Maps.lookup y l = some u ∧ ex ≠ some y ∧ PtrIn (a', some [aid]) u) ∨
        (∃ (g : Nat) (gl : LLVM2Lean.IR.Global) (pl : LLVM2Lean.IR.Ptr) (base : Z),
          m.globals[g]? = some gl ∧ s.addrs.globals[g]? = some pl ∧
          μ.ι.blockOf aid = some (pl.blk, base))) →
      (∀ v w, Vellvm.Semantics.Operations.Select.eval_select vc dt v1 v2 = .raise_ret v →
        LLVM2Lean.IR.Val.select (m := Except LLVM2Lean.IR.Outcome) t xc x1 x2 = .ok w →
        ((v = v1 ∧ w = x1) ∨ (v = v2 ∧ w = x2) ∨ ∀ p, ¬ PtrIn p v)) →
      CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
        [((.IId x, .INSTR_Op (.OP_Select [] (dc, c) (dt, e1) (dt, e2))), md)] [.select ct t c' a b] wild Ad := by
    intro vc xc hvc hec hrel hprov hfrag hpick
    refine op_finish6 cfg f fn lb o genv hE hI0 hx hL hM hfr _ _ dt
      (fun r k st hst hgs => ?_) (fun sl β k => ?_) (by simpa [LLVM2Lean.IR.Inst.resultTy] using ht) hrel
      (Equiv.Sim.InstrF2.NoOom.select _ _ _ _) hprov hfrag
      (fun v w hv hw' => hside v w (hprov v w hv hw').1 (hprov v w hv hw').2.1 (hfrag v w hv hw')
        ⟨v1, v2, x1, x2, hv1, hv2, hloc1, hloc2, hpick v w hv hw'⟩)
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
    obtain ⟨vc, xc, hvc, hec, hrc, -, -, -⟩ := opd_sim6 o hE hc
      hac4 hpc htc hcc hL (hna _ (.inl rfl)) hG hgc
    refine fin vc xc hvc hec
      (Equiv.Sim.InstrF2.select_agree_all μ.ι dt t ht vc v1 v2 xc x1 x2 hrc hr1 hr2)
      (fun v w hv hw' => ?_) (fun v w hv hw' addr aid hp' => ?_)
      (fun v w hv hw' => select_i1_joint hrc hv hw')
    rotate_left
    · rcases (Equiv.Sim.InstrF3.select_i1_prov hrc hv hw').1 with rfl | rfl | hn
      · exact Equiv.Whole.OpAggF6.opd_leaf6 o hE.toEnvRel h1 hx1 hp1 ht hc1 (hna _ (.inr (.inl rfl)))
          hG (hgo (dt, e1) (by simp [Equiv.Corr.opOpdsD])) hv1 hp'
      · exact Equiv.Whole.OpAggF6.opd_leaf6 o hE.toEnvRel h2 hx2 hp2 ht hc2 (hna _ (.inr (.inr rfl)))
          hG (hgo (dt, e2) (by simp [Equiv.Corr.opOpdsD])) hv2 hp'
      · exact absurd hp' (hn _)
    obtain ⟨hpv, hpw⟩ := Equiv.Sim.InstrF3.select_i1_prov hrc hv hw'
    refine ⟨fun p hp' => ?_, ?_, fun hwt => ?_⟩
    rotate_right
    · rcases select_i1_pair hrc hv hw' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hn, rfl⟩
      · exact hw1 hwt
      · exact hw2 hwt
      · have hrel' := Equiv.Sim.InstrF2.select_agree_all μ.ι dt t ht vc v1 v2 xc x1 x2 hrc hr1 hr2
        rw [hv, hw'] at hrel'
        cases hrel' with
        | val _ _ hvw =>
          exact OpWildF6.wildPairV_of_noPtr hvw hn (Equiv.Sim.InstrF3.poisonFill_noprov t)
    · rcases hpv with rfl | rfl | hn
      · exact hl1 p hp'
      · exact hl2 p hp'
      · exact absurd hp' (hn p)
    · intro hwf
      rcases hpw with rfl | rfl | rfl
      · exact hn1 hwf
      · exact hn2 hwf
      · exact Equiv.Sim.InstrF3.poisonFill_noprov t
  · obtain ⟨n, rfl⟩ : ∃ n, dc = Equiv.Ops.vecI n 1 := by
      unfold Equiv.Corr.vecI1D at hv1c; split at hv1c
      · rename_i n t0
        unfold Equiv.Corr.i1TyD at hv1c; split at hv1c <;> first | exact ⟨n, rfl⟩ | cases hv1c
      · cases hv1c
    obtain ⟨vc, xc, hvc, hec, hrc, -, -, -⟩ := opd_sim6 o hE hc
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
        exact Equiv.Sim.InstrF3.noPtr_of_valRel hvw (Equiv.Bridge.TyRel.vec n' dt0 t0 ht0)
          (Equiv.Sim.InstrF3.tyNoPtr_of_ptrFree (Equiv.Bridge.TyRel.vec n' dt0 t0 ht0) hpf)
    refine fin vc xc hvc hec hrel (fun v w hv hw' => ?_) (fun v w hv hw' _ _ hp' => ?_)
      (fun v w hv hw' => .inr (.inr (hnpv v w hv hw').1))
    · have hnp := hnpv v w hv hw'
      have hrel' := hrel
      rw [hv, hw'] at hrel'
      cases hrel' with
      | val _ _ hvw =>
        exact ⟨fun p hp' => absurd hp' (hnp.1 p), fun _ => hnp.2,
          fun _ => OpWildF6.wildPairV_of_noPtr hvw hnp.1 hnp.2⟩
    · exact absurd hp' ((hnpv v w hv hw').1 _)

/-- **`insertvalue` at F6** (`InstrF5.insertValue_sim5` at `CodeSim6A 0`, with `LocalsLive6`/
`MemF6`): F5's proof with `opd_sim6`/`OpAggF6.opd_leaf6` for `opd_sim5`/`opd_leaf5` and
`op_finish6` for `op_finish4`. The step's side condition is asked at the result `r` of
`insert_value` on the two operands' Vellvm values (`hside`), so the caller can place `r`'s
allocations through `insert_ptrIn`. -/
theorem insertValue_core6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env}
    {dt det : dtyp} {e v : exp dtyp} {idxs : List Vellvm.Syntax.LLVMAst.int_syntax}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {md : Equiv.Corr.VMd} {i : Inst}
    {Side : MemMap → local_env → Env → VState → St → Prop}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_InsertValue (dt, e) (det, v) idxs) i)
    (hF : Equiv.Corr.opOkD5 false gl (.OP_InsertValue (dt, e) (det, v) idxs) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hxa : ∀ y, ex = some y → Equiv.Corr.mentionsD y (.OP_InsertValue (dt, e) (det, v) idxs) = false)
    (hM : MemF6 μ σ s.mem wild Ad) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_InsertValue (dt, e) (det, v) idxs), Equiv.Corr.opdPtrOkD y = true)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_InsertValue (dt, e) (det, v) idxs),
      Equiv.Sim.InstrF4Mem.GlobalOpd m y.2)
    (hside : ∀ (v1 v2 r : dvalue) (w : Val),
      Equiv.Sim.OpdF5.atomVal5 l genv (some dt) e = some v1 →
      Equiv.Sim.OpdF5.atomVal5 l genv (some det) v = some v2 →
      insert_value dt v1 v2 (idxs.map Vellvm.Semantics.Attributes.denote_int_syntax) = .raise_ret r →
      (wild = false → Equiv.Whole.RelF3.valNoprov w = false) →
      Side μ (Maps.add x r l) (ρ.push w) σ s) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Op (.OP_InsertValue (dt, e) (det, v) idxs)), md)] [i] wild Ad := by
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
  have hg1 := hgo (dt, e) (by simp [Equiv.Corr.opOpdsD])
  have hg2 := hgo (det, v) (by simp [Equiv.Corr.opOpdsD])
  have hxa1 : NotArgv ex e :=
    NotArgv.of_not_mentions fun y hy => by have := hxa y hy; simp_all [Equiv.Corr.mentionsD]
  have hxa2 : NotArgv ex v :=
    NotArgv.of_not_mentions fun y hy => by have := hxa y hy; simp_all [Equiv.Corr.mentionsD]
  obtain ⟨v1, x1, hv1, he1, hr1, hl1, hn1, hw1⟩ := opd_sim6 o hE h1 hF'.1 hp1 ht hc1 hL hxa1 hG hg1
  obtain ⟨v2, x2, hv2, he2, hr2, hl2, hn2, hw2⟩ := opd_sim6 o hE h2 hF'.2 hp2 hte hc2 hL hxa2 hG hg2
  have hsh := hshape
  simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  split at hsh
  case isFalse => cases hsh
  rename_i hsz
  simp only [Bool.and_eq_true, beq_iff_eq] at hsz
  obtain ⟨dt', hpd, hrt⟩ := Equiv.Sim.InstrF2.pathTy_of_path? is ht hsz.2
  obtain rfl := Equiv.Sim.Instr.TyRel.inj hrt hte
  have hrel := Equiv.Ops.insert_agree μ.ι hr1 hr2 (Equiv.Corr.idxRel_of_lit hi) hpd
  refine op_finish6 (Side := Side) cfg f fn lb o genv hE hI0 hx hL hM hfr _ _ dt
    (fun r k st hst hgs => ?_) (fun sl β k => ?_) (by simpa [LLVM2Lean.IR.Inst.resultTy] using ht) hrel
    (Equiv.Sim.InstrF2.NoOom.insertValue _ _ _) (fun r w hv hw' => ⟨fun p hp' =>
      (Equiv.Sim.InstrF3.insert_ptrIn _ _ _ _ _ hv hp').elim (hl1 p) (hl2 p),
      fun hwf => Equiv.Sim.InstrF3.insertValue_noprov _ _ _ _ hw' (hn1 hwf) (hn2 hwf),
      fun hwt => OpWildF6.insert_wildPair hr1 (hw1 hwt) (hw2 hwt) (Equiv.Corr.idxRel_of_lit hi) hpd
        hv hw'⟩)
    (fun r w hv _ addr aid hp' => (Equiv.Sim.InstrF3.insert_ptrIn _ _ _ _ _ hv hp').elim
      (Equiv.Whole.OpAggF6.opd_leaf6 o hE.toEnvRel h1 hF'.1 hp1 ht hc1 hxa1 hG hg1 hv1)
      (Equiv.Whole.OpAggF6.opd_leaf6 o hE.toEnvRel h2 hF'.2 hp2 hte hc2 hxa2 hG hg2 hv2))
    (fun r w hv hw' => hside v1 v2 r w hv1 hv2 hv
      (fun hwf => Equiv.Sim.InstrF3.insertValue_noprov _ _ _ _ hw' (hn1 hwf) (hn2 hwf)))
  · rw [Equiv.Sim.InstrF2.denote_exp'_insertvalue, bind_bind]
    refine (Equiv.Sim.OpdF5.VRun_atom5 r _ e _ st v1 (by rw [hst, hgs]; exact hv1)).trans ?_
    rw [bind_bind]
    refine (Equiv.Sim.OpdF5.VRun_atom5 r _ v _ st v2 (by rw [hst, hgs]; exact hv2)).trans ?_
    exact .refl _
  · simp only [LLVM2Lean.IR.Inst.exec, bind_assoc]
    rw [he1, he2, Equiv.Ops.insertValue_MG]


/-- **`extractvalue` at F6** (`InstrF5.extractValue_sim5` at `CodeSim6A 0`, with `LocalsLive6`/
`MemF6`): F5's proof with `opd_sim6`/`OpAggF6.opd_leaf6` for `opd_sim5`/`opd_leaf5` and
`op_finish6` for `op_finish4`. The step's side condition is asked at the result `r` of
`extract_value` on the operand's Vellvm value (`hside`), so the caller can place `r`'s
allocations through `extract_ptrIn`. -/
theorem extractValue_core6 {wild : Bool} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {dt : dtyp} {e : exp dtyp} {idxs : List Vellvm.Syntax.LLVMAst.int_syntax}
    {ρ : Env} {σ : VState} {s : St} {x : local_id} {md : Equiv.Corr.VMd} {i : Inst}
    {Side : MemMap → local_env → Env → VState → St → Prop}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env) {gl : List global_id}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ)
    (hI : ExpInstRel m sc (.OP_ExtractValue (dt, e) idxs) i)
    (hF : Equiv.Corr.opOkD5 false gl (.OP_ExtractValue (dt, e) idxs) = true)
    (hx : x ∉ sc.filterMap id) (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hxa : ∀ y, ex = some y → Equiv.Corr.mentionsD y (.OP_ExtractValue (dt, e) idxs) = false)
    (hM : MemF6 μ σ s.mem wild Ad) (hfr : s.mem.frames ≠ [])
    (hP : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_ExtractValue (dt, e) idxs), Equiv.Corr.opdPtrOkD y = true)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_ExtractValue (dt, e) idxs),
      Equiv.Sim.InstrF4Mem.GlobalOpd m y.2)
    (hside : ∀ (v1 r : dvalue) (w : Val),
      Equiv.Sim.OpdF5.atomVal5 l genv (some dt) e = some v1 →
      extract_value dt v1 (idxs.map Vellvm.Semantics.Attributes.denote_int_syntax) = .raise_ret r →
      (wild = false → Equiv.Whole.RelF3.valNoprov w = false) →
      Side μ (Maps.add x r l) (ρ.push w) σ s) :
    CodeSim6A 0 Side cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, .INSTR_Op (.OP_ExtractValue (dt, e) idxs)), md)] [i] wild Ad := by
  have hI0 := hI
  cases hI with
  | @extractValue _ _ _ t a is ht h1 hi =>
  obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
  have ha : Equiv.Corr.tatomD5 gl (dt, e) = true := by
    simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] using hF
  have hp := hP (dt, e) (by simp [Equiv.Corr.opOpdsD])
  have hc1 := hops (a, t) (by simp [LLVM2Lean.IR.Inst.opdTys])
  have hg1 := hgo (dt, e) (by simp [Equiv.Corr.opOpdsD])
  have hxa1 : NotArgv ex e :=
    NotArgv.of_not_mentions fun y hy => by simpa [Equiv.Corr.mentionsD] using hxa y hy
  obtain ⟨v1, x1, hv1, he1, hr1, hl1, hn1, hw1⟩ := opd_sim6 o hE h1 ha hp ht hc1 hL hxa1 hG hg1
  have hsh := hshape
  simp only [LLVM2Lean.IR.Inst.shapeOk, FVM.FrontendKit.req] at hsh
  split at hsh
  case isFalse => cases hsh
  rename_i hsz
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hsz
  obtain ⟨t', htp⟩ := hsz.2
  obtain ⟨dt', hpd, hrt⟩ := Equiv.Sim.InstrF2.pathTy_of_path? is ht htp
  have hrel := Equiv.Ops.extract_agree μ.ι hr1 (Equiv.Corr.idxRel_of_lit hi) hpd
  refine op_finish6 (Side := Side) cfg f fn lb o genv hE hI0 hx hL hM hfr _ _ dt'
    (fun r k st hst hgs => ?_) (fun sl β k => ?_)
    (by simpa [LLVM2Lean.IR.Inst.resultTy, htp] using hrt) hrel
    (Equiv.Sim.InstrF2.NoOom.extractValue _ _) (fun r w hv hw' => ⟨fun p hp' =>
      hl1 p (Equiv.Sim.InstrF3.extract_ptrIn _ _ _ _ hv hp'),
      fun hwf => Equiv.Sim.InstrF3.extractValue_noprov _ _ _ hw' (hn1 hwf),
      fun hwt => OpWildF6.extract_wildPair hr1 (hw1 hwt) (Equiv.Corr.idxRel_of_lit hi) hpd hv hw'⟩)
    (fun r w hv _ addr aid hp' => Equiv.Whole.OpAggF6.opd_leaf6 o hE.toEnvRel h1 ha hp ht hc1 hxa1 hG hg1
      hv1 (Equiv.Sim.InstrF3.extract_ptrIn _ _ _ _ hv hp'))
    (fun r w hv hw' => hside v1 r w hv1 hv
      (fun hwf => Equiv.Sim.InstrF3.extractValue_noprov _ _ _ hw' (hn1 hwf)))
  · rw [Equiv.Sim.InstrF2.denote_exp'_extractvalue, bind_bind]
    refine (Equiv.Sim.OpdF5.VRun_atom5 r _ e _ st v1 (by rw [hst, hgs]; exact hv1)).trans ?_
    exact .refl _
  · simp only [LLVM2Lean.IR.Inst.exec, bind_assoc]
    rw [he1, Equiv.Ops.extractValue_MG]

end Block

/-! ## The instruction facts (`InF6`) -/

section Facts
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX

/-- A private copy of `Equiv.Corr.FactsF6.instrX6_of_mem` (`FactsF6Heads`). -/
private theorem instrX6_of_mem6p {p : Prog} (hp : InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {id : instr_id} {i : instr dtyp} {md}
    (hi : ((id, i), md) ∈ b.blk_code) :
    ∃ ha id0 i0, instrX 6 false (Equiv.Corr.FactsF6.envOf p) ha (id0, i0) = true ∧
      i = tfmap (T := instr) (typ_to_dtyp ((resolve_module_refs p).flatMap type_defs_of))
        (resolve_instr (attribute_groups p) (callee_attrs p) i0) := by
  obtain ⟨d0, hd0, rfl⟩ := Equiv.Corr.FactsF6.lower_def_mem hd
  obtain ⟨rt, -, hbs, -⟩ := Equiv.Corr.FactsF6.defX6_parts (Equiv.Corr.FactsF6.defX6_of_inF6 hp hd0)
  rw [Equiv.Corr.LowerF4.lowerDef_blks, List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  rw [Equiv.Corr.LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  have h := hbs b0 hb0
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at h
  have hx := (h.1.2 _ hm).1
  simp only [Prod.mk.injEq] at he
  exact ⟨_, id0, i0, hx, he.1.2.symm⟩

/-- **The facts of an F6 operation of class `op` that is neither floating-point nor
`getelementptr`** in a block of `lower p`: it is `opOkD5` (`opX 6` of such an operation is
`opX 5`'s: `opF2` at 6 is `opF2` at 5 (`atomX_six`), `opF3` is `getelementptr` only, and `opF6`'s
operations are of class `ptrOp`; then `LowerF5.opX5_ft`). -/
theorem op_facts6p {p : Prog} (hp : InF6 p) {d : Equiv.Corr.VDef}
    (hd : d ∈ (Equiv.Corr.lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {x : raw_id} {op : exp dtyp} {md}
    (hi : ((IId x, INSTR_Op op), md) ∈ b.blk_code) (hcls : cls6 (INSTR_Op op) = .op)
    (hg : ∀ fl dt pe idxs, op ≠ .OP_GetElementPtr fl dt pe idxs) :
    Equiv.Corr.opOkD5 false (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) op = true := by
  obtain ⟨ha, id0, i0, hx, he⟩ := instrX6_of_mem6p hp hd hb hi
  rw [Equiv.Corr.LowerF4.globNamesD_lower]
  generalize (resolve_module_refs p).flatMap type_defs_of = env at *
  cases i0 <;> simp [resolve_instr, tfmap] at he
  rename_i op0
  subst he
  have hop : opX 6 false (Equiv.Corr.FactsF6.envOf p).gl op0 = true := by
    cases id0 with
    | IVoid _ => simp [instrX, instrOk, instrF3] at hx
    | IId _ =>
      simp only [instrX, Bool.or_eq_true] at hx
      rcases hx with (h | h) | h
      · simp only [instrOk] at h; simp [opX, h]
      · simpa using h
      · simp [instrF3] at h
  have h5 : opX 5 false (Equiv.Corr.FactsF6.envOf p).gl op0 = true := by
    simp only [opX, Bool.or_eq_true, Bool.and_eq_true] at hop ⊢
    rcases hop with ((((h | h) | h) | h) | ⟨-, h⟩)
    · exact .inl (.inl (.inl (.inl h)))
    · refine .inl (.inl (.inl (.inr ⟨by decide, ?_⟩))); have h := h.2; revert h
      unfold opF2; split <;> intro h <;>
        simp_all [Equiv.Corr.FactsF6.atomX_six, Equiv.Corr.FactsF6.tatom_six]
    · exfalso; have h := h.2
      cases op0 <;> simp [opF3] at h
      exact hg _ _ _ _ (by rw [ft_exp])
    · refine .inl (.inr ⟨by decide, ?_⟩); have h := h.2; revert h
      unfold opF5; split <;> intro h <;> simp_all [Equiv.Corr.FactsF6.atomX_six]
    · exfalso; revert h hcls
      cases op0 <;> simp [opF6, ft_exp, cls6]
      · rename_i t _ _
        intro hc ht
        cases t <;> simp [ptrTy] at ht
        rw [Equiv.Corr.typ_to_dtyp_Pointer] at hc
        simp at hc
      · rename_i conv _ _ _
        cases conv with
        | CONV_Impure c => simp
        | CONV_Pure c => intro _; cases c <;> rfl
        | _ => intro _; rfl
  have := Equiv.Corr.LowerF5.opX5_ft env _ false op0 h5
  simpa [Equiv.Corr.FactsF6.envOf] using this

/-- **An operation that is not floating-point makes no request** (`F6.opReqs` reads only for
`fadd`…`fdiv` and `fptrunc`/`fpext`). -/
theorem opReqs_nil6p {l : local_env} {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {e : exp dtyp} (h : isFOpD e = false) : Equiv.Whole.F6.opReqs l genv e = [] := by
  unfold Equiv.Whole.F6.opReqs
  split
  · simp [isFOpD] at h
  · rename_i c _ _ _
    cases c <;> simp_all [isFOpD]
  · rfl

end Facts

/-! ## The class helpers -/

/-- **An `op` head `x0 = e` with `Q e`** (the refined classes of the helpers). -/
def OpHead6 (Q : exp dtyp → Prop) (i : Equiv.Whole.RunHypF3.VInstrT) : Prop :=
  cls6 i.1.2 = .op ∧ ∃ e : exp dtyp, i.1.2 = .INSTR_Op e ∧ Q e

/-- `getelementptr`. -/
def IsGep6 (e : exp dtyp) : Prop := ∃ fl dt pe idxs, e = .OP_GetElementPtr fl dt pe idxs
/-- `select` (any fast-math flags; F6's facts give `[]`). -/
def IsSelect6 (e : exp dtyp) : Prop := ∃ fm c e1 e2, e = .OP_Select fm c e1 e2
/-- `extractvalue`. -/
def IsExtract6 (e : exp dtyp) : Prop := ∃ v idxs, e = .OP_ExtractValue v idxs
/-- `insertvalue`. -/
def IsInsert6 (e : exp dtyp) : Prop := ∃ v el idxs, e = .OP_InsertValue v el idxs

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **An integer/pointer-free operation** (`InstrF5.op_sim5` at F6): an `op` head that is not
`getelementptr`, `select`, `extractvalue` or `insertvalue`, and not floating-point (`Rq6 x = []`). -/
theorem op_sim6_ptrFree_rq {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    CodeStep6 p ws m F genv o
      (OpHead6 fun e => ¬ IsGep6 e ∧ ¬ IsSelect6 e ∧ ¬ IsExtract6 e ∧ ¬ IsInsert6 e ∧
        isFOpD e = false) wild Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hP
  obtain ⟨hcls, e, hie, hg, hs, hx', hi', hnf⟩ := hP
  simp only at hie hcls
  subst hie
  have hg' : ∀ fl dt pe idxs, e ≠ .OP_GetElementPtr fl dt pe idxs :=
    fun fl dt pe idxs h => hg ⟨fl, dt, pe, idxs, h⟩
  have hs' : ∀ fm c a b, e ≠ .OP_Select fm c a b := fun fm c a b h => hs ⟨fm, c, a, b, h⟩
  have hx'' : ∀ v idxs, e ≠ .OP_ExtractValue v idxs := fun v idxs h => hx' ⟨v, idxs, h⟩
  have hi'' : ∀ v el idxs, e ≠ .OP_InsertValue v el idxs := fun v el idxs h => hi' ⟨v, el, idxs, h⟩
  cases hI with
  | op hER =>
    rename_i x0
    obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
    have hF := op_facts6p hF6 hdm hbm him hcls hg'
    have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
        Equiv.Corr.instrMentionsD y (.INSTR_Op e) = false := by
      intro y hy
      have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hF6 hdm hy hbm
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
      have := h0.1.2 _ him
      simpa using this
    have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
      (Equiv.Corr.InstRel.op (x := x0) (md := md) hER)
    have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
    have hN : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf (.IId x0)]).filterMap _root_.id).Nodup := by
      refine hN0.sublist ?_
      rw [List.filterMap_append, List.filterMap_append]
      exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
    have hx : x0 ∉ (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap id := by
      rw [List.filterMap_append] at hN
      intro hm
      exact (List.nodup_append.1 hN).2.2 _ hm _ (by simp [Equiv.Corr.slotOf]) rfl
    have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
    have hfr : s.mem.frames ≠ [] := by
      obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
    have hL : LocalsLive6 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ wild := by
      have := Equiv.Whole.AllocaSimGlueF6.localsLive6_of_liveF6' hinv.1; rwa [hst] at this
    cases hIm with
    | op hER' =>
    have hP0 : ∀ y ∈ Equiv.Corr.opOpdsD e, Equiv.Corr.opdPtrOkD y = true := by
      have hp := Equiv.Corr.FactsF6.ptrConstOkD_of_inF6 hF6 hdm
      simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at hp
      intro y hy
      exact (hp vb hbm).1.2 _ him y hy
    have hF4 := opOkD4_of_opOkD5p hER' hF hnf hg' hs' hx'' hi''
    have hf := ptrFree_of_opOkD4p hER' hF4 hg' hs' hx'' hi''
    have hRq : (Equiv.Whole.F6.Rq6 x).length = 0 := by
      have : Equiv.Whole.F6.Rq6 x = Equiv.Whole.F6.opReqs (locals x.st) (globals x.st) e := by
        simp [Equiv.Whole.F6.Rq6, hcode]
      rw [this, opReqs_nil6p hnf]; rfl
    rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]), hRq]
    have hlen : (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size := by
      simpa only [Equiv.Whole.RelF4.maskSc_length] using hE.toEnvRel.1
    letI : Who := Who.main
    refine op_core6 {} cl.f cl.fn lb o genv hE hER' hF4 hx hw hL hMF hfr hP0 hf ?_
    intro v w' hv1 _
    subst hst
    exact StepSideF6.stepSide6_fresh hC hH hb hvb hsc hcodeV (fun t a h => by cases h) hRt hlen
      (Equiv.Bridge.MemMap.Le.refl _) (GlueF6Step.RecKeep6.refl _) rfl
      (fun _ a h => hv1 a (by subst h; exact .base))
      (fun aid ha => by
        obtain ⟨a, hp⟩ := Equiv.Whole.RelF3.ptrIn_of_mem_dvAids ha
        exact (hv1 _ hp).elim)

/-- **`op_sim6_ptrFree` at `Rq6`** (`op_sim6_ptrFree_rq` by `rqStd_rq6`). -/
theorem op_sim6_ptrFree {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o
      (OpHead6 fun e => ¬ IsGep6 e ∧ ¬ IsSelect6 e ∧ ¬ IsExtract6 e ∧ ¬ IsInsert6 e ∧
        isFOpD e = false) wild :=
  op_sim6_ptrFree_rq p ws m F genv o hC hc hF6 hrun Equiv.Whole.F6.rqStd_rq6

/-- **`select` at F6, the block-level wrapper** (`select_core6` under `CodeStep6`'s binders).
The step's side is `StepSideF6.stepSide6_fresh'`: the result's allocation leaves are the picked
arm's (`OpAggF6.stepLeaf_of_atom5`), and if `x0` is a root, `RelF4.rootCode_cases` makes both arms
root locals, so a pointer result is the picked root's slot pair (`llF4_push_copy`) and `RootsF4`
gives its `RootVal`. -/
theorem select_sim6_rq {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    CodeStep6 p ws m F genv o (OpHead6 IsSelect6) wild Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hP
  obtain ⟨hcls, e, hie, fm, ce, ve1, ve2, rfl⟩ := hP
  simp only at hie hcls
  subst hie
  cases hI with
  | op hER =>
    rename_i x0
    obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
    have hF := op_facts6p hF6 hdm hbm him hcls (fun _ _ _ _ h => by cases h)
    have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
        Equiv.Corr.instrMentionsD y (.INSTR_Op (.OP_Select fm ce ve1 ve2)) = false := by
      intro y hy
      have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hF6 hdm hy hbm
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
      have := h0.1.2 _ him
      simpa using this
    have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
      (Equiv.Corr.InstRel.op (x := x0) (md := md) hER)
    have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
    have hN : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf (.IId x0)]).filterMap _root_.id).Nodup := by
      refine hN0.sublist ?_
      rw [List.filterMap_append, List.filterMap_append]
      exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
    have hx : x0 ∉ (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap id := by
      rw [List.filterMap_append] at hN
      intro hm
      exact (List.nodup_append.1 hN).2.2 _ hm _ (by simp [Equiv.Corr.slotOf]) rfl
    have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
    have hfr : s.mem.frames ≠ [] := by
      obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
    have hL : LocalsLive6 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ wild := by
      have := Equiv.Whole.AllocaSimGlueF6.localsLive6_of_liveF6' hinv.1; rwa [hst] at this
    cases hIm with
    | op hER' =>
    obtain ⟨dc, c0⟩ := ce
    obtain ⟨dt, e1⟩ := ve1
    obtain ⟨dt2, e2⟩ := ve2
    have hER2 := hER'
    cases hER2
    have hP0 : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_Select [] (dc, c0) (dt, e1) (dt, e2)),
        Equiv.Corr.opdPtrOkD y = true := by
      have hp := Equiv.Corr.FactsF6.ptrConstOkD_of_inF6 hF6 hdm
      simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at hp
      intro y hy
      exact (hp vb hbm).1.2 _ him y hy
    have hRq : Equiv.Whole.F6.Rq6 x = [] := by
      simp [Equiv.Whole.F6.Rq6, hcode, Equiv.Whole.F6.opReqs]
    rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]), hRq]
    have hxa : ∀ y, Equiv.Corr.argvOf d = some y →
        Equiv.Corr.mentionsD y (.OP_Select [] (dc, c0) (dt, e1) (dt, e2)) = false := by
      intro y hy
      have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hF6 hdm) hy hbm him
      simpa [Equiv.Corr.instrMentionsD] using this
    obtain ⟨hac, ha1, ha2⟩ := select_atoms5 hF
    have hxa1 : ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.mentionsD y e1 = false := by
      intro y hy; have := hxa y hy; simp_all [Equiv.Corr.mentionsD]
    have hxa2 : ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.mentionsD y e2 = false := by
      intro y hy; have := hxa y hy; simp_all [Equiv.Corr.mentionsD]
    have hgo : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_Select [] (dc, c0) (dt, e1) (dt, e2)),
        Equiv.Sim.InstrF4Mem.GlobalOpd m y.2 := by
      intro y hy
      simp only [Equiv.Corr.opOpdsD, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact Equiv.Whole.OpAggF6.globalOpd_of_atomD5 hC hac
      · exact Equiv.Whole.OpAggF6.globalOpd_of_atomD5 hC ha1
      · exact Equiv.Whole.OpAggF6.globalOpd_of_atomD5 hC ha2
    have hlen : (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size := by
      simpa only [Equiv.Whole.RelF4.maskSc_length] using hE.toEnvRel.1
    have hgp := Equiv.Whole.RelF4.globPtrs_of_inv hG x (by rw [hst]; exact hFV.2.1)
    have hgl : globals x.st = genv := by rw [hst]; exact hFV.2.1
    have hNu : (((sc0 ++ Equiv.Corr.codeSlots pre) ++ [some x0]).filterMap _root_.id).Nodup := hN0
    letI : Who := Who.main
    refine select_core6 {} cl.f cl.fn lb o genv hE hER' hF hx hw hL hxa hMF hfr hP0 hGL hgo ?_
    intro v w' _ _ _ ⟨v1, v2, x1, x2, hv1, hv2, hloc1, hloc2, hpick⟩
    subst hst
    refine StepSideF6.stepSide6_fresh' hC hH hb hvb hsc hcodeV (fun t a h => by cases h) hRt hlen
      (Equiv.Bridge.MemMap.Le.refl _) (GlueF6Step.RecKeep6.refl _) rfl ?_ ?_
    · intro hx0 a q hva hq
      have hem : ((Vellvm.Syntax.LLVMAst.instr_id.IId x0,
          Vellvm.Syntax.LLVMAst.instr.INSTR_Op (.OP_Select [] (dc, c0) (dt, e1) (dt, e2))), md) ∈
          vb.blk_code := by rw [hcodeV]; simp
      rcases Equiv.Whole.RelF4.rootCode_cases hH.2.2.2.1 (Equiv.Whole.Scope.vblockOf_mem hvb).1 hem rfl
        hx0 with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, a1, _, b0, he, hr1, hr2⟩
      · cases he
      · cases he
        rcases hpick with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hn
        · obtain ⟨lvl, hs1, hρ1⟩ := hloc1 a1 rfl
          have hs1' := (Equiv.Whole.RelF4.maskSc_getElem? hs1).1
          rw [llF4_push_copy hNu hlen hs1' hρ1] at hq
          have hlv : Equiv.Whole.RelF4.lvF4 (locals x.st) a1 = some a := by
            simp only [Equiv.Whole.RelF4.lvF4]; rw [← atomVal5_local (genv := genv) (t := some dt), hv1, hva]
          exact hRt a1 hr1 a q hlv hq
        · obtain ⟨lvl, hs2, hρ2⟩ := hloc2 b0 rfl
          have hs2' := (Equiv.Whole.RelF4.maskSc_getElem? hs2).1
          rw [llF4_push_copy hNu hlen hs2' hρ2] at hq
          have hlv : Equiv.Whole.RelF4.lvF4 (locals x.st) b0 = some a := by
            simp only [Equiv.Whole.RelF4.lvF4]; rw [← atomVal5_local (genv := genv) (t := some dt), hv2, hva]
          exact hRt b0 hr2 a q hlv hq
        · exact absurd (by rw [hva]; exact .base) (hn a)
    · intro aid ha
      rcases hpick with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hn
      · exact Equiv.Whole.OpAggF6.stepLeaf_of_atom5 hgp ha1 (by rw [hgl]; exact hv1) hxa1 ha
      · exact Equiv.Whole.OpAggF6.stepLeaf_of_atom5 hgp ha2 (by rw [hgl]; exact hv2) hxa2 ha
      · obtain ⟨a, hp⟩ := Equiv.Whole.RelF3.ptrIn_of_mem_dvAids ha
        exact absurd hp (hn _)

/-- **`select_sim6` at `Rq6`** (`select_sim6_rq` by `rqStd_rq6`). -/
theorem select_sim6 {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (OpHead6 IsSelect6) wild :=
  select_sim6_rq p ws m F genv o hC hc hF6 hrun Equiv.Whole.F6.rqStd_rq6

/-- **`extractvalue`** (`InstrF5.extractValue_sim5` at F6; `Rq6 x = []`). -/
theorem extract_sim6_rq {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    CodeStep6 p ws m F genv o (OpHead6 IsExtract6) wild Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hP
  obtain ⟨hcls, e, hie, ve, idxs, rfl⟩ := hP
  simp only at hie hcls
  subst hie
  cases hI with
  | op hER =>
    rename_i x0
    obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
    have hF := op_facts6p hF6 hdm hbm him hcls (fun _ _ _ _ h => by cases h)
    have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
        Equiv.Corr.instrMentionsD y (.INSTR_Op (.OP_ExtractValue ve idxs)) = false := by
      intro y hy
      have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hF6 hdm hy hbm
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
      have := h0.1.2 _ him
      simpa using this
    have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
      (Equiv.Corr.InstRel.op (x := x0) (md := md) hER)
    have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
    have hN : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf (.IId x0)]).filterMap _root_.id).Nodup := by
      refine hN0.sublist ?_
      rw [List.filterMap_append, List.filterMap_append]
      exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
    have hx : x0 ∉ (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap id := by
      rw [List.filterMap_append] at hN
      intro hm
      exact (List.nodup_append.1 hN).2.2 _ hm _ (by simp [Equiv.Corr.slotOf]) rfl
    have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
    have hfr : s.mem.frames ≠ [] := by
      obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
    have hL : LocalsLive6 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ wild := by
      have := Equiv.Whole.AllocaSimGlueF6.localsLive6_of_liveF6' hinv.1; rwa [hst] at this
    cases hIm with
    | op hER' =>
    have hP0 : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_ExtractValue ve idxs), Equiv.Corr.opdPtrOkD y = true := by
      have hp := Equiv.Corr.FactsF6.ptrConstOkD_of_inF6 hF6 hdm
      simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at hp
      intro y hy
      exact (hp vb hbm).1.2 _ him y hy
    have hRq : Equiv.Whole.F6.Rq6 x = [] := by
      simp [Equiv.Whole.F6.Rq6, hcode, Equiv.Whole.F6.opReqs]
    rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]), hRq]
    have hxa : ∀ y, Equiv.Corr.argvOf d = some y →
        Equiv.Corr.mentionsD y (.OP_ExtractValue ve idxs) = false := by
      intro y hy
      have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hF6 hdm) hy hbm him
      simpa [Equiv.Corr.instrMentionsD] using this
    obtain ⟨dt, e1⟩ := ve
    have hF' : Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) (dt, e1) = true := by
      simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] using hF
    have ha1 : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e1 = true := by
      have := hF'; simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at this; exact this.2
    have hxa1 : ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.mentionsD y e1 = false := by
      intro y hy; have := hxa y hy; simp_all [Equiv.Corr.mentionsD]
    have hgo : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_ExtractValue (dt, e1) idxs),
        Equiv.Sim.InstrF4Mem.GlobalOpd m y.2 := by
      intro y hy
      simp only [Equiv.Corr.opOpdsD, List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact Equiv.Whole.OpAggF6.globalOpd_of_atomD5 hC ha1
    have hlen : (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size := by
      simpa only [Equiv.Whole.RelF4.maskSc_length] using hE.toEnvRel.1
    have hgp := Equiv.Whole.RelF4.globPtrs_of_inv hG x (by rw [hst]; exact hFV.2.1)
    have hgl : globals x.st = genv := by rw [hst]; exact hFV.2.1
    letI : Who := Who.main
    refine extractValue_core6 {} cl.f cl.fn lb o genv hE hER' hF hx hw hL hxa hMF hfr hP0 hGL hgo ?_
    intro v1 r w' hv1 hr _
    subst hst
    exact StepSideF6.stepSide6_fresh hC hH hb hvb hsc hcodeV (fun t a h => by cases h) hRt hlen
      (Equiv.Bridge.MemMap.Le.refl _) (GlueF6Step.RecKeep6.refl _) rfl
      (fun h => absurd h (StepSideF6.notRoot_of_code hH hvb hcodeV
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)))
      (fun aid ha => by
        obtain ⟨a, hp⟩ := Equiv.Whole.RelF3.ptrIn_of_mem_dvAids ha
        exact Equiv.Whole.OpAggF6.stepLeaf_of_atom5 hgp ha1 (by rw [hgl]; exact hv1) hxa1
          (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs rfl
            (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn
              (Equiv.Sim.InstrF3.extract_ptrIn _ _ _ _ hr hp))))

/-- **`extract_sim6` at `Rq6`** (`extract_sim6_rq` by `rqStd_rq6`). -/
theorem extract_sim6 {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (OpHead6 IsExtract6) wild :=
  extract_sim6_rq p ws m F genv o hC hc hF6 hrun Equiv.Whole.F6.rqStd_rq6

/-- **`insertvalue`** (`InstrF5.insertValue_sim5` at F6; `Rq6 x = []`). -/
theorem insert_sim6_rq {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop} (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.VPos → Prop} :
    CodeStep6 p ws m F genv o (OpHead6 IsInsert6) wild Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hP
  obtain ⟨hcls, e, hie, ve, el, idxs, rfl⟩ := hP
  simp only at hie hcls
  subst hie
  cases hI with
  | op hER =>
    rename_i x0
    obtain ⟨hdm, hbm, him⟩ := Equiv.Whole.WalkSideF3.mem_walk3 hH hvb hcodeV
    have hF := op_facts6p hF6 hdm hbm him hcls (fun _ _ _ _ h => by cases h)
    have hnm : ∀ y ∈ Equiv.Corr.deadF4 (Equiv.Corr.lower p) d,
        Equiv.Corr.instrMentionsD y (.INSTR_Op (.OP_InsertValue ve el idxs)) = false := by
      intro y hy
      have h0 := Equiv.Corr.FactsF6.noDead_of_inF6 hF6 hdm hy hbm
      simp only [Equiv.Corr.blockMentionsD, Bool.or_eq_false_iff, List.any_eq_false] at h0
      have := h0.1.2 _ him
      simpa using this
    have hIm := Equiv.Whole.RelF4.instRel_mask hnm (fun _ _ h => by cases h)
      (Equiv.Corr.InstRel.op (x := x0) (md := md) hER)
    have hN0 := Equiv.Whole.WalkSideF3.nodup_walk3 hC hH hsc hcodeV
    have hN : ((Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre) ++ [Equiv.Corr.slotOf (.IId x0)]).filterMap _root_.id).Nodup := by
      refine hN0.sublist ?_
      rw [List.filterMap_append, List.filterMap_append]
      exact (Equiv.Whole.RelF4.filterMap_mask_sublist _ _).append (List.Sublist.refl _)
    have hx : x0 ∉ (Equiv.Whole.RelF4.maskSc (Equiv.Corr.deadF4 (Equiv.Corr.lower p) d)
        (sc0 ++ Equiv.Corr.codeSlots pre)).filterMap id := by
      rw [List.filterMap_append] at hN
      intro hm
      exact (List.nodup_append.1 hN).2.2 _ hm _ (by simp [Equiv.Corr.slotOf]) rfl
    have hw := Equiv.Whole.WalkSideF3.wf_walk3 hC hH.1 hb hins
    have hfr : s.mem.frames ≠ [] := by
      obtain ⟨fr, hfr⟩ := hFL.1; rw [hfr]; exact List.cons_ne_nil _ _
    have hL : LocalsLive6 μ s.mem (Equiv.Corr.argvOf d) (locals st) ρ wild := by
      have := Equiv.Whole.AllocaSimGlueF6.localsLive6_of_liveF6' hinv.1; rwa [hst] at this
    cases hIm with
    | op hER' =>
    have hP0 : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_InsertValue ve el idxs), Equiv.Corr.opdPtrOkD y = true := by
      have hp := Equiv.Corr.FactsF6.ptrConstOkD_of_inF6 hF6 hdm
      simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at hp
      intro y hy
      exact (hp vb hbm).1.2 _ him y hy
    have hRq : Equiv.Whole.F6.Rq6 x = [] := by
      simp [Equiv.Whole.F6.Rq6, hcode, Equiv.Whole.F6.opReqs]
    rw [hRqN x (by unfold Equiv.Whole.GlueF4.headMalloc; rw [hcode]), hRq]
    have hxa : ∀ y, Equiv.Corr.argvOf d = some y →
        Equiv.Corr.mentionsD y (.OP_InsertValue ve el idxs) = false := by
      intro y hy
      have := Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.FactsF6.argvUnusedD_of_inF6 hF6 hdm) hy hbm him
      simpa [Equiv.Corr.instrMentionsD] using this
    obtain ⟨dt, e1⟩ := ve
    obtain ⟨det, e2⟩ := el
    have hF' : Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) (dt, e1) = true ∧
        Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) (det, e2) = true := by
      simpa [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] using hF
    have ha1 : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e1 = true := by
      have := hF'.1; simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at this; exact this.2
    have ha2 : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) e2 = true := by
      have := hF'.2; simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at this; exact this.2
    have hxa1 : ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.mentionsD y e1 = false := by
      intro y hy; have := hxa y hy; simp_all [Equiv.Corr.mentionsD]
    have hxa2 : ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.mentionsD y e2 = false := by
      intro y hy; have := hxa y hy; simp_all [Equiv.Corr.mentionsD]
    have hgo : ∀ y ∈ Equiv.Corr.opOpdsD (.OP_InsertValue (dt, e1) (det, e2) idxs),
        Equiv.Sim.InstrF4Mem.GlobalOpd m y.2 := by
      intro y hy
      simp only [Equiv.Corr.opOpdsD, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact Equiv.Whole.OpAggF6.globalOpd_of_atomD5 hC ha1
      · exact Equiv.Whole.OpAggF6.globalOpd_of_atomD5 hC ha2
    have hlen : (sc0 ++ Equiv.Corr.codeSlots pre).length = ρ.size := by
      simpa only [Equiv.Whole.RelF4.maskSc_length] using hE.toEnvRel.1
    have hgp := Equiv.Whole.RelF4.globPtrs_of_inv hG x (by rw [hst]; exact hFV.2.1)
    have hgl : globals x.st = genv := by rw [hst]; exact hFV.2.1
    letI : Who := Who.main
    refine insertValue_core6 {} cl.f cl.fn lb o genv hE hER' hF hx hw hL hxa hMF hfr hP0 hGL hgo ?_
    intro v1 v2 r w' hv1 hv2 hr _
    subst hst
    exact StepSideF6.stepSide6_fresh hC hH hb hvb hsc hcodeV (fun t a h => by cases h) hRt hlen
      (Equiv.Bridge.MemMap.Le.refl _) (GlueF6Step.RecKeep6.refl _) rfl
      (fun h => absurd h (StepSideF6.notRoot_of_code hH hvb hcodeV
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)))
      (fun aid ha => by
        obtain ⟨a, hp⟩ := Equiv.Whole.RelF3.ptrIn_of_mem_dvAids ha
        rcases Equiv.Sim.InstrF3.insert_ptrIn _ _ _ _ _ hr hp with hp1 | hp2
        · exact Equiv.Whole.OpAggF6.stepLeaf_of_atom5 hgp ha1 (by rw [hgl]; exact hv1) hxa1
            (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs rfl
              (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hp1))
        · exact Equiv.Whole.OpAggF6.stepLeaf_of_atom5 hgp ha2 (by rw [hgl]; exact hv2) hxa2
            (Equiv.Whole.LiveBridgeF3.mem_dvAids_of_mem_dvPtrs rfl
              (Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hp2)))

/-- **`insert_sim6` at `Rq6`** (`insert_sim6_rq` by `rqStd_rq6`). -/
theorem insert_sim6 {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (OpHead6 IsInsert6) wild :=
  insert_sim6_rq p ws m F genv o hC hc hF6 hrun Equiv.Whole.F6.rqStd_rq6

/-- **A floating-point operation** (`InstrF5.fop_sim5` at F6): the count is
`(Rq6 x).length = (opReqs (locals x.st) (globals x.st) e).length`, answered by `OracleFrom6`
(needs the `InstrF5Op.reqF` ↔ `F6.opReqs` bridge). -/
theorem fop_sim6 {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (OpHead6 fun e => isFOpD e = true) wild :=
  FopSimF6.fop_sim6 p ws m F genv o hC hc hF6 hrun

/-- **`getelementptr`** (`InstrF5`'s gep case at F6):
`GepSimF6.gep_sim6'`, whose class is `OpHead6 IsGep6` written out. -/
theorem gep_sim6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (OpHead6 IsGep6) :=
  Equiv.Whole.GepSimF6.gep_sim6' p ws m F genv o hC hc hF6 hrun

/-- **`alloca`** (`InstrF5`'s alloca case at F6, the placement read from the oracle, `Rq6`'s
`.place`). Proved in `AllocaSimGlueF6.alloca_sim6'`, from
`AllocaSimF6.alloca_core6` and `AllocaF6.memF6_alloca`, modulo the named premise
`AllocaSimGlueF6.provGe2_reach6`. -/
theorem alloca_sim6 (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o
      (fun i => cls6 i.1.2 = .alloca) :=
  AllocaSimGlueF6.alloca_sim6' p ws m F genv o hC hc hF6 hrun

/-! ## The dispatch -/

/-- An `op`-class head is an `INSTR_Op`. -/
theorem op_of_cls6 {ins : instr dtyp} (h : cls6 ins = .op) : ∃ e, ins = .INSTR_Op e := by
  cases ins <;> simp [cls6] at h ⊢

/-- **The op dispatch at any `wild`, `Rq`, `Ad` and `Bx`, from a gep arm**:
dispatch on the op head (gep,
select, extractvalue, insertvalue, then floating-point or not); the gep arm is the premise `hGep`.
The other arms are the `_rq` helpers at `RunHypF6X Adm`, which read `hB : ¬ Bx x` only through
`CodeStep6`'s binders. `opSim6_of_gep` is it at `Rq6`, `AddrAgreeNoArgv` and `Bad6`. -/
theorem opSim6_of_gep_rq {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hF6 : Equiv.Fragment.InF6 p) {Adm : Prop}
    (hrun : Equiv.Whole.F6.RunHypF6X Adm p)
    {Rq : Equiv.Whole.RunHypF3.VPos → List Equiv.Whole.F6.Req6} (hRqN : Equiv.Whole.F6.RqStd Rq)
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : Equiv.Whole.RunHypF3.VPos → Prop}
    (hGep : CodeStep6 p ws m F genv o (OpHead6 IsGep6) wild Rq Ad Bx) :
    CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .op) wild Rq Ad Bx := by
  intro μ x w d cv cl hH hS hG hGLog hLib hR hB lb b vb sc0 pre c isp isr st ρ s id ins md iL
    hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG hMIL hCG hUO hT hst hcode hnc hli hP
  obtain ⟨e, he⟩ := op_of_cls6 hP
  by_cases hg : IsGep6 e
  · exact (hGep hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG
      hMIL hCG hUO hT hst hcode hnc hli
      ⟨hP, e, he, hg⟩)
  by_cases hs : IsSelect6 e
  · exact ((select_sim6_rq p ws m F genv o hC hc hF6 hrun hRqN (Ad := Ad) (Bx := Bx)) hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG
      hMIL hCG hUO hT hst hcode hnc hli
      ⟨hP, e, he, hs⟩)
  by_cases hx : IsExtract6 e
  · exact ((extract_sim6_rq p ws m F genv o hC hc hF6 hrun hRqN (Ad := Ad) (Bx := Bx)) hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG
      hMIL hCG hUO hT hst hcode hnc hli
      ⟨hP, e, he, hx⟩)
  by_cases hi : IsInsert6 e
  · exact ((insert_sim6_rq p ws m F genv o hC hc hF6 hrun hRqN (Ad := Ad) (Bx := Bx)) hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG
      hMIL hCG hUO hT hst hcode hnc hli
      ⟨hP, e, he, hi⟩)
  cases hf : isFOpD e
  · exact ((op_sim6_ptrFree_rq p ws m F genv o hC hc hF6 hrun hRqN (Ad := Ad) (Bx := Bx)) hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG
      hMIL hCG hUO hT hst hcode hnc hli
      ⟨hP, e, he, hg, hs, hx, hi, hf⟩)
  · exact ((FopSimF6.fop_sim6_rq p ws m F genv o hC hc hF6 hrun hRqN (Ad := Ad) (Bx := Bx)) hH hS hG hGLog hLib hR hB hb hvb hsc hcodeV hins hI hE hFV hFL hMF hGL hAd hPd hinv hRt hAc hLG
      hMIL hCG hUO hT hst hcode hnc hli
      ⟨hP, e, he, hf⟩)

/-- **The op dispatch at any `wild`, from a gep arm**: `opSim6_of_gep_rq`
at `Rq6`, `AddrAgreeNoArgv` and `Bad6`. `opSim6'` is it at `wild := false` with `gep_sim6`;
`OpStepWildF6.opSim6W` at `wild := true` with G5's `GepSimW6`. -/
theorem opSim6_of_gep {wild : Bool} (hC : CorrWith ws (Equiv.Corr.lower p) m)
    (hc : Equiv.Corr.CorrP p m) (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hGep : CodeStep6 p ws m F genv o (OpHead6 IsGep6) wild) :
    CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .op) wild :=
  opSim6_of_gep_rq p ws m F genv o hC hc hF6 hrun Equiv.Whole.F6.rqStd_rq6 hGep

/-- **`WalkOkF6.opSim6` from the helpers**: `opSim6_of_gep` at `wild := false` with `gep_sim6`. -/
theorem opSim6' (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .op) :=
  opSim6_of_gep p ws m F genv o hC hc hF6 hrun (gep_sim6 p ws m F genv o hC hc hF6 hrun)

/-- **`WalkOkF6.allocaSim6` is `alloca_sim6`.** -/
theorem allocaSim6' (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p) :
    CodeStep6 p ws m F genv o (fun i => cls6 i.1.2 = .alloca) :=
  alloca_sim6 p ws m F genv o hC hc hF6 hrun

/-- **`OpStep6` from the helpers.** -/
theorem opStep6' (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o) :
    OpStep6 p ws m F genv o :=
  walkStep6On_of_sim p ws m F genv o hC hc hF6 hrun hMPS hSBR (fun _ h => libIntr_none_of_cls h (by decide))
    (opSim6' p ws m F genv o hC hc hF6 hrun)

/-- **`AllocaStep6` from `alloca_sim6`.** -/
theorem allocaStep6' (hC : CorrWith ws (Equiv.Corr.lower p) m) (hc : Equiv.Corr.CorrP p m)
    (hF6 : Equiv.Fragment.InF6 p) (hrun : Equiv.Whole.F6.RunHypF6 p)
    (hMPS : Equiv.Whole.MemPtrsCodeF6.MemPtrsCode6 p F)
    (hSBR : Equiv.Whole.MemPtrsCodeF6.StoreNoBVR6 p ws m F genv o) :
    AllocaStep6 p ws m F genv o :=
  walkStep6On_of_sim p ws m F genv o hC hc hF6 hrun hMPS hSBR (fun _ h => libIntr_none_of_cls h (by decide))
    (allocaSim6' p ws m F genv o hC hc hF6 hrun)

end Steps

end Equiv.Whole.OpSimF6
