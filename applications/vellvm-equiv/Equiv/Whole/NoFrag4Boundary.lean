import Equiv.Whole.NoFrag4Call
import Equiv.Sim.TermF4Edge
import Equiv.Sim.CallF4
import Equiv.Sim.InstrF2
import Equiv.Whole.RelF3Lock
import Equiv.Whole.LiveBridgeF3

/-!
# `NoFrag4` at a call site and at `@main(i32, ptr)`'s entry

`NoFrag4Call.noFrag4_callSt` gives the callee's `NoFrag4` (`RelF4.R_F4_callee_entry`'s `hNF`) from
the caller's `NoFrag4` and one premise per argument (`ArgBlockOk` of every allocation an argument
points into). This file discharges that premise at an F4 call site, from the facts `call_step4_def`
has about its arguments (those `CallF4.args_sim4` reads), and states `@main(i32, ptr)`'s entry at
`mainPosArgc` (the `NoFrag4` part of `lock_main_argc_F4`'s entry).

* `argBlockOk_of_opd`: one argument `(dt, e)` of `callOkD4` (`tatomD4`, `opdPtrOkD`), not `argv`
  (`NotArgv`; F4's `argvUnused`), read by `atomVal4`. Its pointer leaves point into blocks without
  fragment bytes:
  * a local `%y` (`ex ≠ some y`): `NoFrag4`'s locals clause (`argBlockOk_of_local`);
  * a `ptr` constant (`null`, `@g`, `undef`/`poison`, `zeroinitializer`): `InstrF4Mem.addr_opd4`'s
    three cases; only `@g` has an allocation, a global's block (`NoFrag4`'s globals clause);
  * any other constant is pointer-free (`ptrFreeD`, `noPtrLeafD`): an F2 constant (`const_sim2`)
    with no pointer leaf (`RelF3.plain_of_tyD2`), so the premise is vacuous.
* `argsBlockOk_of_args`/`noFrag4_callEntry4`: the same over `ArgsRel` and `callArgs args dvs`, in
  `args_sim4`'s premise forms; `noFrag4_callEntry4` is `R_F4_callee_entry`'s `hNF` at
  `x.st = callSt st1 dfg (callArgs args dvs)`.
* `noFrag4_mainPosArgc`: `noFrag4_main_argc` at `GlueF3.mainPosArgc`, `lock_main_argc_F4`'s entry
  position. It needs `@main`'s name (`hn`), which `lock_main_argc_F4` does not take yet (it is
  `entry_of_F4`'s, available in `equiv_F4`).

Instances and mutations (rule 6): `NoFrag4BoundaryExamples`.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Handlers.Local
open Equiv.Sim.InstrF3 (PtrIn NotArgv)
open Equiv.Sim.InstrF4Mem (NoFrag4 GlobalOpd AddrCase4)
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomVal4)
open Equiv.Sim.Instr (EnvRel)
open Equiv.Bridge (MemMap TyRel)
open Equiv.Corr (VDef)
open Equiv.Sim.VInstr (callSt locals)
open LLVM2Lean FVM
open LLVM2Lean.IR (St Who Module Ctx Env Opd)
set_option autoImplicit false

namespace Equiv.Whole.NoFrag4Boundary

open Equiv.Whole.NoFrag4Call (ArgBlockOk argBlockOk_of_local noFrag4_callSt noFrag4_main_argc)

open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite in
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- A local's value under `atomVal4`. -/
theorem atomVal4_local (l : local_env) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (t : Option dtyp) (y : local_id) :
    atomVal4 l genv t (.EXP_Ident (.ID_Local y)) = Maps.lookup y l := by
  cases t <;> rfl

/-- **One argument of an F4 call points only into fragment-free blocks.** The argument `(dt, e)`
passes `callOkD4`'s `tatomD4 gl` and `opdPtrOkD`, is not `argv` (`hxa`), and is related to
LLVM2Lean's operand `p` of type `t`; its value `dv` is `atomVal4`'s. Every allocation `aid` that
`dv` points into is `ArgBlockOk` at the caller's state `s`. -/
theorem argBlockOk_of_opd {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {ex : Option local_id}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hN : NoFrag4 μ s ex l)
    {dt : dtyp} {e : exp dtyp} {t : LLVM2Lean.IR.Ty} {p : Opd}
    (hty : TyRel dt t) (hO : Equiv.Corr.OpdRel m sc dt e p)
    (hF : Equiv.Corr.tatomD4 gl (dt, e) = true) (hpo : Equiv.Corr.opdPtrOkD (dt, e) = true)
    (hgo : GlobalOpd m e) (hxa : NotArgv ex e) (hc : Opd.check m Γ p t = .ok ())
    {dv : dvalue} (hv : atomVal4 l genv (some dt) e = some dv) :
    ∀ addr aid, PtrIn (addr, some [aid]) dv → ArgBlockOk μ s aid := by
  intro addr aid hp
  cases hO with
  | loc hx =>
    rename_i y lvl
    rw [atomVal4_local] at hv
    exact argBlockOk_of_local hN hv (fun h => hxa y h rfl) hp
  | const hK =>
    rename_i c
    by_cases hpt : dt = .DTYPE_Base .DTYPE_Pointer
    · subst hpt
      cases hty
      letI : Who := Who.main
      have hO : Equiv.Corr.OpdRel m sc (.DTYPE_Base .DTYPE_Pointer) e (.const c) := .const hK
      have ha4 : Equiv.Sim.LocalsLive4.atomD4 e = true := by
        cases hK <;> simp [Equiv.Sim.LocalsLive4.atomD4, Equiv.Sim.LocalsLive4.isGlobalD,
          Equiv.Corr.atomD3, Equiv.Corr.atomD]
      obtain ⟨a, w, ha, -, hcase, hnf⟩ :=
        Equiv.Sim.InstrF4Mem.addr_opd4 ⟨fun _ => 0, fun _ => 0⟩ hE hO ha4 hL hxa hG hgo hc
      rw [hv] at ha; cases ha
      rcases hcase with ⟨rfl, -⟩ | ⟨a0, rfl, -⟩ | ⟨a0, aid0, b0, base0, rfl, hb0, -, -⟩
      · cases hp
      · cases Equiv.Sim.InstrF3.ptrIn_vptr hp
      · exact fun b base hb o q j as hf => hnf addr aid b base
          (congrArg Equiv.Ops.vptr (Equiv.Sim.InstrF3.ptrIn_vptr hp)).symm hb hN o q j as hf
    · exfalso
      simp only [Equiv.Corr.tatomD4, Bool.and_eq_true] at hF
      simp only [Equiv.Corr.opdPtrOkD, Bool.or_eq_true, Bool.and_eq_true] at hpo
      rcases hpo with (hpd | hloc) | ⟨hpf, hnl⟩
      · apply hpt; revert hpd; cases dt <;> simp [Equiv.Corr.ptrD]
      · cases hK <;> simp [Equiv.Corr.isLocalD] at hloc
      · have h3 := Equiv.Sim.TermF4Edge.atomD3_of_noPtrLeaf4 gl e hF.2 hnl
        have h2 := Equiv.Corr.atomD2_of_noPtrLeaf e h3 hnl
        have ht2 := Equiv.Corr.tyD2_of_ptrFree dt hF.1 hpf
        letI : Who := Who.main
        obtain ⟨dv', w, h1, -, hrel⟩ := Equiv.Sim.InstrF2.const_sim2 (H := LLVM2Lean.IR.Mem)
          (ι := μ.ι) (l := l) hK h2 ht2
        have hng : Equiv.Sim.LocalsLive4.isGlobalD e = false := by
          revert hnl; cases e <;> simp [Equiv.Sim.LocalsLive4.isGlobalD]
          rename_i i; cases i <;> simp [Equiv.Corr.noPtrLeafD]
        have hnn : e ≠ .EXP_Null := by rintro rfl; simp [Equiv.Corr.noPtrLeafD] at hnl
        rw [Equiv.Sim.CallF4.atomVal4_of_not_global _ _ _ hng,
          Equiv.Sim.CallF3.atomVal3_ne_null _ _ _ hnn, h1] at hv
        cases hv
        have hnil := (Equiv.Whole.RelF3.plain_of_tyD2 hrel ht2).1
        have hm := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hp
        rw [hnil] at hm; cases hm

/-- **The arguments of an F4 call point only into fragment-free blocks**: `argBlockOk_of_opd` at
every argument of `callArgs args dvs`, with `CallF4.args_sim4`'s premises (`ArgsRel`, the
arguments' `tatomD4`/`opdPtrOkD`, `GlobalOpd`, `NotArgv` and LLVM2Lean's operand checks) and
`dvs` the arguments' `atomVal4` values. -/
theorem argsBlockOk_of_args {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {ex : Option local_id}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hN : NoFrag4 μ s ex l) :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg} {dvs : List dvalue},
    Equiv.Corr.ArgsRel m sc cps args as →
    args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && Equiv.Corr.opdPtrOkD p.1) = true →
    (∀ p ∈ args, GlobalOpd m p.1.2) →
    (∀ p ∈ args, NotArgv ex p.1.2) →
    (∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ()) →
    args.mapM (fun p => atomVal4 l genv (some p.1.1) p.1.2) = some dvs →
    ∀ a ∈ Equiv.Sim.Call.callArgs args dvs, ∀ addr aid, PtrIn (addr, some [aid]) a.2 →
      ArgBlockOk μ s aid
  | _, _, _, dvs, .nil, _, _, _, _, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm; simp [Equiv.Sim.Call.callArgs]
  | _, _, _, dvs, @Equiv.Corr.ArgsRel.cons _ _ _ dt e pas a rest as _ _ hty ho hr, hF, hgo, hxa,
      hc, hm => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨⟨hd, hk⟩, hF'⟩ := hF
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨dv, hv, dvs', hvs, rfl⟩ := hm
    have ih := argsBlockOk_of_args hE hL hG hN hr (by simpa using hF')
      (fun p h => hgo p (List.mem_cons_of_mem _ h)) (fun p h => hxa p (List.mem_cons_of_mem _ h))
      (fun a' h => hc a' (by simp [h])) hvs
    intro x hx
    simp only [Equiv.Sim.Call.callArgs, List.map_cons, List.zip_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact argBlockOk_of_opd hE hL hG hN hty ho hd hk (hgo _ List.mem_cons_self)
        (hxa _ List.mem_cons_self) (hc a (by simp)) hv
    · exact ih x hx

/-- **The callee's `NoFrag4` at an F4 call site** (`R_F4_callee_entry`'s `hNF`, the caller's
obligation in `call_step4_def`): from the caller's `NoFrag4`, `LocalsLive4` and `GlobalsLive4` at
its state `s`, and `CallF4.args_sim4`'s premises on the arguments. -/
theorem noFrag4_callEntry4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {s : St} {ex : Option local_id}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} {gl : List global_id}
    (hE : EnvRel μ.ι sc Γ l ρ) (hL : LocalsLive4 μ s.mem ex l ρ) (hG : GlobalsLive4 μ m genv s)
    (hN : NoFrag4 μ s ex l)
    {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {as : List LLVM2Lean.IR.Arg} {dvs : List dvalue}
    (hA : Equiv.Corr.ArgsRel m sc cps args as)
    (hF : args.all (fun p => Equiv.Corr.tatomD4 gl p.1 && Equiv.Corr.opdPtrOkD p.1) = true)
    (hgo : ∀ p ∈ args, GlobalOpd m p.1.2) (hxa : ∀ p ∈ args, NotArgv ex p.1.2)
    (hc : ∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ())
    (hm : args.mapM (fun p => atomVal4 l genv (some p.1.1) p.1.2) = some dvs)
    (st1 : Vellvm.Semantics.InterpretationStack.FusedS) (dfg : VDef) :
    NoFrag4 μ s (Equiv.Corr.argvOf dfg) (locals (callSt st1 dfg (Equiv.Sim.Call.callArgs args dvs))) :=
  noFrag4_callSt hN st1 dfg _ (argsBlockOk_of_args hE hL hG hN hA hF hgo hxa hc hm)

/-- **`NoFrag4` at `@main(i32, ptr)`'s entry position** (`lock_main_argc_F4`'s `R_F4_callee_entry`,
`x = mainPosArgc df b0 s0 pv`): `noFrag4_main_argc` from the glue's `NoFragG`. -/
theorem noFrag4_mainPosArgc {μ : MemMap} {s1 : St} (hG : GlueF4.NoFragG s1) (df : VDef)
    (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hlen : (df_args df).length = 2) (b0 : block dtyp)
    (s0 : Vellvm.Semantics.InterpretationStack.FusedS) (pv : Vellvm.Semantics.Interfaces.Pointer.ptr) :
    NoFrag4 μ s1 (Equiv.Corr.argvOf df) (locals (GlueF3.mainPosArgc df b0 s0 pv).st) :=
  noFrag4_main_argc hG df hn hlen pv s0

end Equiv.Whole.NoFrag4Boundary
