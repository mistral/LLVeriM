import Equiv.Whole.RelF4Lock

/-!
# The F4 lock for a call of `f` with scalar arguments

`RelF4.lock_main_argc_F4` gives the lock (`R_F4` closed under `StepF4`, entered at `@main`'s entry)
for `i32 main(i32, ptr)`. This file gives the same lock for a call of any defined `f` whose
parameters are all integers (`FnF4.ScalarCall`'s first clause), called at return type `dt` with
Vellvm arguments `a` and LLVM2Lean arguments `vs` related at the entry map `μ0`
(`ArgsRel μ0.ι a fn.ty.params vs`, `FnF4.ArgsRelEntry`'s conclusion). The entry is
`R_F4_callee_entry` at `callPos` (`mainPosArgc` with `a` for `mainArgs pv`: the callee's entry
block, an empty log, `callSt`), and the step is `blockLockF4_of_sim`.

With scalar arguments, no argument carries a pointer (`scalar_arg`), so the argument clauses of
`R_F4_callee_entry` (`ArgsLiveF4`, `ArgvOnly4`, `LocalsInLogG`, the locals' half of `NoFrag4`) are
vacuous, whatever `argvOf df` is. The memory premises are `lock_main_argc_F4`'s, at the state
before the callee's frame push.
-/

namespace Equiv.Whole.FnF4Lock

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FnWit InF4D InF4L)
open Equiv.Ops (MemF3)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.GlueF4 (StepF4 GlobalsInv LibTable)
open Equiv.Whole.RunHypF3 (VPos)
open Equiv.Whole.GlueF3 (PadG)
open Equiv.Whole.RelEntry (ArgsRel)
open Equiv.Whole.RelF4

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- The callee's entry position for a call of `df` with arguments `a` from `s0`: the entry block
after `Run_function_va`'s (empty) varargs allocation, no caller, an empty alloca log
(`GlueF3.mainPosArgc` with `a` for `mainArgs pv`). -/
def callPos (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS)
    (a : List (dtyp × dvalue)) : VPos :=
  ⟨Equiv.Whole.RunHypF3.entryFrm df b0 (some (callVa s0)), [], callSt s0 df a, fun _ => none⟩

/-- `mainPosArgc` is `callPos` at `mainArgs pv`. -/
theorem mainPosArgc_eq (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS) (pv : ptr) :
    Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv = callPos df b0 s0 (Equiv.Sim.VInstr.mainArgs pv) := rfl

/-- **A scalar argument carries no pointer**: at an integer parameter type, a related Vellvm value
has no pointer leaf and no allocation id, and the LLVM2Lean value has no provenance-less pointer. -/
theorem scalar_arg {ι : PtrMap} {dt : dtyp} {w : Nat} {v : dvalue} {u : Val}
    (ht : TyRel dt (.int w)) (hv : ValRel ι dt v u) :
    RelF3.dvPtrs v = [] ∧ RelF3.dvAids v = [] ∧ RelF3.valNoprov u = false := by
  cases ht with
  | int sz =>
    cases hv with
    | int _ x => exact ⟨rfl, rfl, rfl⟩
    | poison _ t h =>
      simp only [Equiv.Bridge.toTy?, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl⟩

/-- `scalar_arg` over a related argument list at integer parameter types. -/
theorem scalar_args {ι : PtrMap} {a : List (dtyp × dvalue)} {tys : List Ty} {vs : List Val}
    (hA : ArgsRel ι a tys vs) (hs : ∀ t ∈ tys, ∃ w, t = .int w) :
    (∀ x ∈ a, RelF3.dvPtrs x.2 = [] ∧ RelF3.dvAids x.2 = []) ∧ ∀ u ∈ vs, RelF3.valNoprov u = false := by
  obtain ⟨h1, h2, h3⟩ := hA
  refine ⟨fun x hx => ?_, fun u hu => ?_⟩
  · obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
    have hjt : j < tys.length := by omega
    have hjv : j < vs.length := by omega
    obtain ⟨w, hw⟩ := hs _ (List.getElem_mem hjt)
    have := h3 j x tys[j] vs[j] (by rw [List.getElem?_eq_getElem hj, hjx])
      (List.getElem?_eq_getElem hjt) (List.getElem?_eq_getElem hjv)
    rw [hw] at this
    obtain ⟨p1, p2, -⟩ := scalar_arg this.1 this.2
    exact ⟨p1, p2⟩
  · obtain ⟨j, hj, hju⟩ := List.getElem_of_mem hu
    have hja : j < a.length := by omega
    have hjt : j < tys.length := by omega
    obtain ⟨w, hw⟩ := hs _ (List.getElem_mem hjt)
    have := h3 j a[j] tys[j] u (List.getElem?_eq_getElem hja) (List.getElem?_eq_getElem hjt)
      (by rw [List.getElem?_eq_getElem hj, hju])
    rw [hw] at this
    exact (scalar_arg this.1 this.2).2.2

/-- No local of the callee's entry frame carries an allocation id, when no argument does. -/
theorem lookup_callPos_noAid {df : definition dtyp (cfg dtyp)} {b0 : block dtyp} {s0 : FusedS}
    {a : List (dtyp × dvalue)} (hS : ∀ x ∈ a, RelF3.dvPtrs x.2 = [] ∧ RelF3.dvAids x.2 = [])
    {i : raw_id} {v : dvalue} (hv : Maps.lookup i (locals (callPos df b0 s0 a).st) = some v) :
    RelF3.dvPtrs v = [] ∧ RelF3.dvAids v = [] := by
  obtain ⟨x, hx, rfl⟩ := RelF3.lookup_argFrame df a i v hv
  exact hS x hx

/-- **The lock for a call of `f` with scalar arguments, F4**: `lock_main_argc_F4` for
any defined `f` whose parameters are integers, at return type `dt` (related to `fn.ty.ret`) and
arguments related at the entry map `μ0`. The memory premises are `lock_main_argc_F4`'s less the
`argv` ones. -/
theorem lock_call_F4 (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4L m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hsc : ∀ t ∈ fn.ty.params, ∃ w, t = .int w)
    (dt : dtyp) (hdt : TyRel dt fn.ty.ret) (a : List (dtyp × dvalue)) (vs : List Val) :
    ∀ (o : Orc) (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (s0 : FusedS)
      (s1 : St) (μ0 : MemMap),
      ArgsRel μ0.ι a fn.ty.params vs →
      FunTable q F s0.2.2 →
      s1.active = [] → s1.acts = [] →
      MemF3 μ0 s0.1 s1.mem →
      s1.accessFree = true →
      Equiv.Ops.MemInvInitMain.NoStack s1.mem → Equiv.Ops.NoHeap s1.mem → PadG μ0 s1.mem →
      LibTable q F s0.2.2 → GlobalsInv μ0 q s0.2.2 s1 →
      Equiv.Sim.LocalsLive4.GlobalsLive4 μ0 m s0.2.2 s1 → GlueF4.GlobalsLogInv μ0 q s0.2.2 s1.mem →
      GlueF4.MemInLogG q (callPos df b0 s0 a) → GlueF4.ConstGlobals μ0 q s0.2.2 s1.mem →
      GlueF4.NoFragG s1 → Equiv.Sim.BlockSane4.BlockSane4 μ0 s1.mem →
      μ0.pad = Equiv.Ops.MemInvInitF4.padF4 m →
      (∀ n, o.int n ≠ 1) →
      s1.os.started = false →
      ∃ R : MemMap → VPos → SegV → SegL → Prop,
        (∃ n, R μ0 (callPos df b0 s0 a) (entryV df b0 dt a s0) (GlueF4.entryL4 m o f fn vs s1 n)) ∧
        ∀ μ x cv cl, R μ x cv cl → StepF4 F m o q R μ x cv cl := by
  intro o F s0 s1 μ0 hA hT hact hacts hM hAF hNS hNH hPG hLib hG hGL hGLog hMLG hCG hNFG hBK hPd hLO hos
  refine ⟨R_F4 q ws m F s0.2.2 o, ?_, blockLockF4_of_sim q ws m F s0.2.2 o hC hD hL hLO⟩
  obtain ⟨hS, hNP⟩ := scalar_args hA hsc
  have hAL : ArgsLiveF4 μ0 (callPos df b0 s0 a) s1.mem a vs := by
    refine ⟨fun x hx p hp => ?_, hNP, fun x hx aid ha => ?_⟩
    · rw [(hS x hx).1] at hp; cases hp
    · rw [(hS x hx).2] at ha; cases ha
  have hAO : ArgvOnly4 μ0 (Equiv.Corr.argvOf df) (callPos df b0 s0 a) s1.mem := by
    intro i v hv _ aid ha
    rw [(lookup_callPos_noAid hS hv).2] at ha; cases ha
  have hLG : LocalsInLogG q (callPos df b0 s0 a) (Equiv.Corr.argvOf df) := by
    intro i v hv _ aid ha
    rw [(lookup_callPos_noAid hS hv).2] at ha; cases ha
  have hNF : Equiv.Sim.InstrF4Mem.NoFrag4 μ0 s1 (Equiv.Corr.argvOf df)
      (locals (callPos df b0 s0 a).st) := by
    refine fun b o q j as hfr => ⟨hNFG b o q j as hfr, fun i v hv _ p hp => ?_⟩
    have := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_ptrIn hp
    rw [(lookup_callPos_noAid hS hv).1] at this; cases this
  exact R_F4_callee_entry q ws m F s0.2.2 o μ0 hC hT hf hdf hb0 dt hdt a vs hA s0 rfl s1
    (fun x hx => by rw [hact] at hx; exact absurd hx List.not_mem_nil) hM
    (inF4L_attrs hL hf) hAF hG hGLog hLib _ rfl rfl (fun _ _ h => by cases h) hAL
    (fun _ b _ k _ hk hs => (hNS b k hk hs).elim)
    (fun _ b _ k fam _ hk hs => (hNH b k fam hk hs).elim) hAO hPG
    ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun _ _ h => by simp [callPos] at h,
      fun _ _ h => by simp [callPos] at h⟩ hGL hPd hLG hMLG hCG hNF (actsF4_nil hacts) hBK hos

/-- **`lock_main_argc_F4`'s position is `lock_call_F4`'s**: a sanity check that `callPos` is the
existing entry position, so the per-call glue reuses `e1ok_main_argc_F4_key`'s shape. -/
example (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (s0 : FusedS) (pv : ptr) :
    Equiv.Whole.GlueF3.mainPosArgc df b0 s0 pv = callPos df b0 s0 (Equiv.Sim.VInstr.mainArgs pv) :=
  mainPosArgc_eq df b0 s0 pv

end Equiv.Whole.FnF4Lock
