import Equiv.Whole.FnF4Lock

/-!
# The F4 lock for a call of `f` with `tyL2` arguments

`FnF4Lock.lock_call_F4`:

* the callee's parameters are `tyL2` types (integers, integer vectors, and arrays and non-packed
  structs of those), not integers: `agg_arg`/`agg_args` generalize `scalar_arg`/`scalar_args`. A
  value related at a `tyL2` type has no pointer leaf (`RelF3.plain_of_tyD2` through
  `RelF3.tyD2_of_tyRel_tyL2`), hence no allocation id (`LiveBridgeF3.mem_dvPtrs_of_mem_dvAids`), and
  no provenance-less pointer on LLVM2Lean's side;
* the module is in `InF4aL` (`sigL4a?`, aggregate parameters), not `InF4L`: the callee's attributes
  come from `RelF4.inF4L_attrs_a`, and the step of the lock is `RelF4Lock.blockLockF4_of_sim_a`.

`R_F4_callee_entry` takes no fragment premise on LLVM2Lean's signature.
-/

namespace Equiv.Whole.FnF4LockAgg

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FnWit InF4D InF4aL)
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
open Equiv.Whole.FnF4Lock (callPos lookup_callPos_noAid)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- **A `tyL2` argument carries no pointer**: at a `tyL2` parameter type, a related Vellvm value has
no pointer leaf and no allocation id, and the LLVM2Lean value has no provenance-less pointer.
`FnF4Lock.scalar_arg` with `.int w` widened to `tyL2`. -/
theorem agg_arg {ι : PtrMap} {dt : dtyp} {t : Ty} {v : dvalue} {u : Val}
    (ht : TyRel dt t) (hl : Equiv.Corr.tyL2 t = true) (hv : ValRel ι dt v u) :
    RelF3.dvPtrs v = [] ∧ RelF3.dvAids v = [] ∧ RelF3.valNoprov u = false := by
  obtain ⟨h1, h2⟩ := RelF3.plain_of_tyD2 hv (RelF3.tyD2_of_tyRel_tyL2 ht hl)
  refine ⟨h1, ?_, h2⟩
  cases h : RelF3.dvAids v with
  | nil => rfl
  | cons aid _ =>
    obtain ⟨p, hp, -⟩ := Equiv.Whole.LiveBridgeF3.mem_dvPtrs_of_mem_dvAids
      (h ▸ List.mem_cons_self : aid ∈ RelF3.dvAids v)
    rw [h1] at hp; cases hp

/-- **A `tyL2` argument is pointer-free at the top level** (`Sim.L.Val.ptrFreeTop`, the callee
entry check `entryOKa`'s argument condition). -/
theorem agg_ptrFree {ι : PtrMap} {dt : dtyp} {t : Ty} {v : dvalue} {u : Val}
    (ht : TyRel dt t) (hl : Equiv.Corr.tyL2 t = true) (hv : ValRel ι dt v u) :
    Equiv.Sim.L.Val.ptrFreeTop u = true :=
  Equiv.Whole.RelF2.ptrFreeTop_of_tyD2 (RelF3.tyD2_of_tyRel_tyL2 ht hl) hv

/-- The `j`-th triple of a related argument list at `tyL2` parameter types. -/
theorem argsRel_nth {ι : PtrMap} {a : List (dtyp × dvalue)} {tys : List Ty} {vs : List Val}
    (hA : ArgsRel ι a tys vs) (hs : ∀ t ∈ tys, Equiv.Corr.tyL2 t = true) (j : Nat)
    (hja : j < a.length) (hjt : j < tys.length) (hjv : j < vs.length) :
    TyRel a[j].1 tys[j] ∧ Equiv.Corr.tyL2 tys[j] = true ∧ ValRel ι a[j].1 a[j].2 vs[j] := by
  have := hA.2.2 j a[j] tys[j] vs[j] (List.getElem?_eq_getElem hja) (List.getElem?_eq_getElem hjt)
    (List.getElem?_eq_getElem hjv)
  exact ⟨this.1, hs _ (List.getElem_mem hjt), this.2⟩

/-- `agg_arg` over a related argument list at `tyL2` parameter types. -/
theorem agg_args {ι : PtrMap} {a : List (dtyp × dvalue)} {tys : List Ty} {vs : List Val}
    (hA : ArgsRel ι a tys vs) (hs : ∀ t ∈ tys, Equiv.Corr.tyL2 t = true) :
    (∀ x ∈ a, RelF3.dvPtrs x.2 = [] ∧ RelF3.dvAids x.2 = []) ∧ ∀ u ∈ vs, RelF3.valNoprov u = false := by
  have h1 := hA.1; have h2 := hA.2.1
  refine ⟨fun x hx => ?_, fun u hu => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨ht, hl, hv⟩ := argsRel_nth hA hs j hj (by omega) (by omega)
    obtain ⟨p1, p2, -⟩ := agg_arg ht hl hv
    exact ⟨p1, p2⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨ht, hl, hv⟩ := argsRel_nth hA hs j (by omega) (by omega) hj
    exact (agg_arg ht hl hv).2.2

/-- `agg_ptrFree` over a related argument list at `tyL2` parameter types. -/
theorem agg_args_ptrFree {ι : PtrMap} {a : List (dtyp × dvalue)} {tys : List Ty} {vs : List Val}
    (hA : ArgsRel ι a tys vs) (hs : ∀ t ∈ tys, Equiv.Corr.tyL2 t = true) :
    ∀ u ∈ vs, Equiv.Sim.L.Val.ptrFreeTop u = true := by
  have h1 := hA.1; have h2 := hA.2.1
  intro u hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨ht, hl, hv⟩ := argsRel_nth hA hs j (by omega) (by omega) hj
  exact agg_ptrFree ht hl hv

/-- **The lock for a call of `f` with `tyL2` arguments, F4**:
`FnF4Lock.lock_call_F4` over `InF4aL` and `tyL2` parameters; the step is `blockLockF4_of_sim_a`. -/
theorem lock_call_F4_a (q : mcfg dtyp) (ws : List FnWit) (m : Module)
    (hC : CorrWith ws q m) (hD : InF4D q) (hL : InF4aL m)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp) (f : FnId) (fn : Func)
    (hdf : q.m_definitions[f]? = some df) (hf : m.funcs[f]? = some fn)
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (hsc : ∀ t ∈ fn.ty.params, Equiv.Corr.tyL2 t = true)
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
  refine ⟨R_F4 q ws m F s0.2.2 o, ?_, blockLockF4_of_sim_a q ws m F s0.2.2 o hC hD hL hLO⟩
  obtain ⟨hS, hNP⟩ := agg_args hA hsc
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
    (inF4L_attrs_a hL hf) hAF hG hGLog hLib _ rfl rfl (fun _ _ h => by cases h) hAL
    (fun _ b _ k _ hk hs => (hNS b k hk hs).elim)
    (fun _ b _ k fam _ hk hs => (hNH b k fam hk hs).elim) hAO hPG
    ⟨fun _ b _ k _ hk hs => (hNS b k hk hs).elim, fun _ _ h => by simp [callPos] at h,
      fun _ _ h => by simp [callPos] at h⟩ hGL hPd hLG hMLG hCG hNF (actsF4_nil hacts) hBK hos

end Equiv.Whole.FnF4LockAgg
