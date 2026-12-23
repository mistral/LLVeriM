import Equiv.Sim.NoFrag4Sites
import Equiv.Ops.HeapCallSiteExamples

/-!
# F5's `malloc` call site: F4's site lemmas with the internal counter

The twins of
`NoFrag4Sites.mallocSite_core4E`/`_core4X` and `mallocCall_sim4E`/`_sim4X` for F5's walk. Each has
F4's premises verbatim and F4's `CodeSim4X` predicate with one more conjunct at the ok result:

  `FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + 2`.

LLVM2Lean's `malloc` reads two internal answers (`Libc.heapAlloc`: `allocOk`'s `allocSucceeds`, then
the block's placement, `HeapCallExec.mallocExec_run`'s `mallocOut (bump (bump s .int) .int)`), and
nothing else in the call moves the `int` counter. This is `WalkLibF5.libReq`'s `[.free, .free]`: F5's
`OracleFrom … o x'` reads from the counter after the call, which is the one before it plus 2.
The UB and excused alternatives are F4's, unchanged (they keep `s`).

* `malloc_env_tick`, `mallocSite_run_tick`: `HeapCallSite.malloc_env_ok`/`mallocSite_run` with the
  counter (as `HeapCallAddrs.malloc_env_ok_addrs`/`mallocSite_run_addrs` with the address table).
* `mallocSite_core5E`/`_core5X`, `mallocCall_sim5E`/`_sim5X`: the twins. Their predicate is
  `(<F4's predicate>) ∧ tick s' .int = tick s .int + 2`, F4's part as one block (`h.1`) and the
  counter as `h.2`, the same shape as `LibSiteF5b`'s free and memory-intrinsic twins.
* `mallocCall_sim4E_of_5`/`_sim4X_of_5`: the back-maps to F4's predicates (`h.1`).

The free and memory-intrinsic twins (counter `+ 0`) are in `LibSiteF5b`.

**Status:** proved. The twins' proofs are F4's (`NoFrag4Sites`), with the counter from
`mallocSite_run_tick` at `HeapSite.mallocSite_run`'s state; the X variants by `CodeSim4X.mono`. The
instance is F4's `HeapCallSiteExamples.malloc_site_inst` (`heapProg`'s
`call ptr @malloc(i64 16)` at `Orc.zero` from `s0`), whose post-state has counter `2`
(`malloc_site_tick`); the mutation is the `free`/`llvm.mem*` count `+ 0`, which that state refutes
(`malloc_site_tick_ne`). The twins' F4 parts keep F4's instances (`NoFrag4Sites`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.LocalsLive4 (LocalsLive4)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg DeclId)
open FVM (Orc)
open Equiv.Sim.FreeSim4 Equiv.Sim.MallocSim4

namespace Equiv.Whole.LibSiteF5

open Equiv.Sim.NoFrag4Sites

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Block
variable [Who]

/-! ## LLVM2Lean's `malloc` call moves the counter by two -/

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Ops Equiv.Ops.HeapSite in
/-- **`HeapCallSite.malloc_env_ok` with the counter**: the environment step's post-state has the
`int` counter of `s` plus 2 (`allocSucceeds`, then the placement; `HeapCallExec.mallocExec_run`). -/
theorem malloc_env_tick (m : Module) (e : EnvFrame) (dc : Decl) (nb : BitVec 64) (o : Orc)
    (s : St) (q : Ptr) (m' : Mem)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hst : e.started = false) (hex : e.exit = none)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.int 64 (.val nb)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false)
    (hok : o.int (HasTicks.tick s .int) ≠ 1) (hmax : nb.toNat < Mem.maxAlloc)
    (hb0 : 0 < s.mem.blocks.size)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) = .ok (q, m')) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [] (.ok (.inr (.inl (.ret (.ptr (.val q))))), s') ∧
      HasTicks.tick s' .int = HasTicks.tick s .int + 2 := by
  have hx := mallocExec_run {} rfl e dc nb o (pushed e.attrs s) hok hmax hb0
  rw [show (pushed e.attrs s).mem = s.mem from rfl] at hx
  have ht1 : HasTicks.tick (HasTicks.bump (pushed e.attrs s) .int) .int =
      HasTicks.tick (HasTicks.bump s .int) .int := rfl
  rw [ht1, hr] at hx
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
    malloc_prelude e dc nb o s ha hargs hpa hK, withLimits, exitLimits, Libc.Res.endsRun, Libc.exec,
    run_memRead_size]
  rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
  have hnr : e.attrs.noreturn = false := ha.noreturn
  simp [mallocOut, builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa,
    pending_none _ _ dc m _ ha.mem hK ht, pushed]
  show HasTicks.tick (HasTicks.bump (HasTicks.bump (StG.setActs s _) .int) .int) .int = _
  simp only [HasTicks.tick_bump_self]
  rfl

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Ops Equiv.Ops.HeapSite in
/-- **A call of `@malloc` moves the counter by two**: the state `HeapSite.mallocSite_run` returns
has the `int` counter of `s` plus 2 (the shape of `WalkCallF5.putchar_call_tick5`). -/
theorem mallocSite_run_tick (m : Module) (d : DeclId) (dc : Decl) (nb : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St) (q : Ptr) (m' : Mem)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false)
    (hok : o.int (HasTicks.tick s .int) ≠ 1) (hmax : nb.toNat < Mem.maxAlloc)
    (hb0 : 0 < s.mem.blocks.size)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) = .ok (q, m'))
    {s' : St}
    (hc : (Module.call {} m ⟨.decl d, [.int 64 (.val nb)], tys, site⟩ : M Ret).run o s =
      .ret [] (.ok (.ret (.ptr (.val q))), s')) :
    HasTicks.tick s' .int = HasTicks.tick s .int + 2 := by
  obtain ⟨s'', hs, ht2⟩ := malloc_env_tick m
    { decl := d, args := [.int 64 (.val nb)], argTys := tys, attrs := dc.attrs.meet site }
    dc nb o s q m' hd hb hrep rfl rfl hat rfl hpa hK ht hok hmax hb0 hr
  have h2 := call_env_ret m d dc _ tys site o s s'' _ _ hd hs
  rw [hc] at h2
  cases h2
  exact ht2

/-! ## The site twins -/

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **`NoFrag4Sites.mallocSite_core4E` at F5**: the same premises and conclusion, and the ok result's
`int` counter is `s`'s plus 2 (module docstring). -/
theorem mallocSite_core5E {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : Equiv.Ops.MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs) (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    -- Vellvm's call
    (x : local_id) (hx : x ∉ sc.filterMap id)
    (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_malloc)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (sz : positive) (xv : Vellvm.Numeric.Integers.bit_int sz) (hl : args.length = 1)
    (hdvs : args.mapM (fun p => atomVal l (some p.1.1) p.1.2) = some [.DVALUE_Base (.DVALUE_I sz xv)])
    -- the request
    (nb : BitVec 64) (q : LLVM2Lean.IR.Ptr) (m' : LLVM2Lean.IR.Mem)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned sz xv).toInt.toNat) (hpos : 0 < nb.toNat)
    (hmax : nb.toNat < LLVM2Lean.IR.Mem.maxAlloc)
    (hok : o.int (FVM.HasTicks.tick s .int) ≠ 1)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int)) = .ok (q, m'))
    (hb : (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8).toInt + nb.toNat < 2 ^ 62)
    -- LLVM2Lean's call
    (d : DeclId) (dc : Decl) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) {tk : TailKind}
    (hd : m.decls[d]? = some dc) (hbi : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat0 : Equiv.Ops.HeapSite.EnvPlain (dc.attrs.meet {}))
    (hpa0 : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hty : dc.ty = fty) (hva : fty.varargs = false) (hret : fty.ret = .ptr)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    (hra' : dc.retAttrs = {}) (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 1)
    (hev : ∀ p ∈ largs.zip [.int 64 (.val nb)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s)) :
    CodeSim4X (fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ MallocNew x nb.toNat μ μ' l' s' ∧
        MallocMem x nb.toNat s μ' l' s') ∧
        FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + 2)
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩]  := by
  -- LLVM2Lean's call
  obtain ⟨s', hmc, hm, hac, hk1, hk2, hk3⟩ := Equiv.Ops.HeapSite.mallocSite_run m d dc nb
    (largs.map (·.ty)) {} o s q m' hd hbi hrep hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht
    hok hmax hM.inv.wf.nonnull hr
  -- Vellvm's call
  obtain ⟨σ', v, hv⟩ : ∃ σ' v, Equiv.Ops.runMemE (handle_malloc [.DVALUE_I sz xv] 8) σ =
      .raise_ret (σ', v) := by
    rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes]; exact ⟨_, _, rfl⟩
  have hVf : VFrameStep σ σ' := by
    have hv' := hv
    rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes] at hv'
    cases hv'
    intro fs fr h
    exact ⟨fr, by rw [(Equiv.Bridge.allocHeap_eq _ _ _ _).2.1]; exact h⟩
  -- the memories
  obtain ⟨aid, addr, haid, rfl, hqn, hle, hM', hval⟩ :=
    memF3_malloc hM gs hpad sz xv nb.toNat _ hn hpos hmax hv hr hb
  obtain ⟨hqb, hfresh, ⟨a, hk0⟩, hother, hfrm, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hr hqn
  have hmeta : ∀ b k, s.mem.meta? b = some k → m'.meta? b = some k := fun b k hk => by
    have hne : b ≠ q.blk := fun he => by rw [he, hfresh] at hk; cases hk
    rw [hother b hne]; exact hk
  have hpq : ∀ o, μ.pad q.blk o = false := fun o => by
    cases hp : μ.pad q.blk o
    · rfl
    · obtain ⟨k, hk, -⟩ := hM.padG _ _ hp
      rw [hfresh] at hk; cases hk
  -- the counter (the one F5 conjunct)
  have htick : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + 2 :=
    mallocSite_run_tick m d dc nb (largs.map (·.ty)) {} o s q m' hd hbi hrep hat0 hpa0
      (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hok hmax hM.inv.wf.nonnull hr hmc
  -- `SiteFrag`
  have haddrs : s'.addrs = s.addrs := Equiv.Ops.HeapSite.mallocSite_run_addrs m d dc nb
    (largs.map (·.ty)) {} o s q m' hd hbi hrep hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht
    hok hmax hM.inv.wf.nonnull hr hmc
  obtain ⟨hbyte, hpoison⟩ := Equiv.Sim.NoFrag4Mem.byteAt_malloc hM.inv.wf hr hqn
  have hsf : SiteFrag μ s ex l (μ.extend aid q.blk addr nb.toNat)
      (Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l) s' := by
    refine ⟨fun b o q' j as h => ?_, haddrs, fun aid' e h1 h2 o q' j as h => ?_, fun hN => ?_,
      fun aid' b base k fam h1 h2 hk hfam => ?_, fun y u hy hey a0 aid' hp => ?_⟩
    · rw [hm, hbyte] at h; exact h
    · by_cases ha : aid' = aid
      · subst ha
        simp only [MemMap.extend, ite_true, Option.some.injEq] at h2
        subst h2
        rw [← hbyte, hpoison] at h
        simp [LLVM2Lean.IR.Byte.poison] at h
      · simp only [MemMap.extend, ha, ite_false] at h2; rw [h1] at h2; cases h2
    · exact noFrag4_congr (s₁ := s.setMem m') hm haddrs
        (Equiv.Sim.NoFrag4Mem.noFrag4_malloc_extend hN hle hM.inv.wf hr hqn)
    · by_cases ha : aid' = aid
      · subst ha
        simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        rw [hm, hk0] at hk
        cases hk
        simp [MemMap.extend]
      · simp only [MemMap.extend, ha, ite_false] at h2; rw [h1] at h2; cases h2
    · rw [Equiv.Sim.RMLaw.lookup_add] at hy
      by_cases hxy : x = y
      · subst hxy
        simp only [ite_true, Option.some.injEq] at hy
        subst hy
        cases hp
        exact .inr haid
      · simp only [hxy, ite_false] at hy
        exact .inl ⟨y, u, a0, hy, hey, hp⟩
  have haddr : addr = Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
      σ.state_memory_stack.Memory_stack_memory 8 := by
    have h := hv
    rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes] at h
    cases h; rfl
  have hnew : MallocNew x nb.toNat μ (μ.extend aid q.blk addr nb.toNat)
      (Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l) s' := by
    refine ⟨addr, aid, q.blk, _, ?_, haid, by simp [MemMap.extend], by rw [hm]; exact hk0, rfl,
      by simp [MemMap.extend], ⟨2, rfl⟩, ?_, fun a' e h1 h2 => ?_⟩
    · rw [Equiv.Sim.RMLaw.lookup_add]; simp
    · rw [haddr]
      exact Equiv.Whole.RunHypF3.next_key_dvd _ 8 (by decide)
    · by_cases ha : a' = aid
      · exact ha
      · simp only [MemMap.extend, ha, ite_false] at h2; rw [h1] at h2; cases h2
  -- the block step
  have hpa' : dc.paramAttrs.all (· == {}) = true :=
    List.all_eq_true.2 fun a ha => by simp [hpa0 a ha]
  have hev' : ∀ p ∈ largs.zip [.int 64 (.val nb)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
        Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
    intro p hp'
    refine ⟨hev p hp', ?_⟩
    have h2 : p.2 ∈ [Val.int 64 (.val nb)] := (List.of_mem_zip hp').2
    rw [List.mem_singleton.1 h2]
    exact Equiv.Sim.HeapCallSim4.plainVAt_of (Equiv.Sim.HeapCallSim4.plainV_int nb) o s
  have hw : Equiv.Sim.HeapCallSim4.PlainVAt o s' (.ptr (.val q)) :=
    Equiv.Sim.HeapCallSim4.plainVAt_ptr (hm ▸ Equiv.Sim.HeapCallSim4.malloc_addrOf hmax hr)
  have hstep : ∀ (call : LLVM2Lean.IR.CallTarget → M Ret), DeclCallOk m o call →
      ∀ (k : Val → LLVM2Lean.IR.BMl Ret),
        (FVM.blockStep (LLVM2Lean.IR.stepI cfg m call f fn lb ρ k
          (.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩))).run o s =
        (FVM.blockStep (k (.ptr (.val q)))).run o s' := by
    intro call hc k
    have hcm : (call ⟨.decl d, [.int 64 (.val nb)], largs.map (·.ty), {}⟩).run o s =
        .ret [] (.ok (.ret (.ptr (.val q))), s') := (hc _ _ _ _ _).trans hmc
    rw [Equiv.Sim.HeapCallSim4.blockStep_declCall (cfg := cfg) (call := call) (f := f)
      (caller := fn) (lb := lb) (k := k) (cc := cc) (vs := [.int 64 (.val nb)])
      (s₁ := s') (l := []) (w := .ptr (.val q)) hd hty hva hat hpa' hra' hrt htk hlen hev' hcm hw,
      FVM.T.prepend_nil]
  have hLf : LFrameStep s s' := by
    obtain ⟨fr, frs, hf⟩ : ∃ fr frs, s.mem.frames = fr :: frs := by
      cases h : s.mem.frames with
      | nil => exact absurd h hfr
      | cons fr frs => exact ⟨fr, frs, rfl⟩
    exact ⟨⟨fr, fr, frs, hf, by rw [hm, hfrm, hf]⟩, hk1, hac, hk2, hk3, congrArg (·.errno) haddrs⟩
  refine .inl ⟨_, Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l,
    ρ.push (.ptr (.val q)), σ', s', ⟨hle, ?_, hm ▸ hM',
    hm ▸ hL0.add_heap_extend hle (Equiv.Sim.LocalsLive4.MetaKeep4.of_eq hmeta)
      (fun fr h0 b hb => ⟨fr, hfrm ▸ h0, hb⟩) hk0 rfl hpq
      (by simp [Equiv.Whole.RelF3.valNoprov]) x,
    ?_, AllocaFresh.single (fun _ _ h => by cases h),
    CodeKeep4.of3 (CodeKeep.add (hm ▸ hmeta) (fun fr h0 b hb => ⟨fr, by rw [hm, hfrm]; exact h0, hb⟩)
      (fun _ fr h0 b hb => ⟨fr, by rw [hm, hfrm] at h0; exact h0, hb⟩)),
    hVf, hLf, ?_, ?_⟩, ⟨hsf, hnew, q, _, addr, aid, by rw [Equiv.Sim.RMLaw.lookup_add]; simp,
    by simp [MemMap.extend], hqn, by rw [hm]; exact hr⟩, htick⟩
  · have := EnvRel.push (Equiv.Sim.IotaMono.EnvRel.mono hle.ptrLe hE) hx Equiv.Bridge.TyRel.ptr hval
    simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy, hret] using this
  · intro aid0 b0 base0 h0 h0'
    by_cases ha : aid0 = aid
    · subst ha
      simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at h0'
      obtain ⟨rfl, rfl⟩ := h0'
      exact .inr ⟨by rw [hqb]; exact Nat.le_refl _, _, hm ▸ hk0, rfl⟩
    · simp only [MemMap.extend, ha, ite_false] at h0'; rw [h0] at h0'; cases h0'
  · intro T O r va kv st hs1 hs2 hs3
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
    have := Equiv.Sim.HeapCallVRun.VRun_malloc r (.IId x) dt fname args anns md va hint hpa hfa hra hmd
      (fun _ => kv ()) st [.DVALUE_I sz xv] hl (by rw [hs2]; exact hdvs) σ' (addr, some [aid])
      (by rw [hs1]; exact hv)
    simp only [Equiv.Sim.Call.callWrite] at this
    rw [← hs2]
    exact this
  · intro call hc t rest
    simp only [List.singleton_append, LLVM2Lean.IR.instsB]
    exact hstep call hc _

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **`NoFrag4Sites.mallocSite_core4X` at F5**: `mallocSite_core5E` without the `MallocMem`
conjunct. -/
theorem mallocSite_core5X {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : Equiv.Ops.MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs) (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    -- Vellvm's call
    (x : local_id) (hx : x ∉ sc.filterMap id)
    (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_malloc)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (sz : positive) (xv : Vellvm.Numeric.Integers.bit_int sz) (hl : args.length = 1)
    (hdvs : args.mapM (fun p => atomVal l (some p.1.1) p.1.2) = some [.DVALUE_Base (.DVALUE_I sz xv)])
    -- the request
    (nb : BitVec 64) (q : LLVM2Lean.IR.Ptr) (m' : LLVM2Lean.IR.Mem)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned sz xv).toInt.toNat) (hpos : 0 < nb.toNat)
    (hmax : nb.toNat < LLVM2Lean.IR.Mem.maxAlloc)
    (hok : o.int (FVM.HasTicks.tick s .int) ≠ 1)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int)) = .ok (q, m'))
    (hb : (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8).toInt + nb.toNat < 2 ^ 62)
    -- LLVM2Lean's call
    (d : DeclId) (dc : Decl) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) {tk : TailKind}
    (hd : m.decls[d]? = some dc) (hbi : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat0 : Equiv.Ops.HeapSite.EnvPlain (dc.attrs.meet {}))
    (hpa0 : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hty : dc.ty = fty) (hva : fty.varargs = false) (hret : fty.ret = .ptr)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    (hra' : dc.retAttrs = {}) (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 1)
    (hev : ∀ p ∈ largs.zip [.int 64 (.val nb)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s)) :
    CodeSim4X (fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ MallocNew x nb.toNat μ μ' l' s') ∧
        FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + 2)
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩]  := by
  exact CodeSim4X.mono (fun _ _ _ h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩) (mallocSite_core5E hE hM hL0 hfr gs hpad hplain x hx dt fname args anns md hint hpa hfa hra hmd sz xv hl hdvs nb q m' hn hpos hmax hok hr hb d dc fty largs cc hd hbi hrep hat0 hpa0 ht hty hva hret hat hra' hrt htk hlen hev)

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **`NoFrag4Sites.mallocCall_sim4E` at F5**: the same premises and conclusion, and the ok result's
`int` counter is `s`'s plus 2 (module docstring). -/
theorem mallocCall_sim5E {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty))
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc"))
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hM : Equiv.Ops.MemF3 μ σ s.mem)
    (hfr : s.mem.frames ≠ [])
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .malloc = none) (ht : m.mayRunThreads = false)
    (hok : ∀ n, o.int n ≠ 1)
    (hcall : mallocCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) :
    CodeSim4X (fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ MallocNewAt (id, ins) μ μ' l' s' ∧
      MallocMemAt (id, ins) s μ' l' s') ∧
        FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + 2) cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
  obtain ⟨x, dt, fname, t, n, anns, pa, rfl, rfl, hn0, han, hpaI⟩ := mallocCallOk_parts hcall
  have hfn : fname = string.ofString "malloc" := by
    simp only [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hlib
    revert hlib
    cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname <;> simp
  subst hfn
  have hint := lookup_malloc
  have hx : x ∉ sc.filterMap _root_.id := by
    intro hx
    simp only [List.filterMap_append, slotOf, List.filterMap_cons, id, List.filterMap_nil,
      List.nodup_append] at hN
    obtain ⟨-, -, hd⟩ := hN
    exact hd x hx x (by simp) rfl
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, cc⟩ := c
  cases hI with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨fs, hfe, hcn, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  cases hfe
  simp only at hcn hcal hty hA hfaR hrs hmd htail hcc
  -- the callee: a declaration
  obtain ⟨d, dc, rfl, hd, hnm⟩ : ∃ d dc, callee = .external d ∧ m.decls[d]? = some dc ∧
      string.ofString dc.name = string.ofString "malloc" := by
    cases hcal with
    | defined _ _ =>
      have := Equiv.Corr.callNameOk_defined hcn; rw [hint] at this; cases this
    | external hd hnm => exact ⟨_, _, rfl, hd, hnm⟩
    | intrinsic hmi =>
      have h0 : Equiv.Corr.memIntr? (string.ofString "malloc") = none := by
        unfold Equiv.Corr.memIntr?; rw [hint]
      rw [h0] at hmi; cases hmi
  have hname : dc.name = "malloc" := Equiv.Corr.ofString_inj hnm
  have hb : dc.builtin? = some .malloc := by
    have := hdc d dc hd
    unfold Equiv.Corr.heapDeclOk at this
    rw [hname, show Equiv.Corr.pinnedFn? "malloc" = some .malloc by decide] at this
    exact of_decide_eq_true this
  have hdty : dc.ty = ⟨[.int 64], .ptr, false⟩ := Equiv.Sim.FreeSim4.builtin?_ty hb
  have hfty : dc.ty = fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hd, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  subst hfty
  obtain ⟨hin, hpa0⟩ := hdecl d dc hd hb
  have hat0 := hin.meet_empty
  have hrt : dc.attrs.returnsTwice = false := hin.returnsTwice
  -- the annotations
  have hfa := Equiv.Corr.memIntrAnnOk_fun han
  have hra := Equiv.Corr.memIntrAnnOk_ret han
  have hra0 : ann_ret_attributes anns = [] := List.isEmpty_iff.1 hra
  have htk : tk = .none ∨ tk = .notail := htail ▸ Equiv.Corr.memIntrAnnOk_tailTr han
  rw [hfa] at hfaR
  have hcattrs : cattrs = {} := Equiv.Corr.FnAttrRel.nil_call_eq hfaR
  rw [hra0] at hrs
  simp only [Equiv.Corr.calleeAttrs, hd] at hrs hA
  obtain ⟨hcr, hra'⟩ := hrs.nil_eq
  subst hcattrs hcr hmd
  -- the argument
  cases hA with
  | @cons _ _ _ _ a _ as hps _ hta hO hA' =>
  cases hA'
  obtain ⟨hpsa, -⟩ := hps.immarg_eq hpaI
  generalize hav : a.val = av at hO
  cases hO with
  | const hc =>
  cases hc with
  | @int sz _ =>
  have hpar : dc.ty.params = [a.ty] := by
    simp only [Equiv.Corr.CallTyRel, hdty] at hty
    simpa [hdty] using hty.2
  have h64 : sz.toNat = 64 := by
    rw [hdty] at hpar
    have h1 := tyRel_int_inv hta
    simp only [List.cons.injEq, and_true] at hpar
    rw [← hpar] at h1
    exact (LLVM2Lean.IR.Ty.int.inj h1).symm
  -- the request
  generalize hLit : Equiv.Corr.litInt n % 2 ^ 64 = L at hn0
  have hun : (Vellvm.Numeric.Integers.unsigned sz
      (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n))).toInt = L := by
    rw [Equiv.Bridge.Int.unsigned_repr_toInt]
    simp only [Equiv.Corr.litInt] at hLit
    simp only [Vellvm.Semantics.Attributes.denote_int_syntax, h64]
    exact_mod_cast hLit
  have hnb : (Equiv.Corr.litBV 64 n).toNat = L.toNat := by
    simp only [Equiv.Corr.litBV, BitVec.toNat_ofInt]
    simp only [Equiv.Corr.litInt] at hLit
    rw [← hLit]; norm_cast
  have hreq : (Z.to_N (dvalue_base_int_unsigned (.DVALUE_I sz
      (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n))))).toNat =
      (Equiv.Corr.litBV 64 n).toNat := by
    rw [hnb, dvalue_base_int_unsigned, Equiv.Bridge.Num.Z_to_N_toNat]
    exact congrArg Int.toNat hun
  have hdvs : [((DTYPE_Base (DTYPE_I sz), EXP_Integer n), pa)].mapM
      (fun p => atomVal l (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_I sz
        (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n)))] := by
    simp [atomVal, denote_int_syntax_as_int, coerce_integer_to_int]; rfl
  by_cases hAO : Equiv.Whole.RunHypF3.AllocOk (Equiv.Whole.RunHypF3.vlive σ)
      (Equiv.Corr.litBV 64 n).toNat 8 (Equiv.Whole.RunHypF3.nextAddr σ 8)
  · obtain ⟨h63, hV, -, hadr⟩ := hAO
    have hmax : (Equiv.Corr.litBV 64 n).toNat < LLVM2Lean.IR.Mem.maxAlloc := h63
    obtain ⟨q, m', hr⟩ := malloc_ok_of_ne_oom
      (Equiv.Ops.LiveBound.malloc_ne_oom_of_V μ σ s.mem hM.inv.rel hM.inv.wf hM.sb hM.nc .malloc
        (size := (Equiv.Corr.litBV 64 n).toNat) (al := 16) true
        (o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int)) hV (by decide))
    have hAt : ∀ μ' l' s', MallocNew x (Equiv.Corr.litBV 64 n).toNat μ μ' l' s' →
        MallocNewAt ((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
          [((DTYPE_Base (DTYPE_I sz), EXP_Integer n), pa)] anns []) : instr_id × instr dtyp)
          μ μ' l' s' := by
      intro μ' l' s' h x' dt' fname' t' n' anns' pa' e1 e2
      cases e1; cases e2
      rw [hLit, ← hnb]; exact h
    have hAtM : ∀ μ' l' s', MallocMem x (Equiv.Corr.litBV 64 n).toNat s μ' l' s' →
        MallocMemAt ((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
          [((DTYPE_Base (DTYPE_I sz), EXP_Integer n), pa)] anns []) : instr_id × instr dtyp)
          s μ' l' s' := by
      intro μ' l' s' h x' dt' fname' t' n' anns' pa' e1 e2
      cases e1; cases e2
      rw [hLit, ← hnb]; exact h
    refine CodeSim4X.mono (fun μ' l' s' h => ⟨⟨h.1.1, hAt μ' l' s' h.1.2.1, hAtM μ' l' s' h.1.2.2⟩, h.2⟩)
      (mallocSite_core5E hE hM hL hfr gs
      hpad hplain x hx dt _ _ anns md hint (by simpa using hpaI) hfa hra hmdv
      sz _ rfl hdvs (Equiv.Corr.litBV 64 n) q m' (by rw [hnb, hun]) (by rw [hnb]; omega) hmax
      (hok _) hr hadr d dc _ [a] cc hd hb hrep hat0 hpa0 ht rfl (by rw [hdty]) (by rw [hdty])
      (by simp [hpsa]) hra' hrt htk rfl ?_)
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    simp only [hav, const_int_64 n _ h64, LLVM2Lean.IR.Opd.eval_const, LLVM2Lean.IR.Const.eval_int]
    rfl
  · refine .inr (.inr ⟨[], [], _, [], [_], μ, l, ρ, σ, s, rfl, rfl, rfl,
      Equiv.Sim.InstrF4Mem.CodeOk4.refl hE hM hL hfr, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
      .inr (.inl ⟨isMallocExp_malloc, .DVALUE_Base (.DVALUE_I sz
        (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n))), _, ?_, rfl, ?_⟩)⟩)
    · simp only [Equiv.Sim.InstrF2.atomVal2]
      simp [atomVal, denote_int_syntax_as_int, coerce_integer_to_int]; rfl
    · rw [hreq]; exact hAO

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **`NoFrag4Sites.mallocCall_sim4X` at F5**: `mallocCall_sim5E` without the `MallocMemAt`
conjunct. -/
theorem mallocCall_sim5X {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty))
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc"))
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hM : Equiv.Ops.MemF3 μ σ s.mem)
    (hfr : s.mem.frames ≠ [])
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .malloc = none) (ht : m.mayRunThreads = false)
    (hok : ∀ n, o.int n ≠ 1)
    (hcall : mallocCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) :
    CodeSim4X (fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ MallocNewAt (id, ins) μ μ' l' s') ∧
        FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + 2) cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
  exact CodeSim4X.mono (fun _ _ _ h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩)
    (mallocCall_sim5E cfg f fn lb o genv gs hE hI hlib hN hw hL hM hfr hpad hplain hdc hrep ht hok hcall hdecl)

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **Back-map**: `mallocCall_sim5E`'s first component is F4's `NoFrag4Sites.mallocCall_sim4E` predicate (the counter is `h.2`). -/
theorem mallocCall_sim4E_of_5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty))
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc"))
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hM : Equiv.Ops.MemF3 μ σ s.mem)
    (hfr : s.mem.frames ≠ [])
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .malloc = none) (ht : m.mayRunThreads = false)
    (hok : ∀ n, o.int n ≠ 1)
    (hcall : mallocCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) :
    CodeSim4X (fun μ' l' s' => SiteFrag μ s ex l μ' l' s' ∧ MallocNewAt (id, ins) μ μ' l' s' ∧
      MallocMemAt (id, ins) s μ' l' s') cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  CodeSim4X.mono (fun _ _ _ h => h.1)
    (mallocCall_sim5E cfg f fn lb o genv gs hE hI hlib hN hw hL hM hfr hpad hplain hdc hrep ht hok hcall hdecl)

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **Back-map**: `mallocCall_sim5X`'s first component is F4's `NoFrag4Sites.mallocCall_sim4X` predicate. -/
theorem mallocCall_sim4X_of_5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty))
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc"))
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hM : Equiv.Ops.MemF3 μ σ s.mem)
    (hfr : s.mem.frames ≠ [])
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .malloc = none) (ht : m.mayRunThreads = false)
    (hok : ∀ n, o.int n ≠ 1)
    (hcall : mallocCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {}) :
    CodeSim4X (fun μ' l' s' => SiteFrag μ s ex l μ' l' s' ∧ MallocNewAt (id, ins) μ μ' l' s') cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  CodeSim4X.mono (fun _ _ _ h => h.1)
    (mallocCall_sim5X cfg f fn lb o genv gs hE hI hlib hN hw hL hM hfr hpad hplain hdc hrep ht hok hcall hdecl)

end Block

/-! ## Rule 6 -/

namespace Examples

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Ops Equiv.Ops.HeapSite
open Equiv.Ops.HeapCallExecExamples (s0 q1)
open Equiv.Ops.HeapCallSiteExamples (heapProg malloc16_ok)

local instance : Who := Who.main

/-- **Instance** (F4's `HeapCallSiteExamples.malloc_site_inst`, `heapProg`'s
`call ptr @malloc(i64 16)` from LLVM2Lean's entry state at `Orc.zero`): the call's post-state has
counter `2`, the two reads `WalkLibF5.libReq` charges `malloc`. -/
theorem malloc_site_tick (tys : List Ty) :
    ∃ s', (Module.call {} heapProg ⟨.decl 0, [.int 64 (.val 16#64)], tys, {}⟩ : M Ret).run
        Orc.zero s0 = .ret [] (.ok (.ret (.ptr (.val q1))), s') ∧ HasTicks.tick s' .int = 2 := by
  obtain ⟨s', h1, -⟩ := mallocSite_run heapProg 0 (heapProg.decls[0]!) 16#64 tys {} Orc.zero s0 q1 _ rfl
    (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) malloc16_ok
  refine ⟨s', h1, ?_⟩
  rw [LibSiteF5.mallocSite_run_tick heapProg 0 (heapProg.decls[0]!) 16#64 tys {} Orc.zero s0 q1 _ rfl
    (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) malloc16_ok h1]
  rfl

/-- **Mutation**: the count of `free` and the memory intrinsics (`+ 0`, `LibSiteF5b`) is false at a
`malloc` site: the post-state's counter is not the pre-state's. -/
theorem malloc_site_tick_ne (tys : List Ty) :
    ∃ s', (Module.call {} heapProg ⟨.decl 0, [.int 64 (.val 16#64)], tys, {}⟩ : M Ret).run
        Orc.zero s0 = .ret [] (.ok (.ret (.ptr (.val q1))), s') ∧
      HasTicks.tick s' .int ≠ HasTicks.tick s0 .int := by
  obtain ⟨s', h1, h2⟩ := malloc_site_tick tys
  exact ⟨s', h1, by rw [h2]; decide⟩

end Examples

end Equiv.Whole.LibSiteF5
