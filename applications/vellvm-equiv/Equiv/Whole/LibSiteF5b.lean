import Equiv.Sim.NoFrag4Sites
import Equiv.Sim.MemIntrSim4Dispatch
import Equiv.Ops.HeapCallAddrs

/-!
# The `free` and `llvm.mem*` call sites with the internal counter

F5's lib walk (`WalkCallF5`, `walk_step5_lib'`) needs, at every library call site, the internal
oracle counter of the post-state: F5's oracle invariant `OracleFrom` is stated at a counter, so a
site that moves it must say by how much. Two families of sites keep it (`+0`):

* `free`: `NoFrag4Sites.freeCall_sim4E`'s ok result, whose state comes from the `free` built-in's
  environment step. That step draws no internal answer (`free_env_tick5`, the counter twin of
  `HeapSite.free_env_ok_addrs`), so `Module.call` keeps the counter (`free_call_tick5`).
* `llvm.memset`/`memcpy`/`memmove`: `MemIntrSim4.memIntr_sim4E`'s ok result. Every ok state of
  the dispatch is `s.setMem m'` (null, zero-length, excused and in-bounds paths alike), and
  `setMem` keeps the counter by `rfl`; the site lemmas the dispatch calls are generic in the
  result predicate, so the dispatch is rerun at the stronger predicate.

Each twin is the F4 lemma's statement with the conjunct
`FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int` added to `CodeSim4X`'s result predicate, and
its proof is the F4 proof with that conjunct supplied at the ok witness (duplication: no F4 file is
edited). `CodeSim4X.mono` with `And.left` gives back the F4 statements, which is the rule-6
instance check: `freeCall_sim4E_of_5`, `memIntr_sim4E_of_5` below recover the reviewed F4 lemmas,
whose own instances (F4's `CodeSim4Examples`) apply.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

set_option autoImplicit false

namespace Equiv.Whole.LibSiteF5b

section FreeTick
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Ops Equiv.Ops.HeapSite
variable [Who]

/-- **`free`'s environment step keeps the internal counter** (`HeapSite.free_env_ok_addrs` with
the counter in place of the address table): the built-in draws no internal answer. -/
theorem free_env_tick5 (m : Module) (e : EnvFrame) (dc : Decl) (q : Ptr) (a : BitVec 64)
    (o : Orc) (s : St) (m' : Mem)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hst : e.started = false) (hex : e.exit = none)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.ptr (.val q)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val q).addr? s.mem = some a) (ha0 : a ≠ 0)
    (hq : q ≠ Ptr.null)
    (hff : (pushed e.attrs s).freeForbiddenVia q.blk (some q) = false)
    (hcut : ∀ m : Mem, ((pushed e.attrs s).setMem m).extFreeCut? q.blk = none)
    (hfam : ∀ k fam, s.mem.fixedOf q.blk = some k → k.kind = .heap fam → fam = .malloc)
    (hr : s.mem.free .malloc (.val q) = .ok m') :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [] (.ok (.inr (.inl (.ret .unit))), s') ∧ HasTicks.tick s' .int = HasTicks.tick s .int := by
  have hpa0 : (paramAt dc.paramAttrs 0).nofree = false ∧
      (paramAt dc.paramAttrs 0).nofreeobj = false := by
    rw [paramAt_of_empty hpa]; exact ⟨rfl, rfl⟩
  have hx := freeExec_run {} e dc q o (pushed e.attrs s) hq hpa0 hff hcut hfam
    (by rw [show (pushed e.attrs s).mem = s.mem from rfl, ← PPtr.addr?_val, hp]; simpa using ha0)
  rw [show (pushed e.attrs s).mem = s.mem from rfl, hr] at hx
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
    free_prelude e dc q a o s ha hargs hpa hK hp, withLimits, exitLimits, Libc.Res.endsRun,
    Libc.exec, run_memRead_size]
  rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
  have hnr : e.attrs.noreturn = false := ha.noreturn
  simp [freeOut, builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa,
    pending_none _ _ dc m _ ha.mem hK ht, pushed]
  rfl

/-- **A call of `@free` keeps the internal counter** (`HeapSite.freeSite_run_addrs`' counter
twin): the state `freeSite_run`/`freeSite_close` returns has `s`'s counter. -/
theorem free_call_tick5 (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (a : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St) (m' : Mem)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val q).addr? s.mem = some a) (ha0 : a ≠ 0)
    (hq : q ≠ Ptr.null)
    (hff : (pushed (dc.attrs.meet site) s).freeForbiddenVia q.blk (some q) = false)
    (hcut : ∀ m : Mem, ((pushed (dc.attrs.meet site) s).setMem m).extFreeCut? q.blk = none)
    (hfam : ∀ k fam, s.mem.fixedOf q.blk = some k → k.kind = .heap fam → fam = .malloc)
    (hr : s.mem.free .malloc (.val q) = .ok m')
    {s' : St}
    (hc : (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run o s =
      .ret [] (.ok (.ret .unit), s')) :
    HasTicks.tick s' .int = HasTicks.tick s .int := by
  obtain ⟨s'', hs, htk⟩ := free_env_tick5 m
    { decl := d, args := [.ptr (.val q)], argTys := tys, attrs := dc.attrs.meet site }
    dc q a o s m' hd hb hrep rfl rfl hat rfl hpa hK ht hp ha0 hq hff hcut hfam hr
  have h2 := call_env_ret m d dc _ tys site o s s'' _ _ hd hs
  rw [hc] at h2
  cases h2
  exact htk

end FreeTick

open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Sim.LocalsLive4 (LocalsLive4 GlobalsLive4 atomD4 isGlobalD)
open Equiv.Sim.InstrF4Mem (NoFrag4 GlobalOpd)
open Equiv.Sim.NoFrag4Mem (noNewFrag_memmove)
open Equiv.Sim.BlockSane4 (BlockSane4)
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (CodeRel InstRel ExpInstRel codeSlots slotOf instrMentionsD)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg DeclId)
open FVM (Orc)
open Equiv.Sim.FreeSim4 Equiv.Sim.MallocSim4 Equiv.Sim.MemIntrSim4

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Block

variable [Who]

/-! ## `free` -/

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops (blockPtr) in
open Equiv.Ops.HeapSite (PlainActs NofreeYoung) in
/-- **`NoFrag4Sites.freeSite_core4E` with the internal counter**: the same site, whose ok state
also has `s`'s internal counter (`free_call_tick5` at `freeSite_close`'s call). -/
theorem freeSite_core5E {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St}
    (hE : EnvRel μ.ι sc Γ l ρ) (hM : Equiv.Ops.MemF3 μ σ s.mem) (hL0 : LocalsLive4 μ s.mem ex l ρ)
    (hfr : s.mem.frames ≠ []) (gs) (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    -- Vellvm's call
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_free)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (aid : N) (hl : args.length = 1)
    (hdvs : args.mapM (fun p => atomVal l (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))])
    -- the block
    (b : LLVM2Lean.IR.BlockId) (base : Z) (a : BitVec 64) (m' : LLVM2Lean.IR.Mem)
    (hyoung : NofreeYoung s.acts b)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : -2 ^ 64 < addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hapos : 0 < addr.toInt)
    (hD4 : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → k.live = .alive → 0 < k.size)
    (hroot : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV σ) = some ps →
      ∀ p ∈ ps, Equiv.Bridge.VPtr.aid? p = some aid)
    (hfam : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → fam = .malloc)
    (hp : (LLVM2Lean.IR.PPtr.val (blockPtr b addr base)).addr? s.mem = some a)
    (hr : s.mem.free .malloc (.val (blockPtr b addr base)) = .ok m')
    -- LLVM2Lean's call
    (d : DeclId) (dc : Decl) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) {tk : TailKind}
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat0 : Equiv.Ops.HeapSite.EnvPlain (dc.attrs.meet {}))
    (hnf0 : (dc.attrs.meet {}).nofree = false)
    (hpa0 : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hty : dc.ty = fty) (hva : fty.varargs = false) (hret : fty.ret = .void)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    (hra' : dc.retAttrs = {}) (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 1)
    (hev : ∀ p ∈ largs.zip [.ptr (.val (blockPtr b addr base))],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s)) :
    CodeSim4X (fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ ∧
        s.mem.free .malloc (.val (blockPtr b addr base)) = .ok s'.mem) ∧
        FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] := by
  have hb0 : b ≠ 0 := hM.inv.rel.inj.1 aid b base hι
  have hqn : blockPtr b addr base ≠ LLVM2Lean.IR.Ptr.null := by
    intro h'; exact hb0 (congrArg LLVM2Lean.IR.Ptr.blk h')
  -- the state after, independent of the callee
  obtain ⟨s', σ', hmc, hm, hac, hk1, hk2, hk3, hv, hinv, -⟩ :=
    Equiv.Ops.HeapSite.freeSite_close μ gs σ m d dc addr aid b base a (largs.map (·.ty)) {} o s m'
      hM.inv hpad hplain hyoung hι hoff hapos hD4 hroot hfam hd hb hrep hat0 hnf0 hpa0 ht hp hr
  have hfam' : ∀ k fam, s.mem.fixedOf (blockPtr b addr base).blk = some k →
      k.kind = .heap fam → fam = .malloc := by
    intro k fam hk hkind
    simp only [LLVM2Lean.IR.Mem.fixedOf, Option.map_eq_some_iff] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    exact hfam k' fam hk' hkind
  have haddrs : s'.addrs = s.addrs := Equiv.Ops.HeapSite.freeSite_run_addrs m d dc (blockPtr b addr base) a
    (largs.map (·.ty)) {} o s m' hd hb hrep hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hp
    (by
      intro h0; subst h0
      exact Equiv.Ops.addrOf_ne_zero_of_free hM.inv.wf hb0 hr
        (by rw [← LLVM2Lean.IR.PPtr.addr?_val]; exact hp)) hqn
    (Equiv.Ops.HeapSite.hff_of_plain hplain hnf0 hyoung _) (Equiv.Ops.HeapSite.hcut_of_plain hplain _ b)
    hfam' hr hmc
  have htick : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int := free_call_tick5 m d dc (blockPtr b addr base) a
    (largs.map (·.ty)) {} o s m' hd hb hrep hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hp
    (by
      intro h0; subst h0
      exact Equiv.Ops.addrOf_ne_zero_of_free hM.inv.wf hb0 hr
        (by rw [← LLVM2Lean.IR.PPtr.addr?_val]; exact hp)) hqn
    (Equiv.Ops.HeapSite.hff_of_plain hplain hnf0 hyoung _) (Equiv.Ops.HeapSite.hcut_of_plain hplain _ b)
    hfam' hr hmc
  have hsf : SiteFrag μ s ex l μ l s' :=
    SiteFrag.same (by rw [hm]; exact Equiv.Sim.NoFrag4Mem.noNewFrag_free hr) haddrs
  have hpa' : dc.paramAttrs.all (· == {}) = true :=
    List.all_eq_true.2 fun a ha => by simp [hpa0 a ha]
  have hq : (s.mem.addrOf (blockPtr b addr base)).isSome := by
    rw [← LLVM2Lean.IR.PPtr.addr?_val, hp]; rfl
  have hev' : ∀ p ∈ largs.zip [.ptr (.val (blockPtr b addr base))],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
        Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
    intro p hp'
    refine ⟨hev p hp', ?_⟩
    have h2 : p.2 ∈ [Val.ptr (.val (blockPtr b addr base))] := (List.of_mem_zip hp').2
    rw [List.mem_singleton.1 h2]
    exact Equiv.Sim.HeapCallSim4.plainVAt_ptr hq
  have hstep : ∀ (call : LLVM2Lean.IR.CallTarget → M Ret), DeclCallOk m o call →
      ∀ (k : Val → LLVM2Lean.IR.BMl Ret),
        (FVM.blockStep (LLVM2Lean.IR.stepI cfg m call f fn lb ρ k
          (.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩))).run o s =
        (FVM.blockStep (k .unit)).run o s' := by
    intro call hc k
    have hcm : (call ⟨.decl d, [.ptr (.val (blockPtr b addr base))], largs.map (·.ty), {}⟩).run o s =
        .ret [] (.ok (.ret .unit), s') := (hc _ _ _ _ _).trans hmc
    rw [Equiv.Sim.HeapCallSim4.blockStep_declCall (cfg := cfg) (call := call) (f := f)
      (caller := fn) (lb := lb) (k := k) (cc := cc) (vs := [.ptr (.val (blockPtr b addr base))])
      (s₁ := s') (l := []) (w := .unit) hd hty hva hat hpa' hra' hrt htk hlen hev' hcm
      (Equiv.Sim.HeapCallSim4.plainVAt_of Equiv.Sim.InstrF2.plainV_unit o s'), FVM.T.prepend_nil]
  -- Vellvm's frames
  have hVf : VFrameStep σ σ' := by
    have h0 : addr.toInt ≠ 0 := by omega
    cases hl0 : Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV σ) with
    | none =>
      obtain ⟨e, he⟩ := Equiv.Ops.runMemE_free_none σ addr (some [aid]) h0 hl0
      rw [he] at hv; cases hv
    | some blk =>
      rw [Equiv.Ops.runMemE_free_some σ addr (some [aid]) h0 blk hl0] at hv
      cases hv
      intro fs fr h; exact ⟨fr, h⟩
  obtain ⟨k0, -, -, -, -, hm'⟩ := LLVM2Lean.IR.Mem.free_eq_ok hr hqn
  have hfr' : s'.mem.frames = s.mem.frames := by
    rw [hm, hm']; rfl
  have hLf : LFrameStep s s' := by
    obtain ⟨fr, frs, hf⟩ : ∃ fr frs, s.mem.frames = fr :: frs := by
      cases h : s.mem.frames with
      | nil => exact absurd h hfr
      | cons fr frs => exact ⟨fr, frs, rfl⟩
    exact ⟨⟨fr, fr, frs, hf, by rw [hfr', hf]⟩, hk1, hac, hk2, hk3, congrArg (·.errno) haddrs⟩
  refine .inl ⟨μ, l, ρ.push .unit, σ', s', ⟨MemMap.Le.refl μ, ?_,
    hm ▸ memF3_free hM (hm ▸ hinv) hqn hv hr,
    hm ▸ (hL0.free hr).push (by simp [Equiv.Whole.RelF3.valNoprov]),
    AllocaNew4.of3 (AllocaNew.refl _ _ _ _), AllocaFresh.single (fun _ _ h => by cases h),
    ⟨fun _ _ => rfl, hm ▸ recKeep4_free hM.inv.heapNotDead hqn hr,
      fun fr h b hb => ⟨fr, by rw [hfr']; exact h, hb⟩,
      fun _ fr h b hb => ⟨fr, by rw [← hfr']; exact h, hb⟩⟩,
    hVf, hLf, ?_, ?_⟩, ⟨hsf, rfl, by rw [hm]; exact hr⟩, htick⟩
  · have := EnvRel.push_none (t := LLVM2Lean.IR.Ty.void) (w := .unit) hE
    simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy, hret] using this
  · intro T O r va kv st hs1 hs2 hs3
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
    have := Equiv.Sim.HeapCallVRun.VRun_free r n dt fname args anns md va hint hpa hfa hra hmd
      (fun _ => kv ()) st [.DVALUE_Pointer (addr, some [aid])] hl (by rw [hs2]; exact hdvs) σ' ()
      (by rw [hs1]; exact hv)
    rw [← hs2]
    exact this
  · intro call hc t rest
    simp only [List.singleton_append, LLVM2Lean.IR.instsB]
    exact hstep call hc _

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops (blockPtr) in
open Equiv.Ops.HeapSite (PlainActs NofreeYoung) in
/-- **`NoFrag4Sites.freeCall_sim4E` with the internal counter**: the same
premises; the ok result also keeps the internal counter (`freeSite_core5E`). -/
theorem freeCall_sim5E {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty))
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hM : Equiv.Ops.MemF3 μ σ s.mem)
    (hfr : s.mem.frames ≠ [])
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .free = none) (ht : m.mayRunThreads = false)
    (hok : freeCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hroot : ∃ x, freeArg? ins = some x ∧ FreeRoot μ σ s l x) :
    CodeSim4X (fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ ∧
      ∃ p : LLVM2Lean.IR.Ptr, s.mem.free .malloc (.val p) = .ok s'.mem) ∧
      FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
  obtain ⟨n, fname, x, anns, pa, rfl, rfl, han, hpaI⟩ := freeCallOk_parts hok
  obtain ⟨x', hx', addr, aid, b, k, hlx, hι, hapos, hk, hkind, hlive, hsize, hyoung, hheap⟩ := hroot
  simp only [freeArg?, Option.some.injEq] at hx'
  subst hx'
  have hfn : fname = string.ofString "free" := by
    simp only [Equiv.Whole.GlueF4.libIntr?, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp] at hlib
    revert hlib
    cases Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname <;> simp
  subst hfn
  have hint := lookup_free
  obtain ⟨callee, fty, largs, cattrs, crattrs, tk, cmd, cc⟩ := c
  cases hI with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Equiv.Sim.Instr.Inst.wf_ok hw
  obtain ⟨fs, hfe, hcn, hcal, hty, hA, hobs, -, hcc, hfaR, hrs, hmdv, hmd, htail⟩ := hC
  cases hfe
  simp only at hcn hcal hty hA hfaR hrs hmd htail hcc
  -- the callee: a declaration
  obtain ⟨d, dc, rfl, hd, hnm⟩ : ∃ d dc, callee = .external d ∧ m.decls[d]? = some dc ∧
      string.ofString dc.name = string.ofString "free" := by
    cases hcal with
    | defined _ _ =>
      have := Equiv.Corr.callNameOk_defined hcn; rw [hint] at this; cases this
    | external hd hnm => exact ⟨_, _, rfl, hd, hnm⟩
    | intrinsic hmi =>
      have h0 : Equiv.Corr.memIntr? (string.ofString "free") = none := by
        unfold Equiv.Corr.memIntr?; rw [hint]
      rw [h0] at hmi; cases hmi
  have hname : dc.name = "free" := Equiv.Corr.ofString_inj hnm
  have hb : dc.builtin? = some .free := by
    have := hdc d dc hd
    unfold Equiv.Corr.heapDeclOk at this
    rw [hname, show Equiv.Corr.pinnedFn? "free" = some .free by decide] at this
    exact of_decide_eq_true this
  have hdty : dc.ty = ⟨[.ptr], .void, false⟩ := builtin?_ty hb
  have hfty : dc.ty = fty := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Call.shapeOk, hd, FVM.FrontendKit.req] at hsh
    cases hne : (dc.ty == fty)
    · simp [hne, Bind.bind, Except.bind] at hsh
    · exact beq_iff_eq.1 hne
  subst hfty
  obtain ⟨hin, hnf, hpa0⟩ := hdecl d dc hd hb
  have hat0 := hin.meet_empty
  have hnf0 : (dc.attrs.meet {}).nofree = false := by simp [LLVM2Lean.IR.FnAttrs.meet, hnf]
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
  | const hc => cases hc
  | loc hsc =>
  rename_i lvl
  obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hsc
  have hlx' : Maps.lookup x l = some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) := by
    simpa [atomVal] using hlx
  rw [hlx'] at hl; cases hl
  cases hv with
  | ptr _ _ hq =>
  cases hq with
  | alloc _ _ b' base' hb' =>
  rw [hι] at hb'; cases hb'
  have hb0 : b ≠ 0 := hM.inv.rel.inj.1 aid b addr hι
  have hqn : blockPtr b addr addr ≠ LLVM2Lean.IR.Ptr.null := by
    intro h'; exact hb0 (congrArg LLVM2Lean.IR.Ptr.blk h')
  have hr : s.mem.free .malloc (.val (blockPtr b addr addr)) = .ok (s.mem.setLive b .freed) := by
    unfold LLVM2Lean.IR.Mem.free
    simp only [hqn, ite_false]
    rw [hk]
    simp [hlive, hkind]
  refine CodeSim4X.mono (fun _ _ _ h => ⟨⟨h.1.1, h.1.2.1, _, h.1.2.2⟩, h.2⟩) <| freeSite_core5E hE hM hL hfr gs hpad hplain n (.DTYPE_Base .DTYPE_Void) (string.ofString "free")
    _ anns md hint (by simpa using hpaI) hfa hra hmdv addr aid rfl
    (by rw [List.mapM_cons, hlx]; rfl) b addr
    (k.addr + (blockPtr b addr addr).off) (s.mem.setLive b .freed) hyoung hι
    (by constructor <;> simp) hapos
    (fun k' _ hk' _ _ => by rw [hk] at hk'; cases hk'; exact hsize) hheap
    (fun k' fam hk' hkd => by
      rw [hk] at hk'; cases hk'; rw [hkind] at hkd; cases hkd; rfl)
    (by simp [LLVM2Lean.IR.PPtr.addr?, LLVM2Lean.IR.Mem.addrOf, hk]) hr
    d dc _ [a] cc hd hb hrep hat0 hnf0 hpa0 ht rfl (by rw [hdty]) (by rw [hdty]) (by simp [hpsa]) hra' hrt
    htk rfl ?_
  intro p hp
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
  subst hp
  have hρ' : ρ[lvl]? = some (.ptr (.val (blockPtr b addr addr))) := hρ
  simp only [hav, LLVM2Lean.IR.Opd.eval_loc hρ']
  rfl

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops (blockPtr) in
open Equiv.Ops.HeapSite (PlainActs NofreeYoung) in
/-- **`NoFrag4Sites.freeCall_sim4X` with the internal counter**: `freeCall_sim5E` without the
`Mem.free` conjunct. -/
theorem freeCall_sim5X {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty))
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hM : Equiv.Ops.MemF3 μ σ s.mem)
    (hfr : s.mem.frames ≠ [])
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .free = none) (ht : m.mayRunThreads = false)
    (hok : freeCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hroot : ∃ x, freeArg? ins = some x ∧ FreeRoot μ σ s l x) :
    CodeSim4X (fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧
      FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  CodeSim4X.mono (fun _ _ _ h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩)
    (freeCall_sim5E cfg f fn lb o genv gs hE hI hlib hw hL hM hfr hpad hplain hdc hrep ht hok hdecl hroot)

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops (blockPtr) in
open Equiv.Ops.HeapSite (PlainActs NofreeYoung) in
/-- Rule 6: `freeCall_sim5E` gives back the reviewed `NoFrag4Sites.freeCall_sim4E` (drop the counter
conjunct), so F4's instances of that lemma are instances of this one's premises. -/
theorem freeCall_sim4E_of_5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty))
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hM : Equiv.Ops.MemF3 μ σ s.mem)
    (hfr : s.mem.frames ≠ [])
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .free = none) (ht : m.mayRunThreads = false)
    (hok : freeCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hroot : ∃ x, freeArg? ins = some x ∧ FreeRoot μ σ s l x) :
    CodeSim4X (fun μ' l' s' => SiteFrag μ s ex l μ' l' s' ∧ μ' = μ ∧
      ∃ p : LLVM2Lean.IR.Ptr, s.mem.free .malloc (.val p) = .ok s'.mem) cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  CodeSim4X.mono (fun _ _ _ h => h.1)
    (freeCall_sim5E cfg f fn lb o genv gs hE hI hlib hw hL hM hfr hpad hplain hdc hrep ht hok hdecl hroot)

/-! ## `llvm.memset`/`memcpy`/`memmove` -/

/-- **`MemIntrSim4.memIntr_sim4E` with the internal counter**: the same
call site; every ok state of the dispatch is `s.setMem m'`, so the counter is kept (`rfl` at
`hsame` and at the site lemmas' result callbacks). -/
theorem memIntr_sim5E {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l) (hBK : BlockSane4 μ s.mem) :
    CodeSim4X (fun μ' l' s' => ((SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) ∧ FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
  obtain ⟨n0, s0, i, a0, a1, a2, e3, at3, anns, fty, largs, tk, rfl, rfl, hi, he, rfl, hpa, hfa, hra,
    hmd, hat, htk, hlen, hpar, hret, hsg, hA⟩ := Equiv.Corr.memIntrCall_parts hI hok hw
  have hck := (Equiv.Sim.Instr.Inst.wf_ok hw).1
  have hsame : ((SiteFrag μ s ex l μ l (s.setMem s.mem) ∧ μ = μ) ∧
      ∀ b, (s.setMem s.mem).mem.meta? b = s.mem.meta? b) ∧
      FVM.HasTicks.tick (s.setMem s.mem) .int = FVM.HasTicks.tick s .int :=
    ⟨⟨⟨SiteFrag.same (Equiv.Sim.NoFrag4Code.NoNewFrag.refl _) rfl, rfl⟩, fun _ => rfl⟩, rfl⟩
  obtain ⟨⟨dt0, e0⟩, pas0⟩ := a0
  obtain ⟨⟨dt1, e1⟩, pas1⟩ := a1
  obtain ⟨⟨dt2, e2⟩, pas2⟩ := a2
  rcases hA with _ | ⟨-, -, ht0, hO0, hA⟩
  rename_i la0 largs
  rcases hA with _ | ⟨-, -, ht1, hO1, hA⟩
  rename_i la1 largs
  rcases hA with _ | ⟨-, -, ht2, hO2, hA⟩
  rename_i la2 largs
  rcases hA with _ | ⟨-, -, ht3, hO3, hA⟩
  rename_i la3 largs
  rcases hA with _ | _
  have hc : ∀ a ∈ [la0, la1, la2, la3], LLVM2Lean.IR.Opd.check m Γ a.val a.ty = .ok () := by
    intro a ha; exact hck (a.val, a.ty) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; simp only [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; rcases ha with rfl | rfl | rfl | rfl <;> simp)
  have hx : ∀ y, ex = some y → Equiv.Corr.mentionsD y e0 = false ∧ Equiv.Corr.mentionsD y e1 = false ∧
      Equiv.Corr.mentionsD y e2 = false ∧ Equiv.Corr.mentionsD y e3 = false := by
    intro y hy; have := hxa y hy
    simp only [Equiv.Corr.instrMentionsD, Bool.or_eq_false_iff, List.any_cons, List.any_nil,
      Bool.or_false] at this
    exact this.2
  have hg : ∀ e ∈ [e0, e1, e2], GlobalOpd m e := by
    intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl
    · exact hgo (dt0, e) (by simp [Equiv.Corr.instrOpdsD])
    · exact hgo (dt1, e) (by simp [Equiv.Corr.instrOpdsD])
    · exact hgo (dt2, e) (by simp [Equiv.Corr.instrOpdsD])
  obtain ⟨w, hw0, hsg⟩ := hsg
  simp only [List.map_cons, List.map_nil] at hpar
  have ht3' := TyRel.unique ht3 (.int .xH)
  obtain ⟨vsz, vol, hav3, hev3, hpv3⟩ := volArg hO3 he l genv ρ o s μ.ι
  rcases hsg with ⟨rfl, hp⟩ | ⟨hi', hp⟩
  · rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, hq2, -⟩ := hpar
    obtain rfl := tyRel_ptr_inv ht0 hq0.symm
    obtain ⟨sz1, rfl, hsz1⟩ := tyRel_int_inv ht1 hq1.symm
    obtain ⟨sz2, rfl, rfl⟩ := tyRel_int_inv ht2 hq2.symm
    obtain rfl : sz1 = 8 := Pos.toNat_inj (hsz1.trans rfl)
    have hc0 := hc la0 (by simp); rw [← hq0] at hc0
    have hc1 := hc la1 (by simp); rw [← hq1] at hc1
    have hc2 := hc la2 (by simp); rw [← hq2] at hc2
    obtain ⟨a0, w0, hav0, hev0, hcase0⟩ := ptrArg o hE hO0 hL (fun y hy => (hx y hy).1) hG (hg e0 (by simp)) hc0
    obtain ⟨dv1, v1, hav1, hev1, hpv1, hcase1⟩ := intArg o s genv hE hO1 hc1
    obtain ⟨dv2, v2, hav2, hev2, hpv2, hcase2⟩ := intArg o s genv hE hO2 hc2
    have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some .Intr_memset := by
      unfold Equiv.Corr.memIntr? at hi
      split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
    have hnullG := memIntr_sim4_nullX (P := fun μ' l' s' => ((SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) ∧ FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg f fn lb o genv _ hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA
      hVf hfr gs hpad hG hgo hNF hsame
    rcases hcase0 with hpz | ⟨addr, aid, b, base, k, rfl, hι, rfl, hlp, hk, hpd, hpv0, hnf0⟩
    · exact hnullG ⟨_, hi, .inl ⟨(.DTYPE_Base .DTYPE_Pointer, e0), true, a0,
        by simp [Equiv.Whole.GlueF4.intrAccesses], hav0, hpz⟩⟩
    refine hcase2.elim (fun ⟨x, h1, h2⟩ => ?_) (fun ⟨h1, _⟩ => hnullG ⟨_, hi, .inr ⟨_, _, rfl, h1 ▸ hav2⟩⟩)
    subst h1 h2
    by_cases h0 : Vellvm.Numeric.Integers.unsigned sz2 x = 0
    · exact memIntr_sim4_len0X (P := fun μ' l' s' => ((SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) ∧ FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg f fn lb o genv _ hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA
        hVf hfr gs hpad hG hgo hNF hsame ⟨_, _, _, _, _, hi, rfl, hav2, rfl, h0, fun a w' ha => by
          simp [Equiv.Whole.GlueF4.intrAccesses] at ha; obtain ⟨rfl, rfl⟩ := ha
          exact ⟨addr, aid, b, base, hav0, hι, hlp⟩⟩
    have hnb : (Equiv.Bridge.Int.toBV sz2 x).toNat = (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat := by
      rw [Equiv.Bridge.Int.unsigned_toInt]; simp
    have hpos : 0 < (Vellvm.Numeric.Integers.unsigned sz2 x).toInt := by
      have h1 := (Equiv.Bridge.Int.unsigned_range sz2 x).1
      have h2 : (Vellvm.Numeric.Integers.unsigned sz2 x).toInt ≠ 0 := fun h => h0 (Z.toInt_inj (h.trans rfl))
      omega
    by_cases hY : IntrAccessX μ s.mem (Equiv.Ops.vptr (addr, some [aid]))
        (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat true
    · refine .inr (.inr ⟨[], [], _, [], _, μ, l, ρ, σ, s, rfl, rfl, rfl,
        Equiv.Sim.InstrF4Mem.CodeOk4.refl hE hM hL hfr, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, .inr (.inr (.inr ?_))⟩)
      exact ⟨_, (.DTYPE_Base .DTYPE_Pointer, e0), true, _, _, _, .DVALUE_I sz2 x, _, hi,
        by simp [Equiv.Whole.GlueF4.intrAccesses], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav0, hY⟩
    by_cases hX : BlockExcused μ aid k (addr.toInt - base.toInt)
        (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat 1 true
    · exact memIntr_sim4_restX (P := fun μ' l' s' => ((SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) ∧ FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg f fn lb o genv _ hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA
        hVf hfr gs hpad hG hgo hNF hBK ⟨_, (.DTYPE_Base .DTYPE_Pointer, e0), true, _, _, _, .DVALUE_I sz2 x, _, hi,
          by simp [Equiv.Whole.GlueF4.intrAccesses], rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav0,
          ⟨addr, aid, b, base, k, rfl, hι, hk, hX⟩, hY⟩
    obtain ⟨⟨hlo, hoff⟩, -, hacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hk hX
    have hlo' : base.toInt ≤ addr.toInt := by omega
    rw [← hnb] at hacc
    rcases hcase1 with ⟨v, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine memsetSite_sim4E hE hM hL hfr gs hpad n0 _ s0 _ anns md hint hpa hfa hra hmd addr aid b base hι
        hlo' hoff v sz2 x vsz vol rfl ?_ fty _ _ _ _ hp hret hbulk _ _ _ hnb (fun _ => hacc) hat htk rfl ?_ hA (fun _ hB hm => ⟨⟨⟨SiteFrag.same hB rfl, rfl⟩, hm⟩, rfl⟩)
      · simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl
      · intro p hp'
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl
        · exact ⟨hev0, hpv0⟩
        · exact ⟨run_of_evalsTo hev1, hpv1⟩
        · exact ⟨run_of_evalsTo hev2, hpv2⟩
        · exact ⟨hev3, hpv3⟩
    · refine memsetSite_sim4_poisonE hE hM hL hfr gs hpad n0 _ s0 _ anns md hint hpa hfa hra hmd addr aid b base hι
        hlo' hoff sz2 x vsz vol rfl ?_ fty _ _ _ _ hp hret hbulk _ _ _ hnb (fun _ => hacc) hat htk rfl ?_ hA (fun _ hB hm => ⟨⟨⟨SiteFrag.same hB rfl, rfl⟩, hm⟩, rfl⟩)
      · simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl
      · intro p hp'
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl
        · exact ⟨hev0, hpv0⟩
        · exact ⟨run_of_evalsTo hev1, hpv1⟩
        · exact ⟨run_of_evalsTo hev2, hpv2⟩
        · exact ⟨hev3, hpv3⟩
  · rw [hp] at hpar
    simp only [List.cons.injEq, and_true] at hpar
    obtain ⟨hq0, hq1, hq2, -⟩ := hpar
    obtain rfl := tyRel_ptr_inv ht0 hq0.symm
    obtain rfl := tyRel_ptr_inv ht1 hq1.symm
    obtain ⟨sz2, rfl, rfl⟩ := tyRel_int_inv ht2 hq2.symm
    have hc0 := hc la0 (by simp); rw [← hq0] at hc0
    have hc1 := hc la1 (by simp); rw [← hq1] at hc1
    have hc2 := hc la2 (by simp); rw [← hq2] at hc2
    obtain ⟨a0, w0, hav0, hev0, hcase0⟩ := ptrArg o hE hO0 hL (fun y hy => (hx y hy).1) hG (hg e0 (by simp)) hc0
    obtain ⟨a1, w1, hav1, hev1, hcase1⟩ := ptrArg o hE hO1 hL (fun y hy => (hx y hy).2.1) hG (hg e1 (by simp)) hc1
    obtain ⟨dv2, v2, hav2, hev2, hpv2, hcase2⟩ := intArg o s genv hE hO2 hc2
    have hacs : Equiv.Whole.GlueF4.intrAccesses i [(.DTYPE_Base .DTYPE_Pointer, e0),
        (.DTYPE_Base .DTYPE_Pointer, e1), (.DTYPE_Base (.DTYPE_I sz2), e2), (.DTYPE_Base (.DTYPE_I .xH), e3)] =
        [((.DTYPE_Base .DTYPE_Pointer, e0), true), ((.DTYPE_Base .DTYPE_Pointer, e1), false)] := by
      rcases hi' with rfl | rfl <;> rfl
    have hnullG := memIntr_sim4_nullX (P := fun μ' l' s' => ((SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) ∧ FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg f fn lb o genv _ hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA
      hVf hfr gs hpad hG hgo hNF hsame
    rcases hcase0 with hpz | ⟨da, daid, db, dbase, dk, rfl, hdι, rfl, hdlp, hdk, -, hpv0, -⟩
    · exact hnullG ⟨_, hi, .inl ⟨(.DTYPE_Base .DTYPE_Pointer, e0), true, _,
        by simp [hacs], hav0, hpz⟩⟩
    rcases hcase1 with hpz | ⟨sa, said, sb, sbase, sk, rfl, hsι, rfl, hslp, hsk, hspd, hpv1, hsnf⟩
    · exact hnullG ⟨_, hi, .inl ⟨(.DTYPE_Base .DTYPE_Pointer, e1), false, _,
        by simp [hacs], hav1, hpz⟩⟩
    refine hcase2.elim (fun ⟨x, h1, h2⟩ => ?_) (fun ⟨h1, _⟩ => hnullG ⟨_, hi, .inr ⟨_, _, rfl, h1 ▸ hav2⟩⟩)
    subst h1 h2
    by_cases h0 : Vellvm.Numeric.Integers.unsigned sz2 x = 0
    · exact memIntr_sim4_len0X (P := fun μ' l' s' => ((SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) ∧ FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg f fn lb o genv _ hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA
        hVf hfr gs hpad hG hgo hNF hsame ⟨_, _, _, _, _, hi, rfl, hav2, rfl, h0, fun a w' ha => by
          simp only [List.map_cons, List.map_nil, hacs, List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at ha
          rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨da, daid, db, dbase, hav0, hdι, hdlp⟩
          · exact ⟨sa, said, sb, sbase, hav1, hsι, hslp⟩⟩
    have hnb : (Equiv.Bridge.Int.toBV sz2 x).toNat = (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat := by
      rw [Equiv.Bridge.Int.unsigned_toInt]; simp
    have hpos : 0 < (Vellvm.Numeric.Integers.unsigned sz2 x).toInt := by
      have h1 := (Equiv.Bridge.Int.unsigned_range sz2 x).1
      have h2 : (Vellvm.Numeric.Integers.unsigned sz2 x).toInt ≠ 0 := fun h => h0 (Z.toInt_inj (h.trans rfl))
      omega
    have hexc : ∀ (a : dtyp × exp dtyp) (wr : Bool) (av : dvalue),
        (a, wr) ∈ Equiv.Whole.GlueF4.intrAccesses i [(.DTYPE_Base .DTYPE_Pointer, e0),
          (.DTYPE_Base .DTYPE_Pointer, e1), (.DTYPE_Base (.DTYPE_I sz2), e2), (.DTYPE_Base (.DTYPE_I .xH), e3)] →
        Equiv.Sim.LocalsLive4.atomVal4 l genv (some a.1) a.2 = some av →
        IntrAccessX μ s.mem av (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat wr →
        CodeSim4X (fun μ' l' s' => ((SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) ∧ FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg m f fn lb o genv μ sc Γ ex l ρ σ s
          [((IVoid n0, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name s0)))
            [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base DTYPE_Pointer, e1), pas1),
              ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] anns []), md)]
          [Inst.call { callee := LLVM2Lean.IR.Callee.intrinsic i, fty := fty, args := [la0, la1, la2, la3], tail := tk }] := fun a wr av ha hav hX =>
      .inr (.inr ⟨[], [], _, [], _, μ, l, ρ, σ, s, rfl, rfl, rfl,
        Equiv.Sim.InstrF4Mem.CodeOk4.refl hE hM hL hfr, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, .inr (.inr (.inr
        ⟨_, a, wr, _, _, _, .DVALUE_I sz2 x, av, hi, ha, rfl, (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos,
          hav, hX⟩))⟩)
    by_cases hYd : IntrAccessX μ s.mem (Equiv.Ops.vptr (da, some [daid]))
        (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat true
    · exact hexc (DTYPE_Base DTYPE_Pointer, e0) true _ (by simp [hacs]) hav0 hYd
    by_cases hYs : IntrAccessX μ s.mem (Equiv.Ops.vptr (sa, some [said]))
        (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat false
    · exact hexc (DTYPE_Base DTYPE_Pointer, e1) false _ (by simp [hacs]) hav1 hYs
    have hrest : ∀ (a : dtyp × exp dtyp) (wr : Bool) (av : dvalue),
        (a, wr) ∈ Equiv.Whole.GlueF4.intrAccesses i [(.DTYPE_Base .DTYPE_Pointer, e0),
          (.DTYPE_Base .DTYPE_Pointer, e1), (.DTYPE_Base (.DTYPE_I sz2), e2), (.DTYPE_Base (.DTYPE_I .xH), e3)] →
        Equiv.Sim.LocalsLive4.atomVal4 l genv (some a.1) a.2 = some av →
        AccessExcused μ s.mem av (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat 1 wr →
        ¬ IntrAccessX μ s.mem av (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat wr →
        CodeSim4X (fun μ' l' s' => ((SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) ∧ FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg m f fn lb o genv μ sc Γ ex l ρ σ s
          [((IVoid n0, INSTR_Call (DTYPE_Base DTYPE_Void, EXP_Ident (ID_Global (Name s0)))
            [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base DTYPE_Pointer, e1), pas1),
              ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] anns []), md)]
          [Inst.call { callee := LLVM2Lean.IR.Callee.intrinsic i, fty := fty, args := [la0, la1, la2, la3], tail := tk }] :=
      fun a wr av ha hav hX hY =>
        memIntr_sim4_restX (P := fun μ' l' s' => ((SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) ∧ FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg f fn lb o genv _ hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA
          hVf hfr gs hpad hG hgo hNF hBK ⟨_, a, wr, _, _, _, .DVALUE_I sz2 x, av, hi, ha, rfl,
            (atomVal4_int hO2 l genv _) ▸ hav2, rfl, hpos, hav, hX, hY⟩
    by_cases hXd : BlockExcused μ daid dk (da.toInt - dbase.toInt)
        (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat 1 true
    · exact hrest (DTYPE_Base DTYPE_Pointer, e0) true _ (by simp [hacs]) hav0 ⟨da, daid, db, dbase, dk, rfl, hdι, hdk, hXd⟩ hYd
    by_cases hXs : BlockExcused μ said sk (sa.toInt - sbase.toInt)
        (Vellvm.Numeric.Integers.unsigned sz2 x).toInt.toNat 1 false
    · exact hrest (DTYPE_Base DTYPE_Pointer, e1) false _ (by simp [hacs]) hav1 ⟨sa, said, sb, sbase, sk, rfl, hsι, hsk, hXs⟩ hYs
    obtain ⟨⟨hdlo, hdoff⟩, -, hdacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hdk hXd
    obtain ⟨⟨hslo, hsoff⟩, -, hsacc⟩ := Equiv.Sim.InstrF3.accessOk_of_not_blockExcused hsk hXs
    have hdlo' : dbase.toInt ≤ da.toInt := by omega
    have hslo' : sbase.toInt ≤ sa.toInt := by omega
    rw [← hnb] at hdacc hsacc
    have hdvs : List.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2)
        [((DTYPE_Base DTYPE_Pointer, e0), pas0), ((DTYPE_Base DTYPE_Pointer, e1), pas1),
          ((DTYPE_Base (DTYPE_I sz2), e2), pas2), ((DTYPE_Base (DTYPE_I .xH), e3), at3)] =
        some [.DVALUE_Base (.DVALUE_Pointer (da, some [daid])), .DVALUE_Base (.DVALUE_Pointer (sa, some [said])),
          .DVALUE_Base (.DVALUE_I sz2 x), .DVALUE_Base (.DVALUE_I vsz vol)] := by
      simp only [List.mapM_cons, List.mapM_nil, hav0, hav1, hav2, hav3]; rfl
    have hev : ∀ p ∈ [la0, la1, la2, la3].zip [Val.ptr (.val (Equiv.Ops.blockPtr db da dbase)),
        .ptr (.val (Equiv.Ops.blockPtr sb sa sbase)), .int sz2.toNat (.val (Equiv.Bridge.Int.toBV sz2 x)),
        .int 1 (.val 0)],
        (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
      intro p hp'
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact ⟨hev0, hpv0⟩
      · exact ⟨hev1, hpv1⟩
      · exact ⟨run_of_evalsTo hev2, hpv2⟩
      · exact ⟨hev3, hpv3⟩
    have hnopad : ∀ j < (Equiv.Bridge.Int.toBV sz2 x).toNat,
        μ.pad sb ((Equiv.Ops.blockPtr sb sa sbase).off.toNat + j) = false := fun j _ => hspd _
    have hsrc : ∀ k, s.mem.meta? db = some k → k.kind = .stack → ∀ j < (Equiv.Bridge.Int.toBV sz2 x).toNat,
        ∀ q jj as, s.mem.byteAt sb ((Equiv.Ops.blockPtr sb sa sbase).off.toNat + j) ≠ .frag q jj as :=
      fun _ _ _ _ _ q jj as => hsnf hNF _ q jj as
    have hsrc' : ∀ sp, (LLVM2Lean.IR.PPtr.val (Equiv.Ops.blockPtr sb sa sbase)) = .val sp →
        ∀ o q jj as, s.mem.byteAt sp.blk o ≠ .frag q jj as := by
      intro sp hsp o q jj as; cases hsp; exact hsnf hNF o q jj as
    rcases hi' with rfl | rfl
    · have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some .Intr_memcpy := by
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
      exact memcpySite_sim4X hE hM hL hfr gs hpad n0 _ s0 _ anns md hint hpa hfa hra hmd da daid db dbase hdι
        hdlo' hdoff sa said sb sbase hsι hslo' hsoff sz2 x vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ _ hnb
        (fun _ => hdacc) (fun _ => hsacc) hnopad hsrc hat htk rfl hev hA
        (fun _ h => ⟨⟨⟨SiteFrag.same (noNewFrag_memmove (LLVMKit.MemOps.memmove_of_memcpy h) hsrc') rfl, rfl⟩,
          Equiv.Ops.metaSame_memcpy h⟩, rfl⟩)
    · have hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s0 = some .Intr_memmove := by
        unfold Equiv.Corr.memIntr? at hi
        split at hi <;> first | (cases hi; done) | (rename_i h; exact h)
      exact memmoveSite_sim4X hE hM hL hfr n0 _ s0 _ anns md hint hpa hfa hra hmd da daid db dbase hdι
        hdlo' hdoff sa said sb sbase hsι hslo' hsoff sz2 x vsz vol rfl hdvs fty _ _ _ _ hp hret hbulk _ _ _ hnb
        (fun _ => hdacc) (fun _ => hsacc) hnopad hsrc hat htk rfl hev hA
        (fun _ h => ⟨⟨⟨SiteFrag.same (noNewFrag_memmove h hsrc') rfl, rfl⟩, Equiv.Ops.metaSame_memmove h⟩, rfl⟩)

/-- **`MemIntrSim4.memIntr_sim4X` with the internal counter**: `memIntr_sim5E` without the meta
conjunct. -/
theorem memIntr_sim5X {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l) (hBK : BlockSane4 μ s.mem) :
    CodeSim4X (fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int) cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  (memIntr_sim5E cfg f fn lb o genv n hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA hVf hfr gs hpad hG hgo hNF hBK).mono
    (fun _ _ _ h => ⟨h.1.1, h.2⟩)

/-- Rule 6: `memIntr_sim5E` gives back the reviewed `MemIntrSim4.memIntr_sim4E` (drop the counter
conjunct), so F4's instances of that lemma are instances of this one's premises. -/
theorem memIntr_sim4E_of_5 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env) (n : string)
    (hb : cfg.budget = none) (hbulk : cfg.bulkLimit = none)
    (hE : EnvRel μ.ι sc Γ l ρ) (hI : InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some n)
    (hn : n ≠ string.ofString "malloc" ∧ n ≠ string.ofString "free")
    (hok : Equiv.Corr.memIntrCallOk (id, ins) = true)
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive4 μ s.mem ex l ρ)
    (hxa : ∀ y, ex = some y → instrMentionsD y ins = false)
    (hM : MemF3 μ σ s.mem) (hA : s.accessFree = true)
    (hVf : ∃ fs fr, σ.state_memory_stack.Memory_stack_frame_stack = .Snoc fs fr)
    (hfr : s.mem.frames ≠ [])
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) (hpad : μ.PadOf gs)
    (hG : GlobalsLive4 μ m genv s)
    (hgo : ∀ a ∈ Equiv.Corr.instrOpdsD ins, GlobalOpd m a.2)
    (hNF : NoFrag4 μ s ex l) (hBK : BlockSane4 μ s.mem) :
    CodeSim4X (fun μ' l' s' => (SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) ∧ ∀ b, s'.mem.meta? b = s.mem.meta? b) cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  (memIntr_sim5E cfg f fn lb o genv n hb hbulk hE hI hlib hn hok hN hw hL hxa hM hA hVf hfr gs hpad hG hgo hNF hBK).mono
    (fun _ _ _ h => h.1)

end Block

end Equiv.Whole.LibSiteF5b
