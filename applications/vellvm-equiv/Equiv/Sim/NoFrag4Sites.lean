import Equiv.Sim.MallocSim4
import Equiv.Sim.NoFrag4Mem
import Equiv.Sim.CodeSim4X
import Equiv.Ops.HeapCallAddrs
import Equiv.Whole.RunHypF3Align

/-!
# NoFrag4 at the `malloc` and `free` call sites

`MallocSim4.mallocCall_sim4` and `FreeSim4.freeCall_sim4` with `CodeSim4.SiteFrag` in their ok
alternative (`CodeSim4.CodeSim4X`): what `RelF4Walk.noFrag4_lib`/`calleeKeep4_lib'` need at the
step's result beside `CodeOk4`, and `NoFrag4` itself carried across the step.

* `free`: no byte written (`NoFrag4Mem.noNewFrag_free`), `μ` and the locals kept, the address
  table kept (`HeapSite.freeSite_run_addrs`): `SiteFrag.same`.
* `malloc`: no old byte changes and the fresh block reads as poison (`NoFrag4Mem.byteAt_malloc`),
  the address table kept (`HeapSite.mallocSite_run_addrs`), the newly mapped allocation lands on the
  fresh block, and `NoFrag4` by `NoFrag4Mem.noFrag4_malloc_extend`.

The proofs are `mallocSite_core4`/`freeSite_core4`'s and `mallocCall_sim4`/`freeCall_sim4`'s, with
the `SiteFrag` conjunct added at the ok witness (duplication: kept apart so that the reviewed
`CodeSim4` statements stay as they are; `CodeSim4X.to4` recovers them).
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
set_option autoImplicit false

namespace Equiv.Sim.NoFrag4Sites

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Block
variable [Who]

/-! ## `free` -/

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops (blockPtr) in
open Equiv.Ops.HeapSite (PlainActs NofreeYoung) in
/-- **`FreeSim4.freeSite_core4` with `SiteFrag`** (`CodeSim4X`'s ok alternative): no byte written
(`NoFrag4Mem.noNewFrag_free`), the address table kept (`HeapSite.freeSite_run_addrs`), `μ` and the
locals kept. The rest as `freeSite_core4`: a `free` of the start of a `malloc` block at F4: Vellvm's
`call void @fname(ptr x)` with `fname` the `free` intrinsic and `x` evaluating to
`(addr, some [aid])`, LLVM2Lean's plain call of the `free` declaration `d` with the argument
`blockPtr b addr base`. The premises are `HeapCallSim4.freeCall_exec`'s (the root `hι`/`hapos`/
`hyoung`/`hfam`, the not-yet-freed `hr`, the heap-map entry `hroot`) and the Vellvm call shape. -/
theorem freeSite_core4E {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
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
    CodeSim4X (fun μ' l' s' => SiteFrag μ s ex l μ' l' s' ∧ μ' = μ ∧
        s.mem.free .malloc (.val (blockPtr b addr base)) = .ok s'.mem) cfg m f fn lb o genv μ sc Γ ex l ρ σ s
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
    hVf, hLf, ?_, ?_⟩, hsf, rfl, by rw [hm]; exact hr⟩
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
/-- `freeSite_core4E` without the `Mem.free` conjunct. -/
theorem freeSite_core4X {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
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
    CodeSim4X (fun μ' l' s' => SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] :=
  CodeSim4X.mono (fun _ _ _ h => ⟨h.1, h.2.1⟩) (freeSite_core4E hE hM hL0 hfr gs hpad hplain n dt fname args
    anns md hint hpa hfa hra hmd addr aid hl hdvs b base a m' hyoung hι hoff hapos hD4 hroot hfam hp hr d dc fty
    largs cc hd hb hrep hat0 hnf0 hpa0 ht hty hva hret hat hra' hrt htk hlen hev)

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops (blockPtr) in
open Equiv.Ops.HeapSite (PlainActs NofreeYoung) in
/-- **`FreeSim4.freeCall_sim4` with `SiteFrag`**: the same premises; the
ok alternative also gives `SiteFrag` and `μ' = μ` (`freeSite_core4X`). `CodeSim4X.to4` gives back
`freeCall_sim4`'s conclusion. -/
theorem freeCall_sim4E {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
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
      ∃ p : LLVM2Lean.IR.Ptr, s.mem.free .malloc (.val p) = .ok s'.mem) cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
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
  refine CodeSim4X.mono (fun _ _ _ h => ⟨h.1, h.2.1, _, h.2.2⟩) <| freeSite_core4E hE hM hL hfr gs hpad hplain n (.DTYPE_Base .DTYPE_Void) (string.ofString "free")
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
/-- `freeCall_sim4E` without the `Mem.free` conjunct. -/
theorem freeCall_sim4X {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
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
    CodeSim4X (fun μ' l' s' => SiteFrag μ s ex l μ' l' s' ∧ μ' = μ) cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] :=
  CodeSim4X.mono (fun _ _ _ h => ⟨h.1, h.2.1⟩)
    (freeCall_sim4E cfg f fn lb o genv gs hE hI hlib hw hL hM hfr hpad hplain hdc hrep ht hok hdecl hroot)

/-! ## `malloc` -/

/-- **The allocation a `malloc` site adds** (for `walk_step4_lib'`'s new log entry
`GlueF4.logAfterLib`, `LogMatch`, `HeapLogged`, `AlignInv`): the result local `x` holds a pointer to
a fresh allocation `aid` (unmapped in `μ`), mapped in `μ'` to a `malloc` heap block `b` at Vellvm's
base, of `μ'`-size `L` (the request); the block's alignment and the base are multiples of `8`
(Vellvm's `malloc` alignment, `RunHypF3.next_key_dvd`); and `aid` is the only newly mapped
allocation. -/
def MallocNew (x : local_id) (L : Nat) (μ μ' : MemMap) (l' : local_env) (s' : St) : Prop :=
  ∃ (base : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (k : LLVM2Lean.IR.BlockMeta),
    Maps.lookup x l' = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) ∧
    μ.ι.blockOf aid = none ∧ μ'.ι.blockOf aid = some (b, base) ∧
    s'.mem.meta? b = some k ∧ k.kind = .heap .malloc ∧
    μ'.size aid = L ∧ 8 ∣ k.align ∧ (8 : Int) ∣ base.toInt ∧
    ∀ a e, μ.ι.blockOf a = none → μ'.ι.blockOf a = some e → a = aid

/-- `MallocNew` at a `malloc` call `%x = call … @fname(t n)`, `L` the literal's value. -/
def MallocNewAt (ii : instr_id × instr dtyp) (μ μ' : MemMap) (l' : local_env) (s' : St) : Prop :=
  ∀ x dt fname t n anns pa, ii.1 = .IId x →
    ii.2 = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) [((t, .EXP_Integer n), pa)] anns [] →
    MallocNew x (Equiv.Corr.litInt n % 2 ^ 64).toNat μ μ' l' s'

/-- **LLVM2Lean's `malloc` result at a `malloc` site** (for `LibMemX`): the
result local `x` holds a pointer `(base, some [aid])` with `aid` mapped in `μ'` at `q`'s block, and
`Mem.malloc` of `L` bytes at alignment `16` (LLVM2Lean's `heapAlloc`) answered the non-null `q` with
the memory after the step. -/
def MallocMem (x : local_id) (L : Nat) (s : St) (μ' : MemMap) (l' : local_env) (s' : St) : Prop :=
  ∃ (q : LLVM2Lean.IR.Ptr) (c : Nat) (base : Z) (aid : N),
    Maps.lookup x l' = some (DVALUE_Base (DVALUE_Pointer (base, some [aid]))) ∧
    μ'.ι.blockOf aid = some (q.blk, base) ∧ q ≠ LLVM2Lean.IR.Ptr.null ∧
    s.mem.malloc .malloc L 16 true c = .ok (q, s'.mem)

/-- `MallocMem` at a `malloc` call `%x = call … @fname(t n)`, `L` the literal's value. -/
def MallocMemAt (ii : instr_id × instr dtyp) (s : St) (μ' : MemMap) (l' : local_env) (s' : St) : Prop :=
  ∀ x dt fname t n anns pa, ii.1 = .IId x →
    ii.2 = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) [((t, .EXP_Integer n), pa)] anns [] →
    MallocMem x (Equiv.Corr.litInt n % 2 ^ 64).toNat s μ' l' s'

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **`MallocSim4.mallocSite_core4` with `SiteFrag`** (`CodeSim4X`'s ok alternative): no byte
changes and the fresh block reads as poison (`NoFrag4Mem.byteAt_malloc`), the address table kept
(`HeapSite.mallocSite_run_addrs`), the one newly mapped allocation on the fresh block, and
`NoFrag4` by `NoFrag4Mem.noFrag4_malloc_extend`. The rest as `mallocSite_core4`: a `malloc` at F4: Vellvm's `%x = call ptr @fname(iN n)` with
`fname` the `malloc` intrinsic, LLVM2Lean's plain call of the `malloc` declaration `d` with the
argument `i64 nb`, `nb` the same unsigned value, `0 < nb`, LLVM2Lean's `Mem.malloc` answering
`(q, m')` (not `oom`, the oracle lets it succeed), and Vellvm's next address plus the request below
`2^62` (`hb`, `RunHypF3.AllocOk`'s address bound). The map grows by the fresh allocation
(`memF3_malloc`); `x` is bound to the related pointers on both sides. -/
theorem mallocSite_core4E {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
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
    CodeSim4X (fun μ' l' s' => SiteFrag μ s ex l μ' l' s' ∧ MallocNew x nb.toNat μ μ' l' s' ∧
        MallocMem x nb.toNat s μ' l' s')
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] := by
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
    hVf, hLf, ?_, ?_⟩, hsf, hnew, q, _, addr, aid, by rw [Equiv.Sim.RMLaw.lookup_add]; simp,
    by simp [MemMap.extend], hqn, by rw [hm]; exact hr⟩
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
/-- `mallocSite_core4E` without the `MallocMem` conjunct. -/
theorem mallocSite_core4X {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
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
    CodeSim4X (fun μ' l' s' => SiteFrag μ s ex l μ' l' s' ∧ MallocNew x nb.toNat μ μ' l' s')
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] :=
  CodeSim4X.mono (fun _ _ _ h => ⟨h.1, h.2.1⟩) (mallocSite_core4E hE hM hL0 hfr gs hpad hplain x hx dt fname args anns md hint hpa hfa hra hmd sz xv hl hdvs nb q m' hn hpos hmax hok hr hb d dc fty largs cc hd hbi hrep hat0 hpa0 ht hty hva hret hat hra' hrt htk hlen hev)

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **`MallocSim4.mallocCall_sim4` with `SiteFrag`**: the same premises; the
ok alternative also gives `SiteFrag` and `MallocNewAt` (`mallocSite_core4X`), the excused one
(`MallocBoundI`) is unchanged. `CodeSim4X.to4` gives back `mallocCall_sim4`'s conclusion. -/
theorem mallocCall_sim4E {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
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
      MallocMemAt (id, ins) s μ' l' s') cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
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
    refine CodeSim4X.mono (fun μ' l' s' h => ⟨h.1, hAt μ' l' s' h.2.1, hAtM μ' l' s' h.2.2⟩)
      (mallocSite_core4E hE hM hL hfr gs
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
    · simp only [InstrF2.atomVal2]
      simp [atomVal, denote_int_syntax_as_int, coerce_integer_to_int]; rfl
    · rw [hreq]; exact hAO

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- `mallocCall_sim4E` without the `MallocMemAt` conjunct. -/
theorem mallocCall_sim4X {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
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
  CodeSim4X.mono (fun _ _ _ h => ⟨h.1, h.2.1⟩)
    (mallocCall_sim4E cfg f fn lb o genv gs hE hI hlib hN hw hL hM hfr hpad hplain hdc hrep ht hok hcall hdecl)

end Block

end Equiv.Sim.NoFrag4Sites
