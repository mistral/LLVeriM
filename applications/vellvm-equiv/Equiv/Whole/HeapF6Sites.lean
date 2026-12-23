import Equiv.Whole.WalkLibF6
import Equiv.Whole.HeapF6Step
import Equiv.Whole.LibSiteF5
import Equiv.Whole.LibSiteF5b
import Equiv.Whole.OpWildF6

/-!
# F6's `malloc` call site (`CodeOk6L`, count `2`)

The F6 twin of `LibSiteF5.mallocSite_core5E`: the same Vellvm and LLVM2Lean call premises, with F6's
memory relation and oracle in place of F5's.

* `MemF6` for `MemF3`, `WalkOkF6.LocalsLive6` for `LocalsLive4`: `RelF6.memF6_malloc` and
  `RelF6.localsLive6_add_heap_extend` (`HeapF6Step`) for `MallocSim4.memF3_malloc` and
  `LocalsLive4.add_heap_extend`.
* The placement: LLVM2Lean's second read is answered with Vellvm's next address `c` (`hans`) under
  `F6.PlaceOk` (`hplace`, from `¬ F6.BadPlace`), so `RelF6.malloc_eq_vellvm` gives the block. F5's
  `2^62` address premise is not needed (`PlaceOk`'s bound below `argvLow`).
* `hna`: Vellvm's fresh id is not `argv`'s (`OtherIntrF6.not_argvAid_of_provGe2`).

The conclusion is `WalkLibF6.CodeOk6L` with the counter moved by `2` and the facts `LibSide6` needs
at a `malloc` head: the address table is kept, `NoFrag4Sites.MallocNew` (the one new allocation), and
the new heap block is visible, aligned and as large as the request.

`mallocCall_sim6` decodes the call (`InstRel.call`, `mallocCallOk`, the declarations' facts) and
gives `CodeSim6L 2` with `LibSide6` at `malloc`: the `malloc` case of
`OtherIntrF6.libStep6_heap`.

`free`: `freeSite_core6` is `LibSiteF5b.freeSite_core5E` with `MemF6`
(`memF6_free`, the map kept), `LocalsLive6` (`localsLive6_free`: the freed block's pointers stay
`HeapPtr`s of the same block, which `LocalsLive6` does not require alive) and `CodeLeaf6`'s first
alternative (a `void` call adds no local), with the counter unchanged and the address table kept.
`freeCall_sim6` decodes the call as `LibSiteF5b.freeCall_sim5E` does and gives `CodeSim6L 0` with
`LibSide6` at `free` (`libSide6_same`: the map is kept): the root case of `libStep6_heap`'s `free`
case, from `FreeSim4.FreeRoot` at the argument.

All four use only `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr Equiv.Sim.InstrF3 Equiv.Sim.CodeSim4
open Equiv.Bridge (PtrMap TyRel ValRel MemMap VState)
open Equiv.Corr (codeSlots slotOf)
open LLVM2Lean.IR (Env Ctx Val Inst Func Module FnId Label Ret M St Who SemCfg DeclId)
open FVM (Orc)
open Equiv.Sim.NoFrag4Sites (MallocNew)
open Equiv.Whole.RelF6 (MemF6 ArgvAid)
open Equiv.Whole.WalkOkF6 (LocalsLive6 CodeLeaf6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.HeapF6Sites

section Block
variable [Who]

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **F6's `malloc` call site** (module docstring): `LibSiteF5.mallocSite_core5E` with `MemF6`,
`LocalsLive6`, the placement answered with Vellvm's next address under `PlaceOk`, and the ok
alternative only (both sides allocate). -/
theorem mallocSite_core6 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild)
    (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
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
    -- the request and its answers
    (nb : BitVec 64)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned sz xv).toInt.toNat) (hpos : 0 < nb.toNat)
    (hmax : nb.toNat < LLVM2Lean.IR.Mem.maxAlloc)
    (hok : o.int (FVM.HasTicks.tick s .int) ≠ 1) {c : Int}
    (hc : c = (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8).toInt)
    (hplace : F6.PlaceOk σ nb.toNat F6.mallocAlignL c)
    (hna : ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    (hans : o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int) = c.toNat)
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
    ∃ (μ' : MemMap) (l' : local_env) (ρ' : Env) (σ' : VState) (s' : St),
      WalkLibF6.CodeOk6L cfg m f fn lb o genv μ sc Γ ex l ρ σ s
        [((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
        [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] μ' l' ρ' σ' s' wild ∧
      FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + 2 ∧
      s'.addrs = s.addrs ∧ MallocNew x nb.toNat μ μ' l' s' ∧
      (∀ aid b base k fam, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
        s'.mem.meta? b = some k → k.kind = .heap fam →
        k.hidden = false ∧ 0 < k.align ∧ μ'.size aid ≤ k.size) ∧
      (∀ aid b base, μ.ι.blockOf aid = none → μ'.ι.blockOf aid = some (b, base) →
        s'.mem.unnamedAt b = false) := by
  -- LLVM2Lean's block, at Vellvm's address
  obtain ⟨m', -, hL', -⟩ := Equiv.Whole.RelF6.malloc_eq_vellvm hM hplace hmax
  have hL16 : s.mem.malloc .malloc nb.toNat 16 true c.toNat =
      .ok (⟨s.mem.blocks.size, 0, []⟩, m') := hL'
  have hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int)) =
      .ok (⟨s.mem.blocks.size, 0, []⟩, m') := by rw [hans]; exact hL16
  generalize hqdef : (⟨s.mem.blocks.size, 0, []⟩ : LLVM2Lean.IR.Ptr) = q at hr hL'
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
    Equiv.Whole.RelF6.memF6_malloc hM gs hpad sz xv nb.toNat hn hpos hmax hc hplace hna hv hL'
  have hr16 : s.mem.malloc .malloc nb.toNat 16 true c.toNat = .ok (q, m') := hL'
  obtain ⟨hqb, hfresh, ⟨a, hk0⟩, hother, hfrm, -⟩ := LLVM2Lean.IR.Mem.malloc_fresh hr16 hqn
  have hmeta : ∀ b k, s.mem.meta? b = some k → m'.meta? b = some k := fun b k hk => by
    have hne : b ≠ q.blk := fun he => by rw [he, hfresh] at hk; cases hk
    rw [hother b hne]; exact hk
  have hpq : ∀ o, μ.pad q.blk o = false := fun o => by
    cases hp : μ.pad q.blk o
    · rfl
    · obtain ⟨k, hk, -⟩ := hM.padG _ _ hp
      rw [hfresh] at hk; cases hk
  -- the counter
  have htick : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int + 2 :=
    Equiv.Whole.LibSiteF5.mallocSite_run_tick m d dc nb (largs.map (·.ty)) {} o s q m' hd hbi hrep
      hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hok hmax hM.inv.wf.nonnull hr hmc
  have haddrs : s'.addrs = s.addrs := Equiv.Ops.HeapSite.mallocSite_run_addrs m d dc nb
    (largs.map (·.ty)) {} o s q m' hd hbi hrep hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht
    hok hmax hM.inv.wf.nonnull hr hmc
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
  refine ⟨_, Maps.add x (DVALUE_Base (DVALUE_Pointer (addr, some [aid]))) l,
    ρ.push (.ptr (.val q)), σ', s', ⟨hle, ?_, hm ▸ hM', ?_, ?_, AllocaFresh.single (fun _ _ h => by cases h),
    Equiv.Whole.GlueF6Step.CodeKeep6.of4 (CodeKeep4.of3 (CodeKeep.add (hm ▸ hmeta)
      (fun fr h0 b hb => ⟨fr, by rw [hm, hfrm]; exact h0, hb⟩)
      (fun _ fr h0 b hb => ⟨fr, by rw [hm, hfrm] at h0; exact h0, hb⟩))),
    hVf, hLf, ?_, ?_, ?_⟩, htick, haddrs, hnew, ?_, ?_⟩
  · have := WildPairsF6.EnvRel6.push (OpWildF6.envRel6_mono hle.ptrLe hE) hx Equiv.Bridge.TyRel.ptr
      hval fun _ => WildPairsF6.wildPair_alloc addr aid q
    simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy, hret] using this
  · rw [hm]
    exact Equiv.Whole.RelF6.localsLive6_add_heap_extend hL0 hle
      (Equiv.Sim.LocalsLive4.MetaKeep4.of_eq hmeta) hk0 rfl hpq
      (by simp [Equiv.Whole.RelF3.valNoprov]) x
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
  · intro y u hy hey addr' aid' hp
    rw [Equiv.Sim.RMLaw.lookup_add] at hy
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true, Option.some.injEq] at hy
      subst hy
      cases hp
      exact .inr (.inr (.inr haid))
    · simp only [hxy, ite_false] at hy
      exact .inl ⟨y, u, addr', hy, hey, hp⟩
  · intro aid' b base k fam h1 h2 hk hfam
    by_cases ha : aid' = aid
    · subst ha
      simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      rw [hm, hk0] at hk
      cases hk
      simp [MemMap.extend]
    · simp only [MemMap.extend, ha, ite_false] at h2; rw [h1] at h2; cases h2
  · intro aid' b base h1 h2
    by_cases ha : aid' = aid
    · subst ha
      simp only [MemMap.extend, ite_true, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      exact hm ▸ Equiv.Whole.RelF6Unnamed.unnamed_malloc_new hr16 hqn
    · simp only [MemMap.extend, ha, ite_false] at h2; rw [h1] at h2; cases h2

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
open Equiv.Sim.MallocSim4 in
/-- **F6's `malloc` call, decoded** (`LibSiteF5.mallocCall_sim5E` at F6): from `InstRel`'s `call`,
`mallocCallOk` and the declarations' facts, `mallocSite_core6` at the literal's size. The placement
`hplace` is stated for the literal of the call (it is `¬ F6.BadPlace`'s `malloc` disjunct at the
head); `hmax` follows from `PlaceOk`'s bound below `argvLow`. The conclusion is `CodeSim6L` at count
`2` with `LibSide6` at `malloc`. -/
theorem mallocCall_sim6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty)) {wild : Bool}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hI : Equiv.Corr.InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "malloc"))
    (hN : ((sc ++ [slotOf id]).filterMap _root_.id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hM : MemF6 μ σ s.mem wild)
    (hfr : s.mem.frames ≠ [])
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .malloc = none) (ht : m.mayRunThreads = false)
    (hcall : mallocCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .malloc →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hok : o.int (FVM.HasTicks.tick s .int) ≠ 1)
    (hplace : ∀ x dt fname t n anns pa, id = .IId x →
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) [((t, .EXP_Integer n), pa)] anns [] →
      F6.PlaceOk σ (Equiv.Corr.litInt n % 2 ^ 64).toNat F6.mallocAlignL
        (Equiv.Whole.RunHypF3.nextAddr σ 8))
    (hna : ¬ ArgvAid (Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance))
    (hans : o.int (FVM.HasTicks.tick (FVM.HasTicks.bump s .int) .int) =
      (Equiv.Whole.RunHypF3.nextAddr σ 8).toNat) :
    WalkLibF6.CodeSim6L 2 (WalkLibF6.LibSide6 ((id, ins), md) (string.ofString "malloc") μ s)
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] wild := by
  obtain ⟨x, dt, fname, t, n, anns, pa, rfl, rfl, hn0, han, hpaI⟩ := mallocCallOk_parts hcall
  have hpl := hplace x dt fname t n anns pa rfl rfl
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
  generalize hLit : Equiv.Corr.litInt n % 2 ^ 64 = L at hn0 hpl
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
  have hdvs : [((DTYPE_Base (DTYPE_I sz), EXP_Integer n), pa)].mapM
      (fun p => atomVal l (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_I sz
        (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax n)))] := by
    simp [atomVal, denote_int_syntax_as_int, coerce_integer_to_int]; rfl
  have hpl' : F6.PlaceOk σ (Equiv.Corr.litBV 64 n).toNat F6.mallocAlignL
      (Equiv.Whole.RunHypF3.nextAddr σ 8) := by rw [hnb]; exact hpl
  have hmax : (Equiv.Corr.litBV 64 n).toNat < LLVM2Lean.IR.Mem.maxAlloc := by
    have h1 := hpl'.2.2.2.1
    have h2 : F6.argvLow = 2 ^ 46 := rfl
    have h3 : LLVM2Lean.IR.Mem.maxAlloc = 2 ^ 63 := rfl
    omega
  have hAt : ∀ μ' l' s', MallocNew x (Equiv.Corr.litBV 64 n).toNat μ μ' l' s' →
      Equiv.Sim.NoFrag4Sites.MallocNewAt
        ((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))))
        [((DTYPE_Base (DTYPE_I sz), EXP_Integer n), pa)] anns []) : instr_id × instr dtyp)
        μ μ' l' s' := by
    intro μ' l' s' h x' dt' fname' t' n' anns' pa' e1 e2
    cases e1; cases e2
    rw [hLit, ← hnb]; exact h
  have hev : ∀ p ∈ [a].zip [LLVM2Lean.IR.Val.int 64 (.val (Equiv.Corr.litBV 64 n))],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) := by
    intro p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    simp only [hav, const_int_64 n _ h64, LLVM2Lean.IR.Opd.eval_const, LLVM2Lean.IR.Const.eval_int]
    rfl
  obtain ⟨μ', l', ρ', σ', s', hok', htk, haddrs, hnew, hheap, hunn⟩ := mallocSite_core6 hE hM hL hfr gs hpad
    hplain x hx dt _ _ anns md hint (by simpa using hpaI) hfa hra hmdv
    sz _ rfl hdvs (Equiv.Corr.litBV 64 n) (by rw [hnb, hun]) (by rw [hnb]; omega) hmax
    hok rfl hpl' hna hans d dc _ [a] cc hd hb hrep hat0 hpa0 ht rfl (by rw [hdty]) (by rw [hdty])
    (by simp [hpsa]) hra' hrt htk rfl hev
  exact .inl ⟨μ', l', ρ', σ', s', hok', htk, haddrs,
    ⟨fun _ => hAt μ' l' s' hnew, fun h => absurd rfl h⟩, hheap, hunn⟩

/-- **A `void` call's `.unit` keeps `LocalsLive6`** at every `wild` (`valNoprov .unit = false`). -/
theorem localsLive6_push_unit {μ : MemMap} {m : LLVM2Lean.IR.Mem} {ex : Option local_id}
    {l : local_env} {ρ : Env} {wild : Bool} (h : LocalsLive6 μ m ex l ρ wild) :
    LocalsLive6 μ m ex l (ρ.push .unit) wild := by
  cases wild
  · refine ⟨h.1, fun u hu => ?_⟩
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact h.2 u hu
    · simp [Equiv.Whole.RelF3.valNoprov]
  · exact ⟨h.1, trivial⟩

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops (blockPtr) in
open Equiv.Ops.HeapSite (PlainActs NofreeYoung) in
open Equiv.Sim.FreeSim4 in
/-- **F6's `free` call site** (`LibSiteF5b.freeSite_core5E` at F6): `MemF6` by `RelF6.memF6_free`,
`LocalsLive6` by `RelF6.localsLive6_free`, `CodeLeaf6` by the old locals (no local is written). The
map is kept, the counter is kept (`LibSiteF5b.free_call_tick5`) and so is the address table. -/
theorem freeSite_core6 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad : PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild Ad)
    (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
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
    ∃ (ρ' : Env) (σ' : VState) (s' : St),
      WalkLibF6.CodeOk6L cfg m f fn lb o genv μ sc Γ ex l ρ σ s
        [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
        [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] μ l ρ' σ' s' wild Ad ∧
      FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int ∧ s'.addrs = s.addrs := by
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
  have ha0 : a ≠ 0 := by
    intro h0; subst h0
    exact Equiv.Ops.addrOf_ne_zero_of_free hM.inv.wf hb0 hr
      (by rw [← LLVM2Lean.IR.PPtr.addr?_val]; exact hp)
  have haddrs : s'.addrs = s.addrs := Equiv.Ops.HeapSite.freeSite_run_addrs m d dc (blockPtr b addr base) a
    (largs.map (·.ty)) {} o s m' hd hb hrep hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hp
    ha0 hqn (Equiv.Ops.HeapSite.hff_of_plain hplain hnf0 hyoung _)
    (Equiv.Ops.HeapSite.hcut_of_plain hplain _ b) hfam' hr hmc
  have htick : FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int :=
    Equiv.Whole.LibSiteF5b.free_call_tick5 m d dc (blockPtr b addr base) a
    (largs.map (·.ty)) {} o s m' hd hb hrep hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hp
    ha0 hqn (Equiv.Ops.HeapSite.hff_of_plain hplain hnf0 hyoung _)
    (Equiv.Ops.HeapSite.hcut_of_plain hplain _ b) hfam' hr hmc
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
  -- Vellvm's heap entry at the address
  have h0 : addr.toInt ≠ 0 := by omega
  obtain ⟨ps, hlk⟩ : ∃ ps, Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV σ) = some ps := by
    cases hl0 : Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV σ) with
    | none =>
      obtain ⟨e, he⟩ := Equiv.Ops.runMemE_free_none σ addr (some [aid]) h0 hl0
      rw [he] at hv; cases hv
    | some ps => exact ⟨ps, rfl⟩
  -- Vellvm's frames
  have hVf : VFrameStep σ σ' := by
    have hv' := hv
    rw [Equiv.Ops.runMemE_free_some σ addr (some [aid]) h0 ps hlk] at hv'
    cases hv'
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
  have hM' : MemF6 μ σ' m' wild Ad :=
    Equiv.Whole.RelF6.memF6_free hM hinv hqn hv hr h0 hlk hι (hroot ps hlk)
  have hL' : LocalsLive6 μ m' ex l ρ wild := Equiv.Whole.RelF6.localsLive6_free hL0 hr
  have hLp : LocalsLive6 μ m' ex l (ρ.push .unit) wild := localsLive6_push_unit hL'
  refine ⟨ρ.push .unit, σ', s', ⟨MemMap.Le.refl μ, ?_, hm ▸ hM', hm ▸ hLp,
    AllocaNew4.of3 (AllocaNew.refl _ _ _ _), AllocaFresh.single (fun _ _ h => by cases h),
    Equiv.Whole.GlueF6Step.CodeKeep6.of4 ⟨fun _ _ => rfl, hm ▸ recKeep4_free hM.inv.heapNotDead hqn hr,
      fun fr h b hb => ⟨fr, by rw [hfr']; exact h, hb⟩,
      fun _ fr h b hb => ⟨fr, by rw [← hfr']; exact h, hb⟩⟩,
    hVf, hLf, ?_, ?_, fun y v hy hey addr' aid' hp' => .inl ⟨y, v, addr', hy, hey, hp'⟩⟩,
    htick, haddrs⟩
  · have := WildPairsF6.EnvRel6.push_none (t := LLVM2Lean.IR.Ty.void) (w := .unit) hE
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
open Equiv.Ops.HeapSite (PlainActs) in
open Equiv.Sim.FreeSim4 in
/-- **F6's `free` call, decoded** (`LibSiteF5b.freeCall_sim5E` at F6): from `InstRel`'s `call`,
`freeCallOk`, the declarations' facts and the argument's `FreeRoot`, `freeSite_core6`. The conclusion
is `CodeSim6L` at count `0` with `LibSide6` at `free` (`WalkLibF6.libSide6_same`: map and address
table kept). -/
theorem freeCall_sim6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call} (cfg : SemCfg) (f : FnId) (fn : Func)
    (lb : Label) (o : Orc) (genv : Vellvm.Semantics.Handlers.Global.global_env)
    (gs : List (LLVM2Lean.IR.BlockId × LLVM2Lean.IR.Ty))
    {wild : Bool} {Ad : PtrMap → LLVM2Lean.IR.Mem → Prop} {E : N → Prop}
    {New : N → Z → LLVM2Lean.IR.BlockMeta → Prop} [Equiv.Whole.RelF6.AdCarry Ad E New]
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hI : Equiv.Corr.InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hM : MemF6 μ σ s.mem wild Ad)
    (hfr : s.mem.frames ≠ [])
    (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .free = none) (ht : m.mayRunThreads = false)
    (hok : freeCallOk (id, ins) = true)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hroot : ∃ x, freeArg? ins = some x ∧ FreeRoot μ σ s l x) :
    WalkLibF6.CodeSim6L 0 (WalkLibF6.LibSide6 ((id, ins), md) (string.ofString "free") μ s)
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] wild Ad := by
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
  cases hA with
  | @cons _ _ _ _ a _ as hps _ hta hO hA' =>
  cases hA'
  obtain ⟨hpsa, -⟩ := hps.immarg_eq hpaI
  generalize hav : a.val = av at hO
  cases hO with
  | const hc => cases hc
  | loc hsc =>
  rename_i lvl
  obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.toEnvRel.2.2 lvl x hsc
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
  have hn : string.ofString "free" ≠ string.ofString "malloc" := by decide +kernel
  obtain ⟨ρ', σ', s', hok', htk', haddrs⟩ := freeSite_core6 hE hM hL hfr gs hpad hplain n
    (.DTYPE_Base .DTYPE_Void) (string.ofString "free")
    [((.DTYPE_Base .DTYPE_Pointer, .EXP_Ident (.ID_Local x)), pa)] anns md hint
    (by simpa using hpaI) hfa hra hmdv addr aid rfl
    (by rw [List.mapM_cons, hlx]; rfl) b addr
    (k.addr + (blockPtr b addr addr).off) (s.mem.setLive b .freed) hyoung hι
    (by constructor <;> simp) hapos
    (fun k' _ hk' _ _ => by rw [hk] at hk'; cases hk'; exact hsize) hheap
    (fun k' fam hk' hkd => by
      rw [hk] at hk'; cases hk'; rw [hkind] at hkd; cases hkd; rfl)
    (by simp [LLVM2Lean.IR.PPtr.addr?, LLVM2Lean.IR.Mem.addrOf, hk]) hr
    d dc _ [a] cc hd hb hrep hat0 hnf0 hpa0 ht rfl (by rw [hdty]) (by rw [hdty]) (by simp [hpsa]) hra' hrt
    htk rfl (by
      intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
      subst hp
      have hρ' : ρ[lvl]? = some (.ptr (.val (blockPtr b addr addr))) := hρ
      simp only [hav, LLVM2Lean.IR.Opd.eval_loc hρ']
      rfl)
  exact .inl ⟨μ, l, ρ', σ', s', hok', by rw [htk']; rfl, WalkLibF6.libSide6_same hn haddrs⟩
end Block

end Equiv.Whole.HeapF6Sites
