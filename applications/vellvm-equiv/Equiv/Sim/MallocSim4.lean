import Equiv.Sim.FreeSim4
import Equiv.Sim.InstrF4Mem

/-!
# F4's `malloc` call site as a code step

* `memF3_malloc`: Vellvm's `handle_malloc` and LLVM2Lean's `Mem.malloc` keep `MemF3`, at
  `malloc_agree_ext`'s extension `μ.extend aid q.blk addr n`.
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
set_option autoImplicit false

namespace Equiv.Sim.MallocSim4

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The memory side of `malloc` -/

/-- **`malloc` keeps `MemF3`**, at `malloc_agree_ext`'s extension: `MemInv` and `SizeBound`
(`MemInv.malloc_sb`'s pieces), `NoCopy.malloc`, `PtrFragCanon.malloc`, `VAddrBound.malloc` (under
`hb`, Vellvm's address plus the request below `2^62`), `nofrag` and `padG` because the new block is
a heap block and the old records and contents stay. -/
theorem memF3_malloc {μ : MemMap} {σ : VState} {m : LLVM2Lean.IR.Mem} (hM : Equiv.Ops.MemF3 μ σ m)
    (gs) (hpad : μ.PadOf gs) (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (n c : Nat)
    (hn : n = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat)
    (hpos : 0 < n) (hmax : n < LLVM2Lean.IR.Mem.maxAlloc)
    {σ' : VState} {v : Equiv.Bridge.VPtr} {q : LLVM2Lean.IR.Ptr} {m' : LLVM2Lean.IR.Mem}
    (hr : Equiv.Ops.runMemE (handle_malloc [.DVALUE_I sz x] 8) σ = .raise_ret (σ', v))
    (hL : m.malloc .malloc n 16 true c = .ok (q, m'))
    (hb : (Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8).toInt + n < 2 ^ 62) :
    ∃ (aid : N) (addr : Z), μ.ι.blockOf aid = none ∧ v = (addr, some [aid]) ∧
      q ≠ LLVM2Lean.IR.Ptr.null ∧ μ.Le (μ.extend aid q.blk addr n) ∧
      Equiv.Ops.MemF3 (μ.extend aid q.blk addr n) σ' m' ∧
      ValRel (μ.extend aid q.blk addr n).ι Equiv.Ops.ptrT (Equiv.Ops.vptr v) (.ptr (.val q)) := by
  have hA := Equiv.Ops.malloc_agree_ext μ gs σ m hM.inv.rel hM.inv.wf hM.inv.prov hpad sz x n c hn hpos hmax
    (by rw [hL]; simp [Except.map])
  rw [hr, hL] at hA
  cases hA with
  | val a b hR =>
  obtain ⟨μ', hle, hrel, hpb, hval, aid, addr, haid, rfl, rfl⟩ := hR
  have hqn : q ≠ LLVM2Lean.IR.Ptr.null := by
    intro hq0
    unfold LLVM2Lean.IR.Mem.malloc at hL
    split at hL
    · rename_i hc; simp at hc; omega
    · obtain ⟨_, -, hq, -⟩ := LLVM2Lean.IR.Mem.alloc_eq_ok hL
      rw [hq0] at hq
      have h1 := congrArg LLVM2Lean.IR.Ptr.blk hq
      have h2 := hM.inv.wf.nonnull
      change 0 = m.blocks.size at h1; omega
  obtain ⟨-, hfresh, ⟨a, hk0⟩, hother, -, hcont⟩ := LLVM2Lean.IR.Mem.malloc_fresh hL hqn
  have hs := Equiv.Ops.malloc_side hM.inv.rel hM.inv.prov hM.inv.vframes hM.inv.vheap hM.inv.globs sz x hr
  refine ⟨aid, addr, haid, rfl, hqn, hle, ⟨⟨hrel, hpb, hs.1, hs.2.1, hM.inv.wf.malloc hL,
    hM.inv.heapNotDead.malloc hL, hs.2.2, hM.inv.copyStack.malloc hL⟩,
    Equiv.Ops.LiveBound.SizeBound.malloc hM.inv.rel.mapped hM.sb haid addr n hqn hL,
    Equiv.Ops.LiveBound.NoCopy.malloc hM.nc hL,
    Equiv.Ops.PtrFragCanon.malloc hM.inv.rel hM.canon hle hM.inv.wf.nonnull sz x 8 hr hL,
    Equiv.Ops.VAddrBound.malloc hM.vab hM.inv.rel.mapped hr hL hqn haid hb, ?_, ?_⟩, hval⟩
  · intro b k hk hst o p j as
    by_cases hbq : b = q.blk
    · subst hbq; rw [hk0] at hk; cases hk; cases hst
    · rw [hother b hbq] at hk
      have := hM.nofrag b k hk hst o p j as
      simpa [LLVM2Lean.IR.Mem.byteAt, hcont] using this
  · intro b o hp
    obtain ⟨k, hk, hks⟩ := hM.padG b o hp
    have hbq : b ≠ q.blk := fun he => by rw [he, hfresh] at hk; cases hk
    exact ⟨k, by rw [hother b hbq]; exact hk, hks⟩

/-! ## The site -/

section Block
variable [Who]

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **A `malloc` at F4** (`CodeSim4`'s ok alternative): Vellvm's `%x = call ptr @fname(iN n)` with
`fname` the `malloc` intrinsic, LLVM2Lean's plain call of the `malloc` declaration `d` with the
argument `i64 nb`, `nb` the same unsigned value, `0 < nb`, LLVM2Lean's `Mem.malloc` answering
`(q, m')` (not `oom`, the oracle lets it succeed), and Vellvm's next address plus the request below
`2^62` (`hb`, `RunHypF3.AllocOk`'s address bound). The map grows by the fresh allocation
(`memF3_malloc`); `x` is bound to the related pointers on both sides. -/
theorem mallocSite_core4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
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
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [((.IId x, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
      [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] := by
  -- LLVM2Lean's call
  obtain ⟨s', hmc, hm, hac, hk1, hk2, hk3⟩ := Equiv.Ops.HeapSite.mallocSite_run m d dc nb
    (largs.map (·.ty)) {} o s q m' hd hbi hrep hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht
    hok hmax hM.inv.wf.nonnull hr
  have haddrs : s'.addrs = s.addrs := Equiv.Ops.HeapSite.mallocSite_run_addrs m d dc nb
    (largs.map (·.ty)) {} o s q m' hd hbi hrep hat0 hpa0 (Equiv.Ops.HeapSite.hK_of_plain hplain) ht
    hok hmax hM.inv.wf.nonnull hr hmc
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
    ρ.push (.ptr (.val q)), σ', s', hle, ?_, hm ▸ hM',
    hm ▸ hL0.add_heap_extend hle (Equiv.Sim.LocalsLive4.MetaKeep4.of_eq hmeta)
      (fun fr h0 b hb => ⟨fr, hfrm ▸ h0, hb⟩) hk0 rfl hpq
      (by simp [Equiv.Whole.RelF3.valNoprov]) x,
    ?_, AllocaFresh.single (fun _ _ h => by cases h),
    CodeKeep4.of3 (CodeKeep.add (hm ▸ hmeta) (fun fr h0 b hb => ⟨fr, by rw [hm, hfrm]; exact h0, hb⟩)
      (fun _ fr h0 b hb => ⟨fr, by rw [hm, hfrm] at h0; exact h0, hb⟩)),
    hVf, hLf, ?_, ?_⟩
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

/-! ## The call site from `InstRel` -/

/-- **The `malloc` call F4 relates** (as `freeCallOk`
for `free`): `%x = call @f(iN n)` with one literal argument `0 < n < 2^64` (`FragX.libArgsOk`'s
`malloc` clause), no parameter attribute but `immarg` (`memIntrAttrOk`: lowering merges a
declaration's `immarg` into the call, and `pAttr?` drops it), no operand bundle, and annotations
`memIntrAnnOk`. -/
def mallocCallOk : instr_id × instr dtyp → Bool
  | (IId _, INSTR_Call (_, EXP_Ident (ID_Global (Name _))) [((_, EXP_Integer n), pa)] anns obs) =>
      decide (0 < Equiv.Corr.litInt n % 2 ^ 64) &&
        pa.all Equiv.Corr.memIntrAttrOk && obs.isEmpty && anns.all Equiv.Corr.memIntrAnnOk
  | _ => false

omit [Who] in
theorem mallocCallOk_parts {id : instr_id} {ins : instr dtyp} (h : mallocCallOk (id, ins) = true) :
    ∃ x dt fname t n anns pa, id = .IId x ∧
      ins = INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) [((t, .EXP_Integer n), pa)] anns [] ∧
      0 < Equiv.Corr.litInt n % 2 ^ 64 ∧
      anns.all Equiv.Corr.memIntrAnnOk = true ∧ pa.all Equiv.Corr.memIntrAttrOk = true := by
  unfold mallocCallOk at h
  split at h
  · rename_i x dt fname t n pa anns obs heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, hpa⟩, rfl⟩, han⟩ := h
    exact ⟨x, dt, fname, t, n, anns, pa, rfl, rfl, h0, han, hpa⟩
  · cases h

omit [Who] in
theorem string_malloc : (string% "malloc") = string.ofString "malloc" := by decide +kernel

omit [Who] in
theorem lookup_malloc :
    Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string.ofString "malloc") =
      some .Intr_malloc := by
  rw [← string_malloc]; exact Equiv.Ops.heap_names_intrinsic.1

omit [Who] in
theorem isMallocExp_malloc :
    Equiv.Whole.GlueF4.isMallocExp
      (.EXP_Ident (.ID_Global (.Name (string.ofString "malloc"))) : exp dtyp) = true := by
  decide +kernel

omit [Who] in
/-- `Mem.malloc` fails only with `oom`. -/
theorem malloc_ok_of_ne_oom {m : LLVM2Lean.IR.Mem} {fam : LLVM2Lean.IR.Fam} {size al : Nat}
    {ok : Bool} {c : Nat} (h : m.malloc fam size al ok c ≠ .error .oom) :
    ∃ q m', m.malloc fam size al ok c = .ok (q, m') := by
  revert h
  unfold LLVM2Lean.IR.Mem.malloc LLVM2Lean.IR.Mem.alloc
  split
  · intro _; exact ⟨_, _, rfl⟩
  · split
    · intro _; exact ⟨_, _, rfl⟩
    · intro h; exact absurd rfl h

omit [Who] in
theorem tyRel_int_inv {sz : positive} {t : LLVM2Lean.IR.Ty}
    (h : TyRel (.DTYPE_Base (.DTYPE_I sz)) t) : t = .int sz.toNat := by
  cases h; rfl

omit [Who] in
theorem const_int_64 (n : Vellvm.Syntax.LLVMAst.int_syntax) :
    ∀ w, w = 64 → LLVM2Lean.IR.Const.int w (Equiv.Corr.litBV w n) =
      LLVM2Lean.IR.Const.int 64 (Equiv.Corr.litBV 64 n) := by
  intro w h; subst h; rfl

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **A `malloc` call site**: `hcall`, the call's shape (`mallocCallOk`); `hdecl`,
the `malloc` declaration's function attributes are plain for the call (`EnvPlain`; inert ones such
as `nounwind`, `nofree`, `nosync` are allowed, `FreeSim4.declRel_env_plain`) and it carries no
parameter attribute. The step does not use `hb`, `hxa`, `hA`, `hVf`, or `hmarks`. Then the step is
`mallocSite_core4`'s ok alternative when `RunHypF3.AllocOk` holds at Vellvm's state, and
`MallocBoundI` (excused) when it does not. -/
theorem mallocCall_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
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
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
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
    refine mallocSite_core4 hE hM hL hfr gs hpad hplain x hx dt _ _ anns md hint (by simpa using hpaI) hfa hra hmdv
      sz _ rfl hdvs (Equiv.Corr.litBV 64 n) q m' (by rw [hnb, hun]) (by rw [hnb]; omega) hmax
      (hok _) hr hadr d dc _ [a] cc hd hb hrep hat0 hpa0 ht rfl (by rw [hdty]) (by rw [hdty])
      (by simp [hpsa]) hra' hrt htk rfl ?_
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

end Block

end Equiv.Sim.MallocSim4
