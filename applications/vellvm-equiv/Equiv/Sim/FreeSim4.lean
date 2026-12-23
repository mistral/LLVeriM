import Equiv.Sim.CodeSim4
import Equiv.Corr.DefAttrs
import Equiv.Sim.HeapCallSim4
import Equiv.Sim.HeapCallVRun
import Equiv.Ops.VAddrBoundHeap
import Equiv.Ops.PtrRun
import Equiv.Ops.HeapCallAddrs

/-!
# F4's `free` call site as a code step

`call void @free(ptr p)` at F4, as one `CodeSim4.CodeSim4` step. Vellvm runs the `free` intrinsic
(`HeapCallVRun.VRun_free`); LLVM2Lean calls the `free` built-in declaration through a callee of
`CodeSim4.DeclCallOk` (`HeapCallSim4.freeCall_exec`, from `HeapSite.freeSite_close`).

* `memF3_free`: `Mem.free` of a heap block (`setLive b .freed`) and Vellvm's `handle_free` keep
  `MemF3` (`SizeBound`/`NoCopy`/`nofrag`/`padG` because only a heap block's `live` changes,
  `PtrFragCanon.free`, `VAddrBound.free`).
* `recKeep4_free`: that change is `CodeSim4.RecKeep4`'s heap disjunct (the block was alive:
  `Mem.free_eq_ok` excludes `freed`, `MemInv.heapNotDead` excludes `dead`).
* `freeSite_core4`: the ok alternative of `CodeSim4` at a `free` of the start of a `malloc` block,
  with `freeCall_exec`'s premises.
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

namespace Equiv.Sim.FreeSim4

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The memory side of `free` -/

/-- The records after `setLive b .freed`: block `b`'s with `live := .freed`, the others equal. -/
theorem meta?_setLive_freed {m : LLVM2Lean.IR.Mem} {b b' : LLVM2Lean.IR.BlockId} {k : LLVM2Lean.IR.BlockMeta}
    (h : (m.setLive b .freed).meta? b' = some k) :
    ∃ k0, m.meta? b' = some k0 ∧ k.fixed = k0.fixed ∧ k.hidden = k0.hidden ∧
      (k.live = k0.live ∨ k.live = .freed) := by
  unfold LLVM2Lean.IR.Mem.setLive at h
  rw [LLVM2Lean.IR.Mem.meta?_modifyMeta] at h
  split at h
  · obtain ⟨k0, hk0, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨k0, hk0, rfl, rfl, .inr rfl⟩
  · exact ⟨k, h, rfl, rfl, .inl rfl⟩

/-- An alive record after `setLive b .freed` was alive before, with the same fixed part. -/
theorem meta?_setLive_freed_alive {m : LLVM2Lean.IR.Mem} {b b' : LLVM2Lean.IR.BlockId}
    {k : LLVM2Lean.IR.BlockMeta}
    (h : (m.setLive b .freed).meta? b' = some k) (hl : k.live = .alive) :
    ∃ k0, m.meta? b' = some k0 ∧ k.fixed = k0.fixed ∧ k0.live = .alive := by
  obtain ⟨k0, hk0, hf, -, hl'⟩ := meta?_setLive_freed h
  rcases hl' with hl' | hl'
  · exact ⟨k0, hk0, hf, hl' ▸ hl⟩
  · rw [hl] at hl'; cases hl'

/-- **`free` keeps `MemF3`**: LLVM2Lean's `Mem.free` of the non-null `q` and Vellvm's `handle_free`
returning `σ'`, with `MemInv` after (`freeSite_close`). -/
theorem memF3_free {μ : MemMap} {σ σ' : VState} {m m' : LLVM2Lean.IR.Mem}
    (hM : Equiv.Ops.MemF3 μ σ m) (hinv : Equiv.Ops.MemInv μ σ' m')
    {addr : Z} {pr} {fam : LLVM2Lean.IR.Fam} {q : LLVM2Lean.IR.Ptr} (hqn : q ≠ LLVM2Lean.IR.Ptr.null)
    (hv : Equiv.Ops.runMemE (handle_free [.DVALUE_Pointer (addr, pr)]) σ = .raise_ret (σ', ()))
    (hr : m.free fam (.val q) = .ok m') : Equiv.Ops.MemF3 μ σ' m' := by
  obtain ⟨k0, hk0, -, -, hkind0, rfl⟩ := LLVM2Lean.IR.Mem.free_eq_ok hr hqn
  refine ⟨hinv, ?_, ?_, Equiv.Ops.PtrFragCanon.free hM.inv.rel hM.canon hv hr,
    Equiv.Ops.VAddrBound.free hM.vab hv hr, ?_, ?_⟩
  · intro aid b base k hb hk hl
    obtain ⟨k1, hk1, hf, hl1⟩ := meta?_setLive_freed_alive hk hl
    have hs : k.size = k1.size := congrArg (·.size) hf
    rw [hs]; exact hM.sb aid b base k1 hb hk1 hl1
  · intro b k hk hl
    obtain ⟨k1, hk1, hf, hl1⟩ := meta?_setLive_freed_alive hk hl
    have hc : k.copy = k1.copy := congrArg (·.copy) hf
    rw [hc]; exact hM.nc b k1 hk1 hl1
  · intro b k hk hs o' q' j as
    obtain ⟨k1, hk1, hf, -, -⟩ := meta?_setLive_freed hk
    have hs1 : k1.kind = .stack := by rw [← hs]; exact (congrArg (·.kind) hf).symm
    exact hM.nofrag b k1 hk1 hs1 o' q' j as
  · intro b o' hp
    obtain ⟨k1, hk1, hs1⟩ := hM.padG b o' hp
    have := LLVM2Lean.IR.Mem.kind_setLive m q.blk .freed b
    rw [hk1] at this
    obtain ⟨k2, hk2, hkk⟩ := Option.map_eq_some_iff.1 this
    exact ⟨k2, hk2, by rw [hkk]; exact hs1⟩

/-- **`free`'s record change is `RecKeep4`'s**: the freed block was an alive heap block. -/
theorem recKeep4_free {m m' : LLVM2Lean.IR.Mem} (hnd : Equiv.Ops.HeapNotDead m)
    {fam : LLVM2Lean.IR.Fam} {q : LLVM2Lean.IR.Ptr} (hqn : q ≠ LLVM2Lean.IR.Ptr.null)
    (hr : m.free fam (.val q) = .ok m') : RecKeep4 m m' := by
  obtain ⟨k0, hk0, -, hnf, hkind0, rfl⟩ := LLVM2Lean.IR.Mem.free_eq_ok hr hqn
  intro b k hk
  unfold LLVM2Lean.IR.Mem.setLive
  rw [LLVM2Lean.IR.Mem.meta?_modifyMeta]
  by_cases he : q.blk = b
  · subst he
    rw [hk0] at hk; cases hk
    refine .inr ⟨⟨fam, hkind0⟩, ?_, by simp [hk0]⟩
    have hnd' := hnd _ _ fam hk0 hkind0
    cases h : k0.live with
    | alive => rfl
    | dead => exact absurd h hnd'
    | freed => exact absurd h hnf
  · simp only [he, ite_false]; exact .inl hk

/-! ## The site -/

section Block
variable [Who]

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops (blockPtr) in
open Equiv.Ops.HeapSite (PlainActs NofreeYoung) in
/-- **A `free` of the start of a `malloc` block at F4** (`CodeSim4`'s ok alternative): Vellvm's
`call void @fname(ptr x)` with `fname` the `free` intrinsic and `x` evaluating to
`(addr, some [aid])`, LLVM2Lean's plain call of the `free` declaration `d` with the argument
`blockPtr b addr base`. The premises are `HeapCallSim4.freeCall_exec`'s (the root `hι`/`hapos`/
`hyoung`/`hfam`, the not-yet-freed `hr`, the heap-map entry `hroot`) and the Vellvm call shape. -/
theorem freeSite_core4 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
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
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s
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
  refine .inl ⟨μ, l, ρ.push .unit, σ', s', MemMap.Le.refl μ, ?_,
    hm ▸ memF3_free hM (hm ▸ hinv) hqn hv hr,
    hm ▸ (hL0.free hr).push (by simp [Equiv.Whole.RelF3.valNoprov]),
    AllocaNew4.of3 (AllocaNew.refl _ _ _ _), AllocaFresh.single (fun _ _ h => by cases h),
    ⟨fun _ _ => rfl, hm ▸ recKeep4_free hM.inv.heapNotDead hqn hr,
      fun fr h b hb => ⟨fr, by rw [hfr']; exact h, hb⟩,
      fun _ fr h b hb => ⟨fr, by rw [← hfr']; exact h, hb⟩⟩,
    hVf, hLf, ?_, ?_⟩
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

/-! ## The call site: the `CodeSim4` stub's statement with its shape and root premises -/

/-- **The shape of an F4 `free` call** the site lemma covers: `call void @f(ptr %x)` with no
argument attribute but `immarg` (as `MallocSim4.mallocCallOk`), no operand bundle and `notail`
markers only (`memIntrAnnOk`; a `tail` call hides the caller's frame in LLVM2Lean, as for the
memory intrinsics). That the callee is `free` is `libIntr?`'s premise; that the argument is a local
is `freeOk`'s (`FragX.freeOk`). -/
def freeCallOk : instr_id × instr dtyp → Bool
  | (IVoid _, INSTR_Call (.DTYPE_Base .DTYPE_Void, EXP_Ident (ID_Global (Name _)))
      [((.DTYPE_Base .DTYPE_Pointer, EXP_Ident (ID_Local _)), pa)] anns obs) =>
      pa.all Equiv.Corr.memIntrAttrOk && obs.isEmpty && anns.all Equiv.Corr.memIntrAnnOk
  | _ => false

omit [Who] in
theorem freeCallOk_parts {id : instr_id} {ins : instr dtyp} (h : freeCallOk (id, ins) = true) :
    ∃ n fname x anns pa, id = .IVoid n ∧
      ins = INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
        [((.DTYPE_Base .DTYPE_Pointer, .EXP_Ident (.ID_Local x)), pa)] anns [] ∧
      anns.all Equiv.Corr.memIntrAnnOk = true ∧ pa.all Equiv.Corr.memIntrAttrOk = true := by
  unfold freeCallOk at h
  split at h
  · rename_i n fname x pa anns obs heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hpa, rfl⟩, han⟩ := h
    exact ⟨n, fname, x, anns, pa, rfl, rfl, han, hpa⟩
  · cases h

/-- The local a one-argument call passes, if it passes a local. -/
def freeArg? : instr dtyp → Option local_id
  | INSTR_Call _ [((_, EXP_Ident (ID_Local x)), _)] _ _ => some x
  | _ => none

open Equiv.Ops.HeapSite (NofreeYoung) in
/-- **The freed local holds a live `malloc` root** (the run-time half of `free`'s premise;
`HeapRoots.RootVal` with E1's FreeOk): Vellvm's value of `x` is `(addr, some [aid])`, `μ` maps
`aid` to block `b` from `addr` (offset 0), `0 < addr`, block `b` is an alive `malloc` block of
nonzero size made after every `nofree` activation (`NofreeYoung`), and Vellvm's heap map lists only
`aid` at `addr`. StepF4 derives it from `RootsInv` at the local `freeOk` names (`FragX.freeOk`),
the run hypothesis FreeOk (not freed before) and `libArgsOk`'s positive `malloc` size. -/
def FreeRoot (μ : MemMap) (σ : VState) (s : St) (l : local_env) (x : local_id) : Prop :=
  ∃ (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (k : LLVM2Lean.IR.BlockMeta),
    atomVal l (some (.DTYPE_Base .DTYPE_Pointer)) (.EXP_Ident (.ID_Local x)) =
      some (.DVALUE_Base (.DVALUE_Pointer (addr, some [aid]))) ∧
    μ.ι.blockOf aid = some (b, addr) ∧ 0 < addr.toInt ∧
    s.mem.meta? b = some k ∧ k.kind = .heap .malloc ∧ k.live = .alive ∧ 0 < k.size ∧
    NofreeYoung s.acts b ∧
    ∀ ps, Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV σ) = some ps →
      ∀ p ∈ ps, Equiv.Bridge.VPtr.aid? p = some aid

omit [Who] in
theorem string_free : (string% "free") = string.ofString "free" := by decide +kernel

omit [Who] in
theorem lookup_free :
    Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic (string.ofString "free") = some .Intr_free := by
  rw [← string_free]; exact Equiv.Ops.heap_names_intrinsic.2.1

omit [Who] in
theorem builtin?_ty {dc : LLVM2Lean.IR.Decl} {f : LLVM2Lean.IR.Libc.Fn} (h : dc.builtin? = some f) :
    dc.ty = f.ty := by
  unfold LLVM2Lean.IR.Decl.builtin? at h
  obtain ⟨-, h2⟩ := Option.filter_eq_some_iff.1 h
  exact (beq_iff_eq.1 h2).symm

omit [Who] in
/-- One inert raw attribute at an environment site keeps a record `EnvPlain`. -/
theorem apply_env_plain {b c : LLVM2Lean.IR.FnAttrs} (hb : Equiv.Ops.HeapSite.EnvPlain b)
    {r : LLVM2Lean.Frontend.Raw.Attr}
    (hr : Equiv.Corr.inertRaw r = true) (h : LLVM2Lean.Frontend.Elab.applyFnAttr .env b r = .ok c) : Equiv.Ops.HeapSite.EnvPlain c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  cases r with
  | enum s =>
    simp only [Equiv.Corr.inertRaw, List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [LLVM2Lean.Frontend.Elab.applyFnAttr, LLVM2Lean.Frontend.Elab.fnAttrsDropped, pure, Except.pure] at h <;> subst h <;>
      exact ⟨h1, h2, h3, h4, h5⟩
  | uwtable o =>
    simp [LLVM2Lean.Frontend.Elab.applyFnAttr, pure, Except.pure] at h; subst h; exact ⟨h1, h2, h3, h4, h5⟩
  | str k v =>
    unfold LLVM2Lean.Frontend.Elab.applyFnAttr at h
    split at h <;> simp_all [pure, Except.pure] <;> (try split at h) <;> (try simp_all) <;>
      (try subst h) <;> constructor <;> first | rfl | assumption
  | _ => simp [Equiv.Corr.inertRaw] at hr

omit [Who] in
theorem fold_env_plain : ∀ (rs : List LLVM2Lean.Frontend.Raw.Attr) {b c : LLVM2Lean.IR.FnAttrs},
    Equiv.Ops.HeapSite.EnvPlain b → rs.all Equiv.Corr.inertRaw = true →
    rs.foldlM (LLVM2Lean.Frontend.Elab.applyFnAttr .env) b = .ok c → Equiv.Ops.HeapSite.EnvPlain c
  | [], b, c, hb, _, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h; exact h ▸ hb
  | r :: rs, b, c, hb, hr, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hr
    rw [List.foldlM_cons] at h
    cases h1 : LLVM2Lean.Frontend.Elab.applyFnAttr .env b r with
    | error e => rw [h1] at h; cases h
    | ok b' =>
      rw [h1] at h
      exact fold_env_plain rs (apply_env_plain hb hr.1 h1) hr.2 h

omit [Who] in
/-- An inert Vellvm attribute has the same raw counterpart on a declaration as on a call
(only `nobuiltin` differs, and it is not inert). -/
theorem fnRaw_decl_of_inert (f : Vellvm.Syntax.LLVMAst.fn_attr) (hf : Equiv.Fragment.inertFnAttr f = true) :
    Equiv.Corr.fnRaw? true f = Equiv.Corr.fnRaw? false f := by
  cases f <;> simp [Equiv.Fragment.inertFnAttr] at hf <;> rfl

omit [Who] in
theorem mapM_decl_of_inert : ∀ (l : List Vellvm.Syntax.LLVMAst.fn_attr),
    l.all Equiv.Fragment.inertFnAttr = true →
      l.mapM (Equiv.Corr.fnRaw? true) = l.mapM (Equiv.Corr.fnRaw? false)
  | [], _ => rfl
  | f :: l, hl => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    simp only [List.mapM_cons, fnRaw_decl_of_inert f hl.1, mapM_decl_of_inert l hl.2]

omit [Who] in
/-- **A declaration's inert function attributes are plain for a heap call**: the record
`FnAttrRel .env true` relates to a list of inert Vellvm attributes
(`inertFnAttr`, `FragX.declOk`'s condition once attribute groups are resolved) is `EnvPlain`. This
is what discharges `hdecl`'s first conjunct from `DeclRel` (`declRel_env_plain`). -/
theorem fnAttrRel_env_plain {l : List Vellvm.Syntax.LLVMAst.fn_attr} {a : LLVM2Lean.IR.FnAttrs}
    (h : Equiv.Corr.FnAttrRel .env true l a) (hl : l.all Equiv.Fragment.inertFnAttr = true) :
    Equiv.Ops.HeapSite.EnvPlain a := by
  unfold Equiv.Corr.FnAttrRel Equiv.Corr.fnAttrs? at h
  rw [mapM_decl_of_inert l hl] at h
  cases hm : l.mapM (Equiv.Corr.fnRaw? false) with
  | none => rw [hm] at h; cases h
  | some rs =>
    rw [hm] at h
    simp only [Bool.and_eq_true] at h
    cases he : LLVM2Lean.Frontend.Elab.elabFnAttrs .env rs with
    | error e => rw [he] at h; simp at h
    | ok b =>
      rw [he] at h
      have ha : a = Equiv.Corr.declFix rs b := of_decide_eq_true h.2
      have hb := fold_env_plain rs (b := {}) Equiv.Ops.HeapSite.EnvPlain.empty (Equiv.Corr.mapM_inert l hl hm) he
      subst ha
      exact ⟨hb.mem, hb.noreturn, hb.willreturn, hb.fpEnv, hb.returnsTwice⟩

omit [Who] in
/-- `DeclRel` with an all-inert Vellvm list gives `EnvPlain` on the LLVM2Lean declaration. -/
theorem declRel_env_plain {vd : Vellvm.Syntax.LLVMAst.declaration dtyp} {dc : LLVM2Lean.IR.Decl}
    (h : Equiv.Corr.DeclRel vd dc) (hl : vd.dc_attrs.all Equiv.Fragment.inertFnAttr = true) :
    Equiv.Ops.HeapSite.EnvPlain dc.attrs :=
  fnAttrRel_env_plain h.2.2.2.1 hl

omit [Who] in
/-- Inert function attributes (`inertAttrsL`, what `DefAttrRel.inert` gives for an all-inert
Vellvm list) are plain for a heap call (`EnvPlain`). -/
theorem envPlain_of_inert {a : LLVM2Lean.IR.FnAttrs} (h : Equiv.Corr.inertAttrsL a = true) :
    Equiv.Ops.HeapSite.EnvPlain a := by
  obtain ⟨x, y, z, n, o, rfl⟩ := (Equiv.Corr.inertAttrsL_iff a).1 h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops (blockPtr) in
open Equiv.Ops.HeapSite (PlainActs NofreeYoung) in
/-- **A `free` call site**: `hok`, the call's shape (`freeCallOk`); `hdecl`, the
`free` declaration's function attributes are plain for the call (`EnvPlain`: no `memory(…)`,
`noreturn`, `willreturn`, floating-point environment or `returns_twice`; inert ones such as
`nounwind`, `nosync`, `uwtable` are allowed, `declRel_env_plain`) and not `nofree` (a `nofree`
`free` is UB on a block older than the call, D-0023), and it carries no parameter attribute;
`hroot`, the freed local holds a
live `malloc` root (`FreeRoot`). Then the step is `freeSite_core4`'s ok alternative. -/
theorem freeCall_sim4 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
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
    CodeSim4 cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] := by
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
  refine freeSite_core4 hE hM hL hfr gs hpad hplain n (.DTYPE_Base .DTYPE_Void) (string.ofString "free")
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

end Block

end Equiv.Sim.FreeSim4
