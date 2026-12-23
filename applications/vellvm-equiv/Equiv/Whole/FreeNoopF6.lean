import Equiv.Whole.HeapF6Sites
import Equiv.Sim.MemIntrSim4

/-!
# F6's `free` of a null pointer (`CodeOk6L`, count `0`)

The no-op arms of `OtherIntrStepF6.libStep6_heap`'s `free` case: `free(null)`,
`free(zeroinitializer)` and `free` of a local whose value is a null pointer. `HeapCallDecF4.freeShapeD`
admits any `ptr` operand, so outside `freeCallOk` (a local argument) these reach `libStep6_heap`.
Both sides do nothing:

* Vellvm's `handle_free` at address `0` returns the state unchanged (`HeapSite.handle_free_zero`),
  whatever the provenance;
* LLVM2Lean's `free` built-in at `Ptr.null` leaves the memory as it is (`HeapSite.freeSite_null_close`,
  through `Libc.freeChecked`'s null case), and keeps the activations, the address table and the
  internal counter (`freeSite_null_run_eq`).

`freeNullSite_core6` is `HeapF6Sites.freeSite_core6` at a null argument: `MemF6`, `LocalsLive6`, the
map, the memory and the frames are all kept, and `CodeLeaf6`'s first alternative holds (a `void`
call adds no local). Its Vellvm premise reads the arguments with `LocalsLive4.atomVal4`, which
evaluates `null` and `zeroinitializer` constants as well as locals (`VRun_free4`), so one lemma
serves the three arms. LLVM2Lean's null address comes from `MemF6.glue`'s `NullBlk`
(`nullAddr_of_nullBlk`).

`freeNullCall_sim6` decodes the call (as `HeapF6Sites.freeCall_sim6`) at an operand satisfying
`FreeNullArg`: the constant `null` (`ConstRel.null`), the constant `zeroinitializer` at `ptr`
(`ConstRel.zero`, `ZeroConst` `.zero`/`.null`), or a local whose Vellvm value is a pointer at address
`0` outside any allocation (`PtrRel.nullBlock`/`nullBlockWild`, LLVM2Lean's `Ptr.null`; `.noprov` is
excluded by `LocalsLive6`'s `NoNoprov`, `.alloc` by the provenance). It is the body of the
skeleton's `freeNull_sim6` arm.

Evidence: `free(null)`, `free(zeroinitializer)` and `free` of a
null-valued local run to the same result on both sides.

Full F6: the site lemmas and the decoders take `{wild}`
(`WildPairsF6.EnvRel6 wild`, `MemF6 … wild`, `LocalsLive6 … wild`, output `CodeOk6L … wild`).
`freeNoopSite_core6` is the common core; `freeNoprov0Site_core6` (with `freeSite_noprov0_run`) is the
wild zero arm, `free(inttoptr 0)`, where LLVM2Lean's argument is a `.noprov 0`.

**Status:** proved. All declarations use only `propext`, `Classical.choice`, `Quot.sound`.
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
open Equiv.Whole.RelF6 (MemF6)
open Equiv.Whole.WalkOkF6 (LocalsLive6 CodeLeaf6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.FreeNoopF6

/-! ## LLVM2Lean: `free(null)` keeps the address table and the counter -/

section LNull
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Ops Equiv.Ops.HeapSite
variable [Who]

/-- `HeapSite.free_env_null` with the address table and the internal counter: the null `free`
writes neither. -/
theorem free_env_null_eq (m : Module) (e : EnvFrame) (dc : Decl) (a : BitVec 64) (o : Orc) (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hst : e.started = false) (hex : e.exit = none)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.ptr (.val Ptr.null)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val Ptr.null).addr? s.mem = some a) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [] (.ok (.inr (.inl (.ret .unit))), s') ∧ s'.addrs = s.addrs ∧
      HasTicks.tick s' .int = HasTicks.tick s .int := by
  have hx := freeExec_null {} e dc o (pushed e.attrs s)
  rw [show (pushed e.attrs s).mem = s.mem from rfl] at hx
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
    free_prelude e dc Ptr.null a o s ha hargs hpa hK hp, withLimits, exitLimits, Libc.Res.endsRun,
    Libc.exec, run_memRead_size]
  rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
  have hnr : e.attrs.noreturn = false := ha.noreturn
  simp [freeOut, builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa,
    pending_none _ _ dc m _ ha.mem hK ht, pushed]
  rfl

/-- **A call of `@free` at `null` keeps the address table and the counter**: the state
`freeSite_null_run`/`freeSite_null_close` returns. -/
theorem freeSite_null_run_eq (m : Module) (d : DeclId) (dc : Decl) (a : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val Ptr.null).addr? s.mem = some a) {s' : St}
    (hc : (Module.call {} m ⟨.decl d, [.ptr (.val Ptr.null)], tys, site⟩ : M Ret).run o s =
      .ret [] (.ok (.ret .unit), s')) :
    s'.addrs = s.addrs ∧ HasTicks.tick s' .int = HasTicks.tick s .int := by
  obtain ⟨s'', hs, ha, htk⟩ := free_env_null_eq m
    { decl := d, args := [.ptr (.val Ptr.null)], argTys := tys, attrs := dc.attrs.meet site }
    dc a o s hd hb hrep rfl rfl hat rfl hpa hK ht hp
  have h2 := call_env_ret m d dc _ tys site o s s'' _ _ hd hs
  rw [hc] at h2
  cases h2
  exact ⟨ha, htk⟩

/-- **`free` of a pointer without provenance at address `0`** (`free(inttoptr 0)`, full F6's wild
null arm): `resolveP` keeps it (`Mem.noprovAccess 0` is UB, not `unsupported`), `deallocArg` and
`freeGuard` leave it, and `Mem.free` of a `.noprov 0` is the identity. -/
theorem freeExec_noprov0 (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (r : Option Ptr) (sole : Bool)
    (st : Option I2PStamp) (o : Orc) (s : St) :
    (Libc.execAlloc cfg .free e dc [.ptr (.noprov 0 r sole st)] : M Libc.Res).run o s =
      freeOut s (.ok s.mem) := by
  unfold Libc.execAlloc Libc.freeChecked
  simp only [Val.asPtr, PPtr.resolveP, PPtr.resolveR, Mem.noprovAccess, pure_bind, bind_assoc]
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  unfold PPtr.fixedR
  simp only [Libc.deallocArg_noprov, pure_bind]
  unfold Libc.freeGuard
  simp only [pure_bind, access_mem, memAccess_free]
  rw [SemM.run_bind, run_memWrite]
  simp only [Mem.free, ite_true, T.ret_bind, T.prepend_nil]
  rfl

/-- `HeapSite.free_prelude` at a `.noprov` argument (its address is the `.noprov`'s own,
`PPtr.addr?_noprov`). -/
theorem free_prelude_noprov0 (e : EnvFrame) (dc : Decl) (r : Option Ptr) (sole : Bool)
    (st : Option I2PStamp) (o : Orc) (s : St)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.ptr (.noprov 0 r sole st)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true) :
    (Libc.prelude .free e dc : M (List Val)).run o s =
      .ret [] (.ok [.ptr (.noprov 0 r sole st)], s) := by
  have hk := kindExcluded?_of_kindsFree hK Libc.Fn.free.effects
  have hc := HeapSite.checkArgs_ptr (.noprov 0 r sole st) 0 o s rfl
  simp only [BitVec.ofNat_eq_ofNat] at hc
  simp [Libc.prelude, ha.mem, ha.willreturn, ha.fpEnv, hargs, checkArgs_empty _ _ hpa, SemM.run_bind,
    hc]
  have h1 : Val.hasPoisonList [Val.ptr (PPtr.noprov (0#64) r sole st)] = false := rfl
  simp only [h1, Bool.false_eq_true, ↓reduceIte]
  -- `Libc.prelude` (`IR/Sem/Libc/Base.lean:726-727`) judges `f.effectsOn args`: at `{}`
  -- both checks pass by evaluation.
  rw [if_pos ⟨rfl, rfl⟩]
  rw [run_get_bind]
  simp [hk]
  rw [show ∀ {α β : Type} (f : α → β) (x : M α), f <$> x = x >>= fun a => pure (f a) from
    fun _ _ => rfl, SemM.run_bind, forIn_yield_run o s _ _ (fun y hy u => by
      obtain ⟨pa, i⟩ := y
      have : pa = {} := hpa _ (List.fst_mem_of_mem_zipIdx hy)
      subst this
      simp only [breaks_empty])]
  rfl

/-- **`free(inttoptr 0)`'s environment step** (`free_env_null_eq` at a `.noprov 0` argument): it
returns `unit` with the memory, the activations, the address table and the counter unchanged. -/
theorem free_env_noprov0 (m : Module) (e : EnvFrame) (dc : Decl) (r : Option Ptr) (sole : Bool)
    (st : Option I2PStamp) (o : Orc) (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hst : e.started = false) (hex : e.exit = none)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.ptr (.noprov 0 r sole st)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [] (.ok (.inr (.inl (.ret .unit))), s') ∧ s'.mem = s.mem ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧ s'.addrs = s.addrs ∧
      HasTicks.tick s' .int = HasTicks.tick s .int := by
  have hx := freeExec_noprov0 {} e dc r sole st o (pushed e.attrs s)
  rw [show (pushed e.attrs s).mem = s.mem from rfl] at hx
  simp only [BitVec.ofNat_eq_ofNat] at hx
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
    free_prelude_noprov0 e dc r sole st o s ha hargs hpa hK, withLimits, exitLimits,
    Libc.Res.endsRun, Libc.exec, run_memRead_size]
  rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
  have hnr : e.attrs.noreturn = false := ha.noreturn
  simp [freeOut, builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa,
    pending_none _ _ dc m _ ha.mem hK ht, pushed]
  rfl

/-- **A call of `@free` at `inttoptr 0`** (`freeSite_null_run` with `freeSite_null_run_eq` at a
`.noprov 0` argument). -/
theorem freeSite_noprov0_run (m : Module) (d : DeclId) (dc : Decl) (r : Option Ptr) (sole : Bool)
    (st : Option I2PStamp) (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) :
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.noprov 0 r sole st)], tys, site⟩ : M Ret).run o s =
      .ret [] (.ok (.ret .unit), s') ∧ s'.mem = s.mem ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧ s'.addrs = s.addrs ∧
      HasTicks.tick s' .int = HasTicks.tick s .int := by
  obtain ⟨s', hs, hm, hac, hk1, hk2, hk3, ha, htk⟩ := free_env_noprov0 m
    { decl := d, args := [.ptr (.noprov 0 r sole st)], argTys := tys, attrs := dc.attrs.meet site }
    dc r sole st o s hd hb hrep rfl rfl hat rfl hpa hK ht
  exact ⟨s', call_env_ret m d dc _ tys site o s s' _ _ hd hs, hm, hac, hk1, hk2, hk3, ha, htk⟩

omit [Who] in
/-- LLVM2Lean's null pointer has address `0` when block `0` is the null block (`MemF6.glue`'s
`NullBlk`). -/
theorem nullAddr_of_nullBlk {mem : Mem} (h : NullBlk mem) :
    (PPtr.val Ptr.null).addr? mem = some 0 := by
  obtain ⟨k, hk, hka, -⟩ := h
  simp [PPtr.addr?, Mem.addrOf, hk, hka, Ptr.null]

/-- `HeapCallSim4.plainVAt_ptr` at any pointer with an address (a `.noprov` one included). -/
theorem plainVAt_pptr {q : PPtr} {s : St} {a : BitVec 64} (ha : q.addr? s.mem = some a) (o : Orc) :
    Equiv.Sim.HeapCallSim4.PlainVAt o s (.ptr q) := fun what pend => by
  have hl : (({} : ValMd).applyLeaf (.ptr q) : M Val).run o s = .ret [] (.ok (.ptr q), s) := by
    rw [ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem, T.ret_bind]
    simp only [ha]
    rfl
  unfold checkAttrsAll
  simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl,
    show ({} : ParamAttrs).derefBytes = 0 from rfl]
  rw [run_bind_ret hl]
  simp only []
  rw [run_bind_ret hl]
  exact hl

end LNull

/-! ## Vellvm: a `free` call whose arguments are F4 atoms -/

section VRun
open Equiv.Sim.Call Equiv.Sim.VIntr Equiv.Sim.HeapCallVRun Equiv.Sim.MemIntrSim4

/-- `HeapCallVRun.VRun_free` with the arguments read by `LocalsLive4.atomVal4` (`null`,
`zeroinitializer` and globals as well as locals), as `MemIntrSim4.VRun_memIntr4`. -/
theorem VRun_free4 {R O : Type} (r : Runner R O) (n : int_ast) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (anns : List (annotation dtyp))
    (md : List (metadata dtyp)) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some .Intr_free)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (k : Unit → CFGtop R) (st : FusedS) (bs : List dvalue_base) (hl : args.length = bs.length)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 (locals st) (globals st) (some p.1.1) p.1.2) =
      some (bs.map .DVALUE_Base))
    (σ' : VState) (u : Unit) (h : Equiv.Ops.runMemE (handle_free bs) st.1 = .raise_ret (σ', u)) :
    TauTo (r.run (ITree.bind (denote_instr ((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args anns []), md) va) k) st) (r.run (k ()) (σ', st.2)) := by
  refine (VRun_intr_to_event4 r _ dt s args anns md va _ hint hpa hfa k st _ hdvs).trans ?_
  refine (r.intr _ _ _ va _ hint (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) _ st σ'
    (.inr Vellvm.Semantics.Implementations.Memory.NONE) ?_).trans ?_
  · rw [Equiv.Ops.memM_interp_eq_runMemE, callArgs, runMemE_intr_free _ _ _ _ _ hint (by simp [hl]), h]
    rfl
  · exact VRun_call_post r _ dt anns md hfa hra hmd k _ _

end VRun

/-! ## The block step -/

section Block
variable [Who]

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **F6's `free` call that does nothing** (the common core of the no-op arms): Vellvm's argument is
any pointer at address `0` (`hdvs`, `h0`, `HeapSite.handle_free_zero`); LLVM2Lean's is any pointer `q`
with an address (`hq`) whose built-in call returns `unit` and keeps the memory, the activations, the
frames' owners, the address table and the counter (`hmc` and the equations after it). Nothing changes
but the instruction pointer and LLVM2Lean's `void` slot, at either `wild`. -/
theorem freeNoopSite_core6 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild Ad)
    (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ [])
    -- Vellvm's call
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_free)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (pr : Option (List N)) (h0 : addr.toInt = 0) (hl : args.length = 1)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, pr))])
    -- LLVM2Lean's call
    (d : DeclId) (dc : Decl) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) {tk : TailKind}
    (hd : m.decls[d]? = some dc)
    (hpa0 : ∀ a ∈ dc.paramAttrs, a = {})
    (hty : dc.ty = fty) (hva : fty.varargs = false) (hret : fty.ret = .void)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    (hra' : dc.retAttrs = {}) (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 1)
    (q : LLVM2Lean.IR.PPtr) {aq : BitVec 64} (hq : q.addr? s.mem = some aq)
    (hev : ∀ p ∈ largs.zip [.ptr q],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s))
    (s' : St)
    (hmc : (Module.call {} m ⟨.decl d, [.ptr q], largs.map (·.ty), {}⟩ : M Ret).run o s =
      .ret [] (.ok (.ret .unit), s'))
    (hm : s'.mem = s.mem) (hac : s'.acts = s.acts) (hk1 : s'.active = s.active)
    (hk2 : s'.atexit = s.atexit) (hk3 : s'.tagged = s.tagged) (haddrs : s'.addrs = s.addrs) :
    ∃ ρ' : Env,
      WalkLibF6.CodeOk6L cfg m f fn lb o genv μ sc Γ ex l ρ σ s
        [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
        [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] μ l ρ' σ s' wild Ad := by
  have hv := Equiv.Ops.HeapSite.handle_free_zero σ addr pr h0
  have hpa' : dc.paramAttrs.all (· == {}) = true :=
    List.all_eq_true.2 fun a ha => by simp [hpa0 a ha]
  have hev' : ∀ p ∈ largs.zip [.ptr q],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
        Equiv.Sim.HeapCallSim4.PlainVAt o s p.2 := by
    intro p hp'
    refine ⟨hev p hp', ?_⟩
    have h2 : p.2 ∈ [Val.ptr q] := (List.of_mem_zip hp').2
    rw [List.mem_singleton.1 h2]
    exact plainVAt_pptr hq o
  have hstep : ∀ (call : LLVM2Lean.IR.CallTarget → M Ret), DeclCallOk m o call →
      ∀ (k : Val → LLVM2Lean.IR.BMl Ret),
        (FVM.blockStep (LLVM2Lean.IR.stepI cfg m call f fn lb ρ k
          (.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩))).run o s =
        (FVM.blockStep (k .unit)).run o s' := by
    intro call hc k
    have hcm : (call ⟨.decl d, [.ptr q], largs.map (·.ty), {}⟩).run o s =
        .ret [] (.ok (.ret .unit), s') := (hc _ _ _ _ _).trans hmc
    rw [Equiv.Sim.HeapCallSim4.blockStep_declCall (cfg := cfg) (call := call) (f := f)
      (caller := fn) (lb := lb) (k := k) (cc := cc) (vs := [.ptr q])
      (s₁ := s') (l := []) (w := .unit) hd hty hva hat hpa' hra' hrt htk hlen hev' hcm
      (Equiv.Sim.HeapCallSim4.plainVAt_of Equiv.Sim.InstrF2.plainV_unit o s'), FVM.T.prepend_nil]
  have hLf : LFrameStep s s' := by
    obtain ⟨fr, frs, hf⟩ : ∃ fr frs, s.mem.frames = fr :: frs := by
      cases h : s.mem.frames with
      | nil => exact absurd h hfr
      | cons fr frs => exact ⟨fr, frs, rfl⟩
    exact ⟨⟨fr, fr, frs, hf, by rw [hm, hf]⟩, hk1, hac, hk2, hk3, congrArg (·.errno) haddrs⟩
  have hLp : LocalsLive6 μ s.mem ex l (ρ.push .unit) wild := HeapF6Sites.localsLive6_push_unit hL0
  refine ⟨ρ.push .unit, MemMap.Le.refl μ, ?_, hm ▸ hM, hm ▸ hLp,
    AllocaNew4.of3 (AllocaNew.refl _ _ _ _), AllocaFresh.single (fun _ _ h => by cases h),
    hm ▸ Equiv.Whole.GlueF6Step.CodeKeep6.of4 (CodeKeep4.refl _ _ _),
    fun _ fr h => ⟨fr, h⟩, hLf, ?_, ?_, fun y v hy hey addr' aid' hp' => .inl ⟨y, v, addr', hy, hey, hp'⟩⟩
  · have := WildPairsF6.EnvRel6.push_none (t := LLVM2Lean.IR.Ty.void) (w := .unit) hE
    simpa [Equiv.Corr.codeSlots, Equiv.Corr.slotOf, Inst.resultTy, hret] using this
  · intro T O r va kv st hs1 hs2 hs3
    rw [denote_code_cons, bind_bind]
    simp only [denote_code_nil, bind_ret_l]
    have := VRun_free4 r n dt fname args anns md va hint hpa hfa hra hmd
      (fun _ => kv ()) st [.DVALUE_Pointer (addr, pr)] hl (by rw [hs2, hs3]; exact hdvs) σ ()
      (by rw [hs1]; exact hv)
    rw [← hs2]
    exact this
  · intro call hc t rest
    simp only [List.singleton_append, LLVM2Lean.IR.instsB]
    exact hstep call hc _

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **F6's `free` call at a null argument** (module docstring): `freeNoopSite_core6` with
`HeapSite.freeSite_null_close` for the built-in's run. Vellvm's argument is any pointer at address
`0` (`hdvs`, `h0`), LLVM2Lean's is `Ptr.null` (`hev`). Nothing changes but the instruction
pointer and LLVM2Lean's `void` slot. -/
theorem freeNullSite_core6 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild Ad)
    (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ []) (hplain : PlainActs s.acts)
    -- Vellvm's call
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_free)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (pr : Option (List N)) (h0 : addr.toInt = 0) (hl : args.length = 1)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, pr))])
    -- LLVM2Lean's call
    (d : DeclId) (dc : Decl) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) {tk : TailKind}
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat0 : Equiv.Ops.HeapSite.EnvPlain (dc.attrs.meet {}))
    (hpa0 : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hty : dc.ty = fty) (hva : fty.varargs = false) (hret : fty.ret = .void)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    (hra' : dc.retAttrs = {}) (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 1)
    (hev : ∀ p ∈ largs.zip [.ptr (.val LLVM2Lean.IR.Ptr.null)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s)) :
    ∃ (ρ' : Env) (s' : St),
      WalkLibF6.CodeOk6L cfg m f fn lb o genv μ sc Γ ex l ρ σ s
        [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
        [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] μ l ρ' σ s' wild Ad ∧
      FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int ∧ s'.addrs = s.addrs := by
  have hp0 := nullAddr_of_nullBlk hM.glue.1
  obtain ⟨s', hmc, hm, hac, hk1, hk2, hk3, -, -, -⟩ :=
    Equiv.Ops.HeapSite.freeSite_null_close μ σ m d dc addr pr 0 (largs.map (·.ty)) {} o s
      hM.inv hplain h0 hd hb hrep hat0 hpa0 ht hp0
  obtain ⟨haddrs, htick⟩ := freeSite_null_run_eq m d dc 0 (largs.map (·.ty)) {} o s hd hb hrep hat0 hpa0
    (Equiv.Ops.HeapSite.hK_of_plain hplain) ht hp0 hmc
  obtain ⟨ρ', hok⟩ := freeNoopSite_core6 (cfg := cfg) (f := f) (fn := fn) (lb := lb) (genv := genv)
    (cc := cc) hE hM hL0 hfr n dt fname args anns md hint hpa hfa hra hmd addr pr h0 hl hdvs d dc fty
    largs hd hpa0 hty hva hret hat hra' hrt htk hlen _ hp0 hev s' hmc hm hac hk1 hk2 hk3 haddrs
  exact ⟨ρ', s', hok, htick, haddrs⟩

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **F6's `free` call at `inttoptr 0`** (full F6's wild zero arm): `freeNoopSite_core6` with
`freeSite_noprov0_run` for the built-in's run. Vellvm's argument is any pointer at address `0`,
LLVM2Lean's a `.noprov 0` (`hev`). Nothing changes but the instruction pointer and LLVM2Lean's
`void` slot. -/
theorem freeNoprov0Site_core6 {cfg : SemCfg} {m : Module} {f : FnId} {fn : Func} {lb : Label} {o : Orc}
    {genv : Vellvm.Semantics.Handlers.Global.global_env}
    {μ : MemMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {ex : Option local_id} {l : local_env} {ρ : Env}
    {σ : VState} {s : St} {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop}
    (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hM : MemF6 μ σ s.mem wild Ad)
    (hL0 : LocalsLive6 μ s.mem ex l ρ wild)
    (hfr : s.mem.frames ≠ []) (hplain : PlainActs s.acts)
    -- Vellvm's call
    (n : int_ast) (dt : dtyp) (fname : string) (args : List ((dtyp × exp dtyp) × List param_attr))
    (anns : List (annotation dtyp)) (md : Equiv.Corr.VMd)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic fname = some .Intr_free)
    (hpa : args.all (fun p => p.2.all Equiv.Corr.memIntrAttrOk) = true) (hfa : ann_fun_attributes anns = [])
    (hra : (ann_ret_attributes anns).isEmpty = true) (hmd : metadata_range md = none)
    (addr : Z) (pr : Option (List N)) (h0 : addr.toInt = 0) (hl : args.length = 1)
    (hdvs : args.mapM (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
      some [.DVALUE_Base (.DVALUE_Pointer (addr, pr))])
    -- LLVM2Lean's call
    (d : DeclId) (dc : Decl) (fty : FnTy) (largs : List Arg) (cc : Option CallConv) {tk : TailKind}
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat0 : Equiv.Ops.HeapSite.EnvPlain (dc.attrs.meet {}))
    (hpa0 : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hty : dc.ty = fty) (hva : fty.varargs = false) (hret : fty.ret = .void)
    (hat : largs.all (fun a => a.attrs == {}) = true)
    (hra' : dc.retAttrs = {}) (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail) (hlen : largs.length = 1)
    (r : Option LLVM2Lean.IR.Ptr) (sole : Bool) (st : Option LLVM2Lean.IR.I2PStamp)
    (hev : ∀ p ∈ largs.zip [.ptr (.noprov 0 r sole st)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s)) :
    ∃ (ρ' : Env) (s' : St),
      WalkLibF6.CodeOk6L cfg m f fn lb o genv μ sc Γ ex l ρ σ s
        [((.IVoid n, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name fname))) args anns []), md)]
        [.call ⟨.external d, fty, largs, {}, {}, tk, {}, cc⟩] μ l ρ' σ s' wild Ad ∧
      FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int ∧ s'.addrs = s.addrs := by
  obtain ⟨s', hmc, hm, hac, hk1, hk2, hk3, haddrs, htick⟩ :=
    freeSite_noprov0_run m d dc r sole st (largs.map (·.ty)) {} o s hd hb hrep hat0 hpa0
      (Equiv.Ops.HeapSite.hK_of_plain hplain) ht
  obtain ⟨ρ', hok⟩ := freeNoopSite_core6 (cfg := cfg) (f := f) (fn := fn) (lb := lb) (genv := genv)
    (cc := cc) hE hM hL0 hfr n dt fname args anns md hint hpa hfa hra hmd addr pr h0 hl hdvs d dc fty
    largs hd hpa0 hty hva hret hat hra' hrt htk hlen (.noprov 0 r sole st) (aq := 0) rfl hev s' hmc
    hm hac hk1 hk2 hk3 haddrs
  exact ⟨ρ', s', hok, htick, haddrs⟩

/-- **The no-op arms' argument** (module docstring): `free`'s operand `e` is the constant `null`, the
constant `zeroinitializer`, or a local whose value is a pointer at address `0` that is not an
allocation's (provenance `some []` or wildcard). -/
def FreeNullArg (l : local_env) (e : exp dtyp) : Prop :=
  e = .EXP_Null ∨ e = .EXP_Zero_initializer ∨
    ∃ x addr pr, e = .EXP_Ident (.ID_Local x) ∧
      Maps.lookup x l = some (.DVALUE_Base (.DVALUE_Pointer (addr, pr))) ∧ addr.toInt = 0 ∧
      ∀ aid, pr ≠ some [aid]

open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
open Equiv.Sim.FreeSim4 in
/-- **F6's `free` call at a null argument, decoded** (`HeapF6Sites.freeCall_sim6`'s decoder at a
`FreeNullArg` operand): from `InstRel`'s `call`, the call's shape, the declarations' facts and the
operand, `freeNullSite_core6`. The conclusion is `CodeSim6L` at count `0` with `LibSide6` at `free`
(`WalkLibF6.libSide6_same`: map and address table kept).
* `null`: `ConstRel.null`, LLVM2Lean's `Const.null 0`;
* `zeroinitializer` at `ptr`: `ConstRel.zero` with `TyRel.ptr`, so `ZeroConst (.ptr 0)`, i.e.
  `Const.zero (.ptr 0)` (`Val.zeroOf`) or `Const.null 0`;
* a local: `EnvRel`'s value, a `PtrRel` at address `0` outside an allocation, so `nullBlock` or
  `nullBlockWild` (`Ptr.null`). `noprov`: at `false` it is excluded by `LocalsLive6`'s `NoNoprov`; at
  `true`, `noprovNil` is excluded by `WildPairs6` (provenance `some []` against a `.noprov`), and
  `noprovWild` (`inttoptr 0`, LLVM2Lean's unstamped `.noprov 0`) is `freeNoprov0Site_core6`. -/
theorem freeNullCall_sim6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ)
    (n : int_ast) (fname : string) (e : exp dtyp) (pa : List param_attr)
    (anns : List (annotation dtyp))
    (hI : Equiv.Corr.InstRel m sc (.IVoid n)
      (INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
        [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns []) md (.call c))
    (han : anns.all Equiv.Corr.memIntrAnnOk = true) (hpaI : pa.all Equiv.Corr.memIntrAttrOk = true)
    (hlib : Equiv.Whole.GlueF4.libIntr? (((.IVoid n),
      INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
        [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns []), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hM : MemF6 μ σ s.mem wild Ad)
    (hfr : s.mem.frames ≠ []) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .free = none) (ht : m.mayRunThreads = false)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hnull : FreeNullArg l e) :
    WalkLibF6.CodeSim6L 0 (WalkLibF6.LibSide6 (((.IVoid n),
        INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
          [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns []), md) (string.ofString "free") μ s)
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s
      [(((.IVoid n), INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
          [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns []), md)] [.call c] wild Ad := by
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
  obtain ⟨hin, -, hpa0⟩ := hdecl d dc hd hb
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
  have hn : string.ofString "free" ≠ string.ofString "malloc" := by decide +kernel
  -- the operand: Vellvm's value (address `0`) and LLVM2Lean's (`Ptr.null`, or at `wild` a `.noprov 0`)
  obtain ⟨addr, pr, h0, hdvs, hev⟩ : ∃ (addr : Z) (pr : Option (List N)), addr.toInt = 0 ∧
      [((DTYPE_Base DTYPE_Pointer, e), pa)].mapM
        (fun p => Equiv.Sim.LocalsLive4.atomVal4 l genv (some p.1.1) p.1.2) =
        some [.DVALUE_Base (.DVALUE_Pointer (addr, pr))] ∧
      ((a.val.eval ρ : M Val).run o s = .ret [] (.ok (.ptr (.val LLVM2Lean.IR.Ptr.null)), s) ∨
        ∃ r sole st, (a.val.eval ρ : M Val).run o s = .ret [] (.ok (.ptr (.noprov 0 r sole st)), s)) := by
    generalize hav : a.val = av at hO
    rcases hnull with rfl | rfl | ⟨x, addr, pr, rfl, hlx, h0, hpr⟩
    · cases hO with
      | const hc =>
        cases hc
        exact ⟨_, _, rfl, rfl, .inl (by
          simp only [LLVM2Lean.IR.Opd.eval_const, LLVM2Lean.IR.Const.eval_null]; rfl)⟩
    · cases hO with
      | const hc =>
        cases hc with
        | zero hty0 hz =>
          cases hty0
          refine ⟨0, some [], rfl, ?_, .inl ?_⟩
          · simp [Equiv.Sim.LocalsLive4.atomVal4, Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2,
              default_dvalue_of_dtyp, default_dvalue_base_of_dtyp_base]
            rfl
          cases hz with
          | zero => simp only [LLVM2Lean.IR.Opd.eval_const, LLVM2Lean.IR.Const.eval_zero]; rfl
          | null => simp only [LLVM2Lean.IR.Opd.eval_const, LLVM2Lean.IR.Const.eval_null]; rfl
    · cases hO with
      | const hc => cases hc
      | loc hsc =>
        rename_i lvl
        obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.toEnvRel.2.2 lvl x hsc
        rw [hlx] at hl; cases hl
        refine ⟨addr, pr, h0, by rw [List.mapM_cons]; simp [Equiv.Sim.LocalsLive4.atomVal4,
          Equiv.Sim.InstrF3.atomVal3, Equiv.Sim.InstrF2.atomVal2, atomVal, hlx], ?_⟩
        have hρ' : ρ[lvl]? = some w := hρ
        have hwmem : w ∈ ρ.toList := by
          rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hρ'
        cases hv with
        | ptr _ _ hq =>
        cases hq with
        | alloc _ aid _ _ _ => exact absurd rfl (hpr aid)
        | nullBlock _ =>
          exact .inl (by simp only [LLVM2Lean.IR.Opd.eval_loc hρ', h0]; rfl)
        | nullBlockWild _ =>
          exact .inl (by simp only [LLVM2Lean.IR.Opd.eval_loc hρ', h0]; rfl)
        | noprovNil _ _ _ =>
          cases wild
          · have hnp := hL.2 _ hwmem
            simp [Equiv.Whole.RelF3.valNoprov] at hnp
          · have hwp := hE.2 lvl x _ _ hsc hlx hρ'
            exact absurd (hwp.2 ⟨_, _, _, _, rfl⟩) (by simp)
        | noprovWild _ r sole =>
          cases wild
          · have hnp := hL.2 _ hwmem
            simp [Equiv.Whole.RelF3.valNoprov] at hnp
          · exact .inr ⟨r, sole, _, by simp only [LLVM2Lean.IR.Opd.eval_loc hρ', h0]; rfl⟩
  have hevs : ∀ v : Val, (a.val.eval ρ : M Val).run o s = .ret [] (.ok v, s) →
      ∀ p ∈ [a].zip [v], (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) := by
    intro v hv p hp
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact hv
  obtain ⟨ρ', s', hok', htk', haddrs⟩ : ∃ (ρ' : Env) (s' : St),
      WalkLibF6.CodeOk6L cfg m f fn lb o genv μ sc Γ ex l ρ σ s
        [(((.IVoid n), INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name (string.ofString "free"))))
          [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns []), md)]
        [.call ⟨.external d, dc.ty, [a], {}, {}, tk, {}, cc⟩] μ l ρ' σ s' wild Ad ∧
      FVM.HasTicks.tick s' .int = FVM.HasTicks.tick s .int ∧ s'.addrs = s.addrs := by
    rcases hev with hev | ⟨r, sole, st, hev⟩
    · exact freeNullSite_core6 (cfg := cfg) (f := f) (fn := fn) (lb := lb)
        hE hM hL hfr hplain n (.DTYPE_Base .DTYPE_Void) (string.ofString "free")
        [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns md hint
        (by simpa using hpaI) hfa hra hmdv addr pr h0 rfl hdvs
        d dc _ [a] cc hd hb hrep hat0 hpa0 ht rfl (by rw [hdty]) (by rw [hdty]) (by simp [hpsa]) hra' hrt
        htk rfl (hevs _ hev)
    · exact freeNoprov0Site_core6 (cfg := cfg) (f := f) (fn := fn) (lb := lb)
        hE hM hL hfr hplain n (.DTYPE_Base .DTYPE_Void) (string.ofString "free")
        [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns md hint
        (by simpa using hpaI) hfa hra hmdv addr pr h0 rfl hdvs
        d dc _ [a] cc hd hb hrep hat0 hpa0 ht rfl (by rw [hdty]) (by rw [hdty]) (by simp [hpsa]) hra' hrt
        htk rfl r sole st (hevs _ hev)
  exact .inl ⟨μ, l, ρ', σ, s', hok', by rw [htk']; rfl, WalkLibF6.libSide6_same hn haddrs⟩


open LLVM2Lean.IR (FnTy Arg CallConv TailKind Decl) in
open Equiv.Ops.HeapSite (PlainActs) in
/-- **`freeNullCall_sim6` at a generic instruction** (`{id ins}`), for a dispatch that keeps the
instruction abstract: the call's shape (as `FreeUbF6.freeCallOkE_parts` gives it) with a
`FreeNullArg` operand. -/
theorem freeNullCallE_sim6 {μ : MemMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {σ : VState} {s : St} {md : Equiv.Corr.VMd} {c : LLVM2Lean.IR.Call}
    {id : instr_id} {ins : instr dtyp}
    (cfg : SemCfg) (f : FnId) (fn : Func) (lb : Label) (o : Orc)
    (genv : Vellvm.Semantics.Handlers.Global.global_env)
    {wild : Bool} {Ad : Equiv.Bridge.PtrMap → LLVM2Lean.IR.Mem → Prop} (hE : WildPairsF6.EnvRel6 wild μ.ι sc Γ l ρ) (hI : Equiv.Corr.InstRel m sc id ins md (.call c))
    (hlib : Equiv.Whole.GlueF4.libIntr? ((id, ins), md) = some (string.ofString "free"))
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ())
    {ex : Option local_id} (hL : LocalsLive6 μ s.mem ex l ρ wild)
    (hM : MemF6 μ σ s.mem wild Ad)
    (hfr : s.mem.frames ≠ []) (hplain : PlainActs s.acts)
    (hdc : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → Equiv.Corr.heapDeclOk dc = true)
    (hrep : m.replaces? .free = none) (ht : m.mayRunThreads = false)
    (hdecl : ∀ (d : DeclId) (dc : LLVM2Lean.IR.Decl), m.decls[d]? = some dc → dc.builtin? = some .free →
      Equiv.Ops.HeapSite.EnvPlain dc.attrs ∧ dc.attrs.nofree = false ∧ ∀ a ∈ dc.paramAttrs, a = {})
    (hshape : ∃ n fname e anns pa, id = .IVoid n ∧
      ins = INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name fname)))
        [((.DTYPE_Base .DTYPE_Pointer, e), pa)] anns [] ∧
      anns.all Equiv.Corr.memIntrAnnOk = true ∧ pa.all Equiv.Corr.memIntrAttrOk = true ∧
      FreeNullArg l e) :
    WalkLibF6.CodeSim6L 0 (WalkLibF6.LibSide6 ((id, ins), md) (string.ofString "free") μ s)
      cfg m f fn lb o genv μ sc Γ ex l ρ σ s [((id, ins), md)] [.call c] wild Ad := by
  obtain ⟨n, fname, e, anns, pa, rfl, rfl, han, hpaI, hnull⟩ := hshape
  exact freeNullCall_sim6 cfg f fn lb o genv hE n fname e pa anns hI han hpaI hlib hw hL hM hfr hplain
    hdc hrep ht hdecl hnull

end Block

end Equiv.Whole.FreeNoopF6
