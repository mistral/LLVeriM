import Equiv.Sim.InstrF2
import Equiv.Sim.LRun
import Equiv.Ops.HeapCallClose
import Equiv.Sim.MemIntrSite

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Sim.HeapCallSim4
open Equiv.Sim.InstrF2 (PlainV)

section L
variable [Who] {cfg : SemCfg} {m : Module} {o : Orc}

omit [Who] in
/-- `MemIntrSite.argsRefusal_plain` with `ps` implicit. -/
theorem argsRefusal_plain' {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg), args.all (fun a => a.attrs == {}) = true →
      argsRefusal? ps i args = none :=
  Equiv.Sim.MemIntrSite.argsRefusal_plain ps hps

omit [Who] in
theorem abiMismatchArgs_plain' {ps : List ParamAttrs} (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (site : List ParamAttrs), site.all (· == {}) = true →
      abiMismatchArgs ps i site = none
  | _, [], _ => rfl
  | i, a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [abiMismatchArgs, hps i]
    exact abiMismatchArgs_plain' hps (i + 1) as h

omit [Who] in
theorem decl?_of {d : DeclId} {dc : Decl} (hd : m.decls[d]? = some dc) :
    (m.decl? d : M Decl) = pure dc := by
  simp [Module.decl?, hd]

/-- `PlainV` at one state: the empty attribute checks return `w` unchanged and quietly from `s`. A
pointer's check reads its block's address, so it holds only at a state where the block is mapped. -/
def PlainVAt (o : Orc) (s : St) (w : Val) : Prop :=
  ∀ (what : String) (pend : Bool),
    (checkAttrsAll what [({} : ParamAttrs), {}] {} w pend : M Val).run o s = .ret [] (.ok w, s)

theorem plainVAt_of {w : Val} (hw : PlainV w) (o : Orc) (s : St) : PlainVAt o s w := fun what pend => by
  rw [hw what pend]; rfl

theorem run_applyLeaf_ptr {q : Ptr} {s : St} {a : BitVec 64} (ha : s.mem.addrOf q = some a) :
    (({} : ValMd).applyLeaf (.ptr (.val q)) : M Val).run o s = .ret [] (.ok (.ptr (.val q)), s) := by
  rw [ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem, T.ret_bind]
  simp only [PPtr.addr?_val, ha]
  rfl

/-- A pointer whose block is mapped at `s` passes the empty attribute checks unchanged (`malloc`'s
result, `free`'s argument). -/
theorem plainVAt_ptr {q : Ptr} {s : St} (hq : (s.mem.addrOf q).isSome) :
    PlainVAt o s (.ptr (.val q)) := fun what pend => by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hq
  have hl := run_applyLeaf_ptr (o := o) ha
  unfold checkAttrsAll
  simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl,
    show ({} : ParamAttrs).derefBytes = 0 from rfl]
  rw [run_bind_ret hl]
  simp only []
  rw [run_bind_ret hl]
  exact hl

theorem run_checkArg_plainVAt (what : String) {v : Val} {s : St} (hv : PlainVAt o s v) :
    (checkArg what [{}, {}] v : M ArgPre).run o s = .ret [] (.ok (.val v), s) := by
  unfold checkArg
  rw [run_bind_ret (hv what true)]
  unfold checkAbi
  simp only [List.any_cons, List.any_nil]
  rw [argPre_eq_val (by decide)]
  rfl

theorem run_checkCallArgs_at {ρ : Env} {ps : List ParamAttrs} {s : St}
    (hps : ∀ i, ps.getD i {} = {}) :
    ∀ (i : Nat) (args : List Arg) (vs : List Val), args.length = vs.length →
      args.all (fun a => a.attrs == {}) = true →
      (∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
        PlainVAt o s p.2) →
      (checkCallArgs ρ ps i args : M _).run o s = .ret [] (.ok (vs.map .val), s)
  | _, [], [], _, _, _ => rfl
  | i, a :: as, v :: vs, hl, ha, hev => by
    obtain ⟨t, op, at'⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at ha
    obtain ⟨rfl, ha⟩ := ha
    obtain ⟨he, hpv⟩ := hev _ List.mem_cons_self
    have ih := run_checkCallArgs_at hps (i + 1) as vs (by simpa using hl) ha
      fun p hp => hev p (List.mem_cons_of_mem _ hp)
    simp only [checkCallArgs, hps i]
    rw [run_bind_ret he, run_bind_ret (run_checkArg_plainVAt _ hpv), run_bind_ret ih]
    rfl
  | _, [], _ :: _, hl, _, _ => by simp at hl
  | _, _ :: _, [], hl, _, _ => by simp at hl

theorem beginCall_decl {caller : Func} {ρ : Env} {d : DeclId} {dc : Decl} {fty : FnTy}
    {args : List Arg} {tk : TailKind} {cc : Option CallConv} {vs : List Val} {s : St}
    (hd : m.decls[d]? = some dc) (hty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : args.all (fun a => a.attrs == {}) = true)
    (hpa : dc.paramAttrs.all (· == {}) = true) (hra : dc.retAttrs = {})
    (hrt : dc.attrs.returnsTwice = false)
    (hlen : args.length = vs.length)
    (hev : ∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      PlainVAt o s p.2) :
    (beginCall cfg m caller ρ ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ : M _).run o s =
      .ret [] (.ok (.inl ⟨.decl d, vs, args.map (·.ty), {}⟩), s) := by
  have hps : ∀ i, (dc.paramAttrs.map ParamAttrs.valueChecks).getD i {} = {} := by
    intro i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hi : dc.paramAttrs[i]? with
    | none => rfl
    | some a =>
      have := List.all_eq_true.1 hpa a (List.mem_of_getElem? hi)
      simp only [beq_iff_eq] at this
      subst this; rfl
  have hsite : (args.map (·.attrs)).all (· == {}) = true := by simpa [List.all_map] using hat
  have hmis : abiMismatch (args.map (·.attrs)) {} (dc.paramAttrs.map ParamAttrs.valueChecks) {}
      fty.params.length = none := by
    simp only [abiMismatch]
    rw [abiMismatchArgs_plain' hps 0 _ (by
      simp only [List.all_eq_true] at hsite ⊢
      exact fun x hx => hsite x (List.mem_of_mem_take hx))]
    rfl
  have hrd := abiMismatchReads_none hmis
  have href := argsRefusal_plain' hps 0 args hat
  have hini : args.any (fun a => !a.attrs.initializes.isEmpty) = false := by
    simp only [List.all_eq_true, beq_iff_eq] at hat
    exact List.any_eq_false.mpr fun a ha => by simp [hat a ha]
  have hch : Call.copyCharge ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine L.byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  have hE : (evalCallArgs cfg 0 ρ (dc.paramAttrs.map ParamAttrs.valueChecks) 0 args none : M (List Val)).run o s
      = .ret [] (.ok vs, s) := by
    simp only [evalCallArgs, chargeCopies_zero]
    rw [run_bind_ret (run_checkCallArgs_at hps 0 args vs hlen hat hev)]
    simp only [L.checkStoreBacks_vals, L.raiseRefused_vals, L.makeCopies_vals, pure_bind]
    rfl
  subst hty
  simp only [beginCall, Callee.resolve, codeTy, Code.paramAttrs, Code.retAttrs, decl?_of hd,
    pure_bind, beq_self_eq_true, Bool.true_or, ↓reduceIte, hra, hrd, hmis, href, hva,
    Bool.false_eq_true, Option.orElse_none, Call.targetRefusal?, Call.refusal?, hini,
    bne_self_eq_false, Bool.false_and, Code.returnsTwice, hd, Option.map_some, Option.getD_some, hrt,
    Bool.or_false, hch, Code.declParams]
  have hu : ({} : ParamAttrs).unchecked = none := rfl
  simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [Equiv.Sim.L.siteDeadRefusal_plain _ _ hpa 0 args hat, run_bind_ret hE]
  simp only [vaNoteCall, hva, Bool.false_eq_true, ↓reduceIte, pure_bind]
  rfl

omit [Who] in
theorem returnedParams_plain {t : FnTy} {args : List Val} :
    ∀ (ps : List ParamAttrs) (i : Nat), ps.all (· == {}) = true → returnedParams t args ps i = []
  | [], _, _ => rfl
  | a :: as, i, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [returnedParams]
    exact returnedParams_plain as (i + 1) h

omit [Who] in
theorem calleeLate_decl {d : DeclId} {dc : Decl} {vs : List Val} (hd : m.decls[d]? = some dc)
    (hpa : dc.paramAttrs.all (· == {}) = true) : CalleeLate.of m vs false (.decl d) = {} := by
  simp only [CalleeLate.of, hd, returnedParams_plain _ 0 hpa, List.isEmpty_nil, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]

/-- The callee's `ret w` back into the calling block, for a declaration's call of the plain shape
(no attribute, not `tail`, a plain result `w`): the block goes on with `w`. -/
theorem resumeI_decl_ret {caller : Func} {ρ : Env} {d : DeclId} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {w : Val} {s₁ : St}
    (hat : args.all (fun a => a.attrs == {}) = true) (hw : PlainVAt o s₁ w) :
    (resumeI caller ρ ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ {} vs {}
      false (Call.copyCharge ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ cfg)
      (.ret w) : M _).run o s₁ = .ret [] (.ok (.inl w), s₁) := by
  have hch : Call.copyCharge ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩ cfg = 0 := by
    simp only [Call.copyCharge, byvalBytes]
    refine L.byvalBytes_plain _ _ 0 ?_
    simpa [List.all_map] using hat
  simp only [resumeI, callResult, hch, releaseCopies_zero, L.checkReturnedArgs_plain _ _ hat,
    L.returnedArgsBad_plain _ _ hat, Bool.false_eq_true, ↓reduceIte, pure_bind]
  have h1 : ({} : CalleeLate).retdBad w = false := rfl
  have h2 : ({} : CalleeLate).why? w = none := rfl
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, bind_pure, SemM.run_bind]
  rw [hw "call result" false, T.ret_bind]
  rfl

/-- **The block step of a plain call to a declaration** (`stepI .call` with callee `.external d`,
no attribute, not `tail`): the arguments evaluate quietly to `vs`, the callee `call` runs the
declaration as LLVM2Lean's module does (`hc`, from `CodeSim4.DeclCallOk`) and returns a plain
`w`; the block goes on with `w` from the callee's final state. -/
theorem blockStep_declCall {call : CallTarget → M Ret} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → BMl Ret} {d : DeclId} {dc : Decl} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {vs : List Val} {s s₁ : St} {l : List Event} {w : Val}
    (hd : m.decls[d]? = some dc) (hty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : args.all (fun a => a.attrs == {}) = true)
    (hpa : dc.paramAttrs.all (· == {}) = true) (hra : dc.retAttrs = {})
    (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail)
    (hlen : args.length = vs.length)
    (hev : ∀ p ∈ args.zip vs, (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧
      PlainVAt o s p.2)
    (hc : (call ⟨.decl d, vs, args.map (·.ty), {}⟩).run o s = .ret l (.ok (.ret w), s₁))
    (hw : PlainVAt o s₁ w) :
    (blockStep (stepI cfg m call f caller lb ρ k
        (.call ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩))).run o s =
      T.prepend l ((blockStep (k w)).run o s₁) := by
  have htl : (tk == .tail || tk == .musttail) = false := by rcases htk with rfl | rfl <;> rfl
  have hR : (CallTarget.retAttrs m ⟨.decl d, vs, args.map (·.ty), {}⟩ : M _).run o s =
      .ret [] (.ok {}, s) := by
    simp only [CallTarget.retAttrs, Code.retAttrs, decl?_of hd, pure_bind, hra]; rfl
  refine L.run_blockStep_call (beginCall_decl hd hty hva hat hpa hra hrt hlen hev) htl hR hc ?_
  simp only [calleeLate_decl hd hpa]
  exact resumeI_decl_ret hat hw

theorem plainV_int (nb : BitVec 64) : PlainV (.int 64 (.val nb)) := fun what _ => by
  unfold checkAttrsAll
  simp [ValMd.applyPoison, checkDeref, show ({} : ParamAttrs).unchecked = none from rfl,
    ValMd.applyLeaf]
  intro h; exact absurd rfl h

omit [Who] in
/-- The block `Mem.malloc` makes has an address in the new memory. -/
theorem malloc_addrOf {m m' : Mem} {n c : Nat} {q : Ptr} (hmax : n < Mem.maxAlloc)
    (hr : m.malloc .malloc n 16 true c = .ok (q, m')) : (m'.addrOf q).isSome := by
  unfold Mem.malloc at hr
  simp only [Bool.not_true, Bool.false_or, show ¬ Mem.maxAlloc ≤ n by omega, decide_false] at hr
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok hr
  simp [Mem.addrOf, Mem.meta?]

end L

section Exec
open Equiv.Ops Equiv.Ops.HeapSite
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV
variable [Who]
variable {cfg : SemCfg} {m : Module} {o : Orc}

/-- **`malloc` at an F4 call site, one block step**: LLVM2Lean's
`stepI .call` of the `malloc` declaration, with its argument evaluating quietly to the `i64` size
`nb`, goes on with the new pointer `q` from a state whose memory is `Mem.malloc`'s; Vellvm's
`handle_malloc` answers a pointer `v` related to `q` at a larger `μ'` keeping `MemInv`
(`mallocSite_close`). `hc` is `CodeSim4.DeclCallOk` at this target. -/
theorem mallocCall_exec {call : CallTarget → M Ret} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → BMl Ret} {d : DeclId} {dc : Decl} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {s : St}
    (μ : MemMap) (gs) (vs : VState)
    (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (nb : BitVec 64) (q : Ptr) (m' : Mem)
    (h : MemInv μ vs s.mem) (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat) (hpos : 0 < nb.toNat)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat0 : EnvPlain (dc.attrs.meet {}))
    (hpa0 : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hok : o.int (HasTicks.tick s .int) ≠ 1) (hmax : nb.toNat < Mem.maxAlloc)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) = .ok (q, m'))
    (hty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : args.all (fun a => a.attrs == {}) = true)
    (hra : dc.retAttrs = {}) (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail)
    (hlen : args.length = 1)
    (hev : ∀ p ∈ args.zip [.int 64 (.val nb)], (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s))
    (hc : (call ⟨.decl d, [.int 64 (.val nb)], args.map (·.ty), {}⟩).run o s =
      (Module.call {} m ⟨.decl d, [.int 64 (.val nb)], args.map (·.ty), {}⟩ : M Ret).run o s) :
    ∃ s' vs' v μ',
      (blockStep (stepI cfg m call f caller lb ρ k
          (.call ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩))).run o s =
        (blockStep (k (.ptr (.val q)))).run o s' ∧
      s'.mem = m' ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧
      runMemE (handle_malloc [.DVALUE_I sz x] 8) vs = .raise_ret (vs', v) ∧
      μ.Le μ' ∧ MemInv μ' vs' m' ∧ ValRel μ'.ι ptrT (vptr v) (.ptr (.val q)) ∧
      0 < v.1.toInt ∧ q.blk = s.mem.blocks.size ∧ PlainActs s'.acts := by
  obtain ⟨s', vs', v, μ', hmc, hm, hac, hk1, hk2, hk3, hv, hle, hinv, hval, hvpos, hblk, hpl⟩ :=
    mallocSite_close μ gs vs m d dc sz x nb (args.map (·.ty)) {} o s q m' h hpad hplain hn hpos hd
      hb hrep hat0 hpa0 ht hok hmax hr
  have hpa : dc.paramAttrs.all (· == {}) = true :=
    List.all_eq_true.2 fun a ha => by simp [hpa0 a ha]
  have hev' : ∀ p ∈ args.zip [.int 64 (.val nb)],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainVAt o s p.2 := by
    intro p hp
    refine ⟨hev p hp, ?_⟩
    have h2 : p.2 ∈ [Val.int 64 (.val nb)] := (List.of_mem_zip hp).2
    rw [List.mem_singleton.1 h2]
    exact plainVAt_of (plainV_int nb) o s
  have hw : PlainVAt o s' (.ptr (.val q)) := plainVAt_ptr (hm ▸ malloc_addrOf hmax hr)
  have hcm : (call ⟨.decl d, [.int 64 (.val nb)], args.map (·.ty), {}⟩).run o s =
      .ret [] (.ok (.ret (.ptr (.val q))), s') := hc.trans hmc
  have hstep := blockStep_declCall (cfg := cfg) (call := call) (f := f) (caller := caller)
    (lb := lb) (k := k) (cc := cc) (vs := [.int 64 (.val nb)]) (s₁ := s') (l := []) (w := .ptr (.val q)) hd hty hva hat hpa hra hrt htk hlen hev' hcm hw
  refine ⟨s', vs', v, μ', ?_, hm, hac, hk1, hk2, hk3, hv, hle, hinv, hval, hvpos, hblk, hpl⟩
  rw [hstep, T.prepend_nil]

/-- **`free` at an F4 call site, one block step**: LLVM2Lean's
`stepI .call` of the `free` declaration, with its argument evaluating quietly to a pointer into
the `malloc` block `b`, goes on with `unit` from a state whose memory is `Mem.free`'s; Vellvm's
`handle_free` succeeds keeping `MemInv` (`freeSite_close`). `hc` is `CodeSim4.DeclCallOk`. -/
theorem freeCall_exec {call : CallTarget → M Ret} {f : FnId} {caller : Func} {lb : Label}
    {ρ : Env} {k : Val → BMl Ret} {d : DeclId} {dc : Decl} {fty : FnTy} {args : List Arg}
    {tk : TailKind} {cc : Option CallConv} {s : St}
    (μ : MemMap) (gs) (vs : VState)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (a : BitVec 64) (m' : Mem)
    (h : MemInv μ vs s.mem) (hpad : μ.PadOf gs) (hplain : PlainActs s.acts)
    (hyoung : NofreeYoung s.acts b)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : -2 ^ 64 < addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hapos : 0 < addr.toInt)
    (hD4 : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → k.live = .alive → 0 < k.size)
    (hroot : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV vs) = some ps →
      ∀ p ∈ ps, VPtr.aid? p = some aid)
    (hfam : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → fam = .malloc)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat0 : EnvPlain (dc.attrs.meet {}))
    (hnf0 : (dc.attrs.meet {}).nofree = false)
    (hpa0 : ∀ a ∈ dc.paramAttrs, a = {}) (ht : m.mayRunThreads = false)
    (hp : (PPtr.val (blockPtr b addr base)).addr? s.mem = some a)
    (hr : s.mem.free .malloc (.val (blockPtr b addr base)) = .ok m')
    (hty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : args.all (fun a => a.attrs == {}) = true)
    (hra : dc.retAttrs = {}) (hrt : dc.attrs.returnsTwice = false)
    (htk : tk = .none ∨ tk = .notail)
    (hlen : args.length = 1)
    (hev : ∀ p ∈ args.zip [.ptr (.val (blockPtr b addr base))],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s))
    (hc : (call ⟨.decl d, [.ptr (.val (blockPtr b addr base))], args.map (·.ty), {}⟩).run o s =
      (Module.call {} m ⟨.decl d, [.ptr (.val (blockPtr b addr base))], args.map (·.ty), {}⟩
        : M Ret).run o s) :
    ∃ s' vs',
      (blockStep (stepI cfg m call f caller lb ρ k
          (.call ⟨.external d, fty, args, {}, {}, tk, {}, cc⟩))).run o s =
        (blockStep (k .unit)).run o s' ∧
      s'.mem = m' ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧
      runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) vs = .raise_ret (vs', ()) ∧
      MemInv μ vs' m' ∧ PlainActs s'.acts := by
  obtain ⟨s', vs', hmc, hm, hac, hk1, hk2, hk3, hv, hinv, hpl⟩ :=
    freeSite_close μ gs vs m d dc addr aid b base a (args.map (·.ty)) {} o s m' h hpad hplain hyoung
      hι hoff hapos hD4 hroot hfam hd hb hrep hat0 hnf0 hpa0 ht hp hr
  have hpa : dc.paramAttrs.all (· == {}) = true :=
    List.all_eq_true.2 fun a ha => by simp [hpa0 a ha]
  have hq : (s.mem.addrOf (blockPtr b addr base)).isSome := by
    rw [← PPtr.addr?_val, hp]; rfl
  have hev' : ∀ p ∈ args.zip [.ptr (.val (blockPtr b addr base))],
      (p.1.val.eval ρ : M Val).run o s = .ret [] (.ok p.2, s) ∧ PlainVAt o s p.2 := by
    intro p hp'
    refine ⟨hev p hp', ?_⟩
    have h2 : p.2 ∈ [Val.ptr (.val (blockPtr b addr base))] := (List.of_mem_zip hp').2
    rw [List.mem_singleton.1 h2]
    exact plainVAt_ptr hq
  have hcm : (call ⟨.decl d, [.ptr (.val (blockPtr b addr base))], args.map (·.ty), {}⟩).run o s =
      .ret [] (.ok (.ret .unit), s') := hc.trans hmc
  have hstep := blockStep_declCall (cfg := cfg) (call := call) (f := f) (caller := caller)
    (lb := lb) (k := k) (cc := cc) (vs := [.ptr (.val (blockPtr b addr base))]) (s₁ := s')
    (l := []) (w := .unit) hd hty hva hat hpa hra hrt htk hlen hev' hcm
    (plainVAt_of InstrF2.plainV_unit o s')
  refine ⟨s', vs', ?_, hm, hac, hk1, hk2, hk3, hv, hinv, hpl⟩
  rw [hstep, T.prepend_nil]

end Exec
end Equiv.Sim.HeapCallSim4
