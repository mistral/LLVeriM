import LLVM2Lean
import Equiv.Ops.HeapCallExec

/-!
# `malloc` and `free` calls in LLVM2Lean (site layer)

The exec layer (`Ops/HeapCallExec.lean`) computes the built-ins `Libc.execAlloc .malloc/.free`.
A call `call @malloc(i64 n)` / `call @free(ptr p)` of a declaration runs more than that: `Module.call`
starts an environment frame, whose step (`envStep`, `Sem/Env.lean:105`) runs `Libc.prelude`, the
built-in under its own activation (`withLimits`, then `exitLimits`), `builtinResult` and
`Libc.pending`. `mallocSite_run` / `freeSite_run` compute the whole call under:

* `hat : EnvPlain (dc.attrs.meet site)`, `hpa : ∀ a ∈ dc.paramAttrs, a = {}`: the declaration's
  and call site's function attributes leave what the step reads at its default (`EnvPlain`; inert
  ones such as `nounwind`, `nosync`, `nofree` are allowed), and no parameter
  attribute (Corr's `heapDeclOk` relates the declaration);
* `hK : s.acts.all (·.kindsFree)`: no live activation restricts inaccessible or errno memory
  (no `memory(...)` attribute);
* `ht : m.mayRunThreads = false` (`malloc`/`free` may synchronise, `Libc.pending`);
* the exec layer's hypotheses: `hok` (the failure choice not taken; at a `LibOk` oracle, or
  `Orc.zero`, every internal answer is `0`), `hmax`, and for `free` `hff`/`hcut`/`hfam`, restated
  at the state with the built-in's activation pushed (`pushed a s`, `a` the call's attributes).

The result is the exec layer's (`Mem.malloc`'s / `Mem.free`'s answer), and on success the final
state has the new memory and the caller's activations back (`s'.acts = s.acts`).

The generic helpers (`paramAt_of_empty` .. `call_env_ret`) are copies of
`Equiv/Whole/LibIOF4.lean`.

Open (not covered here): `malloc(0)` (D-0004/D-0005: `hpos` in `mallocExec_agree`), `free(null)`
(`hq`), a `free` whose `Mem.free` fails (an error outcome: the call's run is that error), and
`malloc`'s oom answer: `hr` assumes `Mem.malloc` succeeds, so the glue discharges it from
MemBound (D-0048) through `PlaceOk.malloc_ne_oom` (`liveBytes m + size ≤ B`); there is no
Vellvm-side transport like `LiveBound.alloca_ne_oom_of_V` for `malloc` yet.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Ops.HeapSite
variable [Who]

/-! ## Generic helpers (copies of `Equiv/Whole/LibIOF4.lean`) -/

theorem paramAt_of_empty {as : List ParamAttrs} (h : ∀ a ∈ as, a = {}) (i : Nat) :
    paramAt as i = {} := by
  unfold paramAt
  cases hi : as[i]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? hi)

theorem checkArgs_empty (what : String) (f : ParamAttrs → ParamAttrs) {ps : List ParamAttrs}
    (h : ∀ a ∈ ps, a = {}) (args : List Val) :
    (checkArgs what f ps args : M (List Val)) = checkArgs what f [] args := by
  unfold checkArgs
  simp only [paramAt_of_empty h]
  rfl

theorem breaks_empty (e : Libc.ArgEffect) : e.breaks {} = none := by
  unfold Libc.ArgEffect.breaks; rfl

theorem forIn_yield_run (o : Orc) (s : St) :
    ∀ (l : List (ParamAttrs × Nat)) (body : ParamAttrs × Nat → PUnit → M (ForInStep PUnit)),
      (∀ x ∈ l, ∀ u, body x u = pure (ForInStep.yield PUnit.unit)) →
      (forIn l PUnit.unit body : M PUnit).run o s = .ret [] (.ok PUnit.unit, s)
  | [], _, _ => rfl
  | x :: l, body, h => by
    rw [List.forIn_cons, SemM.run_bind, h x List.mem_cons_self]
    show (T.ret [] (Except.ok (ForInStep.yield PUnit.unit), s) >>= _) = _
    simp
    exact forIn_yield_run o s l body (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem exitParams_empty (fin unwind : Bool) (arg : Nat → Option Val) :
    ∀ (as : List ParamAttrs) (i : Nat), (∀ a ∈ as, a = {}) →
      (exitParams fin unwind arg as i : M Unit) = pure ()
  | [], _, _ => rfl
  | a :: as, i, h => by
    have ha : a = {} := h a List.mem_cons_self
    subst ha
    simp only [exitParams]
    rw [exitParams_empty fin unwind arg as (i + 1) (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp

theorem run_get_bind {α : Type} (o : Orc) (f : St → M α) (σ : St) :
    (get >>= f).run o σ = (f σ).run o σ := by
  rw [SemM.run_bind]; show (T.ret [] (Except.ok σ, σ) >>= _) = _; simp

theorem pending_none (f : Libc.Fn) (e : EnvFrame) (dc : Decl) (m : Module) (acts : List Act)
    (hm : e.attrs.mem = {}) (hK : acts.all (·.kindsFree) = true) (ht : m.mayRunThreads = false) :
    Libc.pending f e dc acts m = none := by
  -- `pending` reads `f.effectsOn e.args` (llvm2lean IR/Sem/Libc/Base.lean:667-668), and
  -- the new built-ins' effects are no longer closed terms; `{}` (all `readwrite`) covers any need.
  have hr : ({} : MemEffects).readExcluded? (f.effectsOn e.args) = none := by
    unfold MemEffects.readExcluded?
    have hc : ∀ n : Access, (n.covers .read && !(Access.readwrite).covers .read) = false := by
      intro n; cases n <;> decide
    simp only [show ({} : MemEffects).argmem = .readwrite from rfl,
      show ({} : MemEffects).inaccessiblemem = .readwrite from rfl,
      show ({} : MemEffects).errnomem = .readwrite from rfl,
      show ({} : MemEffects).other = .readwrite from rfl, hc, Bool.false_eq_true, ↓reduceIte]
  simp [Libc.pending, hm, hr, kindReadExcluded?_of_kindsFree hK, ht]

theorem call_env_ret (m : Module) (d : DeclId) (dc : Decl) (vs : List Val) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s s' : St) (es : List Event) (v : Val)
    (hd : m.decls[d]? = some dc)
    (hs : (envStep {} m { decl := d, args := vs, argTys := tys, attrs := dc.attrs.meet site } :
        M StepRes).run o s = .ret es (.ok (.inr (.inl (.ret v))), s')) :
    (Module.call {} m ⟨.decl d, vs, tys, site⟩ : M Ret).run o s = .ret es (.ok (.ret v), s') := by
  unfold Module.call
  rw [callBig_unfold]
  simp only [sem]
  simp [init, Module.decl?, hd]
  rw [iter_unfold]
  simp [bigStep, SemM.run_bind]
  rw [hs]
  simp [bigK, kont, SemM.run_pure]

/-- `Module.call` passes `envStep`'s error through (the error direction of `call_env_ret`).
Shared by `HeapCallSiteExamples` and `Whole.LibIOF4`. -/
theorem call_env_err (m : Module) (d : DeclId) (dc : Decl) (vs : List Val) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s s' : St) (es : List Event) (e : Outcome)
    (hd : m.decls[d]? = some dc)
    (hs : (envStep {} m { decl := d, args := vs, argTys := tys, attrs := dc.attrs.meet site } :
        M StepRes).run o s = .ret es (.error e, s')) :
    (Module.call {} m ⟨.decl d, vs, tys, site⟩ : M Ret).run o s = .ret es (.error e, s') := by
  unfold Module.call
  rw [callBig_unfold]
  simp only [sem]
  simp [init, Module.decl?, hd]
  rw [iter_unfold]
  simp [bigStep, SemM.run_bind]
  rw [hs]
  simp [bigK, kont, SemM.run_pure]

theorem run_getMem' (o : Orc) (σ : St) : (getMem : M Mem).run o σ = .ret [] (.ok σ.mem, σ) := rfl

theorem checkArgs_ptr (p : PPtr) (a : BitVec 64) (o : Orc) (s : St) (hp : p.addr? s.mem = some a) :
    (checkArgs "library call argument" Libc.builtinChecks [] [Val.ptr p] :
      M (List Val)).run o s = .ret [] (.ok [.ptr p], s) := by
  have ha : paramAt [] 0 = {} := rfl
  simp [checkArgs, checkAttrs, List.zipIdx, ha, Libc.builtinChecks, ParamAttrs.unchecked,
    ValMd.applyPoison, Val.noFPClass, ValMd.applyLeaf_ptr_mem, SemM.run_bind, run_getMem', hp]

/-! ## The preludes -/

omit [Who] in
/-- **The attributes a `malloc`/`free` call's environment step reads, at their defaults**
`memory(...)` (`Libc.prelude`, `Libc.pending`, the activation's rights
`FnAttrs.envAct`), `noreturn` (`builtinResult`), `willreturn` (`Libc.prelude`), the floating-point
environment (`Libc.prelude`, `<math.h>` only) and `returns_twice` (`beginCall`). The others do not
change a returning heap call: `nounwind` is read only when a C++ runtime function unwinds, `nosync`
only with `m.mayRunThreads` (`Libc.pending`, `ht`), `allocFamily`/`allocsize`/`allockind` only by an
environment call's result (`IR.envResult`), `noInfer` only by `Decl.allocKindLib`. `nofree` is the
activation's (`pushed`): `free` needs it off (`hff_of_plain`), `malloc` does not read it. -/
structure EnvPlain (a : FnAttrs) : Prop where
  mem : a.mem = {}
  noreturn : a.noreturn = false
  willreturn : a.willreturn = false
  fpEnv : a.fpEnvNonDefault = false
  returnsTwice : a.returnsTwice = false

omit [Who] in
theorem EnvPlain.empty : EnvPlain ({} : FnAttrs) := ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [Who] in
/-- A declaration's plain attributes met with a call site's empty ones stay plain. -/
theorem EnvPlain.meet_empty {a : FnAttrs} (h : EnvPlain a) : EnvPlain (a.meet {}) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [FnAttrs.meet, h1, h2, h3, h4, h5] <;> rfl

/-- The state the built-in runs in: the caller's, with the built-in's activation (attributes `a`,
the declaration's met with the call site's) pushed by `withLimits`. -/
def pushed (a : FnAttrs) (s : St) : St := s.setActs (a.envAct s.mem.blocks.size :: s.acts)

theorem malloc_prelude (e : EnvFrame) (dc : Decl) (nb : BitVec 64) (o : Orc) (s : St)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.int 64 (.val nb)]) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hK : s.acts.all (·.kindsFree) = true) :
    (Libc.prelude .malloc e dc : M (List Val)).run o s = .ret [] (.ok [.int 64 (.val nb)], s) := by
  have hc : (checkArgs "library call argument" Libc.builtinChecks [] [Val.int 64 (.val nb)] :
      M (List Val)).run o s = .ret [] (.ok [.int 64 (.val nb)], s) := rfl
  have hk := kindExcluded?_of_kindsFree hK Libc.Fn.malloc.effects
  simp [Libc.prelude, ha.mem, ha.willreturn, ha.fpEnv, hargs, checkArgs_empty _ _ hpa, SemM.run_bind, hc]
  have h1 : Val.hasPoisonList [Val.int 64 (PVal.val nb)] = false := rfl
  -- `prelude` judges `f.effectsOn args` (llvm2lean IR/Sem/Libc/Base.lean:722-727).
  have h2 : ({} : MemEffects).coversWrites (Libc.Fn.malloc.effectsOn [Val.int 64 (PVal.val nb)]) = true := rfl
  have h3 : ({} : MemEffects).readNoneExcluded? (Libc.Fn.malloc.effectsOn [Val.int 64 (PVal.val nb)]) = none := rfl
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, and_self]
  rw [run_get_bind]
  simp [hk]
  rw [show ∀ {α β : Type} (f : α → β) (x : M α), f <$> x = x >>= fun a => pure (f a) from
    fun _ _ => rfl, SemM.run_bind, forIn_yield_run o s _ _ (fun y hy u => by
      obtain ⟨pa, i⟩ := y
      have : pa = {} := hpa _ (List.fst_mem_of_mem_zipIdx hy)
      subst this
      simp only [breaks_empty])]
  rfl

theorem free_prelude (e : EnvFrame) (dc : Decl) (q : Ptr) (a : BitVec 64) (o : Orc) (s : St)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.ptr (.val q)]) (hpa : ∀ a ∈ dc.paramAttrs, a = {})
    (hK : s.acts.all (·.kindsFree) = true) (hp : (PPtr.val q).addr? s.mem = some a) :
    (Libc.prelude .free e dc : M (List Val)).run o s = .ret [] (.ok [.ptr (.val q)], s) := by
  have hk := kindExcluded?_of_kindsFree hK Libc.Fn.free.effects
  simp [Libc.prelude, ha.mem, ha.willreturn, ha.fpEnv, hargs, checkArgs_empty _ _ hpa, SemM.run_bind,
    checkArgs_ptr _ a o s hp]
  have h1 : Val.hasPoisonList [Val.ptr (PPtr.val q)] = false := rfl
  -- `prelude` judges `f.effectsOn args` (llvm2lean IR/Sem/Libc/Base.lean:722-727).
  have h2 : ({} : MemEffects).coversWrites (Libc.Fn.free.effectsOn [Val.ptr (PPtr.val q)]) = true := rfl
  have h3 : ({} : MemEffects).readNoneExcluded? (Libc.Fn.free.effectsOn [Val.ptr (PPtr.val q)]) = none := rfl
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, and_self]
  rw [run_get_bind]
  simp [hk]
  rw [show ∀ {α β : Type} (f : α → β) (x : M α), f <$> x = x >>= fun a => pure (f a) from
    fun _ _ => rfl, SemM.run_bind, forIn_yield_run o s _ _ (fun y hy u => by
      obtain ⟨pa, i⟩ := y
      have : pa = {} := hpa _ (List.fst_mem_of_mem_zipIdx hy)
      subst this
      simp only [breaks_empty])]
  rfl

/-! ## The environment steps -/

theorem run_memRead_size (o : Orc) (s : St) :
    (memRead (fun mm => Except.ok mm.blocks.size) : M Nat).run o s =
      .ret [] (.ok s.mem.blocks.size, s) := rfl

/-- **`malloc(n)`'s environment step** when `Mem.malloc` answers `(q, m')`: it returns `q`, with the
new memory and the caller's activations. -/
theorem malloc_env_ok (m : Module) (e : EnvFrame) (dc : Decl) (nb : BitVec 64) (o : Orc) (s : St)
    (q : Ptr) (m' : Mem)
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
      .ret [] (.ok (.inr (.inl (.ret (.ptr (.val q))))), s') ∧ s'.mem = m' ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged := by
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
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **`free(p)`'s environment step** when `Mem.free` answers `m'`: it returns, with the new memory
and the caller's activations. `free`'s own checks are read at the state with the built-in's
activation pushed (`pushed e.attrs s`). -/
theorem free_env_ok (m : Module) (e : EnvFrame) (dc : Decl) (q : Ptr) (a : BitVec 64) (o : Orc)
    (s : St) (m' : Mem)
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
      .ret [] (.ok (.inr (.inl (.ret .unit))), s') ∧ s'.mem = m' ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged := by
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

/-! ## The calls -/

/-- **A call of `@malloc(i64 n)`** (a declaration with built-in `malloc`, `EnvPlain` attributes) when
`Mem.malloc` answers `(q, m')`: it returns `q`, the memory is `m'`, and the caller's activations
are back. -/
theorem mallocSite_run (m : Module) (d : DeclId) (dc : Decl) (nb : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St) (q : Ptr) (m' : Mem)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false)
    (hok : o.int (HasTicks.tick s .int) ≠ 1) (hmax : nb.toNat < Mem.maxAlloc)
    (hb0 : 0 < s.mem.blocks.size)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) = .ok (q, m')) :
    ∃ s', (Module.call {} m ⟨.decl d, [.int 64 (.val nb)], tys, site⟩ : M Ret).run o s =
      .ret [] (.ok (.ret (.ptr (.val q))), s') ∧ s'.mem = m' ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged := by
  obtain ⟨s', hs, hm, hac, hk1, hk2, hk3⟩ := malloc_env_ok m
    { decl := d, args := [.int 64 (.val nb)], argTys := tys, attrs := dc.attrs.meet site }
    dc nb o s q m' hd hb hrep rfl rfl hat rfl hpa hK ht hok hmax hb0 hr
  exact ⟨s', call_env_ret m d dc _ tys site o s s' _ _ hd hs, hm, hac, hk1, hk2, hk3⟩

/-- **A call of `@free(ptr p)`** (a declaration with built-in `free`, `EnvPlain` attributes) when
`Mem.free` answers `m'` and none of `free`'s checks fires: it returns, the memory is `m'`, and the
caller's activations are back. -/
theorem freeSite_run (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (a : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St) (m' : Mem)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val q).addr? s.mem = some a) (ha0 : a ≠ 0)
    (hq : q ≠ Ptr.null)
    (hff : (pushed (dc.attrs.meet site) s).freeForbiddenVia q.blk (some q) = false)
    (hcut : ∀ m : Mem, ((pushed (dc.attrs.meet site) s).setMem m).extFreeCut? q.blk = none)
    (hfam : ∀ k fam, s.mem.fixedOf q.blk = some k → k.kind = .heap fam → fam = .malloc)
    (hr : s.mem.free .malloc (.val q) = .ok m') :
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run o s =
      .ret [] (.ok (.ret .unit), s') ∧ s'.mem = m' ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged := by
  obtain ⟨s', hs, hm, hac, hk1, hk2, hk3⟩ := free_env_ok m
    { decl := d, args := [.ptr (.val q)], argTys := tys, attrs := dc.attrs.meet site }
    dc q a o s m' hd hb hrep rfl rfl hat rfl hpa hK ht hp ha0 hq hff hcut hfam hr
  exact ⟨s', call_env_ret m d dc _ tys site o s s' _ _ hd hs, hm, hac, hk1, hk2, hk3⟩

/-! ## With Vellvm's handlers -/

section Agree
open Equiv.Bridge
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Handlers.Intrinsics
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- **`mallocSite_sim`**: when LLVM2Lean's `Mem.malloc` answers `(q, m')` at the call, the call
returns `q`, Vellvm's `handle_malloc` returns some `v`, and `MemInv` holds after both at an
extended map `μ'` that relates `v` to `q`. -/
theorem mallocSite_sim (μ : MemMap) (gs) (vs : VState) (m : Module) (d : DeclId) (dc : Decl)
    (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (nb : BitVec 64) (tys : List Ty)
    (site : FnAttrs) (o : Orc) (s : St) (q : Ptr) (m' : Mem)
    (h : MemInv μ vs s.mem) (hpad : μ.PadOf gs)
    (hn : nb.toNat = (Vellvm.Numeric.Integers.unsigned sz x).toInt.toNat) (hpos : 0 < nb.toNat)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .malloc)
    (hrep : m.replaces? .malloc = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false)
    (hok : o.int (HasTicks.tick s .int) ≠ 1) (hmax : nb.toNat < Mem.maxAlloc)
    (hr : s.mem.malloc .malloc nb.toNat 16 true
      (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) = .ok (q, m')) :
    ∃ s' vs' v μ',
      (Module.call {} m ⟨.decl d, [.int 64 (.val nb)], tys, site⟩ : M Ret).run o s =
        .ret [] (.ok (.ret (.ptr (.val q))), s') ∧ s'.mem = m' ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧
      runMemE (handle_malloc [.DVALUE_I sz x] 8) vs = .raise_ret (vs', v) ∧
      μ.Le μ' ∧ MemInv μ' vs' m' ∧ ValRel μ'.ι ptrT (vptr v) (.ptr (.val q)) := by
  obtain ⟨s', hc, hm, hac, hk1, hk2, hk3⟩ := mallocSite_run m d dc nb tys site o s q m' hd hb hrep hat hpa hK ht
    hok hmax h.wf.nonnull hr
  have hA := MemInv.malloc μ gs vs s.mem h hpad sz x nb.toNat
    (o.int (HasTicks.tick (HasTicks.bump s .int) .int)) hn hpos hmax (by rw [hr]; simp [Except.map])
  rw [hr] at hA
  generalize hv : runMemE (handle_malloc [.DVALUE_I sz x] 8) vs = rv at hA
  cases hA with
  | val a b hR =>
    obtain ⟨vs', v⟩ := a
    obtain ⟨μ', hle, hinv, hval⟩ := hR
    exact ⟨s', vs', v, μ', hc, hm, hac, hk1, hk2, hk3, rfl, hle, hinv, hval⟩

/-- **`freeSite_sim`**: when LLVM2Lean's `Mem.free` answers `m'` at the call of `@free` on the
pointer `blockPtr b addr base` (related to Vellvm's `(addr, [aid])` by `μ`), and none of `free`'s
own checks fires, the call returns, Vellvm's `handle_free` returns, and `MemInv` holds after both. -/
theorem freeSite_sim (μ : MemMap) (gs) (vs : VState) (m : Module) (d : DeclId) (dc : Decl)
    (addr : Z) (aid : N) (b : LLVM2Lean.IR.BlockId) (base : Z) (a : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St) (m' : Mem)
    (h : MemInv μ vs s.mem) (hpad : μ.PadOf gs)
    (hι : μ.ι.blockOf aid = some (b, base))
    (hoff : -2 ^ 64 < addr.toInt - base.toInt ∧ addr.toInt - base.toInt < 2 ^ 64)
    (hnz : addr.toInt ≠ 0)
    (hD4 : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → k.live = .alive → 0 < k.size)
    (hroot : ∀ ps, Vellvm.Utils.IntMaps.lookup addr (heapV vs) = some ps →
      ∀ p ∈ ps, VPtr.aid? p = some aid)
    (hfam : ∀ k fam, s.mem.meta? b = some k → k.kind = .heap fam → fam = .malloc)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false)
    (hp : (PPtr.val (blockPtr b addr base)).addr? s.mem = some a)
    (hff : (pushed (dc.attrs.meet site) s).freeForbiddenVia b (some (blockPtr b addr base)) = false)
    (hcut : ∀ m : Mem, ((pushed (dc.attrs.meet site) s).setMem m).extFreeCut? b = none)
    (hr : s.mem.free .malloc (.val (blockPtr b addr base)) = .ok m') :
    ∃ s' vs',
      (Module.call {} m ⟨.decl d, [.ptr (.val (blockPtr b addr base))], tys, site⟩ : M Ret).run
          o s = .ret [] (.ok (.ret .unit), s') ∧ s'.mem = m' ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧
      runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) vs = .raise_ret (vs', ()) ∧
      MemInv μ vs' m' := by
  have hb0 : b ≠ 0 := h.rel.inj.1 _ _ _ hι
  have hqn : blockPtr b addr base ≠ Ptr.null := by
    intro h'; exact hb0 (congrArg Ptr.blk h')
  have hfam' : ∀ k fam, s.mem.fixedOf (blockPtr b addr base).blk = some k →
      k.kind = .heap fam → fam = .malloc := by
    intro k fam hk hkind
    simp only [Mem.fixedOf, Option.map_eq_some_iff] at hk
    obtain ⟨k', hk', rfl⟩ := hk
    exact hfam k' fam hk' hkind
  have ha0 : a ≠ 0 := by
    intro h0; subst h0
    exact addrOf_ne_zero_of_free h.wf hb0 hr (by rw [← PPtr.addr?_val]; exact hp)
  obtain ⟨s', hc, hm, hac, hk1, hk2, hk3⟩ := freeSite_run m d dc (blockPtr b addr base) a tys site o s m' hd hb
    hrep hat hpa hK ht hp ha0 hqn hff hcut hfam' hr
  have hA := MemInv.free μ gs vs s.mem h hpad addr aid b base hι hoff hnz hD4 hroot hfam
  rw [hr] at hA
  generalize hv : runMemE (handle_free [.DVALUE_Pointer (addr, some [aid])]) vs = rv at hA
  cases hA with
  | val a b hR =>
    obtain ⟨vs', u⟩ := a
    exact ⟨s', vs', hc, hm, hac, hk1, hk2, hk3, rfl, hR⟩
end Agree

end Equiv.Ops.HeapSite
