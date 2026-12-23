import Equiv.Ops.HeapCallClose

/-!
# `malloc` and `free` calls keep LLVM2Lean's address table

`HeapCallSite.malloc_env_ok`/`free_env_ok` and `mallocSite_run`/`freeSite_run` with one more
conclusion, `s'.addrs = s.addrs`: the built-ins' run writes the memory and the activations, never
the module's address table (`StG.addrs`, written only by module initialisation). The proofs are the
originals', whose final `simp` closes the extra equation by `rfl`. `RelF4Walk.noFrag4_lib`'s `hg`
(the globals' table kept) at the heap call sites comes from here, through
`MallocSim4.mallocSite_core4F`/`FreeSim4.freeSite_core4F`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

namespace Equiv.Ops.HeapSite
variable [Who]

/-- `malloc_env_ok`, and the address table is kept. -/
theorem malloc_env_ok_addrs (m : Module) (e : EnvFrame) (dc : Decl) (nb : BitVec 64) (o : Orc)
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
      .ret [] (.ok (.inr (.inl (.ret (.ptr (.val q))))), s') ∧ s'.mem = m' ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧ s'.addrs = s.addrs := by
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
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `free_env_ok`, and the address table is kept. -/
theorem free_env_ok_addrs (m : Module) (e : EnvFrame) (dc : Decl) (q : Ptr) (a : BitVec 64)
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
      .ret [] (.ok (.inr (.inl (.ret .unit))), s') ∧ s'.mem = m' ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧ s'.addrs = s.addrs := by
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

/-- **A call of `@malloc` keeps the address table**: the state `mallocSite_run` returns has
`s.addrs`. -/
theorem mallocSite_run_addrs (m : Module) (d : DeclId) (dc : Decl) (nb : BitVec 64) (tys : List Ty)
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
    s'.addrs = s.addrs := by
  obtain ⟨s'', hs, -, -, -, -, -, ha⟩ := malloc_env_ok_addrs m
    { decl := d, args := [.int 64 (.val nb)], argTys := tys, attrs := dc.attrs.meet site }
    dc nb o s q m' hd hb hrep rfl rfl hat rfl hpa hK ht hok hmax hb0 hr
  have h2 := call_env_ret m d dc _ tys site o s s'' _ _ hd hs
  rw [hc] at h2
  cases h2
  exact ha

/-- **A call of `@free` keeps the address table**: the state `freeSite_run` (or `freeSite_close`)
returns has `s.addrs`. -/
theorem freeSite_run_addrs (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (a : BitVec 64)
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
    s'.addrs = s.addrs := by
  obtain ⟨s'', hs, -, -, -, -, -, ha⟩ := free_env_ok_addrs m
    { decl := d, args := [.ptr (.val q)], argTys := tys, attrs := dc.attrs.meet site }
    dc q a o s m' hd hb hrep rfl rfl hat rfl hpa hK ht hp ha0 hq hff hcut hfam hr
  have h2 := call_env_ret m d dc _ tys site o s s'' _ _ hd hs
  rw [hc] at h2
  cases h2
  exact ha

end Equiv.Ops.HeapSite
