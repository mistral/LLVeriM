import Equiv.Ops.HeapCallClose
import Equiv.Sim.InstrF6Ptr

/-!
# LLVM2Lean's `free` at address `0` is the null no-op

The LLVM2Lean side of `FreeSiteF6.freeZeroProv_sim6`: `free` of a local holding Vellvm's
`(addr, some [aid])` with `addr = 0`.
`Libc.freeChecked` first maps a `.val` pointer whose address (`PPtr.addrF`, read at the block's fixed
fields) is `0` to `Ptr.null` (`Libc.deallocArg`, `Libc/Base.lean:306`), and the rest of the call is
`free(null)`'s: `freeGuard` and the callback cut skip null and `Mem.free_null` leaves the memory as it
is. So LLVM2Lean's call does what Vellvm's `handle_free` does at address `0` (D-0043).

* `freeExec_zeroAddr`: the built-in at a `.val q` whose address is `0` returns `freeOut s (.ok s.mem)`,
  `HeapSite.freeExec_null`'s result.
* `free_env_zeroAddr`, `freeSite_zeroAddr_run`: `HeapSite.free_env_null`/`freeSite_null_run` (and
  `FreeNoopF6.free_env_null_eq`'s address table and counter) at such a `q`: the call returns `void`
  and keeps the memory, the activations, `active`, `atexit`, `tagged`, the address table and the
  internal counter.
* `addr?_zero`: `MemF6.addr` (`AddrAgreeNoArgv`) puts the related block at Vellvm's base, so a
  pointer `PtrRel`-related to `(addr, some [aid])` with `addr = 0` and `aid` not one of `argv`'s
  has LLVM2Lean address `0`. `addr?_zeroAd` is the same at any `MemF6.addr` agreement `Ad` with an
  `AdCarry Ad E New` instance, for `aid` outside its exemption `E` (`AdCarry.read_at`); `addr?_zero`
  is its instance at the default.

**Status:** proved. All declarations use only `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Bridge (MemMap PtrRel VState)
open Vellvm.Semantics.Implementations.IPtrInfinite Vellvm.Semantics.Implementations.Memory
open Equiv.Ops Equiv.Ops.HeapSite

set_option autoImplicit false

namespace Equiv.Whole.FreeZeroAddrF6

section LZero
variable [Who]

/-- **`free` of a pointer at address `0`** through LLVM2Lean's built-in: `deallocArg` sends it to
`Ptr.null`, and the call is `free(null)` (`HeapSite.freeExec_null`). -/
theorem freeExec_zeroAddr (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (q : Ptr) (o : Orc) (s : St)
    (hz : (PPtr.val q).addr? s.mem = some 0) :
    (Libc.execAlloc cfg .free e dc [.ptr (.val q)] : M Libc.Res).run o s =
      freeOut s (.ok s.mem) := by
  unfold Libc.execAlloc Libc.freeChecked
  simp only [Val.asPtr, PPtr.resolveP, PPtr.resolveR, pure_bind, bind_assoc]
  rw [SemM.run_bind, PPtr.fixedR_run]
  simp only [T.ret_bind, T.prepend_nil, Libc.deallocArg_val, PPtr.addrF_fixedP, hz, ↓reduceIte]
  rw [SemM.run_bind, freeGuard_null dc _ _ o s]
  simp only [T.ret_bind, T.prepend_nil, access_mem, memAccess_free]
  rw [SemM.run_bind, run_memWrite]
  simp only [Mem.free_null, T.ret_bind, T.prepend_nil, ne_eq, not_true_eq_false, ↓reduceIte]
  rfl

/-- `HeapSite.free_env_null` (with `FreeNoopF6.free_env_null_eq`'s address table and counter) at a
pointer whose address is `0`. -/
theorem free_env_zeroAddr (m : Module) (e : EnvFrame) (dc : Decl) (q : Ptr) (o : Orc) (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hst : e.started = false) (hex : e.exit = none)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.ptr (.val q)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hz : (PPtr.val q).addr? s.mem = some 0) :
    ∃ s', (envStep {} m e : M StepRes).run o s =
      .ret [] (.ok (.inr (.inl (.ret .unit))), s') ∧ s'.mem = s.mem ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧ s'.addrs = s.addrs ∧
      HasTicks.tick s' .int = HasTicks.tick s .int := by
  have hx := freeExec_zeroAddr {} e dc q o (pushed e.attrs s) hz
  rw [show (pushed e.attrs s).mem = s.mem from rfl] at hx
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
    free_prelude e dc q 0 o s ha hargs hpa hK hz, withLimits, exitLimits, Libc.Res.endsRun,
    Libc.exec, run_memRead_size]
  rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
  have hnr : e.attrs.noreturn = false := ha.noreturn
  simp [freeOut, builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa,
    pending_none _ _ dc m _ ha.mem hK ht, pushed]
  rfl

/-- **A call of `@free` at a pointer whose address is `0`** returns `void` and keeps the memory,
the activations, the address table and the counter (`HeapSite.freeSite_null_run`'s shape). -/
theorem freeSite_zeroAddr_run (m : Module) (d : DeclId) (dc : Decl) (q : Ptr)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hat : EnvPlain (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hz : (PPtr.val q).addr? s.mem = some 0) :
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run o s =
      .ret [] (.ok (.ret .unit), s') ∧ s'.mem = s.mem ∧ s'.acts = s.acts ∧
      s'.active = s.active ∧ s'.atexit = s.atexit ∧ s'.tagged = s.tagged ∧ s'.addrs = s.addrs ∧
      HasTicks.tick s' .int = HasTicks.tick s .int := by
  obtain ⟨s', hs, h1, h2, h3, h4, h5, h6, h7⟩ := free_env_zeroAddr m
    { decl := d, args := [.ptr (.val q)], argTys := tys, attrs := dc.attrs.meet site }
    dc q o s hd hb hrep rfl rfl hat rfl hpa hK ht hz
  exact ⟨s', call_env_ret m d dc _ tys site o s s' _ _ hd hs, h1, h2, h3, h4, h5, h6, h7⟩

end LZero

/-- **LLVM2Lean's address of a zero-address pointer with an allocation's provenance**: `MemF6.addr`
(`AddrAgreeNoArgv`) places the related block at Vellvm's base, so the pointer `PtrRel`-related to
`(addr, some [aid])` with `addr = 0` and `aid` not one of `argv`'s has address `0`. -/
theorem addr?_zeroAd {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {E : N → Prop} {New : N → Z → BlockMeta → Prop}
    [Equiv.Whole.RelF6.AdCarry Ad E New] (hM : Equiv.Whole.RelF6.MemF6 μ σ m wild Ad)
    {addr : Z} {aid : N} {q : Ptr} (hp : PtrRel μ.ι (addr, some [aid]) (.val q))
    (hna : ¬ E aid) (hz : addr.toInt = 0) :
    (PPtr.val q).addr? m = some 0 := by
  cases hp with
  | alloc a aid b base hι =>
    obtain ⟨k, hk⟩ := hM.inv.rel.mapped aid b base hι
    have := Equiv.Whole.RelF6.AdCarry.read_at hM.addr hna hι hk
    simp only [PPtr.addr?_val, Mem.addrOf, hk, Option.map_some, this, ← BitVec.ofInt_add]
    rw [show base.toInt + (addr.toInt - base.toInt) = 0 by omega]; rfl

/-- `addr?_zeroAd` at the default agreement `AddrAgreeNoArgv` (exemption `ArgvAid`). -/
theorem addr?_zero {μ : MemMap} {σ : VState} {m : Mem} {wild : Bool}
    (hM : Equiv.Whole.RelF6.MemF6 μ σ m wild)
    {addr : Z} {aid : N} {q : Ptr} (hp : PtrRel μ.ι (addr, some [aid]) (.val q))
    (hna : ¬ Equiv.Whole.RelF6.ArgvAid aid) (hz : addr.toInt = 0) :
    (PPtr.val q).addr? m = some 0 :=
  addr?_zeroAd hM hp hna hz

end Equiv.Whole.FreeZeroAddrF6
