import Equiv.Whole.StartLinkStepEnvFreeOff

/-!
# `free`'s environment step, in general (option (4), the free arm)

`free_env_ok` (`HeapCallSite`), `free_env_err` (`FreeErrSite`) run `free` when its `nofree` guard
passes (`hff`) and the block is `malloc`'s (`hfam`). F4 definitions may be `nofree` and a block
may be another family's, so the free arm needs the step in every case. Here it is, read off
`Libc.freeChecked` (`Libc/Base.lean:847`), in the code's order:

1. `freeGuard` (`:820`): the parameter's `nofree`/`nofreeobj` (off, `hpa`); `checkFree`, which
   without parameter shadows only notes the free (`checkFree_noParams`: `freeRuleForbids` is
   false, `freeAgeUnknown` is false and `HeapReg.freeNote` is `pure ()` at `Mem`); C++'s pairing
   at offset 0 of a fixed block (`freeCxx`: `cxxMismatch` UB, then `cxxUnsettled`
   `unsupported`, `noreturn` being off, `EnvPlain`);
2. `Mem.free`, whose error is the step's;
3. the callback cut (`hcut`);
4. UB `fnNofreeWhy` when only a function's `nofree` forbids the free (`StG.fnNofreeOnly` at the
   state with the built-in's activation pushed).

`freeExec_gen` is the built-in's run, with exact states; `free_env_gen` is the environment step,
`free_env_ok`'s premises without `hff`, `hfam`, `hr`, plus no parameter shadows (`PlainActs`). No
`sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
namespace Equiv.Whole.StartLinkFreeEnvGen
open Equiv.Ops Equiv.Ops.HeapSite
open Equiv.Whole.StartLinkStepEnvFreeOff
set_option autoImplicit false

/-- **C++'s verdict on `free` of `q`** (`freeGuard`'s pairing checks, family `malloc`, no size,
`noreturn` off): at offset 0 of a fixed block, `cxxMismatch`'s UB, else `cxxUnsettled`'s
`unsupported`; otherwise none. -/
def freeCxx (dc : Decl) (m : Mem) (q : Ptr) : Option Outcome :=
  if q.off = 0 then
    match m.fixedOf q.blk with
    | none => none
    | some k =>
      match Libc.cxxMismatch dc .malloc none k (m.livenessOf q.blk) with
      | some w => some (.ub w)
      | none => (Libc.cxxUnsettled dc .malloc k (m.livenessOf q.blk)).map .unsupported
  else none

variable [Who]

omit [Who] in
/-- **`checkFree` without parameter shadows only notes the free**, whatever the `nofree` verdict. -/
theorem checkFree_noParams (q : Ptr) (o : Orc) (s : St) (hp : ∀ x ∈ s.acts, x.params = []) :
    (checkFree q.blk (some q) (some .malloc) : M Unit).run o s = .ret [] (.ok (), s) := by
  unfold checkFree
  rw [SemM.run_bind, run_get]
  simp only [T.ret_bind, T.prepend_nil, St.freeAgeUnknown_eq, HeapReg.freeNote_mem,
    freeRuleForbids_noParams s q.blk (some q) hp]
  split <;> rfl

/-- **`freeGuard` of a non-null pointer, in general**: C++'s verdict (`freeCxx`) if any, else the
`nofree` reason to raise after the free (`fnNofreeOnly`). The state is unchanged. -/
theorem freeGuard_gen (dc : Decl) (pa : ParamAttrs) (q : Ptr) (o : Orc) (s : St)
    (hq : q ≠ Ptr.null) (hpa : pa.nofree = false ∧ pa.nofreeobj = false)
    (hp : ∀ x ∈ s.acts, x.params = []) :
    (Libc.freeGuard dc pa (.val q) (some .malloc) none true false : M (Option String)).run o s =
      match freeCxx dc s.mem q with
      | some err => .ret [] (.error err, s)
      | none => .ret [] (.ok (if s.fnNofreeOnly q.blk (some q) then some fnNofreeWhy else none), s) := by
  unfold Libc.freeGuard
  simp only [hq, hpa, ne_eq, not_false_eq_true, ↓reduceIte, Bool.and_false,
    Bool.false_eq_true, Option.isSome_some, Bool.true_and, access_mem, memAccess_fixedOf,
    memAccess_liveOf, Bool.or_self]
  rw [SemM.run_bind, run_get]; simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind, checkFree_noParams q o s hp]; simp only [T.ret_bind, T.prepend_nil]
  unfold freeCxx
  by_cases h0 : q.off = 0
  · simp only [h0, ↓reduceIte]
    rw [SemM.run_bind, run_memRead]; simp only [T.ret_bind, T.prepend_nil]
    cases hk : s.mem.fixedOf q.blk with
    | none => rfl
    | some k =>
      simp only
      rw [SemM.run_bind, run_memRead]; simp only [T.ret_bind, T.prepend_nil]
      cases hm : Libc.cxxMismatch dc Fam.malloc none k (s.mem.livenessOf q.blk) with
      | some w => rfl
      | none =>
        cases hu : Libc.cxxUnsettled dc Fam.malloc k (s.mem.livenessOf q.blk) with
        | some w => rfl
        | none => rfl
  · simp only [h0, ↓reduceIte]
    rfl

/-- **The `free` built-in's run of a non-null pointer, in general**, at a state without parameter
shadows (`hp`) and with no callback cut (`hcut`), `noreturn` off and the address not 0 (`hz`,
`deallocArg` keeps `q`): C++'s verdict first, then `Mem.free`'s error, then UB `fnNofreeWhy` if only
a function's `nofree` forbids the free, else the return with the freed memory. -/
theorem freeExec_gen (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (q : Ptr) (o : Orc) (s : St)
    (hq : q ≠ Ptr.null) (hnr : e.attrs.noreturn = false)
    (hpa : (paramAt dc.paramAttrs 0).nofree = false ∧
      (paramAt dc.paramAttrs 0).nofreeobj = false)
    (hp : ∀ x ∈ s.acts, x.params = [])
    (hcut : ∀ m : Mem, (s.setMem m).extFreeCut? q.blk = none)
    (hz : s.mem.addrOf q ≠ some 0) :
    (Libc.execAlloc cfg .free e dc [.ptr (.val q)] : M Libc.Res).run o s =
      match freeCxx dc s.mem q with
      | some err => .ret [] (.error err, s)
      | none =>
        match s.mem.free .malloc (.val q) with
        | .error err => .ret [] (.error err, s)
        | .ok m' =>
          if s.fnNofreeOnly q.blk (some q) then .ret [] (.error (.ub fnNofreeWhy), s.setMem m')
          else .ret [] (.ok (.ret .unit), s.setMem m') := by
  unfold Libc.execAlloc Libc.freeChecked
  simp only [Val.asPtr, PPtr.resolveP, PPtr.resolveR, pure_bind, bind_assoc, hnr]
  rw [SemM.run_bind, PPtr.fixedR_run]
  simp only [T.ret_bind, T.prepend_nil, Libc.deallocArg_val, PPtr.addrF_fixedP, PPtr.addr?_val, hz,
    ↓reduceIte]
  rw [SemM.run_bind, freeGuard_gen dc _ q o s hq hpa hp]
  cases hc : freeCxx dc s.mem q with
  | some err => rfl
  | none =>
    simp only [T.ret_bind, T.prepend_nil, access_mem, memAccess_free]
    rw [SemM.run_bind, run_memWrite]
    cases hm : s.mem.free Fam.malloc (PPtr.val q) with
    | error e' => rfl
    | ok m =>
      simp only [T.ret_bind, T.prepend_nil, hq, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [SemM.run_bind, SemM.run_bind, run_get]
      simp only [T.ret_bind, T.prepend_nil, hcut m]
      cases hf : s.fnNofreeOnly q.blk (some q) <;> rfl

/-- **The `free` built-in's run of a pointer at the address 0** (`hz`): `deallocArg` turns it into
null (whatever its block and tags), so nothing is freed and the state is unchanged. -/
theorem freeExec_zero (cfg : SemCfg) (e : EnvFrame) (dc : Decl) (q : Ptr) (o : Orc) (s : St)
    (hz : s.mem.addrOf q = some 0) :
    (Libc.execAlloc cfg .free e dc [.ptr (.val q)] : M Libc.Res).run o s =
      .ret [] (.ok (.ret .unit), s) := by
  unfold Libc.execAlloc Libc.freeChecked
  simp only [Val.asPtr, PPtr.resolveP, PPtr.resolveR, pure_bind, bind_assoc]
  rw [SemM.run_bind, PPtr.fixedR_run]
  simp only [T.ret_bind, T.prepend_nil, Libc.deallocArg_val, PPtr.addrF_fixedP, PPtr.addr?_val, hz,
    ↓reduceIte]
  rw [SemM.run_bind, Equiv.Ops.HeapSite.freeGuard_null dc _ _ o s]
  simp only [T.ret_bind, T.prepend_nil, access_mem, memAccess_free]
  rw [SemM.run_bind, run_memWrite]
  simp only [Mem.free_null, T.ret_bind, T.prepend_nil, ne_eq, not_true_eq_false, ↓reduceIte]
  rfl

/-- **`free(p)`'s environment step, in general** (`free_env_ok`'s premises without `hff`, `hfam`,
`hr`, with `hq` only for a nonzero address; plus no parameter shadows, `hp0`). At the address 0
(null, or block 0 with tags) nothing is freed and the state is unchanged. Otherwise the checks are
read at `pushed e.attrs s`, whose memory is `s.mem`; on success the final state is exact: the
caller's, with the freed memory. -/
theorem free_env_gen (m : Module) (e : EnvFrame) (dc : Decl) (q : Ptr) (a : BitVec 64) (o : Orc)
    (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .free)
    (hrep : m.replaces? .free = none) (hst : e.started = false) (hex : e.exit = none)
    (ha : EnvPlain e.attrs) (hargs : e.args = [.ptr (.val q)])
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (ht : m.mayRunThreads = false) (hp : (PPtr.val q).addr? s.mem = some a)
    (hq : a ≠ 0 → q ≠ Ptr.null)
    (hcut : ∀ m : Mem, ((pushed e.attrs s).setMem m).extFreeCut? q.blk = none)
    (hp0 : ∀ x ∈ s.acts, x.params = []) :
    if a = 0 then
      (envStep {} m e : M StepRes).run o s = .ret [] (.ok (.inr (.inl (.ret .unit))), s)
    else
    match freeCxx dc s.mem q with
    | some err => ∃ s', (envStep {} m e : M StepRes).run o s = .ret [] (.error err, s')
    | none =>
      match s.mem.free .malloc (.val q) with
      | .error err => ∃ s', (envStep {} m e : M StepRes).run o s = .ret [] (.error err, s')
      | .ok m' =>
        if (pushed e.attrs s).fnNofreeOnly q.blk (some q) then
          ∃ s', (envStep {} m e : M StepRes).run o s = .ret [] (.error (.ub fnNofreeWhy), s')
        else
          (envStep {} m e : M StepRes).run o s =
            .ret [] (.ok (.inr (.inl (.ret .unit))), s.setMem m') := by
  have hpa0 : (paramAt dc.paramAttrs 0).nofree = false ∧
      (paramAt dc.paramAttrs 0).nofreeobj = false := by
    rw [paramAt_of_empty hpa]; exact ⟨rfl, rfl⟩
  have hnr : e.attrs.noreturn = false := ha.noreturn
  by_cases ha0 : a = 0
  · subst ha0
    simp only [↓reduceIte]
    have hx := freeExec_zero {} e dc q o (pushed e.attrs s)
      (by rw [show (pushed e.attrs s).mem = s.mem from rfl, ← PPtr.addr?_val, hp])
    simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
      free_prelude e dc q 0 o s ha hargs hpa hK hp, withLimits, exitLimits, Libc.Res.endsRun,
      Libc.exec, run_memRead_size]
    rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
    simp [builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa,
      pending_none _ _ dc m _ ha.mem hK ht, pushed]
    rfl
  simp only [ha0, ↓reduceIte]
  have hq := hq ha0
  have hx := freeExec_gen {} e dc q o (pushed e.attrs s) hq ha.noreturn hpa0
    (pushed_noParams hp0 e.attrs) hcut
    (by rw [show (pushed e.attrs s).mem = s.mem from rfl, ← PPtr.addr?_val, hp]; simpa using ha0)
  rw [show (pushed e.attrs s).mem = s.mem from rfl] at hx
  cases hc : freeCxx dc s.mem q with
  | some err =>
    rw [hc] at hx
    simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
      free_prelude e dc q a o s ha hargs hpa hK hp, withLimits, exitLimits, Libc.Res.endsRun,
      Libc.exec, run_memRead_size]
    rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
    simp
  | none =>
    rw [hc] at hx
    simp only
    cases hr : s.mem.free .malloc (.val q) with
    | error err =>
      rw [hr] at hx
      simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
        free_prelude e dc q a o s ha hargs hpa hK hp, withLimits, exitLimits, Libc.Res.endsRun,
        Libc.exec, run_memRead_size]
      rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
      simp
    | ok m' =>
      rw [hr] at hx
      simp only
      cases hf : (pushed e.attrs s).fnNofreeOnly q.blk (some q) with
      | true =>
        rw [hf] at hx
        simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
          free_prelude e dc q a o s ha hargs hpa hK hp, withLimits, exitLimits, Libc.Res.endsRun,
          Libc.exec, run_memRead_size]
        rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
        simp
      | false =>
        rw [hf] at hx
        simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢
        simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
          free_prelude e dc q a o s ha hargs hpa hK hp, withLimits, exitLimits, Libc.Res.endsRun,
          Libc.exec, run_memRead_size]
        rw [show s.setActs _ = pushed e.attrs s from rfl, hx]
        simp [builtinResult, hnr, exitParams_empty _ _ _ _ _ hpa,
          pending_none _ _ dc m _ ha.mem hK ht, pushed]
        rfl

end Equiv.Whole.StartLinkFreeEnvGen
