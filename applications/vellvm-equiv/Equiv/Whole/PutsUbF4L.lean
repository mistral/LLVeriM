import Equiv.Whole.LibIOPutsPlainF4

/-!
# `puts` on a string `readCStr` refuses (F4, LLVM2Lean side)

Part (A) of hstr (iii): when the string read `Mem.readCStr` that
`puts` makes fails (UB: no NUL terminator within the object, a poison byte, a dead object), the
built-in's `Module.call` fails with that same outcome, no event, under plain attributes.

* `L.run_cStr_err`: `Libc.cStr` passes `readCStr`'s error through (its first read; the error
  direction of `Own.run_cStr_own`).
* `L.puts_env_err`: `puts`'s environment step passes it through (after `Libc.prelude`, under its
  limits `withLimits`; before `Libc.pending`).
* `L.puts_call_err`: `Module.call` of the built-in passes it through (`Equiv.Ops.HeapSite.call_env_err`).
* `L.puts_call_past`: with part (B), `LibIOF4.Puts.readCStr_ub_of_loads`, `puts`
  on an object whose bytes from `q` to its end are nonzero `i8`s is `.ub` (GAP puts-past-L in
  `RelF4.puts_call_past`).

-/

namespace Equiv.Whole.PutsUbF4L

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.Own Equiv.Whole.LibIOPlainF4

section L
local instance : Who := Who.main
open Equiv.Whole.LibIOF4.L

/-- **`Libc.cStr` passes `readCStr`'s error through**: its first read (`LHeap.access` of
`.readCStr p max []`, an unmasked `Mem.readCStr`) fails, with the state unchanged and no event. -/
theorem run_cStr_err {q : Ptr} {o : Orc} {s : St} {e : Outcome}
    (hr : s.mem.readCStr (.val q) none = .error e) :
    (Libc.cStr (.val q) none : M (List UInt8)).run o s = .ret [] (.error e, s) := by
  unfold Libc.cStr
  have h1 : (LHeap.access Who.main (.readCStr (.val q) none []) : M (List UInt8)).run o s =
      .ret [] (.error e, s) := by
    rw [access_mem, memAccess_readCStr, run_memRead, Mem.maskUnread_nil, hr]
  exact SemM.run_bind_error h1

/-- **`puts(p)`'s environment step when the string read fails**: the prelude passes
(`hpre`), the read under the call's own activation fails with `e`, and so does the step, with no
event. -/
theorem puts_env_err (m : Module) (e : EnvFrame) (dc : Decl) (p : PPtr) (o : Orc) (s : St)
    (err : Outcome)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hst : e.started = false) (hex : e.exit = none)
    (hpre : (Libc.prelude .puts e dc : M (List Val)).run o s = .ret [] (.ok [.ptr p], s))
    (hc : (Libc.cStr p : M (List UInt8)).run o
        (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) =
      .ret [] (.error err, s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts))) :
    ∃ s', (envStep {} m e : M StepRes).run o s = .ret [] (.error err, s') := by
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind, hpre, withLimits,
    Libc.exec, Libc.execStdio, Libc.ptrVal, IR.liftExcept, run_memRead_size, hc]

/-- **`puts(q)` fails as its string read does** (zero environment not needed: the read comes
before any environment answer), under plain attributes: `Module.call` of the built-in is
`.error e` with no event when `s.mem.readCStr (.val q) none = .error e`. -/
theorem puts_call_err (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (a : BitVec 64)
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St) (err : Outcome)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (hp : (PPtr.val q).addr? s.mem = some a)
    (hr : s.mem.readCStr (.val q) none = .error err) :
    ∃ s', (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run o s =
      .ret [] (.error err, s') := by
  let e : EnvFrame := { decl := d, args := [.ptr (.val q)], argTys := tys,
                        attrs := dc.attrs.meet site }
  obtain ⟨s', hs⟩ := puts_env_err m e dc (.val q) o s err hd hb hrep rfl rfl
    (LibIOPutsPlainF4.puts_prelude _ dc q a o s hat rfl hpa hK hp) (run_cStr_err hr)
  exact ⟨s', Equiv.Ops.HeapSite.call_env_err m d dc _ tys site o s s' _ _ hd hs⟩

/-- **`puts` reading past its block is UB in LLVM2Lean** (GAP puts-past-L): the bytes `xs` from
`q` to the block's end are nonzero `i8`s, so
`readCStr`'s next load is out of bounds (`LibIOF4.Puts.readCStr_ub_of_loads`, part (B)) and the call
fails with it (`puts_call_err`). `hw` (the memory is well formed, `MemInv.wf`) keeps the block's size
below `2 ^ 64`. -/
theorem puts_call_past (m : Module) (d : DeclId) (dc : Decl) (q : Ptr) (xs : List (BitVec 8))
    (tys : List Ty) (site : FnAttrs) (o : Orc) (s : St)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .puts)
    (hrep : m.replaces? .puts = none) (hat : PlainAttrs (dc.attrs.meet site))
    (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hK : s.acts.all (·.kindsFree) = true)
    (a : BitVec 64) (hp : (PPtr.val q).addr? s.mem = some a)
    (hw : s.mem.Wf) (k : BlockMeta) (hk : s.mem.meta? q.blk = some k)
    (hck : s.mem.check q 1 1 .read = .ok k) (hkl : k.live ≠ .dead) (hnz : ∀ y ∈ xs, y ≠ 0#8)
    (hl : ∀ i < xs.length, s.mem.loadU (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val (xs.getD i 0#8))))
    (hsz : q.off.toNat + xs.length = k.size) :
    ∃ (msg' : String) (s' : St),
      (Module.call {} m ⟨.decl d, [.ptr (.val q)], tys, site⟩ : M Ret).run o s =
        .ret [] (.error (.ub msg'), s') := by
  have hl' : ∀ i, q.off.toNat + i < k.size → ∃ x : BitVec 8, x ≠ 0#8 ∧
      s.mem.loadU (.int 8) (.val (q.add i)) 1 = .ok (.int 8 (.val x)) := by
    intro i hi
    have hix : i < xs.length := by omega
    refine ⟨xs.getD i 0#8, ?_, hl i hix⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix, Option.getD_some]
    exact hnz _ (List.getElem_mem hix)
  have hfit := hw.fits hk
  obtain ⟨s', h⟩ := puts_call_err m d dc q a tys site o s _ hd hb hrep hat hpa hK hp
    (Equiv.Whole.LibIOF4.Puts.readCStr_ub_of_loads s.mem q k hk hck hkl (by omega) hl')
  exact ⟨_, s', h⟩

end L

end Equiv.Whole.PutsUbF4L
