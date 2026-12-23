import Equiv.Whole.OutTickAt
import Equiv.Whole.LibOkExactF4Stmt
import Equiv.Whole.LibCallL4

/-!
# The output calls' environment answers at the pinned cursor, from `LibCallOkAt`

`RelF4EnvAt.EnvOkL4 m o cl` asks `LibIOEnvAt.OutOkAt` at every `puts`/`putchar` call of
`cl`'s run, at every state. It is the **unpinned** instance: `EnvOkL4.of_zero` gives it under
`LibOk`, and it asks more than `LibOk'` at calls that do not read the environment
(`RelF4EnvAtExamples.libChoiceOk_putchar_poison`). With the pinned statement
(`LibOkExactF4Stmt`), the per-call premise is `LibCallOkAt m o fn ρ isr s` at the cursor's own
witnesses. Here `EnvOkL4` is restated at those witnesses and **proved** from that premise, as
`MallocOkPin.mallocOk_pin` does for `malloc`:

* `hideIf_run_tailOk`: the call's hide leaves the state `s` (a non-`tail` call: nothing; a `tail`
  call: `L.run_hideFrame` and `St.hideMem_of_empty` in a frame that owns no block, as
  `LibCallL4.blockStep_declCall_k`).
* `libStepOk_call1`: `LibCallOkAt` at a plain one-argument declaration call at the head of `isr`
  gives `LibStepOk` at the environment frame the call pushes, at `s`.
* `outOkAt_putchar_pin`, `outOkAt_puts_pin`: with `OutTickAt.libStepOk_putchar`/`libStepOk_puts`
  (`PutcharFrame`/`PutsFrame`), `OutOkAt (dc.attrs.meet {}) o s`. The `puts` string read is
  `LibIOF4.Puts.run_cStr_free` under the built-in's activation, as in
  `LibIOEnvAt.L.puts_call'`.
* `EnvOkPin m o fn ρ isr s`: **`EnvOkL4` at the pinned witnesses**. At the cursor's `ρ`, `isr`, `s`:
  if `isr` starts with a plain call of a `puts`/`putchar` declaration whose argument evaluates to
  an `i32` (`putchar`) or to a pointer whose C string is read (`puts`), then
  `OutOkAt (dc.attrs.meet {}) o s`. Its guard is **`RelF4CallCur.ReadsEnv`'s guard plus the
  call-shape facts**: strictly stronger than `ReadsEnv`, it also asks the call shape (one argument,
  site attributes `{}`, `TailOk`, the tail's `TopFrameEmpty`), the declaration's plain attributes,
  `kindsFree`, `mayRunThreads = false`, the argument's `PlainVAt`, and for `puts` `addr? = some a`
  and `accessFree`. A stronger guard asks less, so `EnvOkPin` does **not** imply
  `OutOkCur`'s per-call form; each pinned leaf discharges those antecedents itself (see below).
* `envOkPin_of_libCallOkAt`: `LibCallOkAt m o fn ρ isr s → EnvOkPin m o fn ρ isr s`. So the
  pinned leaves need no environment hypothesis beyond `LibCallOkAt`.

The call-shape premises of `EnvOkPin` (attributes `{}`, `TailOk`, the declaration's plain
attributes, the argument's `PlainVAt`, the hide's `TopFrameEmpty`) are the facts
`RelF4CallCur.call_step4_putchar_bs_cur`/`call_step4_puts_cur` already extract from the cursor
(`hattrs`, `hrattrs`, `hmd`, `hmt`, `hfty`, `hva`, `hpaE`, `hraE`, `hplain`, `hK`, `hpl0`, `htfe`,
`hcb_of_InF4L_a`), so a pinned leaf uses them where the `OutOkCur` leaves apply `hEnv`.

**Status:** proved, no `sorry`. No new hypothesis about the oracle beyond `LibCallOkAt`,
whose non-vacuity at an output frame is `OutTickAtExamples`' instance and mutation. `EnvOkPin`'s own
guards are jointly satisfiable at a reached cursor, with an instance and an `abort` mutation, in
`OutOkPinExamples` (`putchar(i32 65)`, `LibOkExactF4StmtExamples`' cursor).
-/

namespace Equiv.Whole.OutOkPin

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.LibOkExactF4Stmt (LibCallOkAt TailOk tailB hideIf)
open Equiv.Whole.LibIOPlainF4 (PlainAttrs)
open Equiv.Whole.LibIOEnvAt (OutOkAt)

set_option autoImplicit false

section
local instance : Who := Who.main

/-- **The hide at a `TailOk` call leaves the state**: nothing at a non-`tail` call; at a `tail`
call of a caller without `byval` parameter whose frame owns no block, `hideFrame` is the identity. -/
theorem hideIf_run_tailOk {fn : Func} {ρ : Env} {tk : TailKind} {o : Orc} {s : St}
    (htk : TailOk tk)
    (htl : tk = .tail → fn.paramAttrs.all (·.byval.isNone) = true ∧ TopFrameEmpty s.mem) :
    (hideIf fn ρ (tailB tk)).run o s = .ret [] (.ok (), s) := by
  cases tk with
  | none => rfl
  | notail => rfl
  | musttail => exact absurd rfl htk
  | tail =>
    obtain ⟨hcb, hte⟩ := htl rfl
    have hs : s.setMem (s.hideMem true) = s := by rw [St.hideMem_of_empty hte]; rfl
    show (hideFrame fn ρ true : M Unit).run o s = _
    rw [Equiv.Sim.L.run_hideFrame hcb s, hs]

/-- **`LibCallOkAt` at a plain one-argument declaration call** at the head of `isr`: `LibStepOk`
at the environment frame the call pushes, at the cursor's state `s`. -/
theorem libStepOk_call1 {m : Module} {o : Orc} {fn : Func} {ρ : Env} {s : St}
    {d : DeclId} {dc : Decl} {fty : FnTy} {a0 : Arg} {tk : TailKind} {cc : Option CallConv}
    {rest : List Inst} {v : Val}
    (hLC : LibCallOkAt m o fn ρ (.call ⟨.external d, fty, [a0], {}, {}, tk, {}, cc⟩ :: rest) s)
    (htk : TailOk tk)
    (htl : tk = .tail → fn.paramAttrs.all (·.byval.isNone) = true ∧ TopFrameEmpty s.mem)
    (hd : m.decls[d]? = some dc) (hfty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : a0.attrs = {}) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hra : dc.retAttrs = {})
    (hrt : dc.attrs.returnsTwice = false)
    (hev : (haveI : Who := Who.main; (a0.val.eval ρ : M Val).run o s) = .ret [] (.ok v, s))
    (hpl : LibCallL4.PlainVAt o s v) :
    ∃ st : List CallFrame, LibStepOk m o
      (.exec (.env { decl := d, args := [v], argTys := [a0].map (·.ty), attrs := dc.attrs.meet {} })
        st, s) :=
  hLC d dc fty [a0] tk cc rest [v] rfl htk hd hfty hva (by simp [hat])
    (List.all_eq_true.2 fun a ha => by simp [hpa a ha]) hra hrt rfl
    (by
      intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
      subst hp
      exact ⟨hev, hpl⟩)
    [] s (hideIf_run_tailOk htk htl)

/-- **`putchar(x)` at the pinned cursor**: `LibCallOkAt` gives `OutOkAt (dc.attrs.meet {}) o s`. -/
theorem outOkAt_putchar_pin {m : Module} {o : Orc} {fn : Func} {ρ : Env} {s : St}
    {d : DeclId} {dc : Decl} {fty : FnTy} {a0 : Arg} {tk : TailKind} {cc : Option CallConv}
    {rest : List Inst} {x : BitVec 32}
    (hLC : LibCallOkAt m o fn ρ (.call ⟨.external d, fty, [a0], {}, {}, tk, {}, cc⟩ :: rest) s)
    (htk : TailOk tk)
    (htl : tk = .tail → fn.paramAttrs.all (·.byval.isNone) = true ∧ TopFrameEmpty s.mem)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .putchar)
    (hfty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : a0.attrs = {}) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hra : dc.retAttrs = {})
    (hplain : PlainAttrs dc.attrs) (hK : s.acts.all (·.kindsFree) = true)
    (hthr : m.mayRunThreads = false)
    (hev : (haveI : Who := Who.main; (a0.val.eval ρ : M Val).run o s) =
      .ret [] (.ok (.int 32 (.val x)), s))
    (hpl : LibCallL4.PlainVAt o s (.int 32 (.val x))) :
    OutOkAt (dc.attrs.meet {}) o s := by
  obtain ⟨st, hok⟩ := libStepOk_call1 hLC htk htl hd hfty hva hat hpa hra hplain.returnsTwice hev hpl
  exact OutTickAt.libStepOk_putchar
    ⟨hd, hb, RelF4.replaces_putchar m, rfl, rfl, hplain.meet_empty, ⟨x, rfl⟩, hpa, hK, hthr⟩ hok

/-- **`puts(q)` at the pinned cursor**, its string read succeeding: `LibCallOkAt` gives
`OutOkAt (dc.attrs.meet {}) o s`. -/
theorem outOkAt_puts_pin {m : Module} {o : Orc} {fn : Func} {ρ : Env} {s : St}
    {d : DeclId} {dc : Decl} {fty : FnTy} {a0 : Arg} {tk : TailKind} {cc : Option CallConv}
    {rest : List Inst} {q : Ptr} {a : BitVec 64} {bs : List UInt8}
    (hLC : LibCallOkAt m o fn ρ (.call ⟨.external d, fty, [a0], {}, {}, tk, {}, cc⟩ :: rest) s)
    (htk : TailOk tk)
    (htl : tk = .tail → fn.paramAttrs.all (·.byval.isNone) = true ∧ TopFrameEmpty s.mem)
    (hd : m.decls[d]? = some dc) (hb : dc.builtin? = some .puts)
    (hfty : dc.ty = fty) (hva : fty.varargs = false)
    (hat : a0.attrs = {}) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) (hra : dc.retAttrs = {})
    (hplain : PlainAttrs dc.attrs) (hK : s.acts.all (·.kindsFree) = true)
    (hthr : m.mayRunThreads = false)
    (hev : (haveI : Who := Who.main; (a0.val.eval ρ : M Val).run o s) =
      .ret [] (.ok (.ptr (.val q)), s))
    (hpl : LibCallL4.PlainVAt o s (.ptr (.val q)))
    (hp : (PPtr.val q).addr? s.mem = some a) (hr : s.mem.readCStr (.val q) none = .ok bs)
    (hpass : s.accessFree = true) :
    OutOkAt (dc.attrs.meet {}) o s := by
  obtain ⟨st, hok⟩ := libStepOk_call1 hLC htk htl hd hfty hva hat hpa hra hplain.returnsTwice hev hpl
  let e : EnvFrame :=
    { decl := d, args := [.ptr (.val q)], argTys := [a0].map (·.ty), attrs := dc.attrs.meet {} }
  have hc : (Libc.cStr (.val q) : M (List UInt8)).run o
      (s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) =
      .ret [] (.ok bs, s.setActs (e.attrs.envAct s.mem.blocks.size :: s.acts)) :=
    Equiv.Whole.LibIOF4.Puts.run_cStr_free (s := LLVM2Lean.IR.Own.pushEnv e s) hr
      (Equiv.Whole.LibIOF4.Puts.accessFree_pushEnv_mem (e := e) hplain.meet_empty.mem hpass)
  exact OutTickAt.libStepOk_puts (e := e)
    ⟨hd, hb, RelF4.replaces_puts m, rfl, rfl, hplain.meet_empty,
      ⟨q, a, rfl, hp, [], bs, _, hc, rfl⟩, hpa, hK, hthr⟩ hok

/-- **`EnvOkL4` at the pinned witnesses**: at the cursor's `ρ`, `isr`, `s` of the caller `fn`, if
`isr` starts with a plain call (attributes `{}`, `TailOk`) of a `puts`/`putchar` declaration with
plain attributes, whose one argument evaluates plainly to an `i32` (`putchar`) or to a pointer
whose C string is read (`puts`, with `addr?` and `accessFree`), the call's environment answers are
good: `OutOkAt (dc.attrs.meet {}) o s`. The guard is `RelF4CallCur.ReadsEnv`'s guard plus these
call-shape facts, so it is stronger than `ReadsEnv` and `EnvOkPin` does not give `OutOkCur`. -/
def EnvOkPin (m : Module) (o : Orc) (fn : Func) (ρ : Env) (isr : List Inst) (s : St) : Prop :=
  ∀ (d : DeclId) (dc : Decl) (fty : FnTy) (a0 : Arg) (tk : TailKind) (cc : Option CallConv)
    (rest : List Inst) (v : Val),
    isr = .call ⟨.external d, fty, [a0], {}, {}, tk, {}, cc⟩ :: rest → TailOk tk →
    (tk = .tail → fn.paramAttrs.all (·.byval.isNone) = true ∧ TopFrameEmpty s.mem) →
    m.decls[d]? = some dc → dc.ty = fty → fty.varargs = false → a0.attrs = {} →
    (∀ a ∈ dc.paramAttrs, a = {}) → dc.retAttrs = {} → PlainAttrs dc.attrs →
    s.acts.all (·.kindsFree) = true → m.mayRunThreads = false →
    (haveI : Who := Who.main; (a0.val.eval ρ : M Val).run o s) = .ret [] (.ok v, s) →
    LibCallL4.PlainVAt o s v →
    ((dc.builtin? = some .putchar ∧ ∃ x : BitVec 32, v = .int 32 (.val x)) ∨
     (dc.builtin? = some .puts ∧ ∃ (q : Ptr) (a : BitVec 64) (bs : List UInt8), v = .ptr (.val q) ∧
        (PPtr.val q).addr? s.mem = some a ∧ s.mem.readCStr (.val q) none = .ok bs ∧
        s.accessFree = true)) →
    OutOkAt (dc.attrs.meet {}) o s

/-- **`LibCallOkAt` gives `EnvOkPin`** at the same witnesses: the pinned leaves need no
environment hypothesis beyond the statement's per-call premise. -/
theorem envOkPin_of_libCallOkAt {m : Module} {o : Orc} {fn : Func} {ρ : Env} {isr : List Inst}
    {s : St} (hLC : LibCallOkAt m o fn ρ isr s) : EnvOkPin m o fn ρ isr s := by
  intro d dc fty a0 tk cc rest v hisr htk htl hd hfty hva hat hpa hra hplain hK hthr hev hpl hR
  subst hisr
  rcases hR with ⟨hb, x, rfl⟩ | ⟨hb, q, a, bs, rfl, hp, hr, hpass⟩
  · exact outOkAt_putchar_pin hLC htk htl hd hb hfty hva hat hpa hra hplain hK hthr hev hpl
  · exact outOkAt_puts_pin hLC htk htl hd hb hfty hva hat hpa hra hplain hK hthr hev hpl hp hr hpass

end

end Equiv.Whole.OutOkPin
