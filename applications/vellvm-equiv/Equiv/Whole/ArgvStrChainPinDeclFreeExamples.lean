import Equiv.Whole.ArgvStrChainPinDeclFree
import Equiv.Whole.ArgvStrChainPinDeclExamples
import Equiv.Whole.ArgvStrChainPinDeclFreePin

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# rule 6 for `FreeRunPin`

`FreeRunPin` (`ArgvStrChainPinDeclFree` §1) is L-only. At `DeclResumeArm`'s premises for a built-in
`free`, it concludes three things: the premise run of `Module.call {} m c` at `s0` has no event
(`l = []`), it returns `.ret .unit`, and the caller's call instruction `c'` steps its block to the
continuation at `.unit` and the returned state `s'`. This file gives a reached instance of those
LLVM2Lean premises and of the conclusion, together with two mutations. Every run fact is checked by
kernel evaluation (`decide +kernel`). The block-step equation, which quantifies over every
continuation `k`, is derived from the kernel-checked facts by `LibCallL4.blockStep_declCall`.

The program is `argc_malloc_free.ll` (`ChainPinDeclExamples.mfM`), shared with
`ArgvStrChainPinDeclExamples`. `@main(argc, argv)` calls the
declared `@malloc(i64 16)`, stores `%argc` through the result with `align 4`, calls the declared
`@free` on it and returns `%argc`. It is in F6 (`inF6_mfP`, by kernel on its `.v.ast`) and in
`CorrP` (`corrP_PMF`, `ArgvStrAccEnvExamples`). `FreeRunPin` quantifies under
`ChainSetting`, which contains `StrCtx ⊇ InF6`, so the instance needs an F6 program.
exercised: `FreeRunPin` is L-only, and these premises play no part in its conclusion. The oracle is
`oP`, the stand-in of
`oracleOf6`'s shape used in `ArgvStrChainPinDeclExamples`. `MidF6R` and `ChainSetting` are not

**Instance** (`pin_inst` at `mf_free_pin`, restated in `FreeRunPin`'s conclusion form as
`mf_free_runPin`). The configurations are:
* step 6: `@main`'s frame `fr` at `call void @free(ptr %p)`;
* step 7: the pending call `.call c (.fn fc :: rootStack)` at the same state `s0`;
* step 9: its return `.ret (.ret .unit) (.fn fc :: rootStack)` at `s'`.

At these configurations, the following premises of `FreeRunPin` hold, with `fn = m.funcs[fc.fn]`,
which is `cl.fn` at `cl.f = fc.fn`:
* `c.code = .decl d`, `m.decls[d]? = some dc` and `dc.builtin? = some .free`;
* `headInst m fc = some (.call c')` and `c'.callee = .external d`;
* `beginCall` at `fc.env` returns `c` and keeps `s0`;
* `Module.call {} m c` at `s0` returns `.ret .unit` at `s'`.

The conclusion holds there as well: `l = []`, `r = .ret .unit`, and for every `k` the call
instruction's block step at `s0` equals `blockStep (k .unit)` at `s'`. The call is a plain one: no
attributes, not `tail`, a non-variadic `FnTy` equal to the declaration's, and argument `%p` is a
mapped pointer at `s0`. These facts are checked by kernel, and `LibCallL4.blockStep_declCall` turns
them into the block equation.

**Mutations**
* `mf_free_state` (the returned state `s'` is load-bearing): the reached `free` changes the state
  (`s' ≠ s0`). For the continuation `fun _ => pure (.ret .unit)`, the block step at `s0` therefore
  differs from the continuation run at `s0`, so a pin that keeps the state does not hold.
* `mf_malloc_notUnit` (the premise `dc.builtin? = some .free` is load-bearing): at the reached
  `@malloc(i64 16)` call (steps 1, 2 and 4), every other LLVM2Lean premise holds and the same block
  equation holds, but the run returns `.ret w` with `w ≠ .unit`. So `r = .ret .unit` fails without
  the `free` premise.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrEq.ChainPinDeclFreeExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx
open Equiv.Whole.ArgvStrEq.ChainPinDeclExamples
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)

/-- A value that passes the empty attribute checks at `s` (`LibCallL4.PlainVAt`), as a check: a
pointer whose block is mapped, a 64-bit integer, or `.unit`. -/
def plainAtB (s : St) : Val → Bool
  | .ptr (.val q) => (s.mem.addrOf q).isSome
  | .int w (.val _) => decide (w = 64)
  | .unit => true
  | _ => false

theorem plainVAt_of_plainAtB {o : Orc} {s : St} {w : Val} (h : plainAtB s w = true) :
    (haveI : Who := Who.main; LibCallL4.PlainVAt o s w) := by
  letI : Who := Who.main
  unfold plainAtB at h
  split at h
  · exact LibCallL4.plainVAt_ptr h
  · rename_i w' b
    simp only [decide_eq_true_eq] at h
    subst h
    exact LibCallL4.plainVAt_of (LibCallL4.plainV_int b) o s
  · exact LibCallL4.plainVAt_of Equiv.Sim.InstrF2.plainV_unit o s
  · cases h

/-- The call's arguments evaluate in `ρ` at `s`, without events, to `vs`, and each value is plain at
`s` (`blockStep_declCall`'s `hev`), as a check. -/
def argsB (o : Orc) (ρ : Env) (s : St) (args : List Arg) (vs : List Val) : Bool :=
  (args.zip vs).all fun p =>
    match (haveI : Who := Who.main; (p.1.val.eval ρ : M Val).run o s) with
    | .ret [] (.ok v, s5) => decide (v = p.2) && decide (s5 = s) && plainAtB s v
    | _ => false

theorem hev_of_argsB {o : Orc} {ρ : Env} {s : St} {args : List Arg} {vs : List Val}
    (h : argsB o ρ s args vs = true) :
    ∀ p ∈ args.zip vs, (haveI : Who := Who.main; (p.1.val.eval ρ : M Val).run o s) =
      .ret [] (.ok p.2, s) ∧ (haveI : Who := Who.main; LibCallL4.PlainVAt o s p.2) := by
  intro p hp
  have h1 := List.all_eq_true.1 h p hp
  split at h1
  · rename_i v s5 hrun
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨hv, hs5⟩, hpl⟩ := h1
    subst hv hs5
    exact ⟨hrun, plainVAt_of_plainAtB hpl⟩
  · cases h1

/-- At the `n`-th reached configuration, a function frame `fr` whose head is a call `c'` of an external
`d`, where `d` is the built-in `B`. The check covers:
* `beginCall` returns `c` (`c.code = .decl d`) and keeps the state;
* the call is plain, as `blockStep_declCall` requires: no attributes, not `tail`, the declaration's
  non-variadic type, plain evaluated arguments, and `c = ⟨.decl d, vs, tys, {}⟩`;
* the machine suspends `fr` as `fc` (same `fn`/`blk`/`pc`/`env`);
* the environment frame's run returns `.ret w` without events at the state of the `k`-th reached
  configuration `.ret (.ret w) (.fn fc :: rootStack)`, that state differs from the call's, `w` is
  plain there, and `P w` holds. -/
def pinB (m : Module) (o : Orc) (n k : Nat) (B : Libc.Fn) (P : Val → Bool) : Bool :=
  match at? m "todo" o n, at? m "todo" o k with
  | some (.exec (.fn fr) st, s), some (.ret r st2, s2) =>
    match headInst m fr, m.funcs[fr.fn]? with
    | some (.call c'), some fn =>
      match c'.callee with
      | .external d =>
        match m.decls[d]? with
        | some dc =>
          match (haveI : Who := Who.main; (beginCall {} m fn fr.env c' : M (CallTarget ⊕ Val)).run o s) with
          | .ret [] (.ok (.inl c), s') =>
            decide (st = rootStack) && decide (s' = s) && decide (c.code = .decl d) &&
            decide (dc.builtin? = some B) &&
            decide (c' = ⟨.external d, c'.fty, c'.args, {}, {}, c'.tail, {}, c'.cc⟩) &&
            decide (dc.ty = c'.fty) && !c'.fty.varargs &&
            c'.args.all (fun a => a.attrs == {}) && dc.paramAttrs.all (· == {}) &&
            decide (dc.retAttrs = {}) && !dc.attrs.returnsTwice &&
            (decide (c'.tail = .none) || decide (c'.tail = .notail)) &&
            decide (c = ⟨.decl d, c.args, c'.args.map (·.ty), {}⟩) &&
            decide (c'.args.length = c.args.length) && argsB o fr.env s c'.args c.args &&
            match machineT {} m o (.exec (.fn fr) st, s) with
            | .ret _ (.inl (.call c2 (.fn fc :: st3), s3)) =>
              decide (c2 = c) && decide (st3 = st) && decide (s3 = s) && decide (fc.fn = fr.fn) &&
                decide (fc.blk = fr.blk) && decide (fc.pc = fr.pc) && decide (fc.env = fr.env) &&
                decide (st2 = .fn fc :: st) &&
                match (haveI : Who := Who.main; (envStep {} m (envFr d dc c) : M StepRes).run o s) with
                | .ret es (.ok (.inr (.inl (.ret w))), s4) =>
                  es.isEmpty && decide (Ret.ret w = r) && decide (s4 = s2) && !decide (s2 = s) &&
                    P w && plainAtB s2 w
                | _ => false
            | _ => false
          | _ => false
        | none => false
      | _ => false
    | _, _ => false
  | _, _ => false

theorem mf_freePinB : pinB mfM oP 6 9 .free (fun w => decide (w = .unit)) = true := by decide +kernel
theorem mf_mallocPinB : pinB mfM oP 1 4 .malloc (fun w => !decide (w = .unit)) = true := by
  decide +kernel

/-- **A reached declaration call, pinned.** At the reached pending call (state `s0`) and its reached
return (state `s'`), the LLVM2Lean premises of `FreeRunPin`/`MallocRunPin` hold for the built-in
`B`. The run returns `.ret w` without events, `P w` holds, the state changes (`s' ≠ s0`), and the
call instruction steps its block to `blockStep (k w)` at `s'` for every continuation `k`. -/
def PinInst (m : Module) (o : Orc) (B : Libc.Fn) (P : Val → Bool) : Prop :=
  ∃ (fc : FnFrame) (c : CallTarget) (c' : Call) (d : DeclId) (dc : Decl) (fn : Func) (s0 s' : St)
    (l : List Event) (w : Val),
    ReachL m 0 (argcArgsL "todo") o (.call c (.fn fc :: rootStack), s0) ∧
    ReachL m 0 (argcArgsL "todo") o (.ret (.ret w) (.fn fc :: rootStack), s') ∧
    c.code = .decl d ∧ m.decls[d]? = some dc ∧ dc.builtin? = some B ∧
    m.funcs[fc.fn]? = some fn ∧ headInst m fc = some (.call c') ∧ c'.callee = .external d ∧
    (haveI : Who := Who.main; (beginCall {} m fn fc.env c' : M (CallTarget ⊕ Val)).run o s0) =
      .ret [] (.ok (.inl c), s0) ∧
    (haveI : Who := Who.main; Module.call {} m c).run o s0 = .ret l (.ok (.ret w), s') ∧
    l = [] ∧ P w = true ∧ s' ≠ s0 ∧
    ∀ (k : Val → BMl Ret),
      (haveI : Who := Who.main;
        blockStep (stepI {} m (Module.call {} m) fc.fn fn fc.blk fc.env k (.call c'))).run o s0 =
      (haveI : Who := Who.main; blockStep (k w)).run o s'

/-- `pinB` gives `PinInst`; the block equation is `LibCallL4.blockStep_declCall` at the checked
facts. -/
theorem pin_inst {m : Module} {o : Orc} {n k : Nat} {B : Libc.Fn} {P : Val → Bool}
    (h : pinB m o n k B P = true) : PinInst m o B P := by
  unfold pinB at h
  split at h
  · rename_i fr st s r st2 s2 hat hat2
    split at h
    · rename_i c' fn hhd hfn
      split at h
      · rename_i d hcal
        split at h
        · rename_i dc hdc
          split at h
          · rename_i c s'' hbc
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
              and_assoc] at h
            obtain ⟨hst, hs', hcd, hB, hc', hty, hva, hat', hpa, hra, hrt, htk, hcc, hlen, hargs,
              h⟩ := h
            subst hst hs'
            split at h
            · rename_i l c2 fc st3 s3 hm
              simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
              obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
              subst h1 h2 h3 h8
              split at h
              · rename_i es w s4 hs
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                  decide_eq_false_iff_not, List.isEmpty_iff, and_assoc] at h
                obtain ⟨hes, hr, hs4, hne, hP, hpl⟩ := h
                subst hes hr hs4
                have hhd' : headInst m fc = some (.call c') := (headInst_congr h4 h5 h6).trans hhd
                have hrun := call_of_envFr hcd hdc hs
                refine ⟨fc, c2, c', d, dc, fn, s3, s4, [], w, .step (reach_at hat) hm,
                  reach_at hat2, hcd, hdc, hB, h4 ▸ hfn, hhd', hcal, h7 ▸ hbc, hrun, rfl, hP, hne,
                  ?_⟩
                intro kk
                letI : Who := Who.main
                have hc : (Module.call {} m ⟨.decl d, c2.args, c'.args.map (·.ty), {}⟩).run o s3 =
                    .ret [] (.ok (.ret w), s4) := by
                  rw [← hcc]; exact hrun
                have e := LibCallL4.blockStep_declCall (cfg := {}) (m := m) (o := o)
                  (call := Module.call {} m) (f := fc.fn) (caller := fn) (lb := fc.blk) (k := kk)
                  (fty := c'.fty) (args := c'.args) (tk := c'.tail) (cc := c'.cc) (ρ := fr.env)
                  hdc hty hva hat' hpa hra hrt htk hlen (hev_of_argsB hargs) hc
                  (plainVAt_of_plainAtB hpl)
                rw [FVM.T.prepend_nil, ← hc'] at e
                rw [h7]
                exact e
              all_goals cases h
            all_goals cases h
          all_goals cases h
        all_goals cases h
      all_goals cases h
    all_goals cases h
  all_goals cases h

/-- **Instance, `free`**: `call void @free(ptr %p)` at step 6 of `argc_malloc_free.ll`, its pending
call (step 7) and its return `.ret (.ret .unit)` (step 9). -/
theorem mf_free_pin : PinInst mfM oP .free (fun w => decide (w = .unit)) := pin_inst mf_freePinB

/-- **`FreeRunPin`'s conclusion at the reached `free`**, in its own form: at the reached pending
call (`s0`), with every LLVM2Lean premise of `FreeRunPin` (`cl.f := fc.fn`, `cl.fn := fn`), the
run returns `.ret .unit` at `s'` without events, and the call instruction's block step at `s0` is
the continuation at `.unit` and `s'`. -/
theorem mf_free_runPin : ∃ (fc : FnFrame) (c : CallTarget) (c' : Call) (d : DeclId) (dc : Decl)
    (fn : Func) (s0 s' : St) (l : List Event) (r : Ret),
    ReachL mfM 0 (argcArgsL "todo") oP (.call c (.fn fc :: rootStack), s0) ∧
    ReachL mfM 0 (argcArgsL "todo") oP (.ret r (.fn fc :: rootStack), s') ∧
    c.code = .decl d ∧ mfM.decls[d]? = some dc ∧ dc.builtin? = some .free ∧
    mfM.funcs[fc.fn]? = some fn ∧ headInst mfM fc = some (.call c') ∧ c'.callee = .external d ∧
    (haveI : Who := Who.main; (beginCall {} mfM fn fc.env c' : M (CallTarget ⊕ Val)).run oP s0) =
      .ret [] (.ok (.inl c), s0) ∧
    (haveI : Who := Who.main; Module.call {} mfM c).run oP s0 = .ret l (.ok r, s') ∧
    (l = [] ∧ r = .ret .unit ∧
      ∀ (k : Val → BMl Ret),
        (haveI : Who := Who.main;
          blockStep (stepI {} mfM (Module.call {} mfM) fc.fn fn fc.blk fc.env k (.call c'))).run
            oP s0 =
        (haveI : Who := Who.main; blockStep (k .unit)).run oP s') := by
  obtain ⟨fc, c, c', d, dc, fn, s0, s', l, w, hR1, hR2, hcd, hdc, hB, hfn, hhd, hcal, hbc, hrun,
    hl, hP, -, hk⟩ := mf_free_pin
  simp only [decide_eq_true_eq] at hP
  subst hP
  exact ⟨fc, c, c', d, dc, fn, s0, s', l, .ret .unit, hR1, hR2, hcd, hdc, hB, hfn, hhd, hcal, hbc,
    hrun, hl, rfl, hk⟩

/-! ## Mutations -/

/-- **Mutation** (the returned state is load-bearing): at the reached `free`, the call
instruction's block step at `s0` is not the continuation run at `s0` for every `k`. For
`k := fun _ => pure (.ret .unit)` it is `pure` at `s'`, and `s' ≠ s0` because the free changed the
state. -/
theorem mf_free_state : ∃ (fc : FnFrame) (c : CallTarget) (c' : Call) (fn : Func) (s0 : St),
    ReachL mfM 0 (argcArgsL "todo") oP (.call c (.fn fc :: rootStack), s0) ∧
    mfM.funcs[fc.fn]? = some fn ∧ headInst mfM fc = some (.call c') ∧
    ∃ (k : Val → BMl Ret),
      (haveI : Who := Who.main;
        blockStep (stepI {} mfM (Module.call {} mfM) fc.fn fn fc.blk fc.env k (.call c'))).run
          oP s0 ≠
      (haveI : Who := Who.main; blockStep (k .unit)).run oP s0 := by
  obtain ⟨fc, c, c', d, dc, fn, s0, s', l, w, hR1, -, -, -, -, hfn, hhd, -, -, -, -, hP, hne, hk⟩ :=
    mf_free_pin
  simp only [decide_eq_true_eq] at hP
  subst hP
  refine ⟨fc, c, c', fn, s0, hR1, hfn, hhd, fun _ => pure (.ret .unit), ?_⟩
  intro heq
  rw [hk] at heq
  simp only [FVM.blockStep_pure, FVM.SemM.run_pure, FVM.T.ret.injEq, Prod.mk.injEq] at heq
  exact hne heq.2.2

/-- **Instance, `malloc`** (all the other premises, the same block equation, a non-`.unit` result):
`call ptr @malloc(i64 16)` at step 1, its pending call (step 2) and its return (step 4). -/
theorem mf_malloc_pin : PinInst mfM oP .malloc (fun w => !decide (w = .unit)) :=
  pin_inst mf_mallocPinB

/-- **Mutation** (the `free` premise is load-bearing): at the reached `malloc` call, every other
LLVM2Lean premise of `FreeRunPin` holds, but the run returns `.ret w` with `w ≠ .unit`, so
`r = .ret .unit` fails. -/
theorem mf_malloc_notUnit : ∃ (fc : FnFrame) (c : CallTarget) (c' : Call) (d : DeclId) (dc : Decl)
    (fn : Func) (s0 s' : St) (l : List Event) (r : Ret),
    ReachL mfM 0 (argcArgsL "todo") oP (.call c (.fn fc :: rootStack), s0) ∧
    c.code = .decl d ∧ mfM.decls[d]? = some dc ∧ dc.builtin? ≠ some .free ∧
    mfM.funcs[fc.fn]? = some fn ∧ headInst mfM fc = some (.call c') ∧ c'.callee = .external d ∧
    (haveI : Who := Who.main; (beginCall {} mfM fn fc.env c' : M (CallTarget ⊕ Val)).run oP s0) =
      .ret [] (.ok (.inl c), s0) ∧
    (haveI : Who := Who.main; Module.call {} mfM c).run oP s0 = .ret l (.ok r, s') ∧
    l = [] ∧ r ≠ .ret .unit := by
  obtain ⟨fc, c, c', d, dc, fn, s0, s', l, w, hR1, -, hcd, hdc, hB, hfn, hhd, hcal, hbc, hrun, hl,
    hP, -, -⟩ := mf_malloc_pin
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hP
  refine ⟨fc, c, c', d, dc, fn, s0, s', l, .ret w, hR1, hcd, hdc, ?_, hfn, hhd, hcal, hbc, hrun,
    hl, ?_⟩
  · rw [hB]; intro h; cases h
  · intro h; cases h; exact hP rfl

/-! ## The proved run lemma at the reached `free` -/

/-- Every declaration of `argc_malloc_free.ll` has empty parameter attributes (by kernel). -/
theorem mf_declAttrs : mfM.decls.all (fun dc => dc.paramAttrs.all fun a => decide (a = {})) = true :=
  by decide +kernel

/-- **`freeCall_unit` at the reached `free`** (`ArgvStrChainPinDeclFreePin`, the lemma behind
`freeRun_unit`/`freeRunPin`): its premises (`m.decls[d]? = some dc`, `dc.builtin? = some .free`,
empty parameter attributes, the run at `.ok`) are met at the reached pending call of
`mf_free_runPin`, and its conclusion `l = [] ∧ r = .ret .unit` is the kernel-checked one there.
`mf_malloc_notUnit` is the matching mutation: at the reached `malloc` the `free` premise fails and
so does `r = .ret .unit`. -/
theorem mf_freeCall_unit : ∃ (fc : FnFrame) (c : CallTarget) (d : DeclId) (dc : Decl) (s0 s' : St)
    (l : List Event) (r : Ret),
    ReachL mfM 0 (argcArgsL "todo") oP (.call c (.fn fc :: rootStack), s0) ∧
    c.code = .decl d ∧ mfM.decls[d]? = some dc ∧ dc.builtin? = some .free ∧
    (haveI : Who := Who.main; Module.call {} mfM c).run oP s0 = .ret l (.ok r, s') ∧
    l = [] ∧ r = .ret .unit := by
  obtain ⟨fc, c, -, d, dc, -, s0, s', l, r, hR1, -, hcd, hdc, hB, -, -, -, -, hrun, -⟩ :=
    mf_free_runPin
  refine ⟨fc, c, d, dc, s0, s', l, r, hR1, hcd, hdc, hB, hrun, ?_⟩
  have hp : ∀ a ∈ dc.paramAttrs, a = {} := by
    have hmem : dc ∈ mfM.decls := Array.mem_of_getElem? hdc
    have h := (Array.all_eq_true_iff_forall_mem.mp mf_declAttrs) dc hmem
    simp only [List.all_eq_true, decide_eq_true_eq] at h
    exact h
  obtain ⟨code, args, tys, site⟩ := c
  simp only at hcd
  subst hcd
  letI : Who := Who.main
  exact FreeRun.freeCall_unit mfM hdc hB hp args tys site hrun

end Equiv.Whole.ArgvStrEq.ChainPinDeclFreeExamples
