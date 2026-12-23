import Equiv.Whole.ArgvStrChainPinDeclMallocRun
import Equiv.Whole.ArgvStrChainPinDeclExamples

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

/-!
# Rule 6 for `MallocRunPin`

`MallocRunPin` (ArgvStrChainPinDeclMalloc §1, proved as `mallocRunPin` in
ArgvStrChainPinDeclMallocRun) is the L-only part of `DeclResumeArm`'s `malloc` arm. At a pending call
`c` of a built-in `malloc`, it states that the premise run `Module.call {} m c` at `s0` has no event,
returns `.ret w` with `w` plain at the returned state `s'`, and that the caller's head `.call c'` steps
its block to the continuation at `w` and `s'`.

The fixture is `argc_malloc_free.ll` (`mfM`, ArgvStrChainPinDeclExamples). Its store carries
`align 4`, so it is in F6: `inF6_mfP` there, by kernel on its `.v.ast`, and `inF6_PMF`/`corrP_PMF`
on the same file in ArgvStrAccEnvExamples. The earlier version without `align` was not
in F6 (D-0003). An instance there would have been vacuous for `MallocRunPin`,
which quantifies under `ChainSetting` (`StrCtx`, so `InF6`). `in_f6` below restates `inF6_mfP`. The
oracle `oP` stands in for `oracleOf6`'s shape and is the one `mf_malloc_ret` uses.

**Instance** (`mf_malloc_pin`): the reached `call ptr @malloc(i64 16)`. Step 1 is the frame at the
head, step 2 the pending call, step 4 its return. The pin's premises that are about L hold there:
`c.code = .decl d`, `dc.builtin? = some .malloc`, the head `.call c'` of the external `d`, and
`beginCall` returning `c` with the state kept. The pin's conclusion holds at the reached data:
* the run is `.ret [] (.ok (.ret w), s')`, with `s'` the state of the reached return;
* `w` is `PlainVS` at `s'`;
* the block-step equation holds for every continuation `k`. It comes from `L.run_blockStep_call` at
  the kernel-checked `beginCall`, `retAttrs` and `resumeI` runs. `resumeI` keeps `w`, so `applyPoison`
  keeps the pointer at `s'`, where its block is mapped.

`w` is the pointer to offset `0` of the fresh block `s0.mem.blocks.size`, as the pin's docstring says.
`mf_malloc_pin_concl` puts the conclusion in `MallocRunPin`'s own form: every result of the premise run
at the reached state is `l = []` and `.ret w` with the three conjuncts.

**Mutation** (`mf_malloc_null`): the oracle `oN` is `oP` except that the `int` answer at the malloc's
tick is `1`. That is the case that `o.int (tick s) ≠ 1` (`mallocCallL6`'s `hok`, from `Rq6`'s answer)
excludes. The reached call's run then returns null (`D0044E3ac.mallocSite_null`). No block is added,
so `w` is not a pointer into a fresh block, and the run ends in UB at the store through the result
(`null pointer dereference`). The pin's proof therefore uses the oracle answer: without it, the
fresh-block route of `mallocCallL6` does not apply, and the returned pointer is not the one Vellvm's
`malloc` gives.

The Vellvm side (`MidF6R`, `ChainCtx`) is not exercised here. The instance is about the L run at
reached configurations, as in `ArgvStrChainPinDeclExamples`.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, no `ofReduceBool`).
-/

namespace Equiv.Whole.ArgvStrEq.MallocRunExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrEq.LockEx
open Equiv.Whole.ArgvStrEq.ChainPinDeclExamples
open Equiv.Whole (ReachL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole.F6 (argvLow)

/-! ## Instance: the reached `malloc` call -/

/-- The fixture is in F6 (`ChainPinDeclExamples.inF6_mfP`). -/
theorem in_f6 : Equiv.Fragment.InF6 mfP := inF6_mfP

/-- At the `n`-th reached configuration, a function frame `fr` whose head is a call `c'` of an
external `d`. `beginCall` returns `c` with `c.code = .decl d` and keeps the state, and the machine
suspends `fr` as `fc` at `.call c (.fn fc :: rootStack)`. The declaration is the built-in `malloc`.
Its environment frame's first step returns `.ret w` with no event at the state `s2` of the `k`-th
reached configuration, `.ret (.ret w) (.fn fc :: rootStack)`. The call is neither `tail` nor
`musttail`, its `retAttrs` run keeps the state, and its `resumeI` at `s2` returns `w` and keeps `s2`.
`w` is plain at `s2` and points to offset `0` of the block `s.mem.blocks.size`. -/
def mallocPinB (m : Module) (o : Orc) (n k : Nat) : Bool :=
  match at? m "todo" o n, at? m "todo" o k with
  | some (.exec (.fn fr) st, s), some (.ret r st2, s2) =>
    match headInst m fr, m.funcs[fr.fn]? with
    | some (.call c'), some fn =>
      match c'.callee with
      | .external d =>
        match (haveI : Who := Who.main; (beginCall {} m fn fr.env c' : M (CallTarget ⊕ Val)).run o s) with
        | .ret [] (.ok (.inl c), s') =>
          decide (st = rootStack) && decide (s' = s) && decide (c.code = .decl d) &&
          (c'.tail == .tail || c'.tail == .musttail) == false &&
          match (haveI : Who := Who.main; (CallTarget.retAttrs m c : M ParamAttrs).run o s) with
          | .ret [] (.ok cra, s5) =>
            decide (s5 = s) &&
            match machineT {} m o (.exec (.fn fr) st, s) with
            | .ret _ (.inl (.call c2 (.fn fc :: st3), s3)) =>
              decide (c2 = c) && decide (st3 = st) && decide (s3 = s) && decide (fc.fn = fr.fn) &&
                decide (fc.blk = fr.blk) && decide (fc.pc = fr.pc) && decide (fc.env = fr.env) &&
                decide (st2 = .fn fc :: st) &&
                match m.decls[d]? with
                | some dc =>
                  decide (dc.builtin? = some .malloc) &&
                  match (haveI : Who := Who.main; (envStep {} m (envFr d dc c) : M StepRes).run o s) with
                  | .ret es (.ok (.inr (.inl (.ret w))), s4) =>
                    es.isEmpty && decide (Ret.ret w = r) && decide (s4 = s2) && plainB s2 w &&
                    decide (w = .ptr (.val ⟨s.mem.blocks.size, 0, []⟩)) &&
                    match (haveI : Who := Who.main; (resumeI fn fr.env c' cra c.args
                        (CalleeLate.of m c.args c'.retAttrs.noalias c.code) false (c'.copyCharge {}) (.ret w) :
                        M (Val ⊕ Ret)).run o s2) with
                    | .ret [] (.ok (.inl w2), s6) => decide (w2 = w) && decide (s6 = s2)
                    | _ => false
                  | _ => false
                | none => false
            | _ => false
          | _ => false
        | _ => false
      | _ => false
    | _, _ => false
  | _, _ => false

theorem mf_mallocPinB : mallocPinB mfM oP 1 4 = true := by decide +kernel

/-- **The pin's conclusion at a reached `malloc` call** `n` and its return `k`: the L premises of
`MallocRunPin` (the pending call `c` of the built-in `malloc` declaration `d`, the caller's head
`.call c'` of `d`, `beginCall` returning `c` and keeping the state) and its conclusion (the premise
run is `.ret [] (.ok (.ret w), s')` at the reached return's state, `PlainVS s' w`, and the caller's
block step at `c'` is the continuation's at `w` and `s'`), with `w` in the fresh block. -/
def MallocPinInst (m : Module) (o : Orc) : Prop :=
    ∃ (fc : FnFrame) (c : CallTarget) (c' : Call) (d : DeclId) (dc : Decl) (fn : Func) (s s' : St)
      (w : Val),
    ReachL m 0 (argcArgsL "todo") o (.call c (.fn fc :: rootStack), s) ∧
    ReachL m 0 (argcArgsL "todo") o (.ret (.ret w) (.fn fc :: rootStack), s') ∧
    c.code = .decl d ∧ m.decls[d]? = some dc ∧ dc.builtin? = some .malloc ∧
    m.funcs[fc.fn]? = some fn ∧ headInst m fc = some (.call c') ∧ c'.callee = .external d ∧
    (haveI : Who := Who.main; (beginCall {} m fn fc.env c' : M (CallTarget ⊕ Val)).run o s) =
      .ret [] (.ok (.inl c), s) ∧
    (haveI : Who := Who.main; Module.call {} m c).run o s = .ret [] (.ok (.ret w), s') ∧
    (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := o) s' w) ∧
    (∀ (k : Val → BMl Ret),
      (haveI : Who := Who.main;
        blockStep (stepI {} m (Module.call {} m) fc.fn fn fc.blk fc.env k (.call c'))).run o s =
      (haveI : Who := Who.main; blockStep (k w)).run o s') ∧
    w = .ptr (.val ⟨s.mem.blocks.size, 0, []⟩)

/-- `mallocPinB` gives `MallocPinInst`. -/
theorem mallocPin_inst {m : Module} {o : Orc} {n k : Nat} (h : mallocPinB m o n k = true) :
    MallocPinInst m o := by
  unfold mallocPinB at h
  split at h
  · rename_i fr st s r st2 s2 hat hat2
    split at h
    · rename_i c' fn hhd hfn
      split at h
      · rename_i d hcal
        split at h
        · rename_i c s'' hbc
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨hst, hs'⟩, hcd⟩, htl⟩, h⟩ := h
          subst hs' hst
          split at h
          · rename_i cra s5 hra
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨hs5, h⟩ := h
            subst hs5
            split at h
            · rename_i l c2 fc st3 s3 hm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h⟩ := h
              subst h1 h2 h3 h8
              split at h
              · rename_i dc hdc
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                obtain ⟨hb, h⟩ := h
                split at h
                · rename_i es w s4 hs
                  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
                  obtain ⟨⟨⟨⟨⟨hes, hr⟩, hs4⟩, hpb⟩, hw⟩, h⟩ := h
                  subst hes hr hs4
                  split at h
                  · rename_i w2 s6 hres
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
                    obtain ⟨hw2, hs6⟩ := h
                    subst hw2 hs6
                    have hhd' : headInst m fc = some (.call c') := (headInst_congr h4 h5 h6).trans hhd
                    have hcall := call_of_envFr hcd hdc hs
                    refine ⟨fc, c2, c', d, dc, fn, s3, _, w2, .step (reach_at hat) hm,
                      reach_at hat2, hcd, hdc, hb, h4 ▸ hfn, hhd', hcal, h7 ▸ hbc, hcall,
                      plainVS_of_plainB hpb, ?_, hw⟩
                    intro kk
                    letI : Who := Who.main
                    have e := Equiv.Sim.L.run_blockStep_call (cfg := {}) (m := m)
                      (call := Module.call {} m) (f := fc.fn) (lb := fc.blk) (k := kk) hbc htl hra
                      hcall hres
                    rw [h7]
                    simpa using e
                  · cases h
                · cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- **Instance**: `call ptr @malloc(i64 16)` at step 1 of `argc_malloc_free.ll`, its pending call
(step 2) and its return `.ret (.ret w)` (step 4), with `w` the pointer to the fresh block `7`. -/
theorem mf_malloc_pin : MallocPinInst mfM oP := mallocPin_inst mf_mallocPinB

/-- **The pin's conclusion, in `MallocRunPin`'s form**, at the reached `malloc` call: whatever the
premise run returns at the reached state is event-free and `.ret w`, with `PlainVS` at the returned
state and the block-step equation there. -/
theorem mf_malloc_pin_concl : ∃ (fc : FnFrame) (c : CallTarget) (c' : Call) (fn : Func) (s : St),
    ReachL mfM 0 (argcArgsL "todo") oP (.call c (.fn fc :: rootStack), s) ∧
    headInst mfM fc = some (.call c') ∧ mfM.funcs[fc.fn]? = some fn ∧
    ∀ (l : List Event) (r : Ret) (s' : St),
      (haveI : Who := Who.main; Module.call {} mfM c).run oP s = .ret l (.ok r, s') →
      l = [] ∧ ∃ w, r = .ret w ∧
        (haveI : Who := Who.main; Equiv.Sim.CallF3.PlainVS (o := oP) s' w) ∧
        ∀ (k : Val → BMl Ret),
        (haveI : Who := Who.main;
          blockStep (stepI {} mfM (Module.call {} mfM) fc.fn fn fc.blk fc.env k (.call c'))).run oP s =
        (haveI : Who := Who.main; blockStep (k w)).run oP s' := by
  obtain ⟨fc, c, c', d, dc, fn, s, s', w, hR, -, -, -, -, hfn, hhd, -, -, hrun, hpv, hbs, -⟩ :=
    mf_malloc_pin
  refine ⟨fc, c, c', fn, s, hR, hhd, hfn, ?_⟩
  intro l r s'' h
  rw [hrun] at h
  cases h
  exact ⟨rfl, w, rfl, hpv, hbs⟩

/-! ## Mutation: the oracle answers `1` at the malloc's tick -/

/-- `oP` with the `int` answer `1` at tick `6`, the reached malloc's tick: `Mem.malloc`'s draw
fails. -/
def oN : Orc :=
  ⟨fun n => if n = 4 then argvLow else if n = 5 then argvLow + 2^33 else if n = 6 then 1 else 0,
    fun _ => 0⟩

/-- At the `n`-th reached configuration, a pending call `c` of the built-in `malloc` at a state `s`
whose `int` answer is `1`. Its environment frame's first step returns the null pointer, with no
event, at the state `s2` of the `k`-th reached configuration, `.ret (.ret null) _`, and `s2` has as
many blocks as `s`. The machine's step at the `j`-th reached configuration ends in UB. -/
def mallocNullB (m : Module) (o : Orc) (n k j : Nat) : Bool :=
  match at? m "todo" o n, at? m "todo" o k, at? m "todo" o j with
  | some (.call c _, s), some (.ret r _, s2), some y =>
    decide (o.int (HasTicks.tick s .int) = 1) &&
    decide (r = .ret (.ptr (.val Ptr.null))) && decide (s2.mem.blocks.size = s.mem.blocks.size) &&
    (match c.code with
    | .decl d =>
      match m.decls[d]? with
      | some dc =>
        decide (dc.builtin? = some .malloc) &&
        match (haveI : Who := Who.main; (envStep {} m (envFr d dc c) : M StepRes).run o s) with
        | .ret es (.ok (.inr (.inl (.ret w))), s4) =>
          es.isEmpty && decide (Ret.ret w = r) && decide (s4 = s2)
        | _ => false
      | none => false
    | _ => false) &&
    match machineT {} m o y with
    | .ret _ (.inr (.error (.ub _), _)) => true
    | _ => false
  | _, _, _ => false

theorem mf_mallocNullB : mallocNullB mfM oN 2 4 5 = true := by decide +kernel

/-- **Mutation** (the oracle answer is load-bearing): at `oN`, the reached pending `@malloc(i64 16)`
call (step 2) is at a state whose `int` answer is `1`, the case `o.int (tick s) ≠ 1` excludes. Its run
returns the null pointer with no new block (step 4), so the result is not the fresh block of
`mf_malloc_pin`, and the run reaches UB (step 5, the store through null). -/
theorem mf_malloc_null : ∃ (c : CallTarget) (st : List CallFrame) (s : St) (st2 : List CallFrame)
    (s2 : St) (d : DeclId) (dc : Decl) (y : MCfg),
    ReachL mfM 0 (argcArgsL "todo") oN (.call c st, s) ∧
    ReachL mfM 0 (argcArgsL "todo") oN (.ret (.ret (.ptr (.val Ptr.null))) st2, s2) ∧
    c.code = .decl d ∧ mfM.decls[d]? = some dc ∧ dc.builtin? = some .malloc ∧
    oN.int (HasTicks.tick s .int) = 1 ∧
    (haveI : Who := Who.main; Module.call {} mfM c).run oN s =
      .ret [] (.ok (.ret (.ptr (.val Ptr.null))), s2) ∧
    s2.mem.blocks.size = s.mem.blocks.size ∧
    ReachL mfM 0 (argcArgsL "todo") oN y ∧
    ∃ (l : List Event) (why : String) (s3 : St), machineT {} mfM oN y = .ret l (.inr (.error (.ub why), s3)) := by
  have h := mf_mallocNullB
  unfold mallocNullB at h
  split at h
  · rename_i c st s r st2 s2 y hat hat2 hat3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨htk, hr⟩, hsz⟩, h⟩, hub⟩ := h
    subst hr
    split at h
    · rename_i d hcd
      split at h
      · rename_i dc hdc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hb, h⟩ := h
        split at h
        · rename_i es w s4 hs
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
          obtain ⟨⟨hes, hw⟩, hs4⟩ := h
          subst hes hs4
          cases hw
          split at hub
          · rename_i l why s3 hm
            exact ⟨c, st, s, st2, s4, d, dc, y, reach_at hat, reach_at hat2, hcd, hdc, hb, htk,
              call_of_envFr hcd hdc hs, hsz, reach_at hat3, l, why, s3, hm⟩
          · cases hub
        · cases h
      · cases h
    · cases h
  · cases h

end Equiv.Whole.ArgvStrEq.MallocRunExamples
