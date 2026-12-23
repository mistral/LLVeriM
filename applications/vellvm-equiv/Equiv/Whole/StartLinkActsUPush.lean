import Equiv.Whole.StartLinkActsUPieces
import Equiv.Whole.ArgvStrAccessFreeEnter
import LLVM2Lean.IR.Concurrency.Bind.StepShape

/-!
# The call push for `activeActsU`

`ActsU_stmt` (`StartLinkStepCtl`; invariant and assembly). What the entry of a defined
function does to `St.active` and `St.acts` on an ok run, as exact lists where the code allows it:

* `enterActive_ok`: `active = f :: active`, `acts` unchanged.
* `pushAct_ok`: `acts = a.act mark :: acts`, `active` unchanged.
* `bindRoots_ok`: `active` unchanged; `acts` keeps its length and its tail (only the top
  activation's `id`/`params` are replaced).
* `initFn_ok`: `active = f :: active` and `acts = a :: acts` (`Frame.lean:1463`).
* `vaTakeCall_ok`, `vaSetCall_length`, `vaSetPrep_length`: the variadic bookkeeping rewrites the
  head only.
* `vaInit_ok`: `active = f :: active`, `acts.length + 1`, and `acts.tail.tail = old acts.tail`
  (the caller's head may lose its noted variadic arguments, `vaTakeCall`).
* `init_fn_ok`: the same at `init` with a `.fn` target (`Frame.lean:1499`), both branches.

Everything else these programs run (`func?`, `checkAttrs`, `vaPrep`, `LHeap.access`) fixes
`StG.nonHeap`, which contains both lists (`nonHeap_lists`).
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkActsUPieces
set_option autoImplicit false

variable [Who]

omit [Who] in
theorem fixes_func? (m : Module) (f : FnId) : Fixes StG.nonHeap (m.func? f : M Func) := by
  unfold Module.func?; split
  · exact Fixes.pure' _
  · exact Fixes.throw' _

omit [Who] in
theorem nonHeap_lists {s s' : St} (h : s'.nonHeap = s.nonHeap) :
    s'.active = s.active ∧ s'.acts = s.acts :=
  ⟨by simpa [StG.nonHeap] using congrArg (fun t : StG Unit => t.active) h,
   by simpa [StG.nonHeap] using congrArg (fun t : StG Unit => t.acts) h⟩

omit [Who] in
theorem enterActive_ok {m : Module} {f : FnId} {o : Orc} {s s' : St} {l : List Event} {u : Unit}
    (h : (enterActive m f : M Unit).run o s = .ret l (.ok u, s')) :
    s'.active = f :: s.active ∧ s'.acts = s.acts := by
  unfold enterActive at h
  obtain ⟨l1, s0, s1, l2, h1, h2⟩ := run_bind_ok_inv h
  obtain ⟨l3, u3, s3, l4, h3, h4⟩ := run_bind_ok_inv h2
  simp only [run_get, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨-, rfl, rfl⟩ := h1
  have hF := Fixes.run (f := StG.nonHeap) (by
    refine Fixes.forIn_list fun g _ => Fixes.bind (fixes_func? m g) fun fn => ?_
    split
    · exact Fixes.bind (Fixes.throw' _) fun _ => Fixes.pure' _
    · exact Fixes.pure' _) h3
  have e := nonHeap_lists hF
  rw [run_modify] at h4
  cases h4
  simp [e.1, e.2]

theorem pushAct_ok {a : FnAttrs} {o : Orc} {s s' : St} {l : List Event} {u : Unit}
    (h : (pushAct a : M Unit).run o s = .ret l (.ok u, s')) :
    s'.active = s.active ∧ ∃ mark, s'.acts = a.act mark :: s.acts := by
  unfold pushAct at h
  split at h
  · obtain ⟨l1, u1, s1, l2, h1, h2⟩ := run_bind_ok_inv h
    simp [unsupported, SemM.run_throw] at h1
  · obtain ⟨l1, mk, s1, l2, h1, h2⟩ := run_bind_ok_inv h
    rw [run_access_actMark] at h1
    simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨-, rfl, rfl⟩ := h1
    rw [run_modify] at h2
    cases h2
    exact ⟨by simp, _, St.acts_setActs _ _⟩

omit [Who] in
theorem bindRoots_ok {cfg : SemCfg} {eff : MemEffects} {ps : List ParamAttrs} {args : List Val}
    {o : Orc} {s s' : St} {l : List Event} {r : List Val}
    (h : (bindRoots cfg eff ps args : M (List Val)).run o s = .ret l (.ok r, s')) :
    s'.active = s.active ∧ s'.acts.length = s.acts.length ∧ s'.acts.tail = s.acts.tail := by
  unfold bindRoots at h
  dsimp only at h
  split at h
  · obtain ⟨l1, s0, s1, l2, h1, h2⟩ := run_bind_ok_inv h
    simp only [run_get, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h1
    obtain ⟨-, rfl, rfl⟩ := h1
    split at h2
    · split at h2
      · rename_i top rest hacts
        obtain ⟨l3, u3, s3, l4, h3, h4⟩ := run_bind_ok_inv h2
        rw [run_modify] at h3
        simp only [T.ret.injEq, Prod.mk.injEq] at h3
        obtain ⟨-, -, rfl⟩ := h3
        simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h4
        obtain ⟨-, -, rfl⟩ := h4
        simp [hacts]
      · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h2
        obtain ⟨-, -, rfl⟩ := h2; simp
    · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h2
      obtain ⟨-, -, rfl⟩ := h2; simp
  · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h; simp

omit [Who] in
theorem cons_of_len_tail {xs ys : List Act} {x : Act} {t : List Act} (hx : xs = x :: t)
    (hl : ys.length = xs.length) (ht : ys.tail = xs.tail) : ∃ a, ys = a :: t := by
  subst hx
  cases ys with
  | nil => simp at hl
  | cons a ys => exact ⟨a, by simpa using ht⟩

theorem initFn_ok {cfg : SemCfg} {m : Module} {f : FnId} {args : List Val} {site : FnAttrs}
    {o : Orc} {s s' : St} {l : List Event} {fr : FnFrame}
    (h : (initFn cfg m f args site : M FnFrame).run o s = .ret l (.ok fr, s')) :
    s'.active = f :: s.active ∧ ∃ a, s'.acts = a :: s.acts := by
  unfold initFn at h
  obtain ⟨l0, fn, s0, l0', h0, h⟩ := run_bind_ok_inv h
  have e0 := nonHeap_lists ((fixes_func? m f).run h0)
  dsimp only at h
  split at h
  case isFalse =>
    obtain ⟨_, _, _, _, hu, -⟩ := run_bind_ok_inv h
    have e : (throwIllFormed "call: argument count" : M Unit).run o s0 =
        .ret [] (.error (.illFormed "call: argument count"), s0) := rfl
    rw [e] at hu; cases hu
  obtain ⟨l1, args1, s1, l2, h1, h⟩ := run_bind_ok_inv h
  have e1 := nonHeap_lists ((Fixes.mapM_list fun _ => ArgvStrEq.fixes_checkAttrs _ _ _).run h1)
  obtain ⟨l3, u3, s3, l4, h3, h⟩ := run_bind_ok_inv h
  have e3 := enterActive_ok h3
  obtain ⟨l5, u5, s5, l6, h5, h⟩ := run_bind_ok_inv h
  obtain ⟨e5a, mk, e5c⟩ := pushAct_ok h5
  obtain ⟨l7, args2, s7, l8, h7, h⟩ := run_bind_ok_inv h
  have e7 := bindRoots_ok h7
  obtain ⟨l9, u9, s9, l10, h9, h⟩ := run_bind_ok_inv h
  have e9 := nonHeap_lists ((LHeapFrame.access _ _).run h9)
  simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl⟩ := h
  have hc : s5.acts = (fn.attrs.meet site).act mk :: s.acts := by
    rw [e5c, e3.2, e1.2, e0.2]
  obtain ⟨a, ha⟩ := cons_of_len_tail hc e7.2.1 e7.2.2
  refine ⟨?_, a, ?_⟩
  · rw [e9.1, e7.1, e5a, e3.1, e1.1, e0.1]
  · rw [e9.2, ha]

omit [Who] in
theorem vaSetCall_length (v : Option (List (Ty × Option (Nat × Nat)))) (as : List Act) :
    (Act.vaSetCall v as).length = as.length ∧ (Act.vaSetCall v as).tail = as.tail := by
  cases as <;> simp [Act.vaSetCall]

omit [Who] in
theorem vaSetPrep_length (pr : VaPrep) (as : List Act) :
    (Act.vaSetPrep pr as).length = as.length ∧ (Act.vaSetPrep pr as).tail = as.tail := by
  cases as <;> simp [Act.vaSetPrep]

omit [Who] in
theorem vaTakeCall_ok {o : Orc} {s s' : St} {l : List Event}
    {r : Option (List (Ty × Option (Nat × Nat)))}
    (h : (vaTakeCall : M _).run o s = .ret l (.ok r, s')) :
    s'.active = s.active ∧ s'.acts.length = s.acts.length ∧ s'.acts.tail = s.acts.tail := by
  unfold vaTakeCall at h
  obtain ⟨l1, s0, s1, l2, h1, h2⟩ := run_bind_ok_inv h
  simp only [run_get, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h1
  obtain ⟨-, rfl, rfl⟩ := h1
  split at h2
  · obtain ⟨l3, u3, s3, l4, h3, h4⟩ := run_bind_ok_inv h2
    rw [run_modify] at h3
    simp only [T.ret.injEq, Prod.mk.injEq] at h3
    obtain ⟨-, -, rfl⟩ := h3
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h4
    obtain ⟨-, -, rfl⟩ := h4
    simp [vaSetCall_length]
  · simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h2
    obtain ⟨-, -, rfl⟩ := h2; simp

theorem fixes_vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) :
    Fixes StG.nonHeap (vaPrep fn args ins : M VaPrep) := by
  unfold vaPrep
  repeat' (first
    | with_reducible refine Fixes.bind ?_ fun _ => ?_
    | with_reducible refine Fixes.ite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Fixes.dite' (fun _ => ?_) (fun _ => ?_)
    | with_reducible exact Fixes.pure' _
    | with_reducible exact Fixes.get'
    | exact Fixes.throw' _
    | exact LHeapFrame.access _ _
    | refine Fixes.mapM_list fun _ => ?_
    | split)

theorem vaInit_tail {cfg : SemCfg} {m : Module} {f : FnId} {args : List Val} {site : FnAttrs}
    {pr : VaPrep} {o : Orc} {s s' : St} {l : List Event} {fr : FnFrame}
    (h : ((do
        let fr ← initFn cfg m f args site
        modify fun s => s.setActs (Act.vaSetPrep pr s.acts)
        pure fr) : M FnFrame).run o s = .ret l (.ok fr, s')) :
    s'.active = f :: s.active ∧ ∃ a, s'.acts = a :: s.acts := by
  obtain ⟨l3, fr3, s3, l3', h3, h⟩ := run_bind_ok_inv h
  obtain ⟨e3a, a3, e3c⟩ := initFn_ok h3
  obtain ⟨l4, u4, s4, l4', h4, h⟩ := run_bind_ok_inv h
  rw [run_modify] at h4
  simp only [T.ret.injEq, Prod.mk.injEq] at h4
  obtain ⟨-, -, rfl⟩ := h4
  simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h
  obtain ⟨-, -, rfl⟩ := h
  refine ⟨by simp [e3a], ?_⟩
  simp only [St.acts_setActs, e3c, Act.vaSetPrep]
  exact ⟨_, rfl⟩

theorem vaInit_ok {cfg : SemCfg} {m : Module} {f : FnId} {args : List Val} {site : FnAttrs}
    {o : Orc} {s s' : St} {l : List Event} {fr : FnFrame}
    (h : (vaInit cfg m f args site : M FnFrame).run o s = .ret l (.ok fr, s')) :
    s'.active = f :: s.active ∧ s'.acts.length = s.acts.length + 1 ∧
      s'.acts.tail.tail = s.acts.tail := by
  unfold vaInit at h
  obtain ⟨l0, fn, s0, l0', h0, h⟩ := run_bind_ok_inv h
  have e0 := nonHeap_lists ((fixes_func? m f).run h0)
  obtain ⟨l1, r1, s1, l1', h1, h⟩ := run_bind_ok_inv h
  have e1 := vaTakeCall_ok h1
  obtain ⟨pr, s2, e2a, e2c, l2, h⟩ : ∃ pr s2, s2.active = s1.active ∧ s2.acts = s1.acts ∧
      ∃ l2, ((do
        let fr ← initFn cfg m f (args.take fn.ty.params.length) site
        modify fun s => s.setActs (Act.vaSetPrep pr s.acts)
        pure fr) : M FnFrame).run o s2 = .ret l2 (.ok fr, s') := by
    dsimp only at h
    split at h
    · obtain ⟨l2, pr, s2, l2', h2, h⟩ := run_bind_ok_inv h
      simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at h2
      obtain ⟨-, rfl, rfl⟩ := h2
      exact ⟨_, _, rfl, rfl, _, h⟩
    · obtain ⟨l2, pr, s2, l2', h2, h⟩ := run_bind_ok_inv h
      have e2 := nonHeap_lists ((fixes_vaPrep _ _ _).run h2)
      exact ⟨_, _, e2.1, e2.2, _, h⟩
  obtain ⟨ea, a, ec⟩ := vaInit_tail h
  refine ⟨by rw [ea, e2a, e1.1, e0.1], ?_, ?_⟩
  · rw [ec, List.length_cons, e2c, e1.2.1, e0.2]
  · rw [ec, e2c, List.tail_cons, e1.2.2, e0.2]

/-- **The call push of a defined function** (`init` at a `.fn` target): one more entry on
`active` (the callee) and on `acts`, the older activations below kept (the caller's entry, the
innermost one, may have its pending variadic arguments cleared by `vaTakeCall`). -/
theorem init_fn_ok {cfg : SemCfg} {m : Module} {c : CallTarget} {f : FnId}
    (hc : c.code = .fn f) {o : Orc} {s s' : St} {l : List Event} {cf : CallFrame}
    (h : (init cfg m c : M CallFrame).run o s = .ret l (.ok cf, s')) :
    s'.active = f :: s.active ∧ s'.acts.length = s.acts.length + 1 ∧
      s'.acts.tail.tail = s.acts.tail := by
  unfold init at h
  rw [hc] at h
  dsimp only at h
  obtain ⟨l0, u0, s0, l0', h0, h⟩ := run_bind_ok_inv h
  have e0 := nonHeap_lists ((fixes_func? m f).run h0)
  split at h
  · obtain ⟨_, _, _, _, hu, -⟩ := run_bind_ok_inv h
    have e : (unsupported "call-site norecurse on a call to a function that is not norecurse" :
        M Unit).run o s0 = .ret [] (.error (.unsupported
          "call-site norecurse on a call to a function that is not norecurse"), s0) := rfl
    rw [e] at hu; cases hu
  obtain ⟨l1, fn, s1, l1', h1, h⟩ := run_bind_ok_inv h
  have e1 := nonHeap_lists ((fixes_func? m f).run h1)
  split at h
  · obtain ⟨l2, fr, s2, l2', h2, h⟩ := run_bind_ok_inv h
    obtain ⟨ea, el, et⟩ := vaInit_ok h2
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact ⟨by rw [ea, e1.1, e0.1], by rw [el, e1.2, e0.2], by rw [et, e1.2, e0.2]⟩
  · obtain ⟨l2, fr, s2, l2', h2, h⟩ := run_bind_ok_inv h
    obtain ⟨ea, a, ec⟩ := initFn_ok h2
    simp only [SemM.run_pure, T.ret.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h
    exact ⟨by rw [ea, e1.1, e0.1], by rw [ec, e1.2, e0.2]; rfl, by rw [ec, e1.2, e0.2]; rfl⟩

end Equiv.Whole.StartLinkActsUPieces
