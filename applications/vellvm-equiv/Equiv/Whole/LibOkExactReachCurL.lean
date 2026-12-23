import Equiv.Whole.LibOkExactReach
import Equiv.Whole.LibOkExactF4Stmt

/-!
# The pinned cursor moves along the walk

The reach half of `hSucc` in LibOk''s discharge: `LibOkExactF4Stmt.CurL`,
the pinned cursor beside `MidBlockF4At`/`AtBlockF4At`, is preserved by each step `R_F4` takes.
`CurL` is `LibOkExactReach.CursorL` at `g := cl.f`, `fn := cl.fn` with the stack existential and
without the `m.funcs` conjunct (`curL_iff`), so each case is the `CursorL` lemma:

* (i) **code step**: `curL_inst` (a non-call, non-`alloca` instruction, at the `instRun` run that
  `run_instsB_inst` advances the walk by), `curL_alloca`, `curL_callInline`;
* (ii) **jump**: `curL_jump`, an F4 terminator whose walk run (`termB`) jumps to `(lb', ρ')`;
* (iii) **call of a defined function**: `curL_enter`, the callee's entry (block 0, `enterFn`'s
  environment);
* (iv) **return**: `curL_call`, the callee's real run (`Module.call {} m tgt`) returns `w` and
  `resumeI` binds `v` in the caller (`run_instsB_call` is the walk side).

(iii) and (iv) hold at every tail kind: they take the tail hide's run
`hh : (hideIf fn ρ (tailB c.tail)).run o s1 = .ret lh (.ok (), s1')` (`fnStep` hides the frame
between `beginCall` and `retAttrs` at `tail`/`musttail`; at a non-tail call `hideIf_run_nt` gives
it with `s1' = s1`), and resume at `resumeI … (tailB c.tail)`, which reveals the frame again.

Each takes `m.funcs[cl.f]? = some cl.fn` (`HeadF1` gives it), and all are LLVM2Lean-only.

**(d1)** `libCallOkAt_of_libOk'` proves `LibOkExactF4Stmt.libCallOkAt_of_libOk'_stmt`: at a pinned
cursor on a plain library call, the env frame is reached at the state the tail hide leaves
(`reachL_libCall_plain`; the cursor's own state at a non-tail call), so `LibOk'` gives `LibStepOk`
there.
-/

namespace Equiv.Whole.LibOkExactReachCurL

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.LibOkExactReach
open Equiv.Whole.LibOkExactF4Stmt (CurL tailB hideIf)
open Equiv.Whole.GlueF1 (SegL)

set_option autoImplicit false

/-- **`CurL` is `CursorL`** at the segment's function, for some stack. -/
theorem curL_iff {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {cl : SegL} {lb : Label}
    {b : Block} {ρ : Env} {isr : List Inst} {s : St} (hfn : m.funcs[cl.f]? = some cl.fn) :
    CurL m f args o cl lb b ρ isr s ↔ ∃ stk, CursorL m f args o cl.f cl.fn lb b ρ isr stk s :=
  ⟨fun ⟨hb, fr, stk, h1, h2, h3, h4, hR⟩ => ⟨stk, hfn, hb, fr, h1, h2, h3, h4, hR⟩,
   fun ⟨stk, _, hb, fr, h1, h2, h3, h4, hR⟩ => ⟨hb, fr, stk, h1, h2, h3, h4, hR⟩⟩

/-- **(i)** A non-call, non-`alloca` instruction at the pinned cursor. -/
theorem curL_inst {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {cl : SegL} {lb : Label}
    {b : Block} {ρ : Env} {i : Inst} {isr : List Inst} {v : Val} {s s' : St} {l : List Event}
    (hfn : m.funcs[cl.f]? = some cl.fn) (hC : CurL m f args o cl lb b ρ (i :: isr) s)
    (hc : ∀ c, i ≠ .call c) (ha : ∀ t cw count align sd, i ≠ .alloca t cw count align sd)
    (h : (instRun {} m cl.fn lb ρ i).run o s = .ret l (.ok v, s')) :
    CurL m f args o cl lb b (ρ.push v) isr s' := by
  obtain ⟨stk, hC⟩ := (curL_iff hfn).1 hC
  exact (curL_iff hfn).2 ⟨stk, cursorL_inst hC hc ha h⟩

/-- **(i)** An `alloca` at the pinned cursor. -/
theorem curL_alloca {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {cl : SegL}
    {lb : Label} {b : Block} {ρ : Env} {isr : List Inst} {ty : Ty} {cw : Nat} {count : Opd}
    {al : Nat} {sd : Bool} {v : Val} {s s' : St} {l : List Event}
    (hfn : m.funcs[cl.f]? = some cl.fn)
    (hC : CurL m f args o cl lb b ρ (.alloca ty cw count al sd :: isr) s)
    (h : (haveI : Who := Who.main; (allocaStep {} ρ (allocaStatic lb count) sd ty cw count al : M Val)).run o s
      = .ret l (.ok v, s')) :
    CurL m f args o cl lb b (ρ.push v) isr s' := by
  obtain ⟨stk, hC⟩ := (curL_iff hfn).1 hC
  exact (curL_iff hfn).2 ⟨stk, cursorL_alloca hC h⟩

/-- **(i)** A call that `beginCall` runs in place (an intrinsic returning a value). -/
theorem curL_callInline {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {cl : SegL}
    {lb : Label} {b : Block} {ρ : Env} {c : Call} {isr : List Inst} {v : Val} {s s' : St}
    {l : List Event}
    (hfn : m.funcs[cl.f]? = some cl.fn) (hC : CurL m f args o cl lb b ρ (.call c :: isr) s)
    (h : (haveI : Who := Who.main; (beginCall {} m cl.fn ρ c : M _)).run o s = .ret l (.ok (.inr v), s')) :
    CurL m f args o cl lb b (ρ.push v) isr s' := by
  obtain ⟨stk, hC⟩ := (curL_iff hfn).1 hC
  exact (curL_iff hfn).2 ⟨stk, cursorL_callInline hC h⟩

/-- **(ii)** A jump: at the end of the block, an F4 terminator whose walk run jumps to
`(lb', ρ')` pins the cursor at the start of `lb'`. -/
theorem curL_jump {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {cl : SegL}
    {lb lb' : Label} {b b' : Block} {ρ ρ' : Env} {call : CallTarget → M Ret} {s s' : St}
    {l : List Event}
    (hfn : m.funcs[cl.f]? = some cl.fn) (hC : CurL m f args o cl lb b ρ [] s)
    (ht : Equiv.Corr.termL4 b.term = true)
    (h : (haveI : Who := Who.main; (blockStep (termB {} m call cl.f cl.fn ρ b.term) : M _)).run o s
      = .ret l (.ok (.inl (lb', ρ')), s'))
    (hb' : cl.fn.blocks[lb']? = some b') :
    CurL m f args o cl lb' b' ρ' b'.insts s' := by
  obtain ⟨stk, hC⟩ := (curL_iff hfn).1 hC
  exact (curL_iff hfn).2 ⟨stk, cursorL_jump hC ht h hb'⟩

/-- **(iii)** The callee's entry: a call (of any tail kind) of a defined function pins the callee's segment
`cl'` (`cl'.f = g'`, `cl'.fn` its body) at block 0, in `enterFn`'s environment. -/
theorem curL_enter {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {cl cl' : SegL}
    {lb : Label} {b b' : Block} {ρ ρ' : Env} {c : Call} {isr : List Inst} {tgt : CallTarget}
    {cra : ParamAttrs} {s s1 s1' s2 s3 : St} {l1 lh l2 l3 : List Event}
    (hfn : m.funcs[cl.f]? = some cl.fn) (hC : CurL m f args o cl lb b ρ (.call c :: isr) s)
    (hbc : (haveI : Who := Who.main; (beginCall {} m cl.fn ρ c : M _)).run o s
      = .ret l1 (.ok (.inl tgt), s1))
    (hh : (hideIf cl.fn ρ (tailB c.tail)).run o s1 = .ret lh (.ok (), s1'))
    (hra : (haveI : Who := Who.main; (tgt.retAttrs m : M ParamAttrs)).run o s1' = .ret l2 (.ok cra, s2))
    (hc : tgt.code = .fn cl'.f) (hg : m.funcs[cl'.f]? = some cl'.fn)
    (hb' : cl'.fn.blocks[0]? = some b')
    (he : (haveI : Who := Who.main; (enterFn {} m cl'.f tgt.args tgt.site : M Env)).run o s2
      = .ret l3 (.ok ρ', s3)) :
    CurL m f args o cl' 0 b' ρ' b'.insts s3 := by
  obtain ⟨stk, hC⟩ := (curL_iff hfn).1 hC
  obtain ⟨susp, h⟩ := cursorL_enter hC hbc hh hra hc hg hb' he
  exact (curL_iff hg).2 ⟨_, h⟩

/-- **(iv)** The return: a call (of any tail kind) whose callee's real run (`Module.call {} m tgt`) returns
`w`, and whose `resumeI` binds `v`, pins the caller's cursor after the call with `v` pushed. -/
theorem curL_call {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {cl : SegL}
    {lb : Label} {b : Block} {ρ : Env} {c : Call} {isr : List Inst} {tgt : CallTarget}
    {cra : ParamAttrs} {w v : Val} {s s1 s1' s2 s3 s4 : St} {l1 lh l2 l3 l4 : List Event}
    (hfn : m.funcs[cl.f]? = some cl.fn) (hC : CurL m f args o cl lb b ρ (.call c :: isr) s)
    (hbc : (haveI : Who := Who.main; (beginCall {} m cl.fn ρ c : M _)).run o s
      = .ret l1 (.ok (.inl tgt), s1))
    (hh : (hideIf cl.fn ρ (tailB c.tail)).run o s1 = .ret lh (.ok (), s1'))
    (hra : (haveI : Who := Who.main; (tgt.retAttrs m : M ParamAttrs)).run o s1' = .ret l2 (.ok cra, s2))
    (hcall : (haveI : Who := Who.main; (Module.call {} m tgt : M Ret)).run o s2
      = .ret l3 (.ok (.ret w), s3))
    (hres : (haveI : Who := Who.main; (resumeI cl.fn ρ c cra tgt.args (CalleeLate.of m tgt.args c.retAttrs.noalias tgt.code)
        (tailB c.tail) (c.copyCharge {}) (.ret w) : M (Val ⊕ Ret))).run o s3 = .ret l4 (.ok (.inl v), s4)) :
    CurL m f args o cl lb b (ρ.push v) isr s4 := by
  obtain ⟨stk, hC⟩ := (curL_iff hfn).1 hC
  exact (curL_iff hfn).2 ⟨stk, cursorL_call hC hbc hh hra hcall hres⟩

/-- **(d1)** `LibOk'` gives `LibCallOkAt` at every pinned cursor: the library call's env frame is
reached at the state the tail hide leaves (`reachL_libCall_plain`), and `LibOk'` holds there. -/
theorem libCallOkAt_of_libOk' : LibOkExactF4Stmt.libCallOkAt_of_libOk'_stmt := by
  intro m file o f args cl lb b ρ isr s hL hst hfn hC
  obtain ⟨hb, fr, stk, hf, hl, he, hd, hR⟩ := hC
  intro d dc fty cargs tk cc rest vs hisr _htk hdc hty hva hat hpa hra hrt hlen hev lh s' hh
  subst hl he hisr
  obtain ⟨hin, -⟩ := getElem?_of_drop hd
  obtain ⟨susp, hR'⟩ := reachL_libCall_plain hR (hf ▸ hfn) hb hin hdc hty hva hat hpa hra hrt
    hlen hev hh
  exact ⟨susp :: stk, hL f args hst _ hR'⟩

end Equiv.Whole.LibOkExactReachCurL
