import Equiv.Whole.LibOkExactReach
import Equiv.Corr.Literal

/-!
# Rule 6 for the `ReachL` closure lemmas

Instances, by kernel run (`decide +kernel` on the step runs), of the B1-B4 lemmas of
`LibOkExactReach`, chained from `ReachL.start` on two programs at the oracle `o0` (every read 0):

* **B1, B2** on `uninit_alloca_putchar.ll` (`alloca`, `load`, `call @putchar`, `ret`):
  `reach0` (start) → `reach1` (`reachL_enterFn`, main's entry) → `reach2` (`run_fnStep_alloca`)
  → `reach3` (`reachL_inst`, the `load`) → `reach4` (`reachL_libCall`: `putchar`'s environment
  frame, at the cursor's own state, `s4_eq`).
* **B3, B4** on `cM` (main calls a defined `@f` that returns 7, then `br` to its exit block):
  `reach0` (start) → `reach1` (`reachL_mstep`: main's frame at its `call`) → `reach2`
  (`reachL_mstep`: the call `.call tg2 st2`) → `reach5` (`reachL_ret_of_call` from `call_eq`:
  `@f`'s big step `Module.call` unfolded once through `callBig`, its `init` then a returning
  `fstep`) → `reach6` (`reachL_fnResume`: main at `pc` 1) → `reach7` (`run_fnStep_br` +
  `reachL_fstep`: block 1, `pc` 0, `fr7_at`).

* **Tail calls**: `TailPutchar.reach3` is (B2) at `tail call i32 @putchar`
  in an `alloca`-free `main`, at the state after the kernel-run hide (`ih_eq`:
  `hideFrame fn ρ true`); `TailCall.cur7` is `cursorL_call` past `tail call i32 @f()`, with the
  hide, `@f`'s big step and the revealing `resumeI … true` run by kernel, binding `@f`'s 7
  (`v7_eq`).

Mutations, one per family. The first two are shape contrasts (the premise's failing case gives
a configuration of another shape than the conclusion's); the third is a real failure:

* `mut_inst_call` (B1's `hc`): at main's `call` cursor of `cM` (`x1`) the machine step goes to a
  call configuration, not to the next cursor that `reachL_inst` gives at a non-call.
* `mut_libCall_fn` (B2's `hd`): at a call whose target is a defined function (`tg2.code = .fn 0`),
  `init` gives a function frame, not an environment frame.
* `mut_enter_nofn` (B4's `hg`): with entry function 5, which `cM` lacks, the reached call's
  machine step does not continue.
* B3's stack extension: `LibOkExactReach.toy_app_halt` (the `Live` premise).
-/

namespace Equiv.Whole.LibOkExactReachExamples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole Equiv.Whole.LibOkExact Equiv.Whole.LibOkExactReach
open Equiv.Whole.LibOkExactF4Stmt (tailB hideIf)

/-- The oracle with every read 0. -/
def o0 : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- The events, value and state of a run that returns normally. -/
def okv {E α σ ε : Type} : T E (Except ε α × σ) → Option (List E × α × σ)
  | .ret l (.ok a, s) => some (l, a, s)
  | _ => none

theorem eq_of_okv {E α σ ε : Type} {t : T E (Except ε α × σ)} {l : List E} {a : α} {s : σ}
    (h : okv t = some (l, a, s)) : t = .ret l (.ok a, s) := by
  unfold okv at h; split at h <;> cases h; rfl

set_option maxRecDepth 100000

/-! ## B1, B2 on `uninit_alloca_putchar.ll` -/

namespace Putchar

def uM : Module := ll_file% "fixtures/f34probe/uninit_alloca_putchar.ll"

/-- set-up -/
def su := okv ((mainSetupG uM 0 (pure [])).run o0 St.init)
def c0 : CallTarget := (su.map (·.2.1)).getD ⟨.fn 0, [], [], {}⟩
def s0 : St := (su.map (·.2.2)).getD St.init
theorem su_eq : su = some ([], c0, s0) := by decide +kernel

theorem reach0 : ReachL uM 0 (pure []) o0 (.call c0 rootStack, s0) := .start (eq_of_okv su_eq)
def fn0 : Func := uM.funcs[0]!
theorem hfn0 : uM.funcs[0]? = some fn0 := rfl
theorem hc0 : c0.code = .fn 0 := by decide +kernel
def ie := okv ((haveI : Who := Who.main; (initFn {} uM 0 c0.args c0.site : M FnFrame)).run o0 s0)
def fr1 : FnFrame := (ie.map (·.2.1)).getD default
def s1 : St := (ie.map (·.2.2)).getD St.init
def l1 : List Event := (ie.map (·.1)).getD []
theorem ie_eq : ie = some (l1, fr1, s1) := by decide +kernel
theorem reach1 : ReachL uM 0 (pure []) o0 (.exec (.fn fr1) rootStack, s1) :=
  reachL_enterFn reach0 hc0 hfn0 (by decide +kernel) (by decide +kernel) (eq_of_okv ie_eq)
def b0 : Block := fn0.blocks[0]!
theorem fr1_eq : fr1.fn = 0 ∧ fr1.blk = 0 ∧ fr1.pc = 0 := by decide +kernel
theorem hb0 : fn0.blocks[fr1.blk]? = some b0 := by rw [fr1_eq.2.1]; rfl
theorem hfn1 : uM.funcs[fr1.fn]? = some fn0 := by rw [fr1_eq.1]; rfl
theorem hin0 : b0.insts[fr1.pc]? = some (.alloca (.int 32) 32 (.const (.int 32 1#32)) 4 false) := by
  rw [fr1_eq.2.2]; rfl
def ia := okv ((haveI : Who := Who.main; (allocaStep {} fr1.env (allocaStatic fr1.blk (.const (.int 32 1#32))) false (.int 32) 32 (.const (.int 32 1#32)) 4 : M Val)).run o0 s1)
def v2 : Val := (ia.map (·.2.1)).getD default
def s2 : St := (ia.map (·.2.2)).getD St.init
def l2 : List Event := (ia.map (·.1)).getD []
theorem ia_eq : ia = some (l2, v2, s2) := by decide +kernel
def fr2 : FnFrame := { fr1 with pc := fr1.pc + 1, env := fr1.env.push v2 }
theorem reach2 : ReachL uM 0 (pure []) o0 (.exec (.fn fr2) rootStack, s2) :=
  reachL_fstep reach1 (run_fnStep_alloca hfn1 hb0 hin0 (eq_of_okv ia_eq))
def iL : Inst := (b0.insts[1]?).getD default
theorem hin1 : b0.insts[fr2.pc]? = some iL := by
  show b0.insts[fr1.pc + 1]? = _; rw [fr1_eq.2.2]; rfl
def il := okv ((instRun {} uM fn0 fr2.blk fr2.env iL).run o0 s2)
def v3 : Val := (il.map (·.2.1)).getD default
def s3 : St := (il.map (·.2.2)).getD St.init
def l3 : List Event := (il.map (·.1)).getD []
theorem il_eq : il = some (l3, v3, s3) := by decide +kernel
def fr3 : FnFrame := { fr2 with pc := fr2.pc + 1, env := fr2.env.push v3 }
theorem reach3 : ReachL uM 0 (pure []) o0 (.exec (.fn fr3) rootStack, s3) :=
  reachL_inst reach2 hfn1 hb0 hin1 (by intro c h; cases h) (by intros _ _ _ _ _ h; cases h) (eq_of_okv il_eq)
def cP : Call := match b0.insts[2]? with | some (Inst.call c) => c | _ => default
theorem hin2 : b0.insts[fr3.pc]? = some (.call cP) := by
  show b0.insts[fr1.pc + 1 + 1]? = _; rw [fr1_eq.2.2]; rfl
def ib := okv ((haveI : Who := Who.main; (beginCall {} uM fn0 fr3.env cP : M _)).run o0 s3)
def tgt4 : CallTarget := match ib with | some (_, .inl t, _) => t | _ => default
def s4 : St := (ib.map (·.2.2)).getD St.init
def l4 : List Event := (ib.map (·.1)).getD []
theorem ib_eq : ib = some (l4, .inl tgt4, s4) := by decide +kernel
theorem htg : tgt4.code = .decl 0 := by decide +kernel
def dP : Decl := uM.decls[0]!
theorem hdP : uM.decls[0]? = some dP := rfl
theorem reach4 : ∃ susp, ReachL uM 0 (pure []) o0
    (.exec (.env { decl := 0, args := tgt4.args, argTys := tgt4.argTys, attrs := dP.attrs.meet tgt4.site })
      (susp :: rootStack), s4) :=
  reachL_libCall reach3 hfn1 hb0 hin2 (eq_of_okv ib_eq) (hideIf_run_nt (by decide +kernel)) htg hdP
theorem s4_eq : s4 = s3 := by decide +kernel

end Putchar

/-! ## B3, B4 on a call of a defined function, then a `br` -/

namespace CallBr

def cM : Module := ll_text% "define i32 @f() {
  ret i32 7
}
define i32 @main() {
  %r = call i32 @f()
  br label %done
done:
  ret i32 %r
}
"

abbrev MS := MState CallTarget CallFrame Ret
def ms (x : MS) (s : St) := okv ((haveI : Who := Who.main; (mstep (sem {} cM) x : M (MS ⊕ Ret))).run o0 s)
def su := okv ((mainSetupG cM 1 (pure [])).run o0 St.init)
def c0 : CallTarget := (su.map (·.2.1)).getD ⟨.fn 0, [], [], {}⟩
def s0 : St := (su.map (·.2.2)).getD St.init
theorem su_eq : su = some ([], c0, s0) := by decide +kernel
theorem reach0 : ReachL cM 1 (pure []) o0 (.call c0 rootStack, s0) := .start (eq_of_okv su_eq)
-- step 1: enter main
def m1 := ms (.call c0 rootStack) s0
def x1 : MS := match m1 with | some (_, .inl x, _) => x | _ => .call c0 []
def s1 : St := (m1.map (·.2.2)).getD St.init
def l1 : List Event := (m1.map (·.1)).getD []
theorem m1_eq : m1 = some (l1, .inl x1, s1) := by decide +kernel
theorem reach1 : ReachL cM 1 (pure []) o0 (x1, s1) := reachL_mstep reach0 (eq_of_okv m1_eq)
def m2 := ms x1 s1
def x2 : MS := match m2 with | some (_, .inl x, _) => x | _ => .call c0 []
def s2 : St := (m2.map (·.2.2)).getD St.init
def l2 : List Event := (m2.map (·.1)).getD []
theorem m2_eq : m2 = some (l2, .inl x2, s2) := by decide +kernel
theorem reach2 : ReachL cM 1 (pure []) o0 (x2, s2) := reachL_mstep reach1 (eq_of_okv m2_eq)
def tg2 : CallTarget := match x2 with | .call t _ => t | _ => c0
def st2 : List CallFrame := match x2 with | .call _ st => st | _ => []
theorem x2_eq : x2 = .call tg2 st2 := by decide +kernel
def i3 := okv ((haveI : Who := Who.main; ((sem {} cM).init tg2 : M CallFrame)).run o0 s2)
def fr3 : CallFrame := match i3 with | some (_, fr, _) => fr | none => .fn default
def s3 : St := (i3.map (·.2.2)).getD St.init
def l3 : List Event := (i3.map (·.1)).getD []
theorem i3_eq : i3 = some (l3, fr3, s3) := by decide +kernel
def f4 := okv ((haveI : Who := Who.main; ((sem {} cM).fstep fr3 : M (CallFrame ⊕ (Ret ⊕ CallTarget × CallFrame)))).run o0 s3)
def r4 : Ret := match f4 with | some (_, .inr (.inl r), _) => r | _ => default
def s4 : St := (f4.map (·.2.2)).getD St.init
def l4 : List Event := (f4.map (·.1)).getD []
theorem f4_eq : f4 = some (l4, .inr (.inl r4), s4) := by decide +kernel
theorem call_eq : (haveI : Who := Who.main; (Module.call {} cM tg2 : M Ret)).run o0 s2
    = .ret (l3 ++ l4) (.ok r4, s4) := by
  letI : Who := Who.main
  unfold Module.call
  rw [callBig.eq_1, SemM.run_bind_ok (eq_of_okv i3_eq), SemM.run_iter_inr (r := r4) (l := l4) (s₁ := s4)]
  · simp [T.prepend]
  · unfold bigStep
    rw [SemM.run_bind_ok (eq_of_okv f4_eq)]
    simp [T.prepend]
theorem reach5 : ReachL cM 1 (pure []) o0 (.ret r4 st2, s4) :=
  reachL_ret_of_call (x2_eq ▸ reach2) call_eq
def frM : FnFrame := match st2 with | .fn fr :: _ => fr | _ => default
theorem st2_eq : st2 = .fn frM :: rootStack := by decide +kernel
def rs6 := okv ((haveI : Who := Who.main; (fnResume cM frM r4 : M (CallFrame ⊕ Ret))).run o0 s4)
def fr6 : FnFrame := match rs6 with | some (_, .inl (.fn fr), _) => fr | _ => default
def s6 : St := (rs6.map (·.2.2)).getD St.init
def l6 : List Event := (rs6.map (·.1)).getD []
theorem rs6_eq : rs6 = some (l6, .inl (.fn fr6), s6) := by decide +kernel
theorem reach6 : ReachL cM 1 (pure []) o0 (.exec (.fn fr6) rootStack, s6) :=
  reachL_fnResume (st2_eq ▸ reach5) (eq_of_okv rs6_eq)
theorem fr6_eq : fr6.fn = 1 ∧ fr6.blk = 0 ∧ fr6.pc = 1 := by decide +kernel
def fnM : Func := cM.funcs[1]!
def bM : Block := fnM.blocks[0]!
theorem hfn6 : cM.funcs[fr6.fn]? = some fnM := by rw [fr6_eq.1]; rfl
theorem hb6 : fnM.blocks[fr6.blk]? = some bM := by rw [fr6_eq.2.1]; rfl
theorem hin6 : bM.insts[fr6.pc]? = none := by rw [fr6_eq.2.2]; rfl
def jM : Jump := match bM.term with | .br j => j | _ => default
theorem ht6 : bM.term = .br jM := rfl
def tj := okv ((haveI : Who := Who.main; (takeJump fnM fr6 fr6.env [] [] jM : M CallFrame)).run o0 s6)
def fr7 : CallFrame := match tj with | some (_, fr, _) => fr | _ => .fn default
def s7 : St := (tj.map (·.2.2)).getD St.init
def l7 : List Event := (tj.map (·.1)).getD []
theorem tj_eq : tj = some (l7, fr7, s7) := by decide +kernel
theorem reach7 : ReachL cM 1 (pure []) o0 (.exec fr7 rootStack, s7) :=
  reachL_fstep reach6 (run_fnStep_br hfn6 hb6 hin6 ht6 (eq_of_okv tj_eq))
def fr7b : Nat × Nat × Nat := match fr7 with | .fn fr => (fr.fn, fr.blk, fr.pc) | _ => (0, 0, 0)
theorem fr7_at : fr7b = (1, 1, 0) := by decide +kernel

/-! ## Mutations -/

/-- B1's `hc`: at main's `call` cursor (`x1`) the step is a call configuration, not a cursor. -/
theorem mut_inst_call : (match m2 with | some (_, .inl (.exec _ _), _) => true | _ => false) = false := by
  decide +kernel

/-- B2's `hd`: at a defined callee, `init` gives a function frame, not an environment frame. -/
theorem mut_libCall_fn : tg2.code = .fn 0 ∧
    (match fr3 with | .env _ => true | _ => false) = false := by
  constructor <;> decide +kernel

def su5 := okv ((mainSetupG cM 5 (pure [])).run o0 St.init)
def c5 : CallTarget := (su5.map (·.2.1)).getD ⟨.fn 0, [], [], {}⟩
def s5 : St := (su5.map (·.2.2)).getD St.init

/-- B4's `hg`: with the missing entry function 5 the call `.call c5 rootStack` is reached, and
its step (`init`) does not continue. -/
theorem mut_enter_nofn : ReachL cM 5 (pure []) o0 (.call c5 rootStack, s5) ∧
    (match ms (.call c5 rootStack) s5 with | some (_, .inl _, _) => true | _ => false) = false := by
  refine ⟨.start (eq_of_okv (l := []) ?_), ?_⟩ <;> decide +kernel

end CallBr

/-! ## B2, B3 at `tail` calls

F4 admits `tail` on calls of declarations and defined functions in a function with no `alloca`
(`callL4`, `callOkD4`), and `fnStep` then hides the frame (`hideFrame fn ρ true`) between
`beginCall` and `retAttrs`. -/

namespace TailPutchar

/-- A `tail call` of a declaration in an `alloca`-free `main`. -/
def tM : Module := ll_text% "declare i32 @putchar(i32)
define i32 @main() {
  %r = tail call i32 @putchar(i32 65)
  ret i32 0
}
"

def su := okv ((mainSetupG tM 0 (pure [])).run o0 St.init)
def c0 : CallTarget := (su.map (·.2.1)).getD ⟨.fn 0, [], [], {}⟩
def s0 : St := (su.map (·.2.2)).getD St.init
theorem su_eq : su = some ([], c0, s0) := by decide +kernel
theorem reach0 : ReachL tM 0 (pure []) o0 (.call c0 rootStack, s0) := .start (eq_of_okv su_eq)
def fn0 : Func := tM.funcs[0]!
theorem hfn0 : tM.funcs[0]? = some fn0 := rfl
theorem hc0 : c0.code = .fn 0 := by decide +kernel
def ie := okv ((haveI : Who := Who.main; (initFn {} tM 0 c0.args c0.site : M FnFrame)).run o0 s0)
def fr1 : FnFrame := (ie.map (·.2.1)).getD default
def s1 : St := (ie.map (·.2.2)).getD St.init
def l1 : List Event := (ie.map (·.1)).getD []
theorem ie_eq : ie = some (l1, fr1, s1) := by decide +kernel
theorem reach1 : ReachL tM 0 (pure []) o0 (.exec (.fn fr1) rootStack, s1) :=
  reachL_enterFn reach0 hc0 hfn0 (by decide +kernel) (by decide +kernel) (eq_of_okv ie_eq)
def b0 : Block := fn0.blocks[0]!
theorem fr1_eq : fr1.fn = 0 ∧ fr1.blk = 0 ∧ fr1.pc = 0 := by decide +kernel
theorem hb0 : fn0.blocks[fr1.blk]? = some b0 := by rw [fr1_eq.2.1]; rfl
theorem hfn1 : tM.funcs[fr1.fn]? = some fn0 := by rw [fr1_eq.1]; rfl
def cP : Call := match b0.insts[0]? with | some (Inst.call c) => c | _ => default
theorem hin0 : b0.insts[fr1.pc]? = some (.call cP) := by rw [fr1_eq.2.2]; rfl
/-- The call is `tail`, so `fnStep` hides the frame. -/
theorem cP_tail : cP.tail = .tail ∧ tailB cP.tail = true := by decide +kernel
def ib := okv ((haveI : Who := Who.main; (beginCall {} tM fn0 fr1.env cP : M _)).run o0 s1)
def tgt2 : CallTarget := match ib with | some (_, .inl t, _) => t | _ => default
def s2 : St := (ib.map (·.2.2)).getD St.init
def l2 : List Event := (ib.map (·.1)).getD []
theorem ib_eq : ib = some (l2, .inl tgt2, s2) := by decide +kernel
theorem htg : tgt2.code = .decl 0 := by decide +kernel
/-- The hide's run: `hideFrame fn0 ρ true`. -/
def ih := okv ((hideIf fn0 fr1.env (tailB cP.tail)).run o0 s2)
def s3 : St := (ih.map (·.2.2)).getD St.init
def l3 : List Event := (ih.map (·.1)).getD []
theorem ih_eq : ih = some (l3, (), s3) := by decide +kernel
def dP : Decl := tM.decls[0]!
theorem hdP : tM.decls[0]? = some dP := rfl
/-- `putchar`'s environment frame, at the state after the hide. -/
theorem reach3 : ∃ susp, ReachL tM 0 (pure []) o0
    (.exec (.env { decl := 0, args := tgt2.args, argTys := tgt2.argTys, attrs := dP.attrs.meet tgt2.site })
      (susp :: rootStack), s3) :=
  reachL_libCall reach1 hfn1 hb0 hin0 (eq_of_okv ib_eq) (eq_of_okv ih_eq) htg hdP

end TailPutchar

namespace TailCall

/-- A `tail call` of a defined function in an `alloca`-free `main`; the cursor moves past it. -/
def tM : Module := ll_text% "define i32 @f() {
  ret i32 7
}
define i32 @main() {
  %r = tail call i32 @f()
  ret i32 %r
}
"

def su := okv ((mainSetupG tM 1 (pure [])).run o0 St.init)
def c0 : CallTarget := (su.map (·.2.1)).getD ⟨.fn 0, [], [], {}⟩
def s0 : St := (su.map (·.2.2)).getD St.init
theorem su_eq : su = some ([], c0, s0) := by decide +kernel
theorem reach0 : ReachL tM 1 (pure []) o0 (.call c0 rootStack, s0) := .start (eq_of_okv su_eq)
def fnM : Func := tM.funcs[1]!
theorem hfnM : tM.funcs[1]? = some fnM := rfl
theorem hc0 : c0.code = .fn 1 := by decide +kernel
def ie := okv ((haveI : Who := Who.main; (initFn {} tM 1 c0.args c0.site : M FnFrame)).run o0 s0)
def fr1 : FnFrame := (ie.map (·.2.1)).getD default
def s1 : St := (ie.map (·.2.2)).getD St.init
def l1 : List Event := (ie.map (·.1)).getD []
theorem ie_eq : ie = some (l1, fr1, s1) := by decide +kernel
theorem reach1 : ReachL tM 1 (pure []) o0 (.exec (.fn fr1) rootStack, s1) :=
  reachL_enterFn reach0 hc0 hfnM (by decide +kernel) (by decide +kernel) (eq_of_okv ie_eq)
def bM : Block := fnM.blocks[0]!
def cT : Call := match bM.insts[0]? with | some (Inst.call c) => c | _ => default
theorem fr1_eq : fr1.fn = 1 ∧ fr1.blk = 0 ∧ fr1.pc = 0 := by decide +kernel
theorem cT_tail : cT.tail = .tail ∧ tailB cT.tail = true := by decide +kernel
theorem hdrop : bM.insts.drop fr1.pc = [.call cT] := by rw [fr1_eq.2.2]; rfl
/-- main's cursor at the `tail call`. -/
theorem cur1 : CursorL tM 1 (pure []) o0 1 fnM 0 bM fr1.env [.call cT] rootStack s1 :=
  ⟨hfnM, rfl, fr1, fr1_eq.1, fr1_eq.2.1, rfl, hdrop, reach1⟩
def ib := okv ((haveI : Who := Who.main; (beginCall {} tM fnM fr1.env cT : M _)).run o0 s1)
def tg : CallTarget := match ib with | some (_, .inl t, _) => t | _ => default
def s2 : St := (ib.map (·.2.2)).getD St.init
def l2 : List Event := (ib.map (·.1)).getD []
theorem ib_eq : ib = some (l2, .inl tg, s2) := by decide +kernel
def ih := okv ((hideIf fnM fr1.env (tailB cT.tail)).run o0 s2)
def s3 : St := (ih.map (·.2.2)).getD St.init
def l3 : List Event := (ih.map (·.1)).getD []
theorem ih_eq : ih = some (l3, (), s3) := by decide +kernel
def ir := okv ((haveI : Who := Who.main; (tg.retAttrs tM : M ParamAttrs)).run o0 s3)
def cra : ParamAttrs := (ir.map (·.2.1)).getD {}
def s4 : St := (ir.map (·.2.2)).getD St.init
def l4 : List Event := (ir.map (·.1)).getD []
theorem ir_eq : ir = some (l4, cra, s4) := by decide +kernel
def i5 := okv ((haveI : Who := Who.main; ((sem {} tM).init tg : M CallFrame)).run o0 s4)
def fr5 : CallFrame := match i5 with | some (_, fr, _) => fr | none => .fn default
def s5 : St := (i5.map (·.2.2)).getD St.init
def l5 : List Event := (i5.map (·.1)).getD []
theorem i5_eq : i5 = some (l5, fr5, s5) := by decide +kernel
def f6 := okv ((haveI : Who := Who.main; ((sem {} tM).fstep fr5 : M (CallFrame ⊕ (Ret ⊕ CallTarget × CallFrame)))).run o0 s5)
def w6 : Val := match f6 with | some (_, .inr (.inl (.ret w)), _) => w | _ => default
def s6 : St := (f6.map (·.2.2)).getD St.init
def l6 : List Event := (f6.map (·.1)).getD []
theorem f6_eq : f6 = some (l6, .inr (.inl (.ret w6)), s6) := by decide +kernel
theorem call_eq : (haveI : Who := Who.main; (Module.call {} tM tg : M Ret)).run o0 s4
    = .ret (l5 ++ l6) (.ok (.ret w6), s6) := by
  letI : Who := Who.main
  unfold Module.call
  rw [callBig.eq_1, SemM.run_bind_ok (eq_of_okv i5_eq), SemM.run_iter_inr (r := .ret w6) (l := l6) (s₁ := s6)]
  · simp [T.prepend]
  · unfold bigStep
    rw [SemM.run_bind_ok (eq_of_okv f6_eq)]
    simp [T.prepend]
/-- The resumption at `tl := true`: `hideFrame fnM ρ false` reveals the frame again. -/
def rs := okv ((haveI : Who := Who.main; (resumeI fnM fr1.env cT cra tg.args
    (CalleeLate.of tM tg.args cT.retAttrs.noalias tg.code) (tailB cT.tail) (cT.copyCharge {}) (.ret w6) : M (Val ⊕ Ret))).run o0 s6)
def v7 : Val := match rs with | some (_, .inl v, _) => v | _ => default
def s7 : St := (rs.map (·.2.2)).getD St.init
def l7 : List Event := (rs.map (·.1)).getD []
theorem rs_eq : rs = some (l7, .inl v7, s7) := by decide +kernel
/-- The cursor after the `tail call`, with `@f`'s result 7 bound. -/
theorem cur7 : CursorL tM 1 (pure []) o0 1 fnM 0 bM (fr1.env.push v7) [] rootStack s7 :=
  cursorL_call cur1 (eq_of_okv ib_eq) (eq_of_okv ih_eq) (eq_of_okv ir_eq) call_eq (eq_of_okv rs_eq)
theorem v7_eq : v7 = .int 32 (.val 7#32) := by decide +kernel

end TailCall

end Equiv.Whole.LibOkExactReachExamples
