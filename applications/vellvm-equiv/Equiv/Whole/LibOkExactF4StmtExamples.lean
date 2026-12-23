import Equiv.Whole.LibOkExactF4Stmt
import Equiv.Corr.Literal

/-!
# Rule 6 for `LibCallOkAt`

A pinned cursor (`CurL`) at a `putchar` call, evaluated in the kernel, on
`pM` (`main` runs `call i32 @putchar(i32 65)`, then `ret i32 0`):

* **Instance** (`o2`: internal answers `0`, environment answers `2`): `o2` is `LibOk'`
  (`libOk'_o2`) but not `LibOk` (`not_libOk_o2`). At `main`'s entry cursor (`cur_o2`: block 0,
  empty scope, the whole block), `LibCallOkAt` holds (`libCallOkAt_o2`). So `LibCallOkAt` is
  satisfiable at a reached cursor at an oracle that `LibOk` rejects.
* **Mutation** (`oA`: environment answers `3`, `outAct = abort`): `oA` is not `LibOk'`
  (`not_libOk'_oA`). The same cursor is reached (`cur_oA`), and there `LibCallOkAt` is false
  (`not_libCallOkAt_oA`): `putchar`'s environment step reads the answer `3` at its first env tick,
  which is `abort`, a D-0047 failing choice.
-/

namespace Equiv.Whole.LibOkExactF4StmtExamples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole Equiv.Whole.LibOkExact Equiv.Whole.LibOkExactF4Stmt

def pM : Module := ll_text% "declare i32 @putchar(i32)
define i32 @main() {
  %r = call i32 @putchar(i32 65)
  ret i32 0
}
"

/-- Internal answers `0`, environment answers `2` (even, `outAct 2 = exit`, not allowed for
`putchar`, so decoded to `ret`). -/
def o2 : Orc := ⟨fun _ => 0, fun _ => 2⟩
/-- Environment answers `3`: `outAct 3 = abort`. -/
def oA : Orc := ⟨fun _ => 0, fun _ => 3⟩

set_option maxRecDepth 100000

theorem start_pM : startL pM "putchar65.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := pM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem libOk'_o2 : LibOk' pM "putchar65.ll" o2 :=
  libOk'_of_checkStart start_pM 64 (by decide +kernel)

theorem not_libOk_o2 : ¬ LibOk pM "putchar65.ll" o2 := fun h => absurd (h.2 0) (by decide)

theorem not_libOk'_oA : ¬ LibOk' pM "putchar65.ll" oA :=
  not_libOk'_of_failStart start_pM 64 (by decide +kernel)

/-! ## The cursor -/

def mk0 : MCfg := (.call ⟨.fn 0, [], [], {}⟩ [], St.init)
def x0 (o : Orc) : MCfg := (startCfg pM 0 (pure []) o).getD mk0
def x1 (o : Orc) : MCfg := (stepL pM o (x0 o)).getD mk0
def x2 (o : Orc) : MCfg := (stepL pM o (x1 o)).getD mk0
def x3 (o : Orc) : MCfg := (stepL pM o (x2 o)).getD mk0

theorem reach_of_stepL {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {x x' : MCfg}
    (hx : ReachL m f args o x) (h : stepL m o x = some x') : ReachL m f args o x' := by
  unfold stepL at h
  split at h
  · cases h; exact .step hx (by assumption)
  · cases h

theorem reach1 (o : Orc) (h0 : startCfg pM 0 (pure []) o = some (x0 o))
    (h1 : stepL pM o (x0 o) = some (x1 o)) : ReachL pM 0 (pure []) o (x1 o) :=
  reach_of_stepL (reachL_start h0) h1

def fn0 : Func := pM.funcs[0]!
def b0 : Block := fn0.blocks[0]!
def fr1 : FnFrame := match (x1 o2).1 with | .exec (.fn fr) _ => fr | _ => default
def stk1 : List CallFrame := match (x1 o2).1 with | .exec _ st => st | _ => []
def s1 : St := (x1 o2).2

theorem x1_o2 : x1 o2 = (.exec (.fn fr1) stk1, s1) := by decide +kernel
theorem x1_oA : x1 oA = x1 o2 := by decide +kernel
theorem fr1_at : fr1.fn = 0 ∧ fr1.blk = 0 ∧ fr1.env = #[] ∧ fr1.pc = 0 := by decide +kernel

/-- The segment of `main`'s block 0 (only `f`, `fn` matter to `CurL` and `LibCallOkAt`). -/
def cl0 : GlueF1.SegL := ⟨0, fn0, fun _ => default, 0, s1⟩

theorem cur (o : Orc) (h0 : startCfg pM 0 (pure []) o = some (x0 o))
    (h1 : stepL pM o (x0 o) = some (x1 o)) (hx : x1 o = x1 o2) :
    CurL pM 0 (pure []) o cl0 0 b0 #[] b0.insts s1 := by
  refine ⟨rfl, fr1, stk1, fr1_at.1, fr1_at.2.1, fr1_at.2.2.1, by rw [fr1_at.2.2.2]; rfl, ?_⟩
  have h := reach1 o h0 h1
  rw [hx, x1_o2] at h
  exact h

theorem cur_o2 : CurL pM 0 (pure []) o2 cl0 0 b0 #[] b0.insts s1 :=
  cur o2 (by decide +kernel) (by decide +kernel) rfl

theorem cur_oA : CurL pM 0 (pure []) oA cl0 0 b0 #[] b0.insts s1 :=
  cur oA (by decide +kernel) (by decide +kernel) x1_oA

/-! ## The instance: `LibCallOkAt` at `o2` -/

def c0 : Call := match b0.insts with | [.call c] => c | _ => default
def E3 : EnvFrame := match (x3 o2).1 with | .exec (.env e) _ => e | _ => default
def stk3 : List CallFrame := match (x3 o2).1 with | .exec _ st => st | _ => []

theorem b0_insts : b0.insts = [.call c0] := by rfl
theorem c0_fields : c0.callee = .external 0 ∧ c0.tail = .none ∧ c0.args.length = 1 := by decide +kernel
theorem x3_o2 : x3 o2 = (.exec (.env E3) stk3, s1) := by decide +kernel
def tys0 : List Ty := c0.args.map (fun a => a.ty)
def at0 : FnAttrs := (pM.decls[0]!).attrs.meet {}
theorem E3_eq : E3 = ({ decl := 0, args := [Val.int 32 (.val 65)], argTys := tys0, attrs := at0 } : EnvFrame) := by
  decide +kernel
theorem eval_a0 (o : Orc) : (haveI : Who := Who.main; ((c0.args[0]!).val.eval (#[] : Env) : M Val).run o s1)
    = .ret [] (.ok (.int 32 (.val 65)), s1) := by rfl

theorem reach3 : ReachL pM 0 (pure []) o2 (x3 o2) :=
  reach_of_stepL (x := x2 o2) (reach_of_stepL (x := x1 o2) (reach1 o2 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)) (by decide +kernel)

/-- **Instance**: at `o2` (`LibOk'`, not `LibOk`), `LibCallOkAt` holds at `main`'s entry cursor. -/
theorem libCallOkAt_o2 : LibCallOkAt pM o2 fn0 #[] b0.insts s1 := by
  intro d dc fty cargs tk cc rest vs hisr _ hd _ _ _ _ _ _ hlen hev lh s' hh
  rw [b0_insts] at hisr
  obtain ⟨hc, -⟩ := List.cons.inj hisr
  have hc' : c0 = ⟨.external d, fty, cargs, {}, {}, tk, {}, cc⟩ := Inst.call.inj hc
  have hcal := congrArg Call.callee hc'
  have htl := congrArg Call.tail hc'
  have harg := congrArg Call.args hc'
  rw [c0_fields.1] at hcal
  rw [c0_fields.2.1] at htl
  cases hcal; cases htl
  simp only at harg
  subst harg
  have hdc : dc = pM.decls[0]! := by
    rw [← Option.some_inj, ← hd]; rfl
  subst hdc
  rw [show tailB TailKind.none = false from rfl, hideIf_false] at hh
  cases hh
  obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := by
    match vs, hlen with
    | [v], _ => exact ⟨v, rfl⟩
    | [], h => simp [c0_fields.2.2] at h
    | _ :: _ :: _, h => simp [c0_fields.2.2] at h
  have ha : c0.args = [c0.args[0]!] := by decide +kernel
  have hv := (hev (c0.args[0]!, v) (by rw [ha]; simp)).1
  rw [eval_a0] at hv
  cases hv
  refine ⟨stk3, ?_⟩
  have h := libOk'_o2 0 _ start_pM _ reach3
  rw [x3_o2, E3_eq] at h
  exact h

/-! ## The mutation: `LibCallOkAt` fails at `oA` -/

/-- `putchar`'s environment step at `oA` from the cursor's state. -/
def envR : T Event (Except Outcome StepRes × St) :=
  haveI : Who := Who.main; (envStep {} pM E3 : M StepRes).run oA s1

/-- It throws (the `abort` trap) after reading one environment answer. -/
def envChk : Bool :=
  match envR with
  | .ret _ (.error _, s') => decide (HasTicks.tick s1 .env < HasTicks.tick s' .env)
  | _ => false

theorem envChk_true : envChk = true := by decide +kernel
theorem putchar_b : (pM.decls[0]!).builtin? = some .putchar := by decide +kernel
theorem abort_oA : Libc.outAct at0 (oA.env (HasTicks.tick s1 .env)) = .abort := by decide +kernel

theorem machineT_E3 (st : List CallFrame) :
    machineT {} pM oA (.exec (.env E3) st, s1) =
      route <$> (fun p => (Except.map (FVM.execK st) p.fst, p.snd)) <$> envR := by
  unfold machineT SemM.cstep
  simp only [mstep_exec, SemM.run_map]
  rfl

/-- **Mutation**: at `oA` (`outAct 3 = abort` at `putchar`'s first env answer), `LibCallOkAt` is
false at the same reached cursor. -/
theorem not_libCallOkAt_oA : ¬ LibCallOkAt pM oA fn0 #[] b0.insts s1 := by
  intro h
  have hi : b0.insts = [.call ⟨.external 0, c0.fty, c0.args, {}, {}, .none, {}, c0.cc⟩] := by rfl
  obtain ⟨st, hst⟩ := h 0 (pM.decls[0]!) c0.fty c0.args .none c0.cc [] [.int 32 (.val 65)] hi
    (fun h => by cases h) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rfl) (by decide +kernel) (by rfl)
    (by
      intro p hp
      have hz : c0.args.zip [Val.int 32 (.val 65)] = [(c0.args[0]!, .int 32 (.val 65))] := by rfl
      rw [hz, List.mem_singleton] at hp
      subst hp
      exact ⟨eval_a0 oA, fun what pend => by rfl⟩)
    [] s1 (hideIf_false _ _ _ _)
  replace hst : LibStepOk pM oA (.exec (.env E3) st, s1) := by rw [E3_eq]; exact hst
  have hm := machineT_E3 st
  have hc := envChk_true
  unfold envChk at hc
  generalize envR = r at hm hc
  rcases r with ⟨l, ⟨_ | _, s'⟩⟩ | _
  · rw [T.map_ret, T.map_ret] at hm
    have hok := hst (by rw [E3_eq]) (by rw [E3_eq]) _ (by rw [E3_eq]; rfl) _ _ hm
    have hlt : HasTicks.tick s1 .env < HasTicks.tick s' .env := of_decide_eq_true hc
    rw [E3_eq] at hok
    simp only [LibChoiceOk, postSt, route, Except.map] at hok
    exact (hok.1 hlt).1 abort_oA
  · simp at hc
  · simp at hc

end Equiv.Whole.LibOkExactF4StmtExamples
