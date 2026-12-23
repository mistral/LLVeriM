import Equiv.Whole.RelF4WalkLibPin
import Equiv.Whole.LibOkExactF4StmtExamples
import Equiv.Whole.LibOkExactReachExamples
import Equiv.Whole.MallocTickAt
import Equiv.Whole.LibIOF4

/-!
# Rule 6 for the pinned library-intrinsic leaf

`RelF4WalkLibPin.walk_step4_lib_pin` (hence `PinWalkLib4`) takes a pinned cursor `CurL` at a
library call, `LibOk'`'s per-call premise `LibCallOkAt` there, and in its ok case gives the call's
machine run `InstsRunL … [.call c] ρ' s'` and the successor `CurL` by `WalkPin4.curL_insts`. This file
shows those on the corpus program `docs/hypotheses/f4-examples/mallocsmall.ll`
(`%p = call ptr @malloc(i64 4)`, `store`, `load`, `ret`), evaluated in the kernel:

* **Instance** (`Orc.zero`): the program is `LibOk'` (`libOk'_zero`). At `main`'s entry cursor, the
  `malloc` call (`cur_zero`: block 0, empty environment, the whole block), `LibCallOkAt` holds
  (`libCallOkAt_zero`, by `LibOkExactReachCurL.libCallOkAt_of_libOk'`). The call runs on the machine
  (`run_malloc`: `InstsRunL`'s `callOut`, with `beginCall`, the tail hide, the return attributes,
  `Module.call`'s environment step and `resumeI` each kernel-evaluated) and binds `%p` to the pointer
  of block 4 at offset 0 (`v4_eq`). The successor cursor (`cur_after`, by `curL_insts`) is the
  `store` with `#[v4]`, which is the machine's own next `fn` frame (`x5_eq`).
* **Mutation** (`oM`: the `int` answer at tick 3, `malloc`'s `allocSucceeds` read, is the failing `1`):
  the same cursor is reached (`cur_oM`), and there `LibCallOkAt` is false (`not_libCallOkAt_oM`,
  by `MallocTickAt.libStepOk_malloc`). So the leaf's extra premise is not vacuous, and `oM` is not
  `LibOk'` (`not_libOk'_oM`).

`#print axioms`: propext, Classical.choice, Quot.sound.
-/

namespace Equiv.Whole.RelF4WalkLibPinExamples

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole Equiv.Whole.LibOkExact Equiv.Whole.LibOkExactF4Stmt
open Equiv.Whole.WalkPin4 (InstsRunL curL_insts)
open Equiv.Whole.LibOkExactF4StmtExamples (reach_of_stepL)
open Equiv.Whole.LibOkExactReachExamples (okv eq_of_okv)

/-- `mallocsmall.ll`. -/
def sM : Module := ll_file% "docs/hypotheses/f4-examples/mallocsmall.ll"

/-- The `int` answer at tick 3 is `1` (`allocSucceeds` fails), every other answer `0`. -/
def oM : Orc := ⟨fun n => if n = 3 then 1 else 0, fun _ => 0⟩

set_option maxRecDepth 100000

theorem start_sM : startL sM "mallocsmall.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := sM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

theorem libOk'_zero : LibOk' sM "mallocsmall.ll" Orc.zero :=
  libOk'_of_checkStart start_sM 64 (by decide +kernel)

theorem not_libOk'_oM : ¬ LibOk' sM "mallocsmall.ll" oM :=
  not_libOk'_of_failStart start_sM 64 (by decide +kernel)

/-! ## The cursor at the `malloc` call -/

def mk0 : MCfg := (.call ⟨.fn 0, [], [], {}⟩ [], St.init)
def x0 (o : Orc) : MCfg := (startCfg sM 0 (pure []) o).getD mk0
def x1 (o : Orc) : MCfg := (stepL sM o (x0 o)).getD mk0
def x2 (o : Orc) : MCfg := (stepL sM o (x1 o)).getD mk0
def x3 (o : Orc) : MCfg := (stepL sM o (x2 o)).getD mk0
def x4 (o : Orc) : MCfg := (stepL sM o (x3 o)).getD mk0
def x5 (o : Orc) : MCfg := (stepL sM o (x4 o)).getD mk0

def fn0 : Func := sM.funcs[0]!
def b0 : Block := fn0.blocks[0]!
def fr1 : FnFrame := match (x1 Orc.zero).1 with | .exec (.fn fr) _ => fr | _ => default
def stk1 : List CallFrame := match (x1 Orc.zero).1 with | .exec _ st => st | _ => []
def s1 : St := (x1 Orc.zero).2

theorem hfn : sM.funcs[0]? = some fn0 := rfl
theorem x1_zero : x1 Orc.zero = (.exec (.fn fr1) stk1, s1) := by decide +kernel
theorem x1_oM : x1 oM = x1 Orc.zero := by decide +kernel
theorem fr1_at : fr1.fn = 0 ∧ fr1.blk = 0 ∧ fr1.env = #[] ∧ fr1.pc = 0 := by decide +kernel

/-- `main`'s segment (only `f`, `fn` matter to `CurL` and `LibCallOkAt`). -/
def cl0 : GlueF1.SegL := ⟨0, fn0, fun _ => default, 0, s1⟩

theorem cur (o : Orc) (h0 : startCfg sM 0 (pure []) o = some (x0 o))
    (h1 : stepL sM o (x0 o) = some (x1 o)) (hx : x1 o = x1 Orc.zero) :
    CurL sM 0 (pure []) o cl0 0 b0 #[] b0.insts s1 := by
  refine ⟨rfl, fr1, stk1, fr1_at.1, fr1_at.2.1, fr1_at.2.2.1, by rw [fr1_at.2.2.2]; rfl, ?_⟩
  have h := reach_of_stepL (reachL_start h0) h1
  rw [hx, x1_zero] at h
  exact h

theorem cur_zero : CurL sM 0 (pure []) Orc.zero cl0 0 b0 #[] b0.insts s1 :=
  cur Orc.zero (by decide +kernel) (by decide +kernel) rfl

theorem cur_oM : CurL sM 0 (pure []) oM cl0 0 b0 #[] b0.insts s1 :=
  cur oM (by decide +kernel) (by decide +kernel) x1_oM

/-- The `malloc` call and the rest of the block. -/
def cM : Call := match b0.insts with | .call c :: _ => c | _ => default
def rest0 : List Inst := b0.insts.drop 1

theorem b0_insts : b0.insts = .call cM :: rest0 := by rfl
theorem cM_fields : cM.callee = .external 0 ∧ cM.tail = .none ∧ cM.args.length = 1 ∧
    cM.attrs = {} ∧ cM.retAttrs = {} := by decide +kernel
theorem malloc_b : (sM.decls[0]!).builtin? = some .malloc := by decide +kernel

/-! ## The instance at `Orc.zero` -/

/-- **Instance**: `LibCallOkAt` at the reached `malloc` cursor, from `LibOk'`. -/
theorem libCallOkAt_zero : LibCallOkAt sM Orc.zero fn0 #[] b0.insts s1 :=
  LibOkExactReachCurL.libCallOkAt_of_libOk' sM "mallocsmall.ll" Orc.zero 0 (pure []) cl0 0 b0 #[]
    b0.insts s1 libOk'_zero start_sM hfn cur_zero

def ib := okv ((haveI : Who := Who.main; (beginCall {} sM fn0 #[] cM : M _)).run Orc.zero s1)
def tgt : CallTarget := match ib with | some (_, .inl t, _) => t | _ => default
def sb : St := (ib.map (·.2.2)).getD St.init
def lb1 : List Event := (ib.map (·.1)).getD []
theorem ib_eq : ib = some (lb1, .inl tgt, sb) := by decide +kernel
theorem tgt_eq : tgt = ⟨.decl 0, tgt.args, tgt.argTys, tgt.site⟩ := by decide +kernel

theorem hh : (hideIf fn0 #[] (tailB cM.tail)).run Orc.zero sb = .ret [] (.ok (), sb) :=
  LibOkExactReach.hideIf_run_nt (by decide +kernel)

def ira := okv ((haveI : Who := Who.main; (tgt.retAttrs sM : M ParamAttrs)).run Orc.zero sb)
def cra : ParamAttrs := (ira.map (·.2.1)).getD {}
def s2 : St := (ira.map (·.2.2)).getD St.init
def l2 : List Event := (ira.map (·.1)).getD []
theorem ira_eq : ira = some (l2, cra, s2) := by decide +kernel

/-- `malloc`'s environment frame and its one step. -/
def eM : EnvFrame :=
  { decl := 0, args := tgt.args, argTys := tgt.argTys, attrs := (sM.decls[0]!).attrs.meet tgt.site }
def ie := okv ((haveI : Who := Who.main; (envStep {} sM eM : M StepRes)).run Orc.zero s2)
def w3 : Val := match ie with | some (_, .inr (.inl (.ret w)), _) => w | _ => default
def s3 : St := (ie.map (·.2.2)).getD St.init
def l3 : List Event := (ie.map (·.1)).getD []
theorem ie_eq : ie = some (l3, .inr (.inl (.ret w3)), s3) := by decide +kernel

theorem call_eq : (haveI : Who := Who.main; (Module.call {} sM tgt : M Ret)).run Orc.zero s2
    = .ret l3 (.ok (.ret w3), s3) := by
  rw [tgt_eq]; exact LibIOF4.L.call_env_ret sM 0 _ _ _ _ _ _ _ _ _ rfl (eq_of_okv ie_eq)

def ires := okv ((haveI : Who := Who.main; (resumeI fn0 #[] cM cra tgt.args
    (CalleeLate.of sM tgt.args cM.retAttrs.noalias tgt.code) (tailB cM.tail) (cM.copyCharge {}) (.ret w3) : M (Val ⊕ Ret))).run
    Orc.zero s3)
def v4 : Val := match ires with | some (_, .inl v, _) => v | _ => default
def s4 : St := (ires.map (·.2.2)).getD St.init
def l4 : List Event := (ires.map (·.1)).getD []
theorem ires_eq : ires = some (l4, .inl v4, s4) := by decide +kernel

/-- `%p` is the pointer of block 4 at offset 0. -/
theorem v4_eq : v4 = .ptr (.val ⟨4, 0#64, []⟩) := by decide +kernel

/-- **Instance**: the `malloc` call's machine run (`callOut`), the run `walk_step4_lib_pin`'s ok case
reads off `CodeOk4` by `InstsRunCall`. -/
theorem run_malloc : InstsRunL sM fn0 0 Orc.zero #[] s1 [.call cM] (#[].push v4) s4 :=
  .callOut (eq_of_okv ib_eq) hh (eq_of_okv ira_eq) call_eq (eq_of_okv ires_eq) .nil

/-- **Instance**: the successor cursor (`curL_insts`), the `store` with `%p` bound. -/
theorem cur_after : CurL sM 0 (pure []) Orc.zero cl0 0 b0 (#[].push v4) rest0 s4 :=
  curL_insts (isp := [.call cM]) hfn (by have h := cur_zero; rw [b0_insts] at h; exact h) run_malloc

/-- It is the machine's own frame after the call (the call, environment and return steps `x2`–`x4`):
`x5` is the `fn` frame at `pc = 1` with `#[v4]`, at `s4`. -/
theorem x5_eq : ∃ stk, x5 Orc.zero =
    (.exec (.fn { fn := 0, blk := 0, pc := 1, env := #[].push v4 }) stk, s4) :=
  ⟨stk1, by decide +kernel⟩

/-! ## The mutation at `oM` -/

/-- The environment frame `LibCallOkAt` asks `LibStepOk` at, for `malloc(i64 4)`. -/
def eF : EnvFrame :=
  { decl := 0, args := [.int 64 (.val 4#64)], argTys := cM.args.map (·.ty), attrs := (sM.decls[0]!).attrs.meet {} }

/-- **Mutation**: at `oM` (`malloc`'s first `int` answer is the failing `1`), `LibCallOkAt` is false at
the same reached cursor. -/
theorem not_libCallOkAt_oM : ¬ LibCallOkAt sM oM fn0 #[] b0.insts s1 := by
  intro h
  have hi : b0.insts = .call ⟨.external 0, cM.fty, cM.args, {}, {}, .none, {}, cM.cc⟩ :: rest0 := by rfl
  have hz : cM.args.zip [Val.int 64 (.val 4#64)] = [(cM.args[0]!, .int 64 (.val 4#64))] := by rfl
  obtain ⟨st, hst⟩ := h 0 (sM.decls[0]!) cM.fty cM.args .none cM.cc rest0 [.int 64 (.val 4#64)] hi
    (fun h => by cases h) (by rfl) (by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by rfl) (by decide +kernel) (by rfl)
    (by
      intro p hp
      rw [hz, List.mem_singleton] at hp
      subst hp
      exact ⟨by rfl, fun what pend => by rfl⟩)
    [] s1 (hideIf_false _ _ _ _)
  have hF : MallocTickAt.MallocFrame sM eF (sM.decls[0]!) s1 :=
    ⟨rfl, malloc_b, by decide +kernel, rfl, rfl,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨4#64, rfl⟩, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hne := MallocTickAt.libStepOk_malloc hF hst
  have ht : HasTicks.tick s1 .int = 3 := by decide +kernel
  rw [ht] at hne
  exact hne rfl

end Equiv.Whole.RelF4WalkLibPinExamples
