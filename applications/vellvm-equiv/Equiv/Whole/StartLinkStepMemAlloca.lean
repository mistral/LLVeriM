import Equiv.Whole.StartLinkStepEnvMallocArm
import Equiv.Whole.ArgvStrStepKitOpd
import Equiv.Whole.StartLinkGenericArm
import Equiv.Whole.StartLinkAllocaPair
import Equiv.Whole.StartLinkStepMem
import Equiv.Whole.Scope
import Equiv.Sim.Instr
import Equiv.Sim.CodeCall

/-!
# The `alloca` arm (`MemCase QAlloca`)

Proves `StartLinkStepMem.MemCase QAlloca` (StartLinkStepMem.lean:99/119). No premise is added:
`QAlloca` carries `AllocaRoom` and `frames ≠ []`, and the rest
comes from `MemCase`'s own premises (`Hyp`, `PairEB`, `Rel`).

`fnStep` at `.alloca` is `allocaStep` (FVM Step.lean:900), split as `allocaCount >>= allocaRest`
(`allocaStep_eq`):

* **The count** (`rr_allocaCount`): the F4 operand read renamed (`rr_opdEval`, `opdG` from
  `Func.wf`: `opdG_alloca`), `asInt` (`rr_asInt`) and `getDefined`: the same `BitVec` on both
  sides. It reads no memory and keeps the state (`memFree_allocaCount`, via `opdPlain_of_opdL4`), so
  its unlinked run is the one `AllocaRoom` speaks of, at the step's own state.
* **The rest** (`rrAt_allocaRest`): the `maxAlloc` check (the same size on both sides), one
  internal draw on each side (nothing relates `cU` and `cL`; `StRen` after the draws,
  `stRen_bumpI`), the stack charge at budget `none` (the start link's `SemCfg` is `{}`,
  `charge_none_eq`, `MemRen.charge_ren`) and the placement (`MemRen.alloca_pair`,
  StartLinkAllocaPair):
  `hT`/`hA` from `AllocaRoom`, `hnext` from `SizeGeU` (`hnext_of_size`),
  `hfr` from `QAlloca`, the linked room from `ExtraBound` (`extraBound_hE`). The pointers are
  related by `renPtr`, so the pushed values are related by `renVal`.

`memCase_alloca` puts them together through `StartLinkRelCtlArms.stepSim_of_RRAt`. Axioms: the
standard three.
-/

open LLVM2Lean LLVM2Lean.IR FVM FVM.SemM
open Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel
open Equiv.Whole.ArgvStrEq (ConstPlain OpdPlain MemFree)
namespace Equiv.Whole.StartLinkAllocaArm
set_option autoImplicit false

/-! ## The count reads no memory -/

mutual
/-- An F4 constant is plain (`ConstPlain`: its value reads no memory). -/
theorem constPlain_of_constL4 : (cst : Const) → Equiv.Corr.constL4 cst = true → ConstPlain cst
  | .int .., _ => .int _ _
  | .null _, _ => .null _
  | .global .., _ => .global _ _
  | .undef _, _ => .undef _
  | .poison _, _ => .poison _
  | .zero _, _ => .zero _
  | .vec _ cs, h => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    exact .vec _ _ (constPlainL_of_constL4L cs h.2)
  | .arr _ cs, h => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    exact .arr _ _ (constPlainL_of_constL4L cs h.2)
  | .struct false cs, h => by
    simp only [Equiv.Corr.constL4] at h
    exact .struct _ _ (constPlainL_of_constL4L cs h)
  | .struct true _, h | .func _, h | .extern _, h | .blockaddr .., h | .bin .., h | .cast .., h
  | .gep .., h => by simp [Equiv.Corr.constL4] at h
/-- The list form of `constPlain_of_constL4`. -/
theorem constPlainL_of_constL4L : (cs : List Const) → Equiv.Corr.constL4L cs = true →
    ∀ c ∈ cs, ConstPlain c
  | [], _ => by simp
  | c :: cs, h => by
    simp only [Equiv.Corr.constL4L, Bool.and_eq_true] at h
    intro c' hc'
    rcases List.mem_cons.mp hc' with e | hc'
    · exact e ▸ constPlain_of_constL4 c h.1
    · exact constPlainL_of_constL4L cs h.2 c' hc'
end

/-- An F4 operand is plain. -/
theorem opdPlain_of_opdL4 : (a : Opd) → Equiv.Corr.opdL4 a = true → OpdPlain a
  | .loc l, _ => .inl ⟨l, rfl⟩
  | .const cst, h => .inr ⟨cst, rfl, constPlain_of_constL4 cst h⟩

/-- `getDefined` reads no state. -/
theorem memFree_getDefined {w : Nat} (why : String) (x : PVal w) :
    MemFree (PVal.getDefined why x : M (BitVec w)) := by
  cases x with
  | val x => exact MemFree.pure _
  | poison => exact MemFree.throw _

/-- **The `alloca` count keeps the state and reads no memory.** -/
theorem memFree_allocaCount (ρ : Env) (cw : Nat) {count : Opd} (h : OpdPlain count) :
    MemFree (StartLinkStepMem.allocaCount ρ cw count) := by
  letI : Who := Who.main
  unfold StartLinkStepMem.allocaCount
  exact (MemFree.opdEval ρ h).bind fun v =>
    (MemFree.asInt cw v).bind fun x => memFree_getDefined _ x

section
variable [Who]

/-- `allocaStep`'s part after the count. -/
def allocaRest (st sd : Bool) (t : Ty) (al : Nat) {cw : Nat} (n : BitVec cw) : M Val := do
  let size := n.toNat * t.allocSize
  if Mem.maxAlloc ≤ size then ub "alloca of 2^63 bytes or more"
  let c ← chooseInt
  stackWrite (Stack.charge ({} : SemCfg).budget (({} : SemCfg).cost.alloca st size))
  let p ← LHeap.access ‹Who› (.alloca size (alignOr t al) sd c)
  return .ptr (.val p)

end

/-- `allocaStep` at the start link's `SemCfg` is the count, then `allocaRest`. -/
theorem allocaStep_eq (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat) (count : Opd) (al : Nat) :
    (letI : Who := Who.main; (allocaStep {} ρ st sd t cw count al : M Val)) =
      StartLinkStepMem.allocaCount ρ cw count >>=
        (letI : Who := Who.main; allocaRest st sd t al) := by
  simp only [allocaStep, StartLinkStepMem.allocaCount, bind_assoc]
  rfl


section Kit
variable {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- **`bind` past a pinned, event-free, successful step on both sides.** -/
theorem RRAt.bind_run {α β γ ε : Type} {Rw : γ → ε → Prop} {x : M α} {y : M β}
    {f : α → M γ} {g : β → M ε} {Z Z' : List (BlockId × Nat)} {sU sL tU tL : St}
    {a : α} {b : β}
    (hx : x.run oU sU = .ret [] (.ok a, tU)) (hy : y.run oL sL = .ret [] (.ok b, tL))
    (h : RRAt I c k δ startFn oU oL Rw (f a) (g b) Z' tU tL) :
    RRAt I c k δ startFn oU oL Rw (x >>= f) (y >>= g) Z sU sL :=
  ⟨fun l r t hr => by
    rw [run_bind_ok hy, T.prepend_nil]
    exact h.1 l r t (by rw [run_bind_ok hx, T.prepend_nil] at hr; exact hr),
   fun d hd => by
    rw [run_bind_ok hy, T.prepend_nil]
    exact h.2 d (by rw [run_bind_ok hx, T.prepend_nil] at hd; exact hd)⟩

/-- **`bind` past a pinned, event-free failing step on both sides (the same outcome).** -/
theorem RRAt.bind_run_error {α β γ ε : Type} {Rw : γ → ε → Prop} {x : M α} {y : M β}
    {f : α → M γ} {g : β → M ε} {Z : List (BlockId × Nat)} {sU sL : St} {e : Outcome}
    (hx : x.run oU sU = .ret [] (.error e, sU)) (hy : y.run oL sL = .ret [] (.error e, sL))
    (hs : StRen c k δ Z startFn sU sL) (hI : I Z sU sL) :
    RRAt I c k δ startFn oU oL Rw (x >>= f) (y >>= g) Z sU sL :=
  RRAt.congr (x := (throw e : M γ)) (y := (throw e : M ε))
    (by rw [run_bind_error hx, run_throw]) (by rw [run_bind_error hy, run_throw])
    (RRAt.throw e hs hI)

end Kit

/-- `StRen` after one internal draw on each side. -/
theorem stRen_bumpI {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)} {sf : FnId}
    {sU sL : St} (hS : StRen c k δ Z sf sU sL) :
    StRen c k δ Z sf (HasTicks.bump sU .int) (HasTicks.bump sL .int) :=
  { hS with
    tickI := by
      have := hS.tickI
      simp [HasTicks.bump, Ticks.bump] at this ⊢
      omega
    tickE := by simpa [HasTicks.bump, Ticks.bump] using hS.tickE }

section Rest
variable [Who] {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- **The part of `allocaStep` after the count, under the room** (the `alloca` pair
`MemRen.charge_alloca_pair` at the start link's budget `none`). -/
theorem rrAt_allocaRest (st sd : Bool) (t : Ty) (al : Nat) {cw : Nat} (n : BitVec cw)
    {Z : List (BlockId × Nat)} {sU sL : St} (hs : StRen c k δ Z startFn sU sL)
    (hE : exBytes sL.mem (extrasList c) ≤ 2 ^ 20) (hfr : sU.mem.frames ≠ [])
    (hnext : c.ren (sU.mem.blocks.size + 1) = sL.mem.blocks.size + 1)
    (hT : Equiv.Ops.PlaceOk.liveBytes sU.mem + n.toNat * t.allocSize ≤ Equiv.Ops.PlaceOk.B)
    (hA : alignOr t al ≤ Equiv.Ops.PlaceOk.B) :
    RRAt SInv.top c k δ startFn oU oL (fun v v' => v' = renVal c.ren v)
      (allocaRest st sd t al n) (allocaRest st sd t al n) Z sU sL := by
  unfold allocaRest
  by_cases hm : Mem.maxAlloc ≤ n.toNat * t.allocSize
  · simp only [hm, ite_true]
    exact RRAt.bind (Rv := fun (_ : Unit) (_ : Unit) => False) (RRAt.throw _ hs trivial)
      fun _ _ _ _ _ h _ _ => h.elim
  · simp only [hm, ite_false]
    refine RRAt.bind_run (Z' := Z) (run_choose _ _ _) (run_choose _ _ _) ?_
    rw [stackWrite_charge]
    simp only [access_mem, memAccess_alloca]
    have hs1 := stRen_bumpI (c := c) hs
    have hmU : (HasTicks.bump sU ChoiceKind.int).mem = sU.mem := rfl
    have hmL : (HasTicks.bump sL ChoiceKind.int).mem = sL.mem := rfl
    generalize HasTicks.bump sU ChoiceKind.int = tU at hs1 hmU
    generalize HasTicks.bump sL ChoiceKind.int = tL at hs1 hmL
    generalize oU.get ChoiceKind.int _ = cU
    generalize oL.get ChoiceKind.int _ = cL
    generalize FrameCost.ir.alloca st (n.toNat * t.allocSize) = q
    have hc := hs1.mem.charge_ren q
    rw [charge_none_eq, charge_none_eq] at hc
    refine RRAt.bind_run (Z' := Z) (by rw [run_memWrite, charge_none_eq])
      (by rw [run_memWrite, charge_none_eq]) ?_
    have hs2 := StRen.setMem hs1 hc (fun x hx => hx)
    refine RRAt.bind (Rv := fun pU pL => pL = renPtr c.ren pU) ?_ fun pU pL Z' _ _ hp hs' _ =>
      RRAt.pure (by subst hp; simp [renPPtr]) hs' trivial
    refine RRAt.liftMem ?_ hs2 trivial
    have hpair := MemRen.alloca_pair hc (extrasList c) (hex_extrasList c)
      (by rw [← hmL] at hE; exact hE) (n.toNat * t.allocSize) (alignOr t al) sd cU cL
      (by rw [← hmU] at hfr; exact hfr) (by rw [← hmU, ← hmL] at hnext; exact hnext)
      (by rw [← hmU] at hT; exact hT) hA
    simp only [St.mem_setMem]
    revert hpair
    cases Mem.alloca _ _ _ _ _ <;> cases Mem.alloca _ _ _ _ _ <;> simp only [ExRel] <;> intro hpair
    all_goals first | exact hpair | exact hpair.elim | skip
    exact ⟨hpair.1, Z, StRen.setMem hs2 hpair.2.2 (fun x hx => hx), trivial⟩
end Rest

section Count
variable {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- **The count reads the same on both sides** (the F4 operand renamed, `asInt`, `getDefined`). -/
theorem rr_allocaCount (ρ : Env) (cw : Nat) {count : Opd} (h4 : Equiv.Corr.opdL4 count = true)
    (hG : opdG c.g count = true) :
    RR I c k δ startFn oU oL (fun x y => y = x)
      (StartLinkStepMem.allocaCount ρ cw count)
      (StartLinkStepMem.allocaCount (ρ.map (renVal c.ren)) cw count) := by
  letI : Who := Who.main
  unfold StartLinkStepMem.allocaCount
  refine RR.bind (rr_opdEval rfl count h4 hG) fun v v' hv => ?_
  subst hv
  refine RR.bind (StartLinkRelCtlStep.rr_asInt cw v) fun x y hxy => ?_
  subst hxy
  cases y with
  | val x => exact RR.pure rfl
  | poison => exact RR.throw _
end Count

/-! ## Static facts -/

/-- A well-formed function's instruction is well formed in some context (as
`ArgvStrEq.inst_wf_at`, without its module's imports). -/
theorem inst_wf_at {m : Module} {fn : Func} (hW : Func.wf m fn = .ok ()) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {i : Inst} (hi : b.insts[pc]? = some i) :
    ∃ Γ, LLVM2Lean.IR.Inst.wf m Γ i = .ok () := by
  have hw0 := (LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)).insts
  obtain ⟨isp, isr, hins⟩ := List.append_of_mem (List.mem_of_getElem? hi)
  rw [hins] at hw0
  exact ⟨_, (Equiv.Sim.Instr.wfList_cons (m := m) (Equiv.Sim.CodeCall.wfList_append hw0).2).1⟩

/-- **The count operand of an `alloca` of `m` names only `m`'s globals** (`opdG`, from
`Func.wf`). -/
theorem opdG_alloca {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m)
    {g : FnId} {fn : Func} (hg : m.funcs[g]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) {pc : Nat} {t : Ty} {cw : Nat} {count : Opd} {al : Nat}
    {sd : Bool} (hi : b.insts[pc]? = some (.alloca t cw count al sd)) :
    opdG m.globals.size count = true := by
  obtain ⟨ws, hCW⟩ := hc.1
  obtain ⟨-, -, -, -, -, hW⟩ := Equiv.Whole.Scope.of_corrWith hCW hg
  obtain ⟨Γ, hw⟩ := inst_wf_at hW hb hi
  have hck := (Equiv.Sim.Instr.Inst.wf_ok hw).1 (count, .int cw) (by simp [Inst.opdTys])
  cases count with
  | loc _ => simp [opdG]
  | const cst =>
    simp only [LLVM2Lean.IR.Opd.check, FVM.FrontendKit.req] at hck
    have hwf : cst.wf m = true := by
      cases hq : cst.wf m
      · simp [hq] at hck
      · rfl
    exact constG_of_wf m cst hwf

/-- `fnStep` at an `alloca`: `allocaStep`, then the next instruction with the pointer pushed. -/
theorem fnStep_alloca {m : Module} {fr : FnFrame} {fn : Func} {b : Block} {t : Ty} {cw : Nat}
    {count : Opd} {al : Nat} {sd : Bool}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some (.alloca t cw count al sd)) :
    (letI : Who := Who.main; (fnStep {} m fr : M StepRes)) =
      (fun v => .inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v })) <$>
        (letI : Who := Who.main
         (allocaStep {} fr.env (allocaStatic fr.blk count) sd t cw count al : M Val)) := by
  simp [fnStep, func?_of hf, block?_of hb, hi]

/-! ## The arm -/

open StartLinkStepMem in
/-- **`MemCase QAlloca`**: the `alloca` arm (option (4), address-free `MemRen`). -/
theorem memCase_alloca : MemCase QAlloca := by
  intro p m lm file f args o h hAc δ Z sf xU xL fr st fn b i hP _hIn hx hfn hb hi hl4 hQ _hO hR
  obtain ⟨t, cw, count, al, sd, rfl, hRoom, hfr⟩ := hQ
  have hl4' := hl4
  simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hl4'
  have h4 : Equiv.Corr.opdL4 count = true := hl4'.1.2
  have hext : StartLinkWf.Ext m lm := ext_of_F4 h.inF4 h.corr h.link
  have hG : opdG (Cut.ofLink m lm).g count = true := opdG_alloca h.corr hfn hb hi
  have hpl := opdPlain_of_opdL4 count h4
  have hEnv : StartLinkStepEnv.Hyp p m lm file f args o :=
    { inF4 := h.inF4, sp := h.sp, corr := h.corr, run := h.run, fileOk := h.fileOk, gep := h.gep,
      refusal := h.refusal, link := h.link, start := h.start, lib := h.lib }
  have hsz : (Cut.ofLink m lm).initU ≤ xU.2.mem.blocks.size :=
    StartLinkSizeGeU.sizeGeU hEnv _ hP.1.1
  have hE := extraBound_hE hP.2
  obtain ⟨xUc, sU⟩ := xU
  obtain ⟨xLc, sL⟩ := xL
  obtain ⟨hst, hcfg⟩ := hR
  change xUc = _ at hx
  subst hx
  cases xLc with
  | exec frL stL =>
    obtain ⟨rfl, hstk⟩ := hcfg
    refine StartLinkRelCtlArms.stepSim_of_RRAt (I := SInv.top) (Z := Z) hstk ?_
    rw [fnStep_alloca hfn hb hi, fnStep_alloca (fr := renFnFrame _ fr) (hext.f _ _ hfn) hb hi]
    refine StartLinkGenericArm.RRAt.map (Rv := fun v v' => v' = renVal (Cut.ofLink m lm).ren v)
      ?_ fun v v' hv => ?_
    · rw [allocaStep_eq, allocaStep_eq]
      obtain ⟨r, e1, -⟩ := memFree_allocaCount fr.env cw hpl (oU m lm file o) sU
      obtain ⟨r', e2, -⟩ :=
        memFree_allocaCount (fr.env.map (renVal (Cut.ofLink m lm).ren)) cw hpl
        (oL m lm file o) sL
      obtain ⟨Z1, r1, t1, e3, hR1, -, -⟩ :=
        (rr_allocaCount (I := SInv.top) (k := Off.ofLink m lm file) (δ := δ)
          (startFn := Start.startFn lm) (oU := oU m lm file o) (oL := oL m lm file o)
          fr.env cw h4 hG Z sU sL hst trivial).1 [] r sU e1
      change RRAt _ _ _ _ _ _ _ _ _
        (StartLinkStepMem.allocaCount (fr.env.map (renVal (Cut.ofLink m lm).ren)) cw count >>= _)
        Z sU sL
      rw [e2] at e3
      cases e3
      cases r with
      | error e =>
        cases r' with
        | error e' =>
          cases hR1
          exact RRAt.bind_run_error e1 e2 hst trivial
        | ok _ => exact hR1.elim
      | ok n =>
        cases r' with
        | error _ => exact hR1.elim
        | ok n' =>
          cases hR1
          obtain ⟨hT, hA⟩ := hRoom [] n sU e1
          letI : Who := Who.main
          exact RRAt.bind_run e1 e2 (rrAt_allocaRest _ _ _ _ n hst hE hfr
            (StartLinkStepEnvMalloc.hnext_of_size hst.mem hsz) hT hA)
    · subst hv
      simp [StartLinkRelCtlArms.SR, renCallFrame, renFnFrame, Array.map_push]
  | call _ _ => exact hcfg.elim
  | ret _ _ => exact hcfg.elim

end Equiv.Whole.StartLinkAllocaArm
