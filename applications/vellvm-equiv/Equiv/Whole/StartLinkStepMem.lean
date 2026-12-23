import Equiv.Whole.StartLinkStepKit
import Equiv.Whole.UBFreeOracleIndepAFnStep
import Equiv.Whole.StartLinkLoadStorePair
import Equiv.Whole.StartLinkStepMemDefs
import Equiv.Whole.StartLinkStepMemProps
import Equiv.Whole.StartLinkFramesU
import Equiv.Whole.StartLinkExtraReach

/-!
# `stepSim_stmt .mem`, the memory steps of R

The statement `stepSim_stmt .mem` is taken verbatim; this
file does not change it. A `.mem` configuration runs a defined function's frame at an instruction of
class `.mem` (`instCls`, StartLinkRel.lean:287): `alloca`, `load`, `store`, `cmpxchg`, `atomicrmw`,
`fence`, or a call of an intrinsic. In F4 (`Equiv.Corr.instL4`, FragmentF4.lean:643, and `callL4`,
:628) only these remain:

| case | `fnStep` arm | arm `Prop` |
|---|---|---|
| `alloca` | `allocaStep` (Step.lean:900) | `MemCase QAlloca` |
| `load` | generic: `checkInstEffect`, `Inst.exec` | `MemCase QLoad` |
| `store` | generic | `MemCase QStore` |
| `memcpy`/`memmove`/`memset` | `beginCall`'s intrinsic arm | `MemCase QIntr` |

`cmpxchg`, `atomicrmw`, `fence` and the other intrinsics are not F4 (`instL4 … = false`), so the case
split (`stepSimMemAt_of_cases`) discharges them.

## The named premises (internal; none is a headline premise)

* **`ExtraBound m lm xL`** (StartLinkExtra.lean:84): in the pair predicate (`PairEB`), removed by
  `extraBound_reach` (`stepSimMem_inst`), as in `StartLinkStepEnv`.
* **`GlueF3.ArgcFileOk m file`**: `startLink_stmt`'s premise (h) (StartLink.lean:181), threaded to
  `MemCase` and `byteReadReach_stmt` as `StepEnv`/`FreeOff0U_stmt` do (the read-site lemmas go
  through `UBFreeF4.Setting`, whose fifth conjunct it is). Not a
  new premise.
* **`RoomU`** (C2, form (a)): at every reachable unlinked `alloca`, the unlinked
  live bytes plus the requested size are at most `PlaceOk.B` and the alignment is at most `B`
  (`AllocaRoom`). It feeds `MemRen.alloca_ne_oom_L` (StartLinkMemOom.lean:187). The transfer
  discharges it at `o'` from `MemBound4`/`AllocaBound` and `LiveBound.liveBytes_le`. It is never a
  premise of `startLink`/`e1okLinked`.
* **`FramesU`**: a reachable unlinked function frame has a memory frame (from the run's frame
  count). Internal, as `RoomU`.

## Status

Skeleton: the arm `Prop`s, the case split and the `ExtraBound` bridge are proved; the arms are the
`MemCase …` premises. The statement of `MemCase QAlloca` is fixed and proved. `QLoad`,
`QStore` and `QIntr` may still gain arm premises (`PNotDead`, `saInert`). No
`sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
open Equiv.Whole.StartLink (withStart startOf)

namespace Equiv.Whole.StartLinkStepMem
open Equiv.Whole.StartLinkRel
set_option autoImplicit false

/-! ## The premises (`Hyp`, `oU`/`oL`, `FramesU`: StartLinkStepMemDefs; `PairEB`, `accessFreeL_stmt`,
`byteReadReach_stmt`, `RdLoad`: StartLinkStepMemProps) -/

/-- **`StepSim .mem` at one instance, with `ExtraBound`**: the core this file proves. -/
def StepSimMemAt (m lm : Module) (file : String) (f : FnId) (args : M (List Val)) (o : Orc) : Prop :=
  StepSim m lm (oU m lm file o) (oL m lm file o)
    (Cut.ofLink m lm) (Off.ofLink m lm file) (Start.startFn lm) (PairEB m lm file f args o) .mem

/-! ## The room premise (C2, form (a)) -/

/-- The element count an `alloca`'s step reads (`allocaStep`'s first line, Step.lean:902). -/
def allocaCount (ρ : Env) (cw : Nat) (count : Opd) : M (BitVec cw) :=
  haveI : Who := Who.main
  do PVal.getDefined "alloca: poison element count" (← (← count.eval ρ).asInt cw)

/-- **The room of one `alloca`** in the unlinked state `s` at the oracle `oU`: whenever the count
reads `n`, the live bytes plus the requested size `n · allocSize t` are at most `PlaceOk.B`, and the
alignment `Mem.alloca` is called with (`alignOr t al`) is at most `B`
(`MemRen.alloca_ne_oom_L`'s `hT`/`hA`, StartLinkMemOom.lean:187). -/
def AllocaRoom (oU : Orc) (s : St) (ρ : Env) (t : Ty) (cw : Nat) (count : Opd) (al : Nat) : Prop :=
  ∀ (l : List Event) (n : BitVec cw) (s1 : St),
    (allocaCount ρ cw count).run oU s = .ret l (.ok n, s1) →
    Equiv.Ops.PlaceOk.liveBytes s.mem + n.toNat * t.allocSize ≤ Equiv.Ops.PlaceOk.B ∧
      IR.alignOr t al ≤ Equiv.Ops.PlaceOk.B

/-- **`RoomU`**: the room at every reachable unlinked `alloca` of `main`'s run at `o`. An
internal premise of the `.mem` arm: the transfer discharges it (module docstring). -/
def RoomU (m lm : Module) (file : String) (f : FnId) (args : M (List Val)) (o : Orc) : Prop :=
  ∀ (xU : MCfg) (fr : FnFrame) (st : List CallFrame) (fn : Func) (b : Block) (t : Ty) (cw : Nat)
    (count : Opd) (al : Nat) (sd : Bool),
    ReachL m f args (oU m lm file o) xU → xU.1 = .exec (.fn fr) st →
    m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b →
    b.insts[fr.pc]? = some (.alloca t cw count al sd) →
    AllocaRoom (oU m lm file o) xU.2 fr.env t cw count al

/-! ## The cases -/

/-- **One case of a memory step**: `StepSim`'s conclusion at an unlinked configuration running the
function frame `fr` at the instruction `i` of `fn`'s block `b`, with `Q`. `Q` sees the oracle and the
configuration, so an arm premise about the step (the room) is a conjunct of `Q`. -/
def MemCase (Q : Orc → MCfg → FnFrame → Inst → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId) (args : M (List Val))
    (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
  ∀ (δ : Nat) (Z : List (BlockId × Nat)) (sf : FnFrame) (xU xL : MCfg)
    (fr : FnFrame) (st : List CallFrame) (fn : Func) (b : Block) (i : Inst),
    PairEB m lm file f args o xU xL → InMain xU → xU.1 = .exec (.fn fr) st →
    m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some i →
    Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) i = true →
    Q (oU m lm file o) xU fr i →
    OrcRel (Off.ofLink m lm file) (oU m lm file o) (oL m lm file o) →
    Rel (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z (Start.startFn lm) sf xU xL →
    (∀ l yU, machineT {} m (oU m lm file o) xU = .ret l (.inl yU) →
      ∃ Z' yL, machineT {} lm (oL m lm file o) xL = .ret l (.inl yL) ∧
        Rel (Cut.ofLink m lm) (Off.ofLink m lm file) δ Z' (Start.startFn lm) sf yU yL) ∧
    (∀ l r, machineT {} m (oU m lm file o) xU = .ret l (.inr r) →
      ∃ r', machineT {} lm (oL m lm file o) xL = .ret l (.inr r') ∧
        r'.1 = r.1.map (renRet (Cut.ofLink m lm).ren)) ∧
    (∀ d, machineT {} m (oU m lm file o) xU = .div d → machineT {} lm (oL m lm file o) xL = .div d)

/-- **The `alloca` arm**: an `alloca` with its room and a memory frame. -/
def QAlloca (oU : Orc) (xU : MCfg) (fr : FnFrame) (i : Inst) : Prop :=
  ∃ t cw count al sd, i = .alloca t cw count al sd ∧ AllocaRoom oU xU.2 fr.env t cw count al ∧
    xU.2.mem.frames ≠ []

/-- A `load`. -/
def QLoad (_ : Orc) (_ : MCfg) (_ : FnFrame) (i : Inst) : Prop :=
  ∃ t q al vol md atm sp, i = .load t q al vol md atm sp

/-- A `store`. -/
def QStore (_ : Orc) (_ : MCfg) (_ : FnFrame) (i : Inst) : Prop :=
  ∃ t v q al vol atm sp, i = .store t v q al vol atm sp

/-- A call of `memcpy`, `memmove` or `memset`. -/
def QIntr (_ : Orc) (_ : MCfg) (_ : FnFrame) (i : Inst) : Prop :=
  ∃ c x, i = .call c ∧ c.callee = .intrinsic x ∧ (x = .memcpy ∨ x = .memmove ∨ x = .memset)

/-- A configuration of class `.mem` runs a function frame at an instruction of class `.mem`. -/
theorem exec_fn_of_clsOf_mem {m : Module} {x : MCfg} (h : clsOf m x = .mem) :
    ∃ fr st fn b i, x.1 = .exec (.fn fr) st ∧ m.funcs[fr.fn]? = some fn ∧
      fn.blocks[fr.blk]? = some b ∧ b.insts[fr.pc]? = some i ∧ instCls i = .mem := by
  obtain ⟨mc, s⟩ := x
  cases mc with
  | call c st => simp [clsOf] at h
  | ret r st => simp [clsOf] at h
  | exec fr st =>
    cases fr with
    | env e => simp [clsOf] at h
    | fn fr =>
      simp only [clsOf] at h
      split at h
      · rename_i fn hfn
        split at h
        · rename_i b hb
          split at h
          · rename_i i hi
            exact ⟨fr, st, fn, b, i, rfl, hfn, hb, hi, h⟩
          · cases h
        · cases h
      · cases h

/-- **The case split**: the four arms give `StepSimMemAt`; the room comes from `RoomU`. -/
theorem stepSimMemAt_of_cases (hA : MemCase QAlloca) (hL : MemCase QLoad) (hS : MemCase QStore)
    (hI : MemCase QIntr)
    {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId} {args : M (List Val)}
    {o : Orc} (h : Hyp p m lm file f args o) (hAc : GlueF3.ArgcFileOk m file)
    (hR : RoomU m lm file f args o) (hF : FramesU m lm file f args o) :
    StepSimMemAt m lm file f args o := by
  intro δ Z sf xU xL hP hIn hcls hO hRel
  obtain ⟨fr, st, fn, b, i, hx, hfn, hb, hi, hc⟩ := exec_fn_of_clsOf_mem hcls
  have hm : Equiv.Corr.InF4L m :=
    Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p h.inF4) h.inF4 h.sp h.corr
  have hbl := (UBFreeOracleIndepAFnStep.blockL4_of hm (Array.mem_of_getElem? hfn)
    (Array.mem_of_getElem? hb)).1
  have hl4 : Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) i = true :=
    List.all_eq_true.mp hbl i (List.mem_of_getElem? hi)
  cases i with
  | alloca t cw count al sd =>
    exact hA p m lm file f args o h hAc δ Z sf xU xL fr st fn b _ hP hIn hx hfn hb hi hl4
      ⟨t, cw, count, al, sd, rfl, hR xU fr st fn b t cw count al sd hP.1.1 hx hfn hb hi,
        hF xU fr st hP.1.1 hx⟩ hO hRel
  | load t q al vol md atm sp =>
    exact hL p m lm file f args o h hAc δ Z sf xU xL fr st fn b _ hP hIn hx hfn hb hi hl4
      ⟨t, q, al, vol, md, atm, sp, rfl⟩ hO hRel
  | store t v q al vol atm sp =>
    exact hS p m lm file f args o h hAc δ Z sf xU xL fr st fn b _ hP hIn hx hfn hb hi hl4
      ⟨t, v, q, al, vol, atm, sp, rfl⟩ hO hRel
  | call c =>
    obtain ⟨callee, fty, cargs⟩ := c
    cases callee with
    | intrinsic x =>
      have hx4 := hl4
      simp only [Equiv.Corr.instL4, Equiv.Corr.callL4, Bool.and_eq_true] at hx4
      have hk := hx4.1.1.1.1.1.1.1.1.1.1
      refine hI p m lm file f args o h hAc δ Z sf xU xL fr st fn b _ hP hIn hx hfn hb hi hl4
        ⟨_, x, rfl, rfl, ?_⟩ hO hRel
      cases x <;> simp_all
    | _ => simp [instCls] at hc
  | _ =>
    first
      | (simp [Equiv.Corr.instL4] at hl4; done)
      | (simp [instCls] at hc; done)

/-! ## Removing `ExtraBound` -/

/-- **The `.mem` step simulation at one instance** (the assembly's form). -/
theorem stepSimMem_inst (hI : extraBound_init_stmt) (hS : ∀ cls, extraBound_step_stmt cls)
    {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId} {args : M (List Val)}
    {o : Orc} (h : Hyp p m lm file f args o) (hAt : StepSimMemAt m lm file f args o) :
    StepSim m lm o (withStart (startOf m lm file) o) (Cut.ofLink m lm) (Off.ofLink m lm file)
      (Start.startFn lm) (ReachPair m lm f args o (withStart (startOf m lm file) o)) .mem := by
  intro δ Z sf xU xL hP hIn hcls hO hR
  exact hAt δ Z sf xU xL
    ⟨hP, extraBound_reach hI hS h.inF4 h.sp h.corr h.run h.fileOk h.gep h.refusal h.link h.start
      h.lib hP.2⟩ hIn hcls hO hR

/-- **The instance form from the cases** (the arms still open are the `MemCase` premises; `RoomU`
is the assembly's). -/
theorem stepSimMem_inst_of_cases (hI : extraBound_init_stmt) (hS : ∀ cls, extraBound_step_stmt cls)
    (hA : MemCase QAlloca) (hL : MemCase QLoad) (hSt : MemCase QStore)
    (hIn : MemCase QIntr)
    {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId} {args : M (List Val)}
    {o : Orc} (h : Hyp p m lm file f args o) (hAc : GlueF3.ArgcFileOk m file)
    (hR : RoomU m lm file f args o) (hF : FramesU m lm file f args o) :
    StepSim m lm o (withStart (startOf m lm file) o) (Cut.ofLink m lm) (Off.ofLink m lm file)
      (Start.startFn lm) (ReachPair m lm f args o (withStart (startOf m lm file) o)) .mem :=
  stepSimMem_inst hI hS h (stepSimMemAt_of_cases hA hL hSt hIn h hAc hR hF)

/-- **`stepSim_stmt .mem` from the cases**, class level (as `StartLinkStepEnv.stepSim_env_of_cases`):
`stepSim_stmt` carries `GlueF3.ArgcFileOk m file` (start-link premise (h)), which `MemCase`
and `FramesU`'s discharge (`StartLinkFramesU.framesU_of_hyp`) take. The `ExtraBound` statements are
discharged inside (`StartLinkRel.ExtraReach.extraBound_init`/`extraBound_step`), so the
open `.mem` inputs are exactly the four `MemCase` arms and `RoomU`, the latter in its discharge form
(under `Hyp` and (h), as `reachL_lockPair_stmt`'s route gives it). -/
theorem stepSim_mem_of_cases
    (hA : MemCase QAlloca) (hL : MemCase QLoad) (hSt : MemCase QStore) (hIn : MemCase QIntr)
    (hR : ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
      (args : M (List Val)) (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
      RoomU m lm file f args o) :
    stepSim_stmt .mem := by
  intro p m lm file f args o h1 h2 h3 h4 h5 h6 hAc h7 h8 h9 h10
  have h : Hyp p m lm file f args o := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact stepSimMem_inst_of_cases ExtraReach.extraBound_init ExtraReach.extraBound_step hA hL hSt
    hIn h hAc (hR p m lm file f args o h hAc) (StartLinkFramesU.framesU_of_hyp h hAc)

end Equiv.Whole.StartLinkStepMem
