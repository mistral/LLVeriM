import Equiv.Whole.RelF6Lock
import Equiv.Sim.InstrF5MemExamples

/-!
# F6's code step (`RelF6Lock.WalkStep6`) from its instruction classes

`walk_step6` proves `RelF6Lock.WalkStep6`, the code step of F6's block lock
(`RelF6Lock.blockLockF6_of_steps`), from six **named hypotheses**, one per class of head
instruction. Each is `WalkStep6` itself restricted to its class (`WalkStep6On`), so that the
per-instruction cases are proved at the interface the lock consumes:

| hypothesis    | heads (`cls6`, `libIntr?`)                                         | F5 original                      |
|---------------|--------------------------------------------------------------------|----------------------------------|
| `OpStep6`     | `INSTR_Op`, other than the address operations below (incl. GEP)   | `walk_step5_instr_gen`, op arm   |
| `PtrOpStep6`  | `CONV_Impure` (`ptrtoint`/`inttoptr`/`ptrtoaddr`/`addrspacecast`), `icmp` at `ptr` | (`InstrF6Ptr`) |
| `AllocaStep6` | `INSTR_Alloca`                                                     | `walk_step5_instr_gen`, alloca   |
| `LoadStep6`   | `INSTR_Load`                                                       | `walk_step5_instr_gen`, load     |
| `StoreStep6`  | `INSTR_Store`                                                      | `walk_step5_instr_gen`, store    |
| `IntrStep6`   | a call of any Vellvm intrinsic (`libIntr? i = some n`; at F6 `malloc`, `free`, `llvm.mem*`) | `walk_step5_lib'` |

`IntrStep6` splits further (`intrStep6_of_split`) into `MemIntrStep6` (`llvm.memcpy`/`memmove`/
`memset`, `memIntrName6`) and `OtherIntrStep6` (`malloc`, `free`, the rest).

The classes cover every head that `WalkStep6` can meet. A head of `WalkStep6` is not a user call
(`isUCall i = false`), so a call head is an intrinsic call (`IntrStep6`). `Mid6`'s `CodeRel` relates
the head, and `Corr.InstRel` has no `comment`, `fence`, `cmpxchg`, `atomicrmw`, `va_arg` or
`landingpad` case, so those heads do not occur (`head_instRel6`). No fragment premise is needed for
the dispatch; the class hypotheses are where `InF6` enters.

**Named hypotheses.** The six are `Prop` definitions, not axioms or `sorry`s. `walk_step6` takes
them as premises. `walkStep6On_true` shows that `WalkStep6On` adds
nothing but the class premise: at the trivial class it is `WalkStep6`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Bridge (MemMap)
open Equiv.Corr (CorrWith FnWit VDef VBlock)
open Equiv.Whole.RunHypF3 (VPos SegAt)
open Equiv.Whole.RelF1 (HeadF1)
open Equiv.Whole.RelF6 (MemF6 InvF6 MidBlockF6)
open Equiv.Whole.F6 (Reach6 VSteps6 VStep6 Rq6 Req6 OracleFrom6)
open Equiv.Whole.GlueF6Step (ExcusedV6)
open Equiv.Whole.GlueF4 (GlobalsInv LibTable)
open Equiv.Whole.RelF6Lock (Mid6 WalkStep6)

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkStepF6

/-! ## The instruction classes -/

/-- The classes of a head instruction (module docstring's table). `call` heads are split off by
`libIntr?` instead (`IntrStep6`); `other` heads are not related by `Corr.InstRel`. -/
inductive Cls6 where
  | op | ptrOp | alloca | load | store | call | other
  deriving DecidableEq, Repr

/-- **The class of an instruction.** The address operations of F6 (`ptrtoint`, `inttoptr`, the
other impure conversions `ptrtoaddr`/`addrspacecast`, and `icmp` at scalar type `ptr`) are `ptrOp`;
every other `INSTR_Op` is `op`, including `getelementptr`, `bitcast` and an `icmp` on a vector of
pointers. -/
def cls6 : instr dtyp → Cls6
  | INSTR_Op (OP_Conversion (CONV_Impure _) _ _ _) => .ptrOp
  | INSTR_Op (OP_ICmp _ _ (DTYPE_Base DTYPE_Pointer) _ _) => .ptrOp
  | INSTR_Op _ => .op
  | INSTR_Call .. => .call
  | INSTR_Alloca .. => .alloca
  | INSTR_Load .. => .load
  | INSTR_Store .. => .store
  | _ => .other

/-- **A head of `MidBlockF6`'s code is related by `Corr.InstRel`** (its `CodeRel` at the position). -/
theorem head_instRel6 {q : mcfg dtyp} {μ : MemMap} {F : Vellvm.Utils.IntMaps.IntMap function_denotation}
    {m : Module} {o : Orc} {genv : rmap dvalue} {w : FnWit} {d : VDef} {dead : List local_id}
    {cv : SegV} {cl : SegL} {Tr : Nat → Prop} {inv : Env → Mem → Prop} {x : VPos} {wild : Bool}
    {Ad : Equiv.Bridge.PtrMap → Mem → Prop}
    (hM : MidBlockF6 q μ F m o genv w d dead cv cl Tr inv (some x) wild Ad)
    {i : Equiv.Whole.RunHypF3.VInstrT} {c : code dtyp} (hcode : x.top.code = i :: c) :
    ∃ sc iL, Equiv.Corr.InstRel m sc i.1.1 i.1.2 i.2 iL := by
  obtain ⟨lb, b, vb, sc0, pre, rest, isp, isr, st, ρ, s, -, -, -, -, -, -, hCR, -, -, -, -, -, -, -, -,
    -, -, -, hpos, -⟩ := hM
  obtain ⟨-, hcx, -, -⟩ := hpos x rfl
  rw [hcode] at hcx
  subst hcx
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases hCR with
  | cons hI _ _ => exact ⟨_, _, hI⟩

/-- An operation is of class `op` or `ptrOp`. -/
theorem cls6_op (e : exp dtyp) : cls6 (INSTR_Op e) = .op ∨ cls6 (INSTR_Op e) = .ptrOp := by
  unfold cls6; split <;> simp_all

/-- A head that is not a user call and is a call is an intrinsic call. -/
theorem libIntr_of_call {i : Equiv.Whole.RunHypF3.VInstrT} (hnc : Equiv.Whole.RelF4.isUCall i = false)
    (hc : cls6 i.1.2 = .call) : ∃ n, GlueF4.libIntr? i = some n := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Call fn args anns obs =>
    obtain ⟨dt, f⟩ := fn
    simp only [Equiv.Whole.RelF4.isUCall] at hnc
    simp only [GlueF4.libIntr?]
    cases h : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp f with
    | none => rw [h] at hnc; cases hnc
    | some n => exact ⟨n, rfl⟩
  | INSTR_Op op => rcases cls6_op op with h | h <;> rw [h] at hc <;> cases hc
  | _ => simp [cls6] at hc

/-- `Corr.InstRel` relates no instruction of class `other`. -/
theorem not_other_of_instRel {m : Module} {sc : Equiv.Corr.Scope} {id : instr_id} {ins : instr dtyp}
    {md : Equiv.Corr.VMd} {iL : LLVM2Lean.IR.Inst} (hI : Equiv.Corr.InstRel m sc id ins md iL) :
    cls6 ins ≠ .other := by
  cases hI with
  | op h => rename_i e; rcases cls6_op e with h | h <;> rw [h] <;> simp
  | _ => simp [cls6]

/-! ## The named hypotheses -/

section Steps
variable (p : Equiv.Fragment.Prog) (ws : List FnWit) (m : Module)
  (F : Vellvm.Utils.IntMaps.IntMap function_denotation) (genv : rmap dvalue) (o : Orc)

/-- **`WalkStep6` at the heads that satisfy `P`**: `RelF6Lock.WalkStep6 … wild` with the extra
premise `P i` on the head instruction `i`; nothing else changes. The default `wild := false` is F6a's
class step; `wild := true` is full F6's. -/
def WalkStep6On (P : Equiv.Whole.RunHypF3.VInstrT → Prop) (wild : Bool := false)
    (Rq : VPos → List Req6 := Rq6) (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  ∀ {μ : MemMap} {x : VPos} {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL},
    HeadF1 (Equiv.Corr.lower p) ws m F genv w d cv cl → SegAt F cv x →
    GlobalsInv μ (Equiv.Corr.lower p) genv cl.s0 →
    GlueF4.GlobalsLogInv μ (Equiv.Corr.lower p) genv cl.s0.mem → LibTable (Equiv.Corr.lower p) F genv →
    Reach6 p F x → Mid6 p m F genv o μ x w d cv cl wild (Rq := Rq) (Ad := Ad) →
    ∀ (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp), x.top.code = i :: c →
      Equiv.Whole.RelF4.isUCall i = false → P i →
    (∃ μ' x', μ.Le μ' ∧ VSteps6 (Equiv.Corr.lower p) F x x' ∧ x'.callers = x.callers ∧
      Equiv.Whole.RunHypF3.LogExt x.log x'.log ∧ x'.top.code = c ∧ SegAt F cv x' ∧
      Mid6 p m F genv o μ' x' w d cv cl wild (Rq := Rq) (Ad := Ad)) ∨
    (∃ (msg : string) (msg' : String) (s' : St),
      (∀ {T O : Type} (r : Runner T O), @Eq (CallE ~> CFGtop) r.ctx (mcfg_ctx F) → MemUbLaw r → IntrUbLaw r →
        ∀ k : block_id ⊕ dvalue → CFGtop T,
        TauTo (r.run (ITree.bind cv.seg k) cv.st) (raiseUB msg)) ∧
      (∀ X, cl.run X = .ret [] (.error (.ub msg'), s'))) ∨
    ExcusedV6 (Equiv.Corr.lower p) F x cv Bx

/-- **Named hypothesis: an operation step** (not an address operation; `cls6 = op`). -/
def OpStep6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  WalkStep6On p ws m F genv o (fun i => cls6 i.1.2 = .op) wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **Named hypothesis: an address-operation step** (`ptrtoint`, `inttoptr`, `icmp` at `ptr`;
`cls6 = ptrOp`). -/
def PtrOpStep6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  WalkStep6On p ws m F genv o (fun i => cls6 i.1.2 = .ptrOp) wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **Named hypothesis: an `alloca` step.** -/
def AllocaStep6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  WalkStep6On p ws m F genv o (fun i => cls6 i.1.2 = .alloca) wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **Named hypothesis: a `load` step.** -/
def LoadStep6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  WalkStep6On p ws m F genv o (fun i => cls6 i.1.2 = .load) wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **Named hypothesis: a `store` step.** -/
def StoreStep6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  WalkStep6On p ws m F genv o (fun i => cls6 i.1.2 = .store) wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **Named hypothesis: an intrinsic-call step**: a call of any Vellvm intrinsic (`libIntr?`, as in
`GlueF4.LibCallStep.intr`; at F6 these are `malloc`, `free`, `llvm.mem*`). -/
def IntrStep6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  WalkStep6On p ws m F genv o (fun i => ∃ n, GlueF4.libIntr? i = some n) wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- The memory intrinsics: `llvm.memcpy.*`, `llvm.memmove.*`, `llvm.memset.*`
(`lookup_intrinsic`'s `Intr_memcpy`/`Intr_memmove`/`Intr_memset`). -/
def memIntrName6 (n : string) : Bool :=
  match Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic n with
  | some .Intr_memcpy | some .Intr_memmove | some .Intr_memset => true
  | _ => false

/-- **Named hypothesis: a memory-intrinsic step** (`memcpy`, `memmove`, `memset`). Part of
`IntrStep6` (`intrStep6_of_split`). -/
def MemIntrStep6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  WalkStep6On p ws m F genv o (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = true) wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **Named hypothesis: the other intrinsic calls**: every Vellvm intrinsic that is not a memory
intrinsic (at F6 `malloc` and `free`). Part of `IntrStep6` (`intrStep6_of_split`). -/
def OtherIntrStep6 (wild : Bool := false) (Rq : VPos → List Req6 := Rq6)
    (Ad : Equiv.Bridge.PtrMap → Mem → Prop := RelF6.AddrAgreeNoArgv)
    (Bx : VPos → Prop := Equiv.Whole.GlueF6Step.Bad6 (Equiv.Corr.lower p) F) : Prop :=
  WalkStep6On p ws m F genv o (fun i => ∃ n, GlueF4.libIntr? i = some n ∧ memIntrName6 n = false) wild (Rq := Rq) (Ad := Ad) (Bx := Bx)

/-- **`WalkStep6On` is `WalkStep6` restricted, and nothing more**: at the trivial class it is
`WalkStep6`. -/
theorem walkStep6On_true {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : VPos → Prop} :
    WalkStep6On p ws m F genv o (fun _ => True) wild (Rq := Rq) (Ad := Ad) (Bx := Bx) ↔
      WalkStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  ⟨fun h _ _ _ _ _ _ hH hS hG hGL hLib hR hM i c hc hnc => h hH hS hG hGL hLib hR hM i c hc hnc trivial,
   fun h _ _ _ _ _ _ hH hS hG hGL hLib hR hM i c hc hnc _ => h hH hS hG hGL hLib hR hM i c hc hnc⟩

/-- **`WalkStep6On` is monotone**: a step for a wider class is one for a narrower class. -/
theorem WalkStep6On.mono {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : VPos → Prop}
    {P P' : Equiv.Whole.RunHypF3.VInstrT → Prop}
    (hPP : ∀ i, P i → P' i) (h : WalkStep6On p ws m F genv o P' wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    WalkStep6On p ws m F genv o P wild (Rq := Rq) (Ad := Ad) (Bx := Bx) :=
  fun hH hS hG hGL hLib hR hM i c hc hnc hP => h hH hS hG hGL hLib hR hM i c hc hnc (hPP i hP)

/-- **`IntrStep6` from the memory intrinsics and the rest.** -/
theorem intrStep6_of_split {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : VPos → Prop}
    (hM : MemIntrStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hO : OtherIntrStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) :
    IntrStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGL hLib hR hM' i c hc hnc ⟨n, hn⟩
  cases hb : memIntrName6 n with
  | true => exact hM hH hS hG hGL hLib hR hM' i c hc hnc ⟨n, hn, hb⟩
  | false => exact hO hH hS hG hGL hLib hR hM' i c hc hnc ⟨n, hn, hb⟩

/-- **One code step, F6** (`RelF6Lock.WalkStep6`), from the six class steps, at any `wild`. The head's class
(`cls6`) picks the hypothesis; a call head is an intrinsic call (`libIntr_of_call`), and an `other`
head is not related by `Mid6`'s `CodeRel` (`head_instRel6`). -/
theorem walk_step6 {wild : Bool} {Rq : VPos → List Req6} {Ad : Equiv.Bridge.PtrMap → Mem → Prop} {Bx : VPos → Prop}
    (hOp : OpStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hPtr : PtrOpStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) (hAl : AllocaStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hLd : LoadStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) (hSt : StoreStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx))
    (hIn : IntrStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx)) : WalkStep6 p ws m F genv o wild (Rq := Rq) (Ad := Ad) (Bx := Bx) := by
  intro μ x w d cv cl hH hS hG hGL hLib hR hM i c hc hnc
  cases hcl : cls6 i.1.2 with
  | op => exact hOp hH hS hG hGL hLib hR hM i c hc hnc hcl
  | ptrOp => exact hPtr hH hS hG hGL hLib hR hM i c hc hnc hcl
  | alloca => exact hAl hH hS hG hGL hLib hR hM i c hc hnc hcl
  | load => exact hLd hH hS hG hGL hLib hR hM i c hc hnc hcl
  | store => exact hSt hH hS hG hGL hLib hR hM i c hc hnc hcl
  | call => exact hIn hH hS hG hGL hLib hR hM i c hc hnc (libIntr_of_call hnc hcl)
  | other =>
    obtain ⟨sc, iL, hI⟩ := head_instRel6 hM.toMid hc
    exact absurd hcl (not_other_of_instRel hI)

end Steps

/-! ## Rule 6

**Instances.** Each class is met by a real head: `double_mem_call.ll`'s `alloca`, `store` and `load`
(`Sim.InstrF5MemExamples`), an `fadd`, a `ptrtoint`, an `icmp eq ptr`, and a `memcpy` call, whose
`libIntr?` is `some` (`intr_memcpy`).

**Mutations.** The classes are disjoint where it matters: an `icmp` at `i64` is `op`, not `ptrOp`
(`icmp_i64_op`), and a call of a defined `@f` is not an intrinsic call (`call_f_not_intr`). A
`fence` is `other` (`fence_other`), which `Corr.InstRel` rejects (`not_other_of_instRel`). -/

section Examples
open Equiv.Sim.InstrF5MemExamples (xp xx xy dblT ptrT al8 allocaD storeD loadD)

def i64T : dtyp := .DTYPE_Base (.DTYPE_I 64)

/-- `%y = fadd double %x, %x`. -/
def faddI : instr dtyp :=
  .INSTR_Op (.OP_FBinop .FAdd [] dblT (.EXP_Ident (.ID_Local xx)) (.EXP_Ident (.ID_Local xx)))
/-- `%y = ptrtoint ptr %p to i64`. -/
def ptrtointI : instr dtyp :=
  .INSTR_Op (.OP_Conversion (.CONV_Impure .Ptrtoint) ptrT (.EXP_Ident (.ID_Local xp)) i64T)
/-- `%y = inttoptr i64 %x to ptr`. -/
def inttoptrI : instr dtyp :=
  .INSTR_Op (.OP_Conversion (.CONV_Impure .Inttoptr) i64T (.EXP_Ident (.ID_Local xx)) ptrT)
/-- `%y = icmp eq ptr %p, %x`. -/
def icmpPtrI : instr dtyp :=
  .INSTR_Op (.OP_ICmp false .Eq ptrT (.EXP_Ident (.ID_Local xp)) (.EXP_Ident (.ID_Local xx)))
/-- `%y = icmp eq i64 %x, %x` (mutation of `icmpPtrI`'s type). -/
def icmpI64I : instr dtyp :=
  .INSTR_Op (.OP_ICmp false .Eq i64T (.EXP_Ident (.ID_Local xx)) (.EXP_Ident (.ID_Local xx)))
/-- `call void @llvm.memcpy.p0.p0.i64(ptr %p, ptr %x, i64 %y, i1 false)`. -/
def memcpyI : Equiv.Whole.RunHypF3.VInstrT :=
  ((.IVoid 0, .INSTR_Call (.DTYPE_Base .DTYPE_Void,
      .EXP_Ident (.ID_Global (.Name (string% "llvm.memcpy.p0.p0.i64"))))
    [((ptrT, .EXP_Ident (.ID_Local xp)), []), ((ptrT, .EXP_Ident (.ID_Local xx)), []),
     ((i64T, .EXP_Ident (.ID_Local xy)), []), ((.DTYPE_Base (.DTYPE_I 1), .EXP_Bool false), [])] [] []), [])
/-- The same call of a defined `@f` (mutation of `memcpyI`'s callee). -/
def callFI : Equiv.Whole.RunHypF3.VInstrT :=
  ((.IVoid 0, .INSTR_Call (.DTYPE_Base .DTYPE_Void, .EXP_Ident (.ID_Global (.Name (string% "f"))))
    [((ptrT, .EXP_Ident (.ID_Local xp)), [])] [] []), [])

/-- **Instances**: one head of each class. -/
theorem cls_alloca : cls6 allocaD.2 = .alloca := by decide +kernel
theorem cls_store : cls6 storeD.2 = .store := by decide +kernel
theorem cls_load : cls6 loadD.2 = .load := by decide +kernel
theorem cls_fadd : cls6 faddI = .op := by decide +kernel
theorem cls_ptrtoint : cls6 ptrtointI = .ptrOp := by decide +kernel
theorem cls_inttoptr : cls6 inttoptrI = .ptrOp := by decide +kernel
theorem cls_icmpPtr : cls6 icmpPtrI = .ptrOp := by decide +kernel
theorem intr_memcpy : GlueF4.libIntr? memcpyI = some (string% "llvm.memcpy.p0.p0.i64") ∧
    Equiv.Whole.RelF4.isUCall memcpyI = false := by decide +kernel
/-- `memcpy` is a memory intrinsic (`MemIntrStep6`); mutation: `malloc` is not (`OtherIntrStep6`). -/
theorem memIntr_memcpy : memIntrName6 (string% "llvm.memcpy.p0.p0.i64") = true := by decide +kernel
theorem memIntr_not_malloc : memIntrName6 (string% "malloc") = false := by decide +kernel

/-- **Mutations**: an `icmp` at `i64` is an ordinary operation, a call of `@f` is a user call and no
intrinsic, and a `fence` is `other`. -/
theorem icmp_i64_op : cls6 icmpI64I = .op := by decide +kernel
theorem call_f_not_intr : GlueF4.libIntr? callFI = none ∧ Equiv.Whole.RelF4.isUCall callFI = true := by
  decide +kernel
theorem fence_other : cls6 (.INSTR_Fence none .Seq_cst) = .other := by decide +kernel

end Examples

end Equiv.Whole.WalkStepF6
