import LLVM2Lean.IR.CallKept.Keeps

/-!
# Values, operands, jumps and callees keep `CallKept`

The value operations, constants, operands and jumps a frame step or a resumption evaluates, the
lookups of a call's callee, and the value operations of instructions (aggregates, vectors, `icmp`,
`freeze`, load metadata) read the memory (and the address table), draw internal choices, throw, or
mark a block escaped (`ptrtoint`, `StG.expose`): each keeps `CallKept` (`Keeps`). A jump keeps a
running frame's assertion (`kt_takeJump`). Shared by the `fnStep`, `fnResume` and `envStep`
obligations.
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst
variable {w : Who}

variable {α : Type}

/-! ## Lookups, value metadata, attributes -/

theorem keeps_func? (m : Module) (f : FnId) : Keeps (m.func? f) := by
  unfold Module.func?; ck_keeps

theorem keeps_decl? (m : Module) (d : DeclId) : Keeps (m.decl? d) := by
  unfold Module.decl?; ck_keeps

/-- The function a frame names, with the fact that names it. -/
theorem kt_funcQ {m : Module} {f : FnId} {P : St → Prop} :
    KT P (m.func? f) (fun fn s => m.funcs[f]? = some fn ∧ P s) := by
  unfold Module.func?
  split
  · rename_i fn hfn
    exact KT.pure _ fun _ h => ⟨hfn, h⟩
  · exact KT.throw _

theorem keeps_fixedR {p : PPtr} : Keeps p.fixedR := by
  unfold PPtr.fixedR; ck_keeps

theorem keeps_applyLeaf (md : ValMd) (v : Val) : Keeps (md.applyLeaf v) := by
  unfold ValMd.applyLeaf
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_fixedR
    | ck_keeps_leaf)

theorem keeps_applyPoison (md : ValMd) (v : Val) : Keeps (md.applyPoison v) := by
  unfold ValMd.applyPoison
  split
  · exact (Keeps.mapM_list fun _ _ => keeps_applyLeaf _ _).bind fun _ => Keeps.pure _
  · exact keeps_applyLeaf _ _

theorem keeps_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Keeps (checkDerefBytes what attr p n) := by
  rw [checkDerefBytes_mem]; exact Keeps.memRead

theorem keeps_checkR {p : Ptr} {n a : Nat} {acc : Mem.Access} : Keeps (checkR p n a acc) := by
  rw [checkR_mem]; exact Keeps.memRead

/-- A pointer's resolution at its use (`PPtr.resolveR`): record requests and a state read. -/
theorem keeps_resolveR {p : PPtr} {n al : Nat} {c : Bool} : Keeps (p.resolveR n al c) := by
  unfold PPtr.resolveR; ck_keeps

theorem keeps_resolveP {p : PPtr} {n : Nat} {c : Bool} : Keeps (p.resolveP n c) := by
  unfold PPtr.resolveP
  repeat' (first | keeps_struct | with_reducible exact keeps_resolveR | ck_keeps_leaf)

macro_rules | `(tactic| ck_keeps_leaf) => `(tactic| with_reducible exact keeps_resolveR)
macro_rules | `(tactic| ck_keeps_leaf) => `(tactic| with_reducible exact keeps_resolveP)

/-- `ptrtoint`'s exposure through the record request `expose` (`exposeR`): at `Mem` it is
`StG.expose` (`exposeR_mem`). -/
theorem keeps_exposeR {q : Ptr} : Keeps (exposeR q) := by
  rw [exposeR_mem]; exact Keeps.expose q

/-- The record reads are leaves of every `Keeps` walk below. -/
macro_rules | `(tactic| ck_keeps_leaf) => `(tactic| with_reducible exact keeps_checkR)
macro_rules | `(tactic| ck_keeps_leaf) => `(tactic| with_reducible exact keeps_exposeR)
macro_rules | `(tactic| ck_keeps_leaf) => `(tactic| with_reducible exact keeps_fixedR)

theorem keeps_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Keeps (checkAttrs what a v) := by
  unfold checkAttrs
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_applyPoison _ _
    | with_reducible exact keeps_checkDerefBytes _ _ _ _
    | ck_keeps_leaf)

/-! ## Values -/

theorem keeps_asInt {w : Nat} {v : Val} : Keeps (Val.asInt (m := M) w v) := by
  unfold Val.asInt; ck_keeps

theorem keeps_asIntLanes {w : Nat} {v : Val} : Keeps (Val.asIntLanes (m := M) w v) := by
  unfold Val.asIntLanes
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asInt
    | ck_keeps_leaf)

theorem keeps_asPtr {v : Val} : Keeps (Val.asPtr (m := M) v) := by
  unfold Val.asPtr; ck_keeps

theorem keeps_asVec {v : Val} : Keeps (Val.asVec (m := M) v) := by
  unfold Val.asVec; ck_keeps

theorem keeps_getDefined {w : Nat} {why : String} {x : PVal w} :
    Keeps (PVal.getDefined (m := M) why x) := by
  unfold PVal.getDefined
  repeat' (first
    | keeps_struct
    | with_reducible exact Keeps.throwThe _
    | ck_keeps_leaf)

theorem keeps_asCond {w : Nat} {why : String} {c : Val} : Keeps (Val.asCond (m := M) w why c) := by
  unfold Val.asCond
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asInt
    | with_reducible exact keeps_getDefined
    | ck_keeps_leaf)

theorem keeps_asIdx {v : Val} : Keeps (Val.asIdx v) := by
  unfold Val.asIdx; ck_keeps

theorem keeps_opRun {w : Nat} {op : IBinOp} {fl : IFlags} {a b : PVal w} :
    Keeps (op.run (m := M) fl a b) := by
  unfold IBinOp.run
  repeat' (first
    | keeps_struct
    | with_reducible exact Keeps.throwThe _
    | ck_keeps_leaf)

theorem keeps_runLanes {w : Nat} {op : IBinOp} {fl : IFlags} {as bs : List (PVal w)} :
    Keeps (op.runLanes (m := M) fl as bs) := by
  unfold IBinOp.runLanes
  repeat' (first
    | keeps_struct
    | with_reducible exact Keeps.throwThe _
    | ck_keeps_leaf)

theorem keeps_binOp {op : IBinOp} {fl : IFlags} {w : Nat} {a b : Val} :
    Keeps (Val.binOp (m := M) op fl w a b) := by
  unfold Val.binOp
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asIntLanes
    | with_reducible exact keeps_asInt
    | with_reducible exact keeps_opRun
    | with_reducible exact keeps_runLanes
    | ck_keeps_leaf)

theorem keeps_valCast {op : CastOp} {fl : CastFlags} {w v : Nat} {a : Val} :
    Keeps (Val.cast (m := M) op fl w v a) := by
  unfold Val.cast
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asIntLanes
    | with_reducible exact keeps_asInt
    | ck_keeps_leaf)

theorem keeps_bitLanes {w : Nat} {v : Val} : Keeps (Val.bitLanes w v) := by
  unfold Val.bitLanes
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asInt
    | ck_keeps_leaf)

theorem keeps_asBytes {v : Val} : Keeps (Val.asBytes (m := M) v) := by
  unfold Val.asBytes; ck_keeps

theorem keeps_byteResolveR {b : Byte} : Keeps b.resolveR := by
  unfold Byte.resolveR; ck_keeps

theorem keeps_bytesResolveR {bs : List Byte} : Keeps (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; exact Keeps.mapM_list fun _ _ => keeps_byteResolveR

theorem keeps_bytesCastR {t : Ty} {bs : List Byte} : Keeps (Bytes.castR t bs) := by
  unfold Bytes.castR
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_bytesResolveR
    | ck_keeps_leaf)

theorem keeps_bitcastLanesVal {src dst : Ty} {v : Val} : Keeps (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_bitLanes
    | ck_keeps_leaf)

theorem keeps_bitcastVal {src dst : Ty} {v : Val} : Keeps (bitcastVal src dst v) := by
  unfold bitcastVal
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_bitcastLanesVal
    | with_reducible exact keeps_asBytes
    | with_reducible exact keeps_bytesCastR
    | ck_keeps_leaf)

theorem keeps_addrR {p : PPtr} : Keeps p.addrR := by
  unfold PPtr.addrR; ck_keeps

theorem keeps_castR {d : AddrSpace} {p : PPtr} : Keeps (p.castR d) := by
  unfold PPtr.castR
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_fixedR
    | ck_keeps_leaf)

theorem keeps_toIntR {b : Nat} {p : PPtr} : Keeps (p.toIntR b) := by
  unfold PPtr.toIntR
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_addrR
    | ck_keeps_leaf)

/-- An `inttoptr`'s stamp (`PPtr.stampR`): a state read. -/
theorem keeps_stampR {p : PPtr} : Keeps (p.stampR) := by
  unfold PPtr.stampR; ck_keeps

macro_rules | `(tactic| ck_keeps_leaf) => `(tactic| with_reducible exact keeps_stampR)

theorem keeps_castVal {op : CastOp} {fl : CastFlags} {src dst : Ty} {v : Val} :
    Keeps (castVal op fl src dst v) := by
  unfold castVal
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_toIntR
    | with_reducible exact keeps_castR
    | with_reducible exact keeps_bitcastVal
    | with_reducible exact keeps_asPtr
    | with_reducible exact keeps_asVec
    | with_reducible exact keeps_asInt
    | with_reducible exact keeps_asIntLanes
    | with_reducible exact keeps_valCast
    | with_reducible exact Keeps.expose _
    | ck_keeps_leaf)

theorem keeps_gepWalk : ∀ (t : Ty) (is : List Int), Keeps (gepWalk t is)
  | _, [] => by unfold gepWalk; ck_keeps
  | .arr _ e, i :: is => by
    unfold gepWalk
    exact (keeps_gepWalk e is).bind fun _ => Keeps.pure _
  | .vec _ e, i :: is => by
    unfold gepWalk
    exact (keeps_gepWalk e is).bind fun _ => Keeps.pure _
  | .struct p fs, i :: is => by
    unfold gepWalk
    split
    · split
      · exact (keeps_gepWalk _ is).bind fun _ => Keeps.pure _
      · exact Keeps.throwIllFormed _
    · exact Keeps.throwIllFormed _
  | .int _, _ :: _ | .byte _, _ :: _ | .fp _, _ :: _ | .ptr _, _ :: _ | .void, _ :: _ => by
    unfold gepWalk; ck_keeps

theorem keeps_gepTerms {t : Ty} {is : List Int} : Keeps (gepTerms t is) := by
  unfold gepTerms
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_gepWalk _ _
    | ck_keeps_leaf)

theorem keeps_blockSize? {b : BlockId} : Keeps (blockSize? b) := by
  unfold blockSize?; ck_keeps

theorem keeps_blockAddr? {b : BlockId} : Keeps (blockAddr? b) := by
  unfold blockAddr?; ck_keeps

theorem keeps_gep {fl : GepFlags} {t : Ty} {base : PPtr} {idxs : List ((w : Nat) × PVal w)}
    {as : AddrSpace} : Keeps (LLVM2Lean.IR.gep fl t base idxs as) := by
  unfold LLVM2Lean.IR.gep
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_gepTerms
    | with_reducible exact keeps_blockSize?
    | with_reducible exact keeps_blockAddr?
    | ck_keeps_leaf)

theorem keeps_addrOf {what : String} {p : Option Ptr} : Keeps (addrOf what p) := by
  unfold addrOf; ck_keeps

/-- An `inttoptr` result's resolved contributor (`provRes`): address table and record reads. -/
theorem keeps_provRes {ρ : Env} {sl : I2PSlice} {v : Val} : Keeps (provRes ρ sl v) := by
  unfold provRes
  repeat' (first
    | keeps_struct
    | with_reducible exact Keeps.getAddrs
    | ck_keeps_leaf)

macro_rules | `(tactic| ck_keeps_leaf) => `(tactic| with_reducible exact keeps_provRes)

mutual
theorem keeps_constEval : ∀ c : Const, Keeps c.eval
  | .int _ _ => by unfold Const.eval; ck_keeps
  | .poison _ => by unfold Const.eval; ck_keeps
  | .undef _ => by unfold Const.eval; ck_keeps
  | .null _ => by unfold Const.eval; ck_keeps
  | .zero _ => by unfold Const.eval; ck_keeps
  | .global _ _ => by
    unfold Const.eval
    exact Keeps.getAddrs.bind fun _ => keeps_addrOf
  | .func _ => by
    unfold Const.eval
    exact Keeps.getAddrs.bind fun _ => keeps_addrOf
  | .extern _ => by
    unfold Const.eval
    exact Keeps.getAddrs.bind fun _ => keeps_addrOf
  | .blockaddr _ _ => by
    unfold Const.eval
    exact Keeps.getAddrs.bind fun _ => keeps_addrOf
  | .vec _ cs => by
    unfold Const.eval
    exact (keeps_constEvalList cs).bind fun _ => Keeps.pure _
  | .arr _ cs => by
    unfold Const.eval
    exact (keeps_constEvalList cs).bind fun _ => Keeps.pure _
  | .struct _ cs => by
    unfold Const.eval
    exact (keeps_constEvalList cs).bind fun _ => Keeps.pure _
  | .bin _ _ _ a b => by
    unfold Const.eval
    exact (keeps_constEval a).bind fun _ => (keeps_constEval b).bind fun _ => keeps_binOp
  | .cast _ _ _ _ c => by
    unfold Const.eval
    exact (keeps_constEval c).bind fun _ => keeps_castVal.bind fun _ => keeps_provRes
  | .gep _ _ base idxs => by
    unfold Const.eval
    refine (keeps_constEval base).bind fun _ => keeps_asPtr.bind fun _ => ?_
    refine (keeps_constEvalList idxs).bind fun _ =>
      (Keeps.mapM_list fun _ _ => keeps_asIdx).bind fun _ => ?_
    refine keeps_gep.bind fun _ => ?_
    ck_keeps
theorem keeps_constEvalList : ∀ cs : List Const, Keeps (Const.evalList cs)
  | [] => by unfold Const.evalList; ck_keeps
  | c :: cs => by
    unfold Const.evalList
    exact (keeps_constEval c).bind fun _ => (keeps_constEvalList cs).bind fun _ => Keeps.pure _
end

theorem keeps_opdEval {ρ : Env} {o : Opd} : Keeps (o.eval ρ) := by
  unfold Opd.eval
  split
  · ck_keeps
  · exact keeps_constEval _

theorem keeps_opdEvalList {ρ : Env} {os : List Opd} : Keeps (Opd.evalList ρ os) := by
  unfold Opd.evalList
  exact Keeps.mapM_list fun _ _ => keeps_opdEval

theorem keeps_blockQ {fn : Func} {l : Label} : Keeps (fn.block? l) := by
  unfold Func.block?; ck_keeps

theorem keeps_takeJump {fn : Func} {fr : FnFrame} {ρ : Env} {visible pushed : List Val} {j : Jump} :
    Keeps (takeJump fn fr ρ visible pushed j) := by
  unfold takeJump
  exact keeps_blockQ.bind fun _ => keeps_opdEvalList.bind fun _ => Keeps.pure _

/-- A jump continues a defined function's frame: it returns a defined function's frame, and keeps
a running frame's assertion (`fnStep`, `fnResume`). -/
theorem kt_takeJump {g : Glob} {fn : Func} {fr : FnFrame} {ρ : Env} {vis pushed : List Val}
    {j : Jump} :
    KT (fun s => FnKept g (globOf s.mem)) (takeJump fn fr ρ vis pushed j)
      (fun x s => (∃ f, x = CallFrame.fn f) ∧ FnKept g (globOf s.mem)) := by
  unfold takeJump
  refine keeps_blockQ.kt_bind (fnKept_ext g) fun _ => ?_
  refine keeps_opdEvalList.kt_bind (fnKept_ext g) fun _ => ?_
  exact KT.pure _ fun _ h => ⟨⟨_, rfl⟩, h⟩

/-- A jump continues a defined function's frame, as the left summand of a step's or a
resumption's result (`kt_takeJump_inl`, `kt_takeJump_step`): any postcondition that a running
frame's assertion gives on a continued frame. -/
theorem kt_takeJump_sumInl {γ : Type} {g : Glob} {fn : Func} {fr : FnFrame} {ρ : Env}
    {vis pushed : List Val} {j : Jump} {Q : CallFrame ⊕ γ → St → Prop}
    (hQ : ∀ f s, FnKept g (globOf s.mem) → Q (.inl (.fn f)) s) :
    KT (fun s => FnKept g (globOf s.mem))
      (takeJump fn fr ρ vis pushed j >>= fun x => pure (Sum.inl x)) Q :=
  kt_takeJump.bind fun _ => KT.pure _ fun _ ⟨⟨f, hx⟩, h⟩ => hx ▸ hQ f _ h

/-! ## A call's callee -/

theorem keeps_codeTy {m : Module} (c : Code) : Keeps (codeTy m c) := by
  unfold codeTy
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_func? _ _
    | with_reducible exact keeps_decl? _ _
    | ck_keeps_leaf)

theorem keeps_resolve {m : Module} {ρ : Env} {c : Call} {callee : Callee} :
    Keeps (Callee.resolve m ρ c callee) := by
  unfold Callee.resolve
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_opdEval
    | with_reducible exact keeps_asPtr
    | with_reducible exact Keeps.getAddrs
    | with_reducible exact keeps_codeTy _
    | ck_keeps_leaf)

theorem keeps_codeParamAttrs {m : Module} (c : Code) : Keeps (c.paramAttrs m) := by
  unfold Code.paramAttrs
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_func? _ _
    | with_reducible exact keeps_decl? _ _
    | ck_keeps_leaf)

theorem keeps_codeRetAttrs {m : Module} (c : Code) : Keeps (c.retAttrs m) := by
  unfold Code.retAttrs
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_func? _ _
    | with_reducible exact keeps_decl? _ _
    | ck_keeps_leaf)

theorem keeps_targetRetAttrs {m : Module} {t : CallTarget} : Keeps (t.retAttrs m) :=
  keeps_codeRetAttrs _

/-! ## The operations of instructions

The value layer's operations an instruction runs (`IR/Value/Aggregate.lean`, `IR/Value/Dyn.lean`)
and the instance's `icmp` on pointers, `freeze` and load metadata (`IR/Sem/Inst.lean`): each reads
its operands and the memory, draws internal choices or throws. -/

/-- Reading an aggregate's elements throws or returns. -/
theorem keeps_asAgg {v : Val} : Keeps (Val.asAgg (m := M) v) := by
  unfold Val.asAgg; ck_keeps

/-- `extractelement` reads its operands' lanes. -/
theorem keeps_extractElement {vt : Ty} {w : Nat} {v idx : Val} :
    Keeps (Val.extractElement (m := M) vt w v idx) := by
  unfold Val.extractElement
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asVec
    | with_reducible exact keeps_asInt
    | ck_keeps_leaf)

/-- `insertelement` reads its operands' lanes. -/
theorem keeps_insertElement {vt : Ty} {w : Nat} {v e idx : Val} :
    Keeps (Val.insertElement (m := M) vt w v e idx) := by
  unfold Val.insertElement
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asVec
    | with_reducible exact keeps_asInt
    | ck_keeps_leaf)

/-- `shufflevector` reads its operands' lanes; an out-of-range mask element is ill-formed. -/
theorem keeps_shuffle {t : Ty} {v₁ v₂ : Val} {mask : List (Option Nat)} :
    Keeps (Val.shuffle (m := M) t v₁ v₂ mask) := by
  unfold Val.shuffle
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asVec
    | ck_keeps_leaf)

/-- `extractvalue` walks its index path. -/
theorem keeps_extractValue : ∀ (v : Val) (is : List Nat), Keeps (Val.extractValue (m := M) v is)
  | _, [] => by unfold Val.extractValue; ck_keeps
  | _, _ :: is => by
    unfold Val.extractValue
    repeat' (first
      | keeps_struct
      | with_reducible exact keeps_asAgg
      | with_reducible exact keeps_extractValue _ is
      | ck_keeps_leaf)

/-- `insertvalue` walks its index path. -/
theorem keeps_insertValue :
    ∀ (v e : Val) (is : List Nat), Keeps (Val.insertValue (m := M) v e is)
  | _, _, [] => by unfold Val.insertValue; ck_keeps
  | _, e, _ :: is => by
    unfold Val.insertValue
    repeat' (first
      | keeps_struct
      | with_reducible exact keeps_asAgg
      | with_reducible exact keeps_insertValue _ e is
      | ck_keeps_leaf)

/-- `select` on an `i1` condition. -/
theorem keeps_select1 {t : Ty} {c a b : Val} : Keeps (Val.select1 (m := M) t c a b) := by
  unfold Val.select1
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asInt
    | ck_keeps_leaf)

/-- `select`, lane by lane on a vector condition. -/
theorem keeps_select {t : Ty} {c a b : Val} : Keeps (Val.select (m := M) t c a b) := by
  unfold Val.select
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asVec
    | with_reducible exact keeps_select1
    | ck_keeps_leaf)

/-- `icmp` on integers (the value layer). -/
theorem keeps_valIcmp {p : ICmpPred} {s : Bool} {w : Nat} {a b : Val} :
    Keeps (Val.icmp (m := M) p s w a b) := by
  unfold Val.icmp
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asIntLanes
    | with_reducible exact keeps_asInt
    | ck_keeps_leaf)

/-- `icmp` on pointers reads the memory's addresses and `unnamed_addr`/label marks (docs: conversion
and other operations, "Comparing pointers with icmp"). -/
theorem keeps_ptrIcmp {p : ICmpPred} {s : Bool} {a b : PPtr} : Keeps (ptrIcmp p s a b) := by
  unfold ptrIcmp
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_fixedR
    | ck_keeps_leaf)

/-- `icmp` at an operand type: integers, pointers, vectors of either. -/
theorem keeps_icmpVal {p : ICmpPred} {s : Bool} {t : Ty} {a b : Val} :
    Keeps (icmpVal p s t a b) := by
  unfold icmpVal
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asPtr
    | with_reducible exact keeps_asVec
    | with_reducible exact keeps_ptrIcmp
    | with_reducible exact keeps_valIcmp
    | ck_keeps_leaf)

/-- A pointer `cmpxchg`'s check under `captures`: record reads, a state read, a refusal. -/
theorem keeps_cmpxchgCapture {t : Ty} {c r : Val} : Keeps (cmpxchgCapture t c r) := by
  unfold cmpxchgCapture
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_fixedR
    | ck_keeps_leaf)

/-- `n` internal choices change only the oracle's position. -/
theorem keeps_chooseInts : ∀ n : Nat, Keeps (chooseInts n)
  | 0 => by unfold chooseInts; ck_keeps
  | n + 1 => by
    unfold chooseInts
    exact Keeps.chooseInt.bind fun _ => (keeps_chooseInts n).bind fun _ => Keeps.pure _

/-- `n` answers of the environment change only the oracle's position. -/
theorem keeps_chooseEnvs : ∀ n, Keeps (chooseEnvs n)
  | 0 => Keeps.pure _
  | n + 1 => Keeps.chooseEnv.bind fun _ => (keeps_chooseEnvs n).bind fun _ => Keeps.pure _

/-- `freeze`: one internal choice per scalar leaf. -/
theorem keeps_freezeVal {v : Val} : Keeps (freezeVal v) := by
  unfold freezeVal
  exact (keeps_chooseInts _).bind fun _ => Keeps.pure _

/-- `bitextract` reads the memory's records (`Bytes.resolveR`); `bitinsert` reads none. -/
theorem keeps_bitextractVal {t : Ty} {src off : Val} : Keeps (bitextractVal t src off) := by
  unfold bitextractVal
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asBytes
    | with_reducible exact keeps_asInt
    | with_reducible exact keeps_bytesCastR
    | with_reducible exact keeps_bytesResolveR
    | ck_keeps_leaf)

theorem keeps_bitinsertVal {bt t : Ty} {base v off : Val} : Keeps (bitinsertVal bt t base v off) := by
  unfold bitinsertVal
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asBytes
    | with_reducible exact keeps_asInt
    | with_reducible exact keeps_bytesResolveR
    | ck_keeps_leaf)

/-- A load's metadata (`!range`, `!nonnull`, `!align`, `!noundef`) reads the memory or is UB. -/
theorem keeps_valMdApply {md : ValMd} {v : Val} : Keeps (md.apply v) := by
  unfold ValMd.apply
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_applyLeaf _ _
    | ck_keeps_leaf)

end LLVM2Lean.IR.CallKept
