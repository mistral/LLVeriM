import Equiv.Whole.ArgvStrStepKit

/-!
# Operand evaluation in the `ArgvStrEq` run kit

The `.mem`, `.ops`/`.triv` and `.call` pieces of `StepStrSimStmt` evaluate the current instruction's
operands on the two related states (`ArgvStrStepKit.SS`). This file gives the kit lemmas for that
step, so that the pieces share them.

An operand's value reads only the environment `ρ`, the address table (`getAddrs`) and, for a
constant, the memory in two places: `provRes`'s `fixedOf` reads (only for a constant `inttoptr`, a
cast whose `i2pSliceCast` is not empty) and the constant expressions (`bin`, `gep`, `cast` through
`castVal`). The operands Corr relates have none of these (`ConstRel`,
`Corr/Defs.lean:366-410`): integers, booleans, `undef`, `poison`, `zeroinitializer` (`ZeroConst`:
`zero`, `int`, `null`), `null`, the address of a function, global or declaration, the F5
floating-point literal `.cast .bitcast {} (.int w) (.fp f) (.int w k)` (its slice is empty), and
vector, array and structure literals of those. `ConstPlain` names that set, and `OpdPlain` the
operands over it (a local, or a plain constant).

* `SS.constEval`, `SS.constEvalList`: a plain constant's value is the same on both sides, and the
  states are unchanged.
* `SS.opdEval`, `SS.opdEvalList`: the same for plain operands.
* `SS.asPtr`, `SS.asInt`: the `Val` accessors at any value.

All of them come from `SS.of_memFree`: a computation that leaves the state as it is, with an answer
that does not depend on the memory (`MemFree`), is the same on both sides. The F5 literal's
`castVal .bitcast` from `.int w` to `.fp f` is `bitcastLanesVal`, which reads no state
(`MemFree.bitcastLanes`), and its `provRes` slice is empty.

Rule 6: `constPlain_fp` (the F5 literal is plain), and the mutations `not_constPlain_inttoptr` and
`not_constPlain_blockaddr` (a constant `inttoptr` and a `blockaddress`, the constants that read a
block's fixed fields or a block table, are not).

Everything here is proved; nothing is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

/-- **A constant whose value reads no memory** (module docstring): the constants `ConstRel`
relates. -/
inductive ConstPlain : Const → Prop where
  | int (w : Nat) (k : BitVec w) : ConstPlain (.int w k)
  | poison (t : Ty) : ConstPlain (.poison t)
  | undef (t : Ty) : ConstPlain (.undef t)
  | null (as : AddrSpace) : ConstPlain (.null as)
  | zero (t : Ty) : ConstPlain (.zero t)
  | global (g : GlobalId) (as : AddrSpace) : ConstPlain (.global g as)
  | func (f : FnId) : ConstPlain (.func f)
  | decl (d : DeclId) : ConstPlain (.extern d)
  /-- F5's floating-point literal, `ConstRel.fp`. -/
  | fp (f : FTy) (k : BitVec f.width) :
      ConstPlain (.cast .bitcast {} (.int f.width) (.fp f) (.int f.width k))
  | vec (t : Ty) (cs : List Const) : (∀ c ∈ cs, ConstPlain c) → ConstPlain (.vec t cs)
  | arr (t : Ty) (cs : List Const) : (∀ c ∈ cs, ConstPlain c) → ConstPlain (.arr t cs)
  | struct (pk : Bool) (cs : List Const) : (∀ c ∈ cs, ConstPlain c) → ConstPlain (.struct pk cs)

/-- **An operand whose value reads no memory**: a local, or a plain constant. -/
def OpdPlain (a : Opd) : Prop := (∃ l, a = .loc l) ∨ ∃ c, a = .const c ∧ ConstPlain c

section
variable {sb : BlockId} {o : Orc}

/-- **A computation that keeps the state and answers from the non-memory fields**: on two
`ArgvStrEq` states (equal but for the memory) it gives the same result. -/
def MemFree {α : Type} (x : M α) : Prop :=
  ∀ o (s : St), ∃ r, x.run o s = .ret [] (r, s) ∧ ∀ m, x.run o (s.setMem m) = .ret [] (r, s.setMem m)

theorem SS.of_memFree {α : Type} {P : St → Prop} {x : M α} (h : MemFree x) :
    SS sb o P Eq x x := by
  intro s s' _ hs hB
  obtain ⟨r, h1, h2⟩ := h o s
  have e : s' = s.setMem s'.mem := hs.rest
  have hy : x.run o s' = .ret [] (r, s') := by rw [e, h2]
  exact SSAt.of_run h1 hy (SRes.refl r) hs hB

theorem MemFree.pure {α : Type} (a : α) : MemFree (Pure.pure a : M α) :=
  fun _ _ => ⟨_, rfl, fun _ => rfl⟩

theorem MemFree.throw {α : Type} (e : Outcome) : MemFree (MonadExcept.throw e : M α) :=
  fun _ _ => ⟨_, rfl, fun _ => rfl⟩

theorem MemFree.bind {α β : Type} {x : M α} {f : α → M β} (hx : MemFree x)
    (hf : ∀ a, MemFree (f a)) : MemFree (x >>= f) := by
  intro o s
  obtain ⟨r, h1, h2⟩ := hx o s
  cases r with
  | error e =>
    exact ⟨.error e, run_bind_error h1, fun m => run_bind_error (h2 m)⟩
  | ok a =>
    obtain ⟨r', g1, g2⟩ := hf a o s
    refine ⟨r', ?_, fun m => ?_⟩
    · rw [run_bind_ok h1, g1]; rfl
    · rw [run_bind_ok (h2 m), g2 m]; rfl

theorem MemFree.getAddrs : MemFree (IR.getAddrs : M Addrs) :=
  fun _ _ => ⟨_, rfl, fun _ => rfl⟩

theorem MemFree.map {α β : Type} {x : M α} (f : α → β) (hx : MemFree x) : MemFree (f <$> x) := by
  rw [map_eq_pure_bind]
  exact hx.bind fun a => MemFree.pure (f a)

theorem MemFree.mapM {α β : Type} {f : α → M β} (hf : ∀ a, MemFree (f a)) :
    ∀ l : List α, MemFree (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact MemFree.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun b => (MemFree.mapM hf l).bind fun bs => MemFree.pure _

theorem MemFree.asInt (w : Nat) (v : Val) : MemFree (Val.asInt w v : M (PVal w)) := by
  unfold Val.asInt
  split
  · split
    · exact MemFree.pure _
    · exact MemFree.throw _
  · exact MemFree.throw _

theorem MemFree.asPtr (v : Val) : MemFree (Val.asPtr v : M PPtr) := by
  unfold Val.asPtr
  split
  · exact MemFree.pure _
  · exact MemFree.throw _

theorem MemFree.addrOf (what : String) (q : Option Ptr) : MemFree (IR.addrOf what q : M Val) := by
  unfold IR.addrOf
  split
  · exact MemFree.pure _
  · exact MemFree.throw _

theorem MemFree.bitLanes (w : Nat) (v : Val) : MemFree (Val.bitLanes w v : M (List (PVal w))) := by
  unfold Val.bitLanes
  split
  · exact MemFree.mapM (fun _ => MemFree.asInt _ _) _
  · exact (MemFree.asInt _ _).bind fun _ => MemFree.pure _

/-- `bitcastLanesVal` (the F5 literal's conversion) reads no state. -/
theorem MemFree.bitcastLanes (s d : Ty) (v : Val) : MemFree (bitcastLanesVal s d v : M Val) := by
  unfold bitcastLanesVal
  repeat' first
    | exact MemFree.pure _
    | exact MemFree.throw _
    | refine MemFree.bind (MemFree.bitLanes _ _) fun _ => ?_
    | (dsimp only; split)
    | split

variable [Who]

mutual
theorem MemFree.constEval : ∀ c : Const, ConstPlain c → MemFree (c.eval : M Val)
  | .int .., _ | .poison _, _ | .undef _, _ | .null _, _ | .zero _, _ => by
    rw [Const.eval]; exact MemFree.pure _
  | .global _ _, _ | .func _, _ | .extern _, _ => by
    rw [Const.eval]; exact MemFree.getAddrs.bind fun _ => MemFree.addrOf _ _
  | .vec _ cs, h => by
    rw [Const.eval]
    refine (MemFree.constEvalList cs ?_).bind fun _ => MemFree.pure _
    cases h with | vec _ _ h => exact h
  | .arr _ cs, h => by
    rw [Const.eval]
    refine (MemFree.constEvalList cs ?_).bind fun _ => MemFree.pure _
    cases h with | arr _ _ h => exact h
  | .struct _ cs, h => by
    rw [Const.eval]
    refine (MemFree.constEvalList cs ?_).bind fun _ => MemFree.pure _
    cases h with | struct _ _ h => exact h
  | .cast op fl src dst c, h => by
    cases h with
    | fp f k =>
      rw [Const.eval]
      refine (MemFree.constEval _ (.int _ k)).bind fun v => ?_
      exact (MemFree.bitcastLanes (.int f.width) (.fp f) v).bind fun w => MemFree.pure w
  | .blockaddr .., h => nomatch h
  | .bin .., h => nomatch h
  | .gep .., h => nomatch h
theorem MemFree.constEvalList : ∀ cs : List Const, (∀ c ∈ cs, ConstPlain c) →
    MemFree (Const.evalList cs : M (List Val))
  | [], _ => by rw [Const.evalList]; exact MemFree.pure _
  | c :: cs, h => by
    rw [Const.evalList]
    exact (MemFree.constEval c (h c (List.mem_cons_self ..))).bind fun _ =>
      (MemFree.constEvalList cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')).bind fun _ =>
        MemFree.pure _
end

theorem MemFree.opdEval (ρ : Env) {a : Opd} (h : OpdPlain a) : MemFree (a.eval ρ : M Val) := by
  rcases h with ⟨l, rfl⟩ | ⟨c, rfl, hc⟩
  · simp only [Opd.eval]
    split
    · exact MemFree.pure _
    · exact MemFree.throw _
  · exact MemFree.constEval c hc

theorem MemFree.opdEvalList (ρ : Env) {os : List Opd} (h : ∀ a ∈ os, OpdPlain a) :
    MemFree (Opd.evalList ρ os : M (List Val)) := by
  unfold Opd.evalList
  induction os with
  | nil => rw [List.mapM_nil]; exact MemFree.pure _
  | cons a os ih =>
    rw [List.mapM_cons]
    exact (MemFree.opdEval ρ (h a (List.mem_cons_self ..))).bind fun _ =>
      (ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')).bind fun _ => MemFree.pure _

/-! ## The kit lemmas -/

theorem SS.constEval {P : St → Prop} {c : Const} (hc : ConstPlain c) :
    SS sb o P Eq (c.eval : M Val) c.eval :=
  SS.of_memFree (MemFree.constEval c hc)

theorem SS.constEvalList {P : St → Prop} {cs : List Const} (hc : ∀ c ∈ cs, ConstPlain c) :
    SS sb o P Eq (Const.evalList cs : M (List Val)) (Const.evalList cs) :=
  SS.of_memFree (MemFree.constEvalList cs hc)

/-- **A plain operand's value is the same on both sides.** -/
theorem SS.opdEval {P : St → Prop} {ρ : Env} {a : Opd} (hc : OpdPlain a) :
    SS sb o P Eq (a.eval ρ : M Val) (a.eval ρ) :=
  SS.of_memFree (MemFree.opdEval ρ hc)

theorem SS.opdEvalList {P : St → Prop} {ρ : Env} {os : List Opd} (hc : ∀ a ∈ os, OpdPlain a) :
    SS sb o P Eq (Opd.evalList ρ os : M (List Val)) (Opd.evalList ρ os) :=
  SS.of_memFree (MemFree.opdEvalList ρ hc)

omit [Who] in
theorem SS.asPtr {P : St → Prop} (v : Val) : SS sb o P Eq (Val.asPtr v : M PPtr) (Val.asPtr v) :=
  SS.of_memFree (MemFree.asPtr v)

omit [Who] in
theorem SS.asInt {P : St → Prop} (w : Nat) (v : Val) :
    SS sb o P Eq (Val.asInt w v : M (PVal w)) (Val.asInt w v) :=
  SS.of_memFree (MemFree.asInt w v)

end

/-! ## Rule 6 -/

/-- Instance: F5's `double` literal `1.0` is plain. -/
theorem constPlain_fp :
    ConstPlain (.cast .bitcast {} (.int 64) (.fp .double) (.int 64 0x3FF0000000000000)) :=
  .fp .double _

/-- Mutation: a constant `inttoptr`, whose `provRes` reads `fixedOf`, is not plain. -/
theorem not_constPlain_inttoptr (c : Const) :
    ¬ ConstPlain (.cast .inttoptr {} (.int 64) (.ptr 0) c) := nofun

/-- Mutation: a `blockaddress` is not plain. -/
theorem not_constPlain_blockaddr (f : FnId) (l : Label) : ¬ ConstPlain (.blockaddr f l) := nofun

end Equiv.Whole.ArgvStrEq
