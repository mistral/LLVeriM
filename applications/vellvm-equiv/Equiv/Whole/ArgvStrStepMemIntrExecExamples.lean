import Equiv.Whole.ArgvStrStepMemIntrExec
import Equiv.Whole.ArgvStrStepMemOfExamples
import Equiv.Whole.MemIntrReachedF6

/-!
# Rule 6 for `intrExec_ss`

**Instance** (`g7w_intrExec`): `g7w_memcpy.ll` (`fixtures/f6-g7/`, the all-premise G7
probe, `MemIntrReachedF6.g7wM`). Its `@main` is `i32 ()`, so `llvm2lean-run`'s set-up passes no
arguments (`startL g7wM "todo" = some (0, pure [])`, `start_g7w`). Six machine steps (`ReachL`, at
`ArgvStrSimExamples.oM`) reach the first `call void @llvm.memcpy.p0.p0.i64(ptr @gd, ptr %s, i64 8,
i1 false)`; its arguments evaluate to `@gd`'s block `1`, `%s`'s block `8`, `8` and `i1 0`. There the
state is on the fast path (`accessFree`) and both blocks are alive, so for the block `7` (`%a`'s
`alloca`, which the copy does not touch) both accessed arguments are `AccValStr 7` and
`intrExec_ss` gives the call's `SS 7 … Eq` with every premise discharged. Every run is evaluated in
the kernel (`decide +kernel`).

**Mutations.**
* `g7w_src_in_sb`: for the block `8` (`%s`, the copy's source) the source argument is not
  `AccValStr 8`, so `IntrExecStmt`'s access premise excludes a copy that reads the distinguished
  block.
* `g7w_volatile_event`: at the same reached state, the same `memcpy` with `i1 true` as `isvolatile`
  (`args[3]`, the premise `IntrExecStmt` fixes to `i1 false`) emits an event that the non-volatile
  call does not (`volatileBulk`), so the volatile path is a different run that the premise excludes.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrStepMemIntrExecExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Whole.ArgvStrStepMemOfExamples (aliveB sbAbove_of_aliveB)
open Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples (stepsL reachL_stepsL)
open Equiv.Whole.MemIntrReachedF6 (g7wM)
open Equiv.Whole (mainSetupG ReachL)

theorem start_g7w : startL g7wM "todo" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := g7wM.funcs[0]) (by decide +kernel) (by rfl) (by rfl)

/-- `llvm.memcpy.p0.p0.i64`'s type in `g7w_memcpy.ll`. -/
def g7Fty : FnTy := ⟨[.ptr 0, .ptr 0, .int 64, .int 1], .void, false⟩

/-- The first `memcpy`'s evaluated arguments, with `isvolatile = v`. -/
def g7Args (v : BitVec 1) : List Val :=
  [.ptr (.val ⟨1, 0, []⟩), .ptr (.val ⟨8, 0, []⟩), .int 64 (.val 8), .int 1 (.val v)]

/-- Each argument operand evaluates to the given value. -/
def argsB (o : Orc) (s : St) (ρ : Env) : List Arg → List Val → Bool
  | a :: as, v :: vs =>
    (match (letI : Who := Who.main; (Opd.eval ρ a.val : M Val)).run o s with
      | .ret _ (.ok w, _) => decide (w = v)
      | _ => false) && argsB o s ρ as vs
  | [], [] => true
  | _, _ => false

/-- Each argument operand evaluates to the given value (`OpdVal`, pointwise). -/
def ArgsVal (o : Orc) (s : St) (ρ : Env) : List Arg → List Val → Prop
  | a :: as, v :: vs => OpdVal o s ρ a.val v ∧ ArgsVal o s ρ as vs
  | [], [] => True
  | _, _ => False

theorem argsB_sound {o : Orc} {s : St} {ρ : Env} :
    ∀ {as : List Arg} {vs : List Val}, argsB o s ρ as vs = true → ArgsVal o s ρ as vs
  | a :: as, v :: vs, h => by
    simp only [argsB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, argsB_sound h2⟩
    split at h1
    · rename_i l w s' he
      simp only [decide_eq_true_eq] at h1
      subst h1
      exact ⟨l, s', he⟩
    · cases h1
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [argsB] at h
  | _ :: _, [], h => by simp [argsB] at h

/-- A `memcpy` callee. -/
def isMemcpyB : Callee → Bool
  | .intrinsic .memcpy => true
  | _ => false

/-- The decidable form of the instance: `n` steps from the set-up reach a function frame whose head
is a `call` of `memcpy` at `g7Fty`, with arguments `g7Args 0`, on the fast path, with blocks `1` and
`8` alive. -/
def reachedB (n : Nat) : Bool :=
  match (mainSetupG g7wM 0 (pure [])).run oM St.init with
  | .ret _ (.ok c, s0) =>
    match stepsL g7wM oM n (.call c rootStack, s0) with
    | some (.exec (.fn fr) _, s) =>
      match headInst g7wM fr with
      | some (.call cc) =>
        isMemcpyB cc.callee && decide (cc.fty = g7Fty) && argsB oM s fr.env cc.args (g7Args 0) &&
          s.accessFree && aliveB s.mem 1 && aliveB s.mem 8
      | _ => false
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
theorem reachedB_6 : reachedB 6 = true := by decide +kernel

/-- **The reached `memcpy`** of `g7w_memcpy.ll`, its evaluated arguments, and its run's
`SS 7 … Eq` by `intrExec_ss`. -/
theorem g7w_intrExec : ∃ (fr : FnFrame) (st : List CallFrame) (s : St) (cc : Call),
    ReachL g7wM 0 (pure []) oM (.exec (.fn fr) st, s) ∧
    headInst g7wM fr = some (.call cc) ∧ cc.callee = .intrinsic .memcpy ∧ cc.fty = g7Fty ∧
    ArgsVal oM s fr.env cc.args (g7Args 0) ∧
    s.accessFree = true ∧ (∀ v ∈ intrAccVals .memcpy (g7Args 0), AccValStr 7 s.mem v) ∧
    SS 7 oM (· = s) Eq
      (haveI : Who := Who.main; (Intrinsic.exec .memcpy (g7Args 0) cc.fty {} : M Val))
      (haveI : Who := Who.main; (Intrinsic.exec .memcpy (g7Args 0) cc.fty {} : M Val)) := by
  have h := reachedB_6
  unfold reachedB at h
  split at h
  · rename_i l0 c s0 hs
    split at h
    · rename_i fr st s h6
      split at h
      · rename_i cc hi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨hm, hfty⟩, ha⟩, hfree⟩, h1⟩, h8⟩ := h
        have hcal : cc.callee = .intrinsic .memcpy := by
          revert hm; cases cc.callee with
          | intrinsic i => cases i <;> simp [isMemcpyB]
          | _ => simp [isMemcpyB]
        have hacc : ∀ v ∈ intrAccVals .memcpy (g7Args 0), AccValStr 7 s.mem v := by
          intro v hv
          simp only [g7Args, intrAccVals, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact .inl ⟨_, rfl, by decide, sbAbove_of_aliveB h1⟩
          · exact .inl ⟨_, rfl, by decide, sbAbove_of_aliveB h8⟩
        refine ⟨fr, st, s, cc, reachL_stepsL 6 (ReachL.start hs) h6, hi, hcal, hfty,
          argsB_sound ha, hfree, hacc, ?_⟩
        exact intrExec_ss 7 oM (· = s) .memcpy (g7Args 0) cc.fty {} (.inl rfl) rfl
          (fun s' hs' => hs' ▸ ⟨hfree, hacc⟩)
      · simp at h
    · simp at h
  · simp at h

/-! ## Mutations -/

/-- **Mutation, a source in `sb`**: for the block `8` (`%s`), the copy's source argument is not
`AccValStr 8` at any memory. -/
theorem g7w_src_in_sb (m : Mem) : ∃ v ∈ intrAccVals .memcpy (g7Args 0), ¬ AccValStr 8 m v :=
  ⟨.ptr (.val ⟨8, 0, []⟩), by simp [g7Args, intrAccVals], by
    rintro (⟨r, hr, hb, -⟩ | h)
    · cases hr; exact hb rfl
    · cases h⟩

/-- The number of events a run emits, if it returns. -/
def evN : FVM.T Event (Except Outcome Val × St) → Option Nat
  | .ret l _ => some l.length
  | .div _ => none

/-- The decidable form of the volatile mutation at the reached state. -/
def volB : Bool :=
  match (mainSetupG g7wM 0 (pure [])).run oM St.init with
  | .ret _ (.ok c, s0) =>
    match stepsL g7wM oM 6 (.call c rootStack, s0) with
    | some (_, s) =>
      evN ((letI : Who := Who.main;
          (Intrinsic.exec .memcpy (g7Args 0) g7Fty {} : M Val)).run oM s) == some 0 &&
        evN ((letI : Who := Who.main;
          (Intrinsic.exec .memcpy (g7Args 1) g7Fty {} : M Val)).run oM s) == some 1
    | none => false
  | _ => false

set_option maxRecDepth 100000 in
theorem volB_true : volB = true := by decide +kernel

/-- **Mutation, a volatile `memcpy`**: `args[3] = i1 1` breaks `IntrExecStmt`'s non-volatile
premise, and at the reached state of `g7w_intrExec` that call emits one event where the
non-volatile one emits none. -/
theorem g7w_volatile_event : (g7Args 1)[3]? ≠ some (.int 1 (.val 0)) ∧
    ∃ (c : MCfg), (∃ c0 l s0, (mainSetupG g7wM 0 (pure [])).run oM St.init = .ret l (.ok c0, s0) ∧
      stepsL g7wM oM 6 (.call c0 rootStack, s0) = some c) ∧
    evN ((letI : Who := Who.main;
        (Intrinsic.exec .memcpy (g7Args 0) g7Fty {} : M Val)).run oM c.2) = some 0 ∧
    evN ((letI : Who := Who.main;
        (Intrinsic.exec .memcpy (g7Args 1) g7Fty {} : M Val)).run oM c.2) = some 1 := by
  refine ⟨by decide, ?_⟩
  have h := volB_true
  unfold volB at h
  split at h
  · rename_i l c0 s0 hs
    split at h
    · rename_i x s h6
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨(x, s), ⟨c0, l, s0, hs, h6⟩, h.1, h.2⟩
    · simp at h
  · simp at h

end Equiv.Whole.ArgvStrStepMemIntrExecExamples
