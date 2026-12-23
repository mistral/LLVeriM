import Equiv.Whole.ArgvStrLowNewRestCallIntr
import Equiv.Whole.F6Corpus
import Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples

/-!
# Rule 6 for the intrinsic arm of `beginCall`

**Instance** (`intr_reached`). `fixtures/f6/nullpun.ll` is in F6
(`F6Corpus.inF6_nullpun`) and its two front ends agree (`F6Corpus.corrP_nullpun`). From its set-up at
the zero oracle, 8 machine steps reach `@main`'s frame at pc 7, the
`call @llvm.memcpy.p0.p0.i64(ptr %d, ptr %n, i64 4, i1 false)`. There `beginCall` returns, 6 blocks
before and after (kernel evaluation), and the arm's bound applies with its premises discharged by the
corpus lemmas. The instance goes through `size_beginCall_intr`, which is `sizeIntrArm` without its
`Mem.Wf` premise: the proof does not use `Mem.Wf`, and this set-up (`pure []` arguments, zero
oracle) is not the `"todo"` run that `wf_reach6` covers.

**Mutation** (`vaStart_grows`). `vaM` (an inline text, not in F6) calls a variadic `@f` whose body
calls `llvm.va_start`. Four machine steps reach that call; its `beginCall` runs the intrinsic
branch and returns with 8 blocks where it started with 6 (the first `va_start` makes the register
save and overflow areas, `vaBuild`). The intrinsic branch therefore does not keep the count for
every intrinsic. The premises `InF6` and `CorrP`, through `callFacts_of_corrP`'s
`CallPlain.intr` (memcpy, memmove or memset only), are load-bearing.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrLowNewRestCallIntrExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples (stepsL reachL_stepsL)
open Equiv.Whole (mainSetupG ReachL)
open Equiv.Whole.F6Corpus (nullpunM nullpunP inF6_nullpun corrP_nullpun)

/-- The decidable form: the set-up at entry `f` and `n` steps reach a function frame whose head is a call of
intrinsic `want` (`wantB`), and its `beginCall` returns from `s` in `s'` with `ok (s, s')`. -/
def headRun (m : Module) (f : FnId) (n : Nat) (wantB : Intrinsic → Bool) (ok : St → St → Bool) :
    Bool :=
  match (mainSetupG m f (pure [])).run Orc.zero St.init with
  | .ret _ (.ok c, s0) =>
    match stepsL m Orc.zero n (.call c rootStack, s0) with
    | some (.exec (.fn fr) _, s) =>
      match m.funcs[fr.fn]? with
      | some fn =>
        match fn.blocks[fr.blk]? with
        | some b =>
          match b.insts[fr.pc]? with
          | some (.call c) =>
            match c.callee with
            | .intrinsic i =>
              wantB i &&
              match (letI : Who := Who.main;
                  (beginCall {} m fn fr.env c : M (CallTarget ⊕ Val))).run Orc.zero s with
              | .ret _ (.ok _, s') => ok s s'
              | _ => false
            | _ => false
          | _ => false
        | none => false
      | none => false
    | _ => false
  | _ => false

/-- What `headRun` decides, as a proposition. -/
def HeadRun (m : Module) (f : FnId) (want : Intrinsic → Prop) (P : St → St → Prop) : Prop :=
  ∃ (fr : FnFrame) (st : List CallFrame) (s : St) (fn : Func) (b : Block) (c : Call) (i : Intrinsic)
    (ev : List Event) (r : CallTarget ⊕ Val) (s' : St),
    ReachL m f (pure []) Orc.zero (.exec (.fn fr) st, s) ∧
    m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧ b.insts[fr.pc]? = some (.call c) ∧
    c.callee = .intrinsic i ∧ want i ∧
    (letI : Who := Who.main; (beginCall {} m fn fr.env c : M (CallTarget ⊕ Val))).run Orc.zero s
      = .ret ev (.ok r, s') ∧ P s s'

theorem headRun_sound {m : Module} {f : FnId} {n : Nat} {wantB : Intrinsic → Bool} {ok : St → St → Bool}
    (h : headRun m f n wantB ok = true) :
    HeadRun m f (fun i => wantB i = true) (fun s s' => ok s s' = true) := by
  unfold headRun at h
  split at h
  · rename_i l0 c0 s0 hs
    split at h
    · rename_i fr st s hn
      split at h
      · rename_i fn hf
        split at h
        · rename_i b hb
          split at h
          · rename_i c hi
            split at h
            · rename_i i hcal
              rw [Bool.and_eq_true] at h
              obtain ⟨hw, h⟩ := h
              split at h
              · rename_i ev r s' hr
                exact ⟨fr, st, s, fn, b, c, i, ev, r, s', reachL_stepsL n (ReachL.start hs) hn,
                  hf, hb, hi, hcal, hw, hr, h⟩
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-! ## Instance: `nullpun.ll`'s `memcpy` -/

/-- A `memcpy`. -/
def isMemcpyB : Intrinsic → Bool
  | .memcpy => true
  | _ => false

/-- The count before and after, `6` and `6`. -/
def keeps6B (s s' : St) : Bool := s.mem.blocks.size == 6 && s'.mem.blocks.size == 6

set_option maxRecDepth 100000 in
theorem headRun_nullpun : headRun nullpunM 0 8 isMemcpyB keeps6B = true := by decide +kernel

/-- **Instance**: at the `memcpy` of the F6 program `nullpun.ll` that 8 steps reach, `beginCall`
returns, and `size_beginCall_intr` (with `inF6_nullpun`, `corrP_nullpun`) bounds the count, here
6 and 6. -/
theorem intr_reached : ∃ (fr : FnFrame) (st : List CallFrame) (s : St) (fn : Func) (b : Block)
    (c : Call) (ev : List Event) (r : CallTarget ⊕ Val) (s' : St),
    ReachL nullpunM 0 (pure []) Orc.zero (.exec (.fn fr) st, s) ∧ nullpunM.funcs[fr.fn]? = some fn ∧
    fn.blocks[fr.blk]? = some b ∧ b.insts[fr.pc]? = some (.call c) ∧
    c.callee = .intrinsic .memcpy ∧
    (letI : Who := Who.main; (beginCall {} nullpunM fn fr.env c : M (CallTarget ⊕ Val))).run
      Orc.zero s = .ret ev (.ok r, s') ∧
    s'.mem.blocks.size ≤ s.mem.blocks.size ∧ s.mem.blocks.size = 6 ∧ s'.mem.blocks.size = 6 := by
  obtain ⟨fr, st, s, fn, b, c, i, ev, r, s', hR, hf, hb, hi, hcal, hw, hr, hk⟩ :=
    headRun_sound headRun_nullpun
  have hi' : i = .memcpy := by cases i <;> first | rfl | cases hw
  subst hi'
  simp only [keeps6B, Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨fr, st, s, fn, b, c, ev, r, s', hR, hf, hb, hi, hcal, hr,
    size_beginCall_intr inF6_nullpun corrP_nullpun hf hb hi hcal fr.env Orc.zero s ev r s' hr,
    hk.1, hk.2⟩

/-! ## Mutation: `llvm.va_start` makes blocks -/

/-- A variadic function that starts its argument list, called from `@main`. Not in F6. -/
def vaM : Module := ll_text% "declare void @llvm.va_start.p0(ptr)
declare void @llvm.va_end.p0(ptr)
define i32 @f(i32 %n, ...) {
  %ap = alloca [24 x i8], align 8
  call void @llvm.va_start.p0(ptr %ap)
  call void @llvm.va_end.p0(ptr %ap)
  ret i32 0
}
define i32 @main() {
  %r = call i32 (i32, ...) @f(i32 1, i32 2)
  ret i32 %r
}
"

/-- A `va_start`. -/
def isVaStartB : Intrinsic → Bool
  | .vaStart => true
  | _ => false

/-- The count grows. -/
def growsB (s s' : St) : Bool := decide (s.mem.blocks.size < s'.mem.blocks.size)

set_option maxRecDepth 100000 in
theorem headRun_vaM : headRun vaM 1 4 isVaStartB growsB = true := by decide +kernel

/-- **Mutation**: a reached intrinsic call (`llvm.va_start`, outside F6) whose `beginCall` returns
with more blocks than it started with: `size_beginCall_intr`'s conclusion fails without its
`InF6`/`CorrP` premises. -/
theorem vaStart_grows : ∃ (fr : FnFrame) (st : List CallFrame) (s : St) (fn : Func) (c : Call)
    (ev : List Event) (r : CallTarget ⊕ Val) (s' : St),
    ReachL vaM 1 (pure []) Orc.zero (.exec (.fn fr) st, s) ∧ vaM.funcs[fr.fn]? = some fn ∧
    c.callee = .intrinsic .vaStart ∧
    (letI : Who := Who.main; (beginCall {} vaM fn fr.env c : M (CallTarget ⊕ Val))).run Orc.zero s
      = .ret ev (.ok r, s') ∧
    ¬ s'.mem.blocks.size ≤ s.mem.blocks.size := by
  obtain ⟨fr, st, s, fn, b, c, i, ev, r, s', hR, hf, -, -, hcal, hw, hr, hk⟩ :=
    headRun_sound headRun_vaM
  have hi : i = .vaStart := by cases i <;> first | rfl | cases hw
  subst hi
  exact ⟨fr, st, s, fn, c, ev, r, s', hR, hf, hcal, hr,
    Nat.not_le.mpr (of_decide_eq_true hk)⟩

end Equiv.Whole.ArgvStrLowNewRestCallIntrExamples
