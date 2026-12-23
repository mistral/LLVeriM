import Equiv.Whole.ArgvStrStepMemIntr
import Equiv.Whole.ArgvStrStepMemOfExamples

/-!
# Rule 6 for the memory intrinsics' arm

**Instances** (`memset_reached`, `memcpy_reached`). `memIntrM` is a `@main(i32 %argc, ptr %argv)`
that `memset`s one stack array and `memcpy`s it into another:

```
%a = alloca [4 x i8]
%b = alloca [4 x i8]
call void @llvm.memset.p0.i64(ptr %a, i8 7, i64 4, i1 false)           ; step 3
call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %a, i64 4, i1 false)      ; step 4
```

From the `"todo"` set-up at `ArgvStrSimExamples.oM` (string block `3`), 3 (4) machine steps reach the
`memset` (`memcpy`). There the head instruction has the shape `memIntrSite_F6` gives on F6 (no
attributes, `tail` none, four plain arguments, the last the literal `i1 false`: `siteB`), both
`MemStrHyp 3` fields hold (the accessed pointers are into the alive `alloca` blocks `5` and `6`),
and `memIntrArm_at`, the arm's body, gives the step's `SS … Eq` at block `3` from the seam
`IntrExecStmt`. Every run is evaluated in the kernel (`decide +kernel`).

Scope: `memIntrM` is LLVM2Lean's module of an inline text (`ll_text%`); there is no Vellvm dump of it
in the sandbox, so `InF6`/`CorrP` are not stated here, and the instance goes through
`memIntrArm_at` (the arm after `memIntrSite_F6`), not `memIntrArm_of_exec`.

**Mutation** (`not_memStrHyp_argv`). `memArgvM` loads `argv[0]` and `memset`s its first byte. The
configuration 2 steps reach is a `MemIntrG` state (a `memset` call), but its accessed pointer is
into the string block `3`, so `MemStrHyp 3` fails there: the arm's premise `MemStrHyp.acc` (hence
`IntrExecStmt`'s `AccValStr`) is what keeps writes off the string block.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrStepMemIntrExamples

open Equiv.Whole.ArgvStrEq
open Equiv.Whole.ArgvStrSimExamples (oM)
open Equiv.Whole.ArgvStrStepMemOfExamples (memHypB memStrHyp_of_B)
open Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples (stepsL reachL_stepsL)
open Equiv.Whole.GlueF6Full (argcArgsL)
open Equiv.Whole (mainSetupG ReachL)

/-- `memset` one stack array, `memcpy` it into another, read a byte back. -/
def memIntrM : Module := ll_text% "declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @main(i32 %argc, ptr %argv) {
  %a = alloca [4 x i8], align 1
  %b = alloca [4 x i8], align 1
  call void @llvm.memset.p0.i64(ptr %a, i8 7, i64 4, i1 false)
  call void @llvm.memcpy.p0.p0.i64(ptr %b, ptr %a, i64 4, i1 false)
  %p = getelementptr [4 x i8], ptr %b, i64 0, i64 2
  %v = load i8, ptr %p, align 1
  %r = zext i8 %v to i32
  ret i32 %r
}
"

/-- The mutation: `memset` of `argv[0]`'s first byte. -/
def memArgvM : Module := ll_text% "declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
define i32 @main(i32 %argc, ptr %argv) {
  %s = load ptr, ptr %argv, align 8
  call void @llvm.memset.p0.i64(ptr %s, i8 0, i64 1, i1 false)
  ret i32 0
}
"

/-! ## The site's shape, decided -/

/-- A plain operand (`OpdPlain`). -/
def plainB : Opd → Bool
  | .loc _ => true
  | .const (.int ..) | .const (.poison _) | .const (.undef _) | .const (.null _)
  | .const (.zero _) | .const (.global ..) | .const (.func _) | .const (.extern _) => true
  | _ => false

theorem opdPlain_of_B {a : Opd} (h : plainB a = true) : OpdPlain a := by
  unfold plainB at h
  split at h
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl, .int _ _⟩
  · exact .inr ⟨_, rfl, .poison _⟩
  · exact .inr ⟨_, rfl, .undef _⟩
  · exact .inr ⟨_, rfl, .null _⟩
  · exact .inr ⟨_, rfl, .zero _⟩
  · exact .inr ⟨_, rfl, .global _ _⟩
  · exact .inr ⟨_, rfl, .func _⟩
  · exact .inr ⟨_, rfl, .decl _⟩
  · cases h

/-- The literal `i1 false`. -/
def falseLitB : Opd → Bool
  | .const (.int w k) => w == 1 && k.toNat == 0
  | _ => false

theorem falseLit_of_B {a : Opd} (h : falseLitB a = true) : a = .const (.int 1 0) := by
  unfold falseLitB at h
  split at h
  · rename_i w k
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hk⟩ := h
    rw [show k = 0 from BitVec.eq_of_toNat_eq (by simpa using hk)]
  · cases h

/-- `memIntrSite_F6`'s conclusion at a call, as a `Bool`. -/
def siteB (c : Call) : Bool :=
  match c with
  | ⟨.intrinsic i, _, [a0, a1, a2, a3], fa, ra, tk, md, cc⟩ =>
    (i == .memcpy || i == .memmove || i == .memset) && (tk == .none || tk == .notail) &&
      fa == {} && ra == {} && md == {} && cc.isNone &&
      [a0, a1, a2, a3].all (fun a => a.attrs == {} && plainB a.val) && falseLitB a3.val
  | _ => false

theorem site_of_B {c : Call} (h : siteB c = true) :
    ∃ i fty la0 la1 la2 la3 tk, c = ⟨.intrinsic i, fty, [la0, la1, la2, la3], {}, {}, tk, {}, none⟩ ∧
      (i = .memcpy ∨ i = .memmove ∨ i = .memset) ∧ (tk = .none ∨ tk = .notail) ∧
      (∀ a ∈ [la0, la1, la2, la3], a.attrs = {} ∧ OpdPlain a.val) ∧
      la3.val = .const (.int 1 0) := by
  unfold siteB at h
  split at h
  · rename_i i fty a0 a1 a2 a3 fa ra tk md cc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hi, htk⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ha⟩, hv⟩ := h
    refine ⟨i, fty, a0, a1, a2, a3, tk, rfl, or_assoc.mp hi, htk, fun a hm => ?_, falseLit_of_B hv⟩
    have := List.all_eq_true.mp ha a hm
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1, opdPlain_of_B this.2⟩
  · cases h

/-- The head instruction is a call with `siteB`'s shape. -/
def headSiteB : Option Inst → Bool
  | some (.call c) => siteB c
  | _ => false

/-! ## Reached instances -/

/-- The decidable form: `initModule` gives the string block `3`; the `"todo"` set-up and `n` machine
steps reach a function frame whose head satisfies `want` and `headSiteB`, where both `MemStrHyp 3`
fields hold. -/
def reachedB (m : Module) (n : Nat) (want : Option Inst → Bool) : Bool :=
  match (letI : Who := Who.main; (IR.initModule m : M Unit)).run oM St.init with
  | .ret _ (.ok (), s1) =>
    match (mainSetupG m 0 (argcArgsL "todo")).run oM St.init with
    | .ret _ (.ok c, s0) =>
      match stepsL m oM n (.call c rootStack, s0) with
      | some (.exec (.fn fr) _, s) =>
        s1.mem.blocks.size == 3 && want (headInst m fr) && headSiteB (headInst m fr) &&
          memHypB m 3 oM fr s
      | _ => false
    | _ => false
  | _ => false

/-- **A reached memory-intrinsic step** of `m` at a head satisfying `want`: `ReachL` from the
`"todo"` set-up at `oM`, a `MemIntrG` state, both `MemStrHyp 3` fields, and the step's `SS … Eq` at
the string block `3`. -/
def MemIntrReached (m : Module) (want : Option Inst → Bool) : Prop :=
  ∃ (fr : FnFrame) (st : List CallFrame) (s : St),
    ReachL m 0 (argcArgsL "todo") oM (.exec (.fn fr) st, s) ∧ want (headInst m fr) = true ∧
    MemIntrG m (.exec (.fn fr) st) ∧ MemStrHyp m 3 oM (.exec (.fn fr) st, s) ∧
    SS 3 oM (· = s) Eq (haveI : Who := Who.main;
        (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main;
        (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))

/-- The step at a reached memory-intrinsic configuration, by the arm's body `memIntrArm_at`. -/
theorem memIntrReached_of_B (hX : IntrExecStmt) {m : Module} {n : Nat} {want : Option Inst → Bool}
    (h : reachedB m n want = true) : MemIntrReached m want := by
  unfold reachedB at h
  split at h
  · split at h
    · rename_i l0 c s0 hs
      split at h
      · rename_i fr st s h3
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨⟨-, hw⟩, hsite⟩, hm⟩ := h
        have hH := memStrHyp_of_B (st := st) hm
        unfold headSiteB headInst at hsite
        cases hf : m.funcs[fr.fn]? with
        | none => simp [hf] at hsite
        | some fn =>
          cases hb : fn.blocks[fr.blk]? with
          | none => simp [hf, hb] at hsite
          | some b =>
            cases hi : b.insts[fr.pc]? with
            | none => simp [hf, hb, hi] at hsite
            | some ins =>
              cases ins with
              | call c =>
                simp only [hf, hb, hi, Option.bind_eq_bind, Option.bind_some] at hsite
                obtain ⟨i, fty, la0, la1, la2, la3, tk, rfl, hii, htk, harg, hvol⟩ :=
                  site_of_B hsite
                refine ⟨fr, st, s, reachL_stepsL n (ReachL.start hs) h3, hw,
                  ⟨fn, b, _, hf, hb, hi, ?_⟩, hH,
                  memIntrArm_at hX hf hb hi hii htk harg hvol hH⟩
                rcases hii with rfl | rfl | rfl <;> rfl
              | _ => simp [hf, hb, hi] at hsite
      · simp at h
    · simp at h
  · simp at h

/-- A `memset` head. -/
def isMemsetB : Option Inst → Bool
  | some (.call c) => match c.callee with
    | .intrinsic .memset => true
    | _ => false
  | _ => false

/-- A `memcpy` head. -/
def isMemcpyB : Option Inst → Bool
  | some (.call c) => match c.callee with
    | .intrinsic .memcpy => true
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
theorem reachedB_memset : reachedB memIntrM 3 isMemsetB = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem reachedB_memcpy : reachedB memIntrM 4 isMemcpyB = true := by decide +kernel

/-- **Reached instance, `memset`**: `memIntrM`'s `memset(%a, 7, 4, false)`, given the seam. -/
theorem memset_reached (hX : IntrExecStmt) : MemIntrReached memIntrM isMemsetB :=
  memIntrReached_of_B hX reachedB_memset

/-- **Reached instance, `memcpy`**: `memIntrM`'s `memcpy(%b, %a, 4, false)`, given the seam. -/
theorem memcpy_reached (hX : IntrExecStmt) : MemIntrReached memIntrM isMemcpyB :=
  memIntrReached_of_B hX reachedB_memcpy

/-! ## Mutation: an intrinsic writing into the string block -/

/-- Some accessed operand of the head evaluates to a pointer into block `sb`. -/
def inSbB (m : Module) (sb : BlockId) (o : Orc) (fr : FnFrame) (s : St) : Bool :=
  match headInst m fr with
  | some i => (accOpds i).any fun op =>
    match (letI : Who := Who.main; (Opd.eval fr.env op : M Val)).run o s with
    | .ret _ (.ok (.ptr (.val r)), _) => r.blk == sb
    | _ => false
  | none => false

theorem not_memStrHyp_of_inSbB {m : Module} {sb : BlockId} {o : Orc} {fr : FnFrame}
    {st : List CallFrame} {s : St} (h : inSbB m sb o fr s = true) :
    ¬ MemStrHyp m sb o (.exec (.fn fr) st, s) := by
  intro hH
  unfold inSbB at h
  split at h
  · rename_i i hi
    obtain ⟨op, hop, h⟩ := List.any_eq_true.mp h
    split at h
    · rename_i l r s' hr
      simp only [beq_iff_eq] at h
      rcases hH.acc fr st i rfl hi op hop _ ⟨l, s', hr⟩ with ⟨r', he, hne, -⟩ | he
      · cases he; exact hne h
      · cases he
    · cases h
  · cases h

/-- The decidable form: the `"todo"` set-up and `n` steps reach a function frame of `m` at a call
of `memcpy`, `memmove` or `memset`, an accessed operand of which is into the string block `3`. -/
def mutB (m : Module) (n : Nat) : Bool :=
  match (mainSetupG m 0 (argcArgsL "todo")).run oM St.init with
  | .ret _ (.ok c, s0) =>
    match stepsL m oM n (.call c rootStack, s0) with
    | some (.exec (.fn fr) _, s) =>
      decide (strKind m (.exec (.fn fr) []) = .mem) && headSiteB (headInst m fr) && inSbB m 3 oM fr s
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
theorem mutB_argv : mutB memArgvM 2 = true := by decide +kernel

/-- **Mutation**: `memArgvM`'s `memset(argv[0], 0, 1, false)` is reached at a memory-intrinsic call
(`siteB`), but `MemStrHyp 3` fails there: its pointer is into the string block. -/
theorem not_memStrHyp_argv : ∃ (fr : FnFrame) (st : List CallFrame) (s : St),
    ReachL memArgvM 0 (argcArgsL "todo") oM (.exec (.fn fr) st, s) ∧
    headSiteB (headInst memArgvM fr) = true ∧ ¬ MemStrHyp memArgvM 3 oM (.exec (.fn fr) st, s) := by
  have h := mutB_argv
  unfold mutB at h
  split at h
  · rename_i l0 c s0 hs
    split at h
    · rename_i fr st s h3
      simp only [Bool.and_eq_true] at h
      exact ⟨fr, st, s, reachL_stepsL 2 (ReachL.start hs) h3, h.1.2, not_memStrHyp_of_inSbB h.2⟩
    · simp at h
  · simp at h

end Equiv.Whole.ArgvStrStepMemIntrExamples
