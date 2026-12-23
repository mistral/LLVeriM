import SvComp.Canonical
import SvComp.TotalRules
import LLVM2Lean.IR.Own.BodyCalls

/-!
# Tests for SV-COMP global-initialisation bridges (`SvComp.InitGlobals`)

Exercises `init_globals`, `body_const_global`, and the `_own` entry bridges over
`LLVM2Lean.IR.Own.InitGlobals` and `LLVM2Lean.IR.Own.Globals` (`globalsInitOK`,
`InitGlobals.ownArr`, `InitGlobals.ownSlotI`, `InitGlobals.accessOK_read`,
`InitGlobals.accessOK_write`, `own_sep_globalArr`) across:

1. An `unreach-call` module whose `reach_error() { assert(0); }` emits three string globals
   (including an 84-byte filename global) plus a helper function — proved end-to-end as
   `CanonicalProperty`.
2. An `unreach-call` module with a constant struct/array global copied into a stack slot by
   `llvm.memcpy` (`@__const.main.x`) — verifying `init_globals`, `InitGlobals.ownArr`,
   `InitGlobals.accessOK_read`, and `own_sep_globalArr`.
3. A `no-overflow` module with a mutable `i32` global (`@x = global i32 0`) — proved end-to-end as
   `CanonicalProperty` via `init_globals`, `InitGlobals.ownSlotI`, `InitGlobals.accessOK_read`,
   `bigStepSafe_of_ltripleL_own`, `ltripleL_main_of_body_ov_own`, and `body_const_global`.
4. A module whose global initialisers store direct pointers to another global and a defined
   function (`@px = global ptr @x`, `@pf = global ptr @main`).
5. Negative check: a module with a non-static `gep` constant initialiser returns
   `globalsInitOK = false`.
-/

open Std.WP Lean.Order

namespace SvComp.Tests.InitGlobals

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp MemModel
open scoped SvComp

/-! ## 1. Multi-global `unreach-call` module (three `assert(0)` strings + helper) -/

svcomp_def strGlobalsMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

@.str = private unnamed_addr constant [2 x i8] c\"0\\00\", align 1
@.str.1 = private unnamed_addr constant [84 x i8] c\"/sources/c/firmware-common-simple/enum_int_cast_with_long_source_path_for_test.c\\00\\00\\00\\00\", align 1
@__PRETTY_FUNCTION__.reach_error = private unnamed_addr constant [19 x i8] c\"void reach_error()\\00\", align 1

define dso_local void @reach_error() {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str.1, i32 noundef 10, ptr noundef @__PRETTY_FUNCTION__.reach_error)
  unreachable
}

declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef)

define dso_local i64 @foo() {
  ret i64 -9223372036854775808
}

define dso_local i32 @main() {
  %1 = call i64 @foo()
  %2 = icmp eq i64 %1, -9223372036854775808
  br i1 %2, label %4, label %3

3:
  call void @reach_error()
  ret i32 1

4:
  ret i32 0
}
"

#guard globalsInitOK strGlobalsMod == true
#guard maxGlobalSize strGlobalsMod == 84

private theorem strGlobals_admit : admitModule {} strGlobalsMod = .ok 2 :=
  admit_of_toOption (by decide +kernel)

theorem strGlobals_init :
    TST (· = St.init) (IR.initModule strGlobalsMod) (fun _ s => InitGlobals strGlobalsMod s) :=
  init_globals strGlobals_admit (by decide +kernel)

private theorem strGlobals_foo_body (s₀ : St) :
    LTriple stL (runBM (fnBody semCfg strGlobalsMod (call {} strGlobalsMod) 1 strGlobalsMod.f1)
      (0, #[]))
      (fun _ s _ r => InBody s₀ s ∧ sepList [] r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (-9223372036854775808#64))) ∧ St.Kept s₀ s) ∧
        sepList [] r)
      (fun _ _ _ _ => False) DivPost.partial := by
  let cut : LProp → Label × Env → SemM.Assn St Event
    | R, (0, ρ), _, s, _ => ρ = #[] ∧ Body stL R [] (InBody s₀) s
    | _, _, _, _, _ => False
  refine LTriple.runBM_body cut (fun _ => 0) _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
    fun R ⟨l, ρ⟩ => ⟨fun o s hi hI => ?_⟩
  match l, hI with
  | 0, ⟨hρ, hb⟩ =>
    subst hρ
    have hblk :
        ⦃fun _ s _ => Body stL R [] (InBody s₀) s⦄
          fnBody semCfg strGlobalsMod (call {} strGlobalsMod) 1 strGlobalsMod.f1 (0, #[])
        ⦃fun v _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
            (v = .ret (.int 64 (.val (-9223372036854775808#64))) ∧ St.Kept s₀ s) ∧ sepList [] r)
            (stL.get s);
          (fun j' => ⌜(0 : Nat) < 0⌝ ⊓ cut R j',
            (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
              DivPost.partial))⦄ := by
      llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (InBody s₀) (fun _ h => h)
        DivPost.partial) R []]
      rename_i hb'; exact hb'.toPost rfl
    exact hblk.le_wp o s hi hb

private theorem strGlobals_foo_spec (tys : List Ty) (s₀ : St) :
    LTriple stL (call {} strGlobalsMod ⟨.fn 1, [], tys, {}⟩ : M Ret)
      (fun _ s _ r => (s = s₀ ∧ 1 ∉ s.active) ∧ emp r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (-9223372036854775808#64))) ∧ St.Kept s₀ s) ∧
        emp r)
      (fun _ _ _ _ => False) DivPost.partial :=
  ltripleL_call_of_body (cfg := {}) (A := fun s => s = s₀ ∧ 1 ∉ s.active) rfl
    strGlobalsMod.get_f1 rfl rfl (fun _ hs => entryFacts_nil hs.2 trivial) fun s₁ ⟨hs₁, _⟩ => by
      subst hs₁
      rw [enterR_of_unrooted s₁ rfl]
      exact (strGlobals_foo_body s₁).conseq
        (fun _ _ _ _ ⟨hs, hr⟩ => ⟨hs ▸ inBody_enter .., hr⟩)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)

private abbrev StrInMain (s₀ s : St) : Prop := InBody s₀ s ∧ 1 ∉ s.active

private theorem strInMain_kept {s₀ s₁ s₂ : St} (h : StrInMain s₀ s₁) (hk : St.Kept s₁ s₂) :
    StrInMain s₀ s₂ :=
  ⟨⟨h.1.1.kept hk, by unfold TopFrameEmpty; rw [hk.frames]; exact h.1.2⟩,
    by rw [hk.active]; exact h.2⟩

theorem strGlobals_safe :
    CanonicalProperty { property := .unreachCall, target := "reach_error" } strGlobalsMod := by
  refine canonicalProperty_of_bigStep (cfg := {}) (main := 2)
    (bigStepSafe_of_ltripleL (I := InitGlobals strGlobalsMod) strGlobals_admit strGlobals_init ?_)
  refine ltripleL_main_of_body (cfg := {}) rfl strGlobalsMod.get_f2 rfl rfl rfl
    (fun _ h => by simp [h.active]) fun s₀ h₀ => ?_
  let cut : LProp → Label × Env → SemM.Assn St Event
    | R, (0, ρ), _, s, _ => ρ = #[] ∧ Body stL R [] (StrInMain s₀) s
    | R, (2, _), _, s, _ => Body stL R [] (StrInMain s₀) s
    | _, _, _, _, _ => False
  let μ : Label × Env → Nat
    | (0, _) => 1
    | _ => 0
  have hfoo : ∀ (tys : List Ty) (F : LProp), LTriple stL (call {} strGlobalsMod ⟨.fn 1, [], tys, {}⟩ : M Ret)
      (fun _ s _ r => (StrInMain s₀ s ∧ True) ∧ F r)
      (fun v _ s _ r => (v = .ret (.int 64 (.val (-9223372036854775808#64))) ∧ StrInMain s₀ s) ∧
        F r)
      (fun _ _ _ _ => False) DivPost.partial := fun tys F =>
    (ltripleL_call_keep (Φ := StrInMain s₀) (A := fun s => 1 ∉ s.active)
      (R := St.Kept) (B := fun v => v = .ret (.int 64 (.val (-9223372036854775808#64))))
      (F := emp) (F' := fun _ => emp) (D := DivPost.partial)
      (fun _ h => h.2) (fun _ _ h hk => strInMain_kept h hk) (strGlobals_foo_spec tys) F
      (fun _ _ _ _ => False)).conseq
      (fun _ _ _ _ ⟨⟨h, _⟩, hr⟩ => ⟨h, by rwa [MProp.emp_sep]⟩)
      (fun _ _ _ _ _ ⟨hb, hΦ, hr⟩ => ⟨⟨hb, hΦ⟩, by rwa [MProp.emp_sep] at hr⟩)
      (fun _ _ _ _ h => h)
  have hbody : LTriple stL (runBM (fnBody semCfg strGlobalsMod (call {} strGlobalsMod) 2
        strGlobalsMod.f2) (0, #[]))
      (fun _ s _ r => StrInMain s₀ s ∧ sepList [] r)
      (fun _ _ s _ r => (True ∧ St.Kept s₀ s) ∧ sepList [] r)
      (fun _ _ _ _ => False) DivPost.partial := by
    refine LTriple.runBM_body cut μ _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
      fun R ⟨l, ρ⟩ => ⟨fun o s hi hI => ?_⟩
    match l, hI with
    | 0, ⟨hρ, hb⟩ =>
      subst hρ
      have hblk :
          ⦃fun _ s _ => Body stL R [] (StrInMain s₀) s⦄
            fnBody semCfg strGlobalsMod (call {} strGlobalsMod) 2 strGlobalsMod.f2 (0, #[])
          ⦃fun _ _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
              (True ∧ St.Kept s₀ s) ∧ sepList [] r) (stL.get s);
            (fun j' => ⌜μ j' < μ (0, #[])⌝ ⊓ cut R j',
              (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
                DivPost.partial))⦄ := by
        have hlate : CalleeLate.of strGlobalsMod [] false (.fn 1) = {} := by
          simp [CalleeLate.of, strGlobalsMod.get_f1]; rfl
        llvm_bwalk [LTriple.bodySpec0 (hfoo _) R []] using strGlobalsMod.get_f1, hlate
        all_goals first | rfl | (simp [μ]; done) | assumption
      exact hblk.le_wp o s hi hb
    | 2, hb =>
      have hblk :
          ⦃fun _ s _ => Body stL R [] (StrInMain s₀) s⦄
            fnBody semCfg strGlobalsMod (call {} strGlobalsMod) 2 strGlobalsMod.f2 (2, ρ)
          ⦃fun _ _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
              (True ∧ St.Kept s₀ s) ∧ sepList [] r) (stL.get s);
            (fun j' => ⌜μ j' < μ (2, ρ)⌝ ⊓ cut R j',
              (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
                DivPost.partial))⦄ := by
        llvm_bwalk [LTriple.bodySpec0 (body_popFrame_keptU s₀ (StrInMain s₀) (fun _ h => h.1)
          DivPost.partial) R []]
        rename_i hb'; exact hb'.toPost trivial
      exact hblk.le_wp o s hi hb
  exact hbody.conseq
    (fun _ s _ _ ⟨hs, hr⟩ => by
      subst hs
      refine ⟨⟨inBody_enter .., by simp [enterSt, h₀.active]⟩, hr⟩)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ h => h)

/-! ## 2. Constant-aggregate global + `llvm.memcpy` -/

svcomp_def memcpyGlobalMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

%union.u = type { i64 }

@.str = private unnamed_addr constant [2 x i8] c\"0\\00\", align 1
@__const.main.x = private unnamed_addr constant { [2 x i32] } { [2 x i32] [i32 1, i32 1] }, align 8

define dso_local void @reach_error() {
  call void @__assert_fail(ptr noundef @.str, ptr noundef @.str, i32 noundef 1, ptr noundef @.str)
  unreachable
}

declare void @__assert_fail(ptr noundef, ptr noundef, i32 noundef, ptr noundef)
declare void @llvm.memcpy.p0.p0.i64(ptr noalias writeonly captures(none), ptr noalias readonly captures(none), i64, i1 immarg)

define dso_local i32 @main() {
  %1 = alloca %union.u, align 8
  call void @llvm.memcpy.p0.p0.i64(ptr align 8 %1, ptr align 8 @__const.main.x, i64 8, i1 false)
  %2 = load i64, ptr %1, align 8
  %3 = icmp ne i64 %2, 4294967297
  br i1 %3, label %4, label %5

4:
  call void @reach_error()
  ret i32 1

5:
  ret i32 0
}
"

def constXBytes : List Byte :=
  [Byte.ofBits 1, Byte.ofBits 0, Byte.ofBits 0, Byte.ofBits 0,
   Byte.ofBits 1, Byte.ofBits 0, Byte.ofBits 0, Byte.ofBits 0]

#guard globalsInitOK memcpyGlobalMod == true
#guard globalInitBytes memcpyGlobalMod memcpyGlobalMod.globals[1]! == some constXBytes

theorem memcpyGlobal_init :
    TST (· = St.init) (IR.initModule memcpyGlobalMod) (fun _ s => InitGlobals memcpyGlobalMod s) :=
  init_globals (cfg := {}) (main := 1) (admit_of_toOption (by decide +kernel)) (by decide)

theorem memcpyGlobal_own_x {s : St} (h : InitGlobals memcpyGlobalMod s) :
    own (LLVM2Lean.IR.Own.ownArr (globalPtr 1) Perm.full constXBytes) s.mem :=
  h.ownArr 1 (Nat.lt_succ_self 1) rfl

theorem memcpyGlobal_accessOK_x {s : St} (h : InitGlobals memcpyGlobalMod s) :
    AccessOK (globOf s.mem) (globalPtr 1) 8 1 .read :=
  h.accessOK_read 1 (Nat.lt_succ_self 1) (Nat.le_refl 8) ⟨Nat.zero_lt_succ 7, Nat.mod_one _⟩

theorem memcpyGlobal_sep {s : St} (h : InitGlobals memcpyGlobalMod s) :
    own (LLVM2Lean.IR.Own.ownArr (globalPtr 0) Perm.full [Byte.ofBits 48, Byte.ofBits 0] ∗
      LLVM2Lean.IR.Own.ownArr (globalPtr 1) Perm.full constXBytes) s.mem :=
  own_sep_globalArr Nat.zero_ne_one
    (h.ownArr 0 (Nat.zero_lt_succ 1) rfl)
    (memcpyGlobal_own_x h)

/-! ## 3. Mutable `i32` global (`no-overflow`, end-to-end with `_own` entry bridges) -/

svcomp_def mutGlobalMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

@x = dso_local global i32 0, align 4

define dso_local i32 @main() {
  %1 = load i32, ptr @x, align 4
  %2 = add nsw i32 %1, 1
  ret i32 %2
}
"

#guard globalsInitOK mutGlobalMod == true

private theorem mutGlobal_admit : admitModule ovConfig mutGlobalMod = .ok 0 :=
  admit_of_toOption (by decide +kernel)

theorem mutGlobal_init :
    TST (· = St.init) (IR.initModule mutGlobalMod) (fun _ s => InitGlobals mutGlobalMod s) :=
  init_globals mutGlobal_admit (by decide)

theorem mutGlobal_ownSlotI {s : St} (h : InitGlobals mutGlobalMod s) :
    own (slotI 32 (globalPtr 0) 0#32) s.mem :=
  h.ownSlotI 0 (Nat.zero_lt_succ 0) rfl

theorem mutGlobal_accessOK_write {s : St} (h : InitGlobals mutGlobalMod s) :
    AccessOK (globOf s.mem) (globalPtr 0) 4 4 .write :=
  h.accessOK_write 0 (Nat.zero_lt_succ 0) rfl (Nat.le_refl 4) ⟨Nat.zero_lt_succ 3, Nat.mod_self 4⟩

private structure MutMainInv (s₀ s : St) : Prop where
  inBody : InBody s₀ s
  accessFree : s.accessFree = true
  table : s.addrs.globals[0]? = some (globalPtr 0)
  accR : AccessOK (globOf s.mem) (globalPtr 0) 4 4 .read

theorem mutGlobal_noOverflow :
    CanonicalProperty { property := .noOverflow, target := "reach_error" } mutGlobalMod := by
  refine canonicalProperty_of_bigStep (cfg := ovConfig) (main := 0)
    (bigStepSafe_of_ltripleL_own (I := InitGlobals mutGlobalMod)
      (F := slotI 32 (globalPtr 0) 0#32) (QE := fun _ _ _ _ => False)
      mutGlobal_admit mutGlobal_init
      (fun _ h => mutGlobal_ownSlotI h) (fun _ _ _ _ h => h.elim) ?_)
  refine ltripleL_main_of_body_ov_own mutGlobalMod.get_f0 rfl rfl
    (fun _ h => by simp [h.active]) fun s₀ h₀ => ?_
  let cut : LProp → Label × Env → SemM.Assn St Event
    | R, (0, ρ), _, s, _ => ρ = #[] ∧ Body stL R [slotI 32 (globalPtr 0) 0#32] (MutMainInv s₀) s
    | _, _, _, _, _ => False
  have hbody : LTriple stL (runBM (fnBodyOv semCfg mutGlobalMod (call ovConfig mutGlobalMod) 0
        mutGlobalMod.f0) (0, #[]))
      (fun _ s _ r => MutMainInv s₀ s ∧ sepList [slotI 32 (globalPtr 0) 0#32] r)
      (fun _ _ s _ r => (True ∧ St.Kept s₀ s) ∧ sepList [slotI 32 (globalPtr 0) 0#32] r)
      (fun _ _ _ _ => False) DivPost.partial := by
    refine LTriple.runBM_body cut (fun _ => 0) _ (fun R _ _ _ h => ⟨rfl, Body.ofPre h⟩)
      fun R ⟨l, ρ⟩ => ⟨fun o s hi hI => ?_⟩
    match l, hI with
    | 0, ⟨hρ, hb⟩ =>
      subst hρ
      have hblk :
          ⦃fun _ s _ => Body stL R [slotI 32 (globalPtr 0) 0#32] (MutMainInv s₀) s⦄
            fnBodyOv semCfg mutGlobalMod (call ovConfig mutGlobalMod) 0 mutGlobalMod.f0 (0, #[])
          ⦃fun _ _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun r =>
              (True ∧ St.Kept s₀ s) ∧ sepList [slotI 32 (globalPtr 0) 0#32] r) (stL.get s);
            (fun j' => ⌜(0 : Nat) < 0⌝ ⊓ cut R j',
              (fun _ s _ => MemModel.Wf (stL.get s) ∧ FVM.Memory.own (R ∗ fun _ => False) (stL.get s),
                DivPost.partial))⦄ := by
        llvm_bwalk [
          LTriple.bodySpec0
            (body_const_global 0 (MutMainInv s₀) (fun _ h => h.table) DivPost.partial)
            R [slotI 32 (globalPtr 0) 0#32],
          LTriple.bodySpecAtLit
            (body_loadInt_slot (wd := 32) (by omega) 0#32 (show 4 < 2 ^ 64 by omega) (MutMainInv s₀)
              (fun _ h => h.accR) DivPost.partial)
            R [slotI 32 (globalPtr 0) 0#32] [slotI 32 (globalPtr 0) 0#32] [] [] rfl rfl,
          LTriple.bodySpec0 (body_popFrame_keptU s₀ (MutMainInv s₀) (fun _ h => h.inBody)
            DivPost.partial) R [slotI 32 (globalPtr 0) 0#32]]
        all_goals first
          | omega
          | (rename_i h; exact absurd (by simp [InRange] : InRange 32 1) h)
          | (rename_i hb'; exact hb'.toPost trivial)
          | (rename_i hb'; exact hb'.facts.accessFree)
      exact hblk.le_wp o s hi hb
  exact hbody.conseq
    (fun _ s _ _ ⟨hs, hr⟩ => by
      subst hs
      refine ⟨⟨inBody_enter .., accessFree_enterSt h₀.accessFree _ rfl,
        h₀.globals_addrs 0 (Nat.zero_lt_succ 0), ?_⟩, by simpa [sepList, MProp.sep_emp] using hr⟩
      exact h₀.accessOK_read 0 (Nat.zero_lt_succ 0) (Nat.le_refl 4)
        ⟨Nat.zero_lt_succ 3, Nat.mod_self 4⟩)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ h => h)

/-! ## 4. Pointer-initialised globals (`.global` and `.func` initialisers) -/

svcomp_def ptrGlobalMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

@x = dso_local global i32 15, align 4
@px = dso_local global ptr @x, align 8
@pf = dso_local global ptr @main, align 8

define dso_local i32 @main() {
  ret i32 0
}
"

#guard globalsInitOK ptrGlobalMod == true

theorem ptrGlobal_init :
    TST (· = St.init) (IR.initModule ptrGlobalMod) (fun _ s => InitGlobals ptrGlobalMod s) :=
  init_globals (cfg := {}) (main := 0) (admit_of_toOption (by decide +kernel)) (by decide)

/-! ## 5. Negative check: non-static `gep` constant initialiser -/

svcomp_def gepGlobalMod "
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-pc-linux-gnu\"

@arr = dso_local global [4 x i32] [i32 1, i32 2, i32 3, i32 4], align 16
@mid = dso_local global ptr getelementptr inbounds ([4 x i32], ptr @arr, i64 0, i64 2), align 8

define dso_local i32 @main() {
  ret i32 0
}
"

#guard globalsInitOK gepGlobalMod == false

end SvComp.Tests.InitGlobals
