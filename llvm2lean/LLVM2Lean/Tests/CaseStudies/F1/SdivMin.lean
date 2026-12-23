import LLVM2Lean.Tests.CaseStudies.Kit.Eval.Eval
import LLVM2Lean.Tests.CaseStudies.Kit.Eval.UB
import LLVM2Lean.Tests.Bench.B2.Common
import Std.Tactic.Do
import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.IR.Own.VCGen
import LLVM2Lean.IR.Own.CallUnrooted
import LLVM2Lean.IR.Own.Bridge
import LLVM2Lean.Tests.Bench.OwnTests.Concrete

/-!
# F1 `sdiv_min`: a proved bug (UB presence, `-O2`)

```c
__attribute__((noinline)) int quot(int a, int b) { return a / b; }
int main(void) {
  printf("%d\n", quot(7, -2));
  printf("%d\n", quot(-2147483647 - 1, -1));
  return 0;
}
```

`bench/cases/f1/ll/sdiv_min.O2.ll` (clang 23.1.5, `-O2`), card
`bench/cases/f1/sdiv_min.yaml`, target `quot_ub_presence`. `quot` keeps `sdiv i32 %a, %b`;
`INT_MIN / -1` overflows, immediate UB (LangRef c46feed: `sdiv`). Functions: `f0` = `quot`,
`f1` = `main`.

**By evaluation** (`decide +kernel` on the fuelled driver, `LLVM2Lean.Tests.CaseStudies.Kit.Eval.Eval`):
* `quot_ub_presence`: no safety from every state with nothing active: `quot(INT_MIN, -1)`'s run
  from the state initialisation builds ends in UB, which the statement does not record;

**By the program logic**, over owned memory: `quot`'s body at `(INT_MIN, -1)` is walked by
`llvm_lvcgen` (one block, `LTriple.runBM_one`), every run ending in `sdiv`'s UB
(`quot_ub_body`); the call from the body by the entry rule of a function that roots no argument
(`quot_ub_local`). The whole-state triple follows through `IR/Own/Bridge.lean`, with `Mem.Wf` at
the call (`quot_ub_triple`), and from it `HasUB` and the facade's failure.

`main`'s run (it prints `quot(7, -2)` first) is evaluated in `LLVM2Lean/Tests/CaseStudies/Eval/Memory.lean`
(`sdiv_main_ub_run`, `sdiv_main_not_safe`); the card's recorded run (`summary.tsv`) reports `main`'s UB.
-/

open Lean.Order Std.WP LLVM2Lean FVM LLVM2Lean.IR FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own
open CaseStudies.Kit.Eval
open BenchProofs.OwnTests.Concrete (Applies)

namespace CaseStudies.F1.SdivMin

ll_def sdivMod "; ModuleID = 'src/sdiv_min.c'
source_filename = \"src/sdiv_min.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

@.str = private unnamed_addr constant [4 x i8] c\"%d\\0A\\00\", align 1

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local noundef i32 @quot(i32 noundef %a, i32 noundef %b) local_unnamed_addr #0 {
entry:
  %div = sdiv i32 %a, %b
  ret i32 %div
}

; Function Attrs: nofree nounwind uwtable
define dso_local noundef i32 @main() local_unnamed_addr #1 {
entry:
  %call = tail call i32 @quot(i32 noundef 7, i32 noundef -2)
  %call1 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call)
  %call2 = tail call i32 @quot(i32 noundef -2147483648, i32 noundef -1)
  %call3 = tail call i32 (ptr, ...) @printf(ptr noundef nonnull dereferenceable(1) @.str, i32 noundef %call2)
  ret i32 0
}

; Function Attrs: nofree nounwind
declare noundef i32 @printf(ptr noundef readonly captures(none), ...) local_unnamed_addr #2

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { nofree nounwind uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { nofree nounwind \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }

!llvm.module.flags = !{!0, !1, !2}
!llvm.ident = !{!3}
!llvm.errno.tbaa = !{!4}

!0 = !{i32 8, !\"PIC Level\", i32 2}
!1 = !{i32 7, !\"PIE Level\", i32 2}
!2 = !{i32 7, !\"uwtable\", i32 2}
!3 = !{!\"clang version 23.1.5 (https://github.com/llvm/llvm-project 392dfff97d29b59d77e5cac6d4b6ef2585fe7117)\"}
!4 = !{!5, !6, i64 0}
!5 = !{!\"__libc_errno\", !6, i64 0}
!6 = !{!\"int\", !7, i64 0}
!7 = !{!\"omnipotent char\", !8, i64 0}
!8 = !{!\"Simple C/C++ TBAA\"}
"

/-- `quot`'s call with `a`, `b`. -/
abbrev quotCall (a b : BitVec 32) : CallTarget := ⟨.fn 0, [.int 32 (.val a), .int 32 (.val b)], [], {}⟩

/-- The start state: what initialisation builds; nothing is active there. -/
theorem initState_active : (initState sdivMod).active = [] := by decide +kernel

/-- **`quot_ub_presence` (by evaluation): no safety from every state with nothing active.**
`quot(INT_MIN, -1)` is not safe from every state with nothing active: from the one initialisation
builds, its run at the zero oracle ends in UB (`HasUB`); the statement does not record that run. -/
theorem quot_ub_presence {T : AATable} :
    ∃ a b : BitVec 32, ¬ ∀ s₀ : St, s₀.active = [] →
      haveI : Who := Who.main; SafeCall sdivMod T (quotCall a b) s₀ :=
  letI : Who := Who.main
  ⟨BitVec.intMin 32, -1, fun h => not_safeCallAt_of_ubWhy (o := Orc.zero) (fuel := 10000)
    (why := "sdiv: divisor may be zero, or INT_MIN / -1") (by decide +kernel)
    (h _ initState_active).strip⟩


/-! ## By the program logic: every oracle, every state where `quot` is not active, any module -/

section
variable {w : Who}

/-- The arguments of `quot(a, b)`. -/
def args (a b : BitVec 32) : List Val := [.int 32 (.val a), .int 32 (.val b)]

/-- `sdiv`'s UB reason. -/
abbrev sdivWhy : String := "sdiv: divisor may be zero, or INT_MIN / -1"

/-- **`quot`'s body at `(INT_MIN, -1)`, over owned memory**: every run ends in `sdiv`'s UB. -/
theorem quot_ub_body (mdl : Module) (g : FnId) (call : CallTarget → M Ret) :
    LTriple stL (runBM (fnBody {} mdl call g sdivMod.f0) (0, (args (BitVec.intMin 32) (-1)).toArray))
      (fun _ s _ r => TopFrameEmpty s.mem ∧ MProp.emp r) (fun _ _ _ _ _ => False)
      (fun e _ _ r => e = .ub sdivWhy ∧ MProp.emp r) DivPost.total := by
  refine LTriple.runBM_one ?_
  simp only [args]
  llvm_lvcgen
  vcs_eq 0

/-- **`quot(INT_MIN, -1)`'s call over owned memory**, in any module whose function `g` is this
`quot`: from a caller state where `quot` is not active, every run halts in `sdiv`'s UB; any owned
memory passes it. -/
theorem quot_ub_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some sdivMod.f0)
    (tys : List Ty) :
    LTriple stL (Module.call {} mdl ⟨.fn g, args (BitVec.intMin 32) (-1), tys, {}⟩ : M Ret)
      (fun _ s _ r => g ∉ s.active ∧ MProp.emp r) (fun _ _ _ _ _ => False)
      (fun e _ _ r => e = .ub sdivWhy ∧ MProp.emp r) DivPost.total :=
  ltripleL_call_unrooted (cfg := {}) hg rfl rfl
    (fun _ hs => ⟨NorecOK.of_not_mem hs, .cons (Or.inl rfl) (.cons (Or.inl rfl) (.nil _ _)), trivial⟩)
    fun _ _ => (quot_ub_body mdl g _).pre fun _ _ _ _ ⟨⟨_, ht⟩, he⟩ => ⟨ht, he⟩

/-- **`quot(INT_MIN, -1)` ends in UB** (total correctness of a bug): in any module whose function
`g` is this `quot`, from any caller state where `quot` is not active and the memory is well
formed, every run of the call halts in `sdiv`'s UB. -/
theorem quot_ub_triple (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some sdivMod.f0)
    (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ s.mem.Wf⦄
      Module.call {} mdl ⟨.fn g, args (BitVec.intMin 32) (-1), tys, {}⟩
    ⦃fun _ _ _ _ => False; UBE sdivWhy⦄ :=
  triple_of_ltripleL (quot_ub_local mdl g hg tys)
    (fun _ s _ ⟨_, hg', hw⟩ => ⟨hw, own_mono (fun _ he => ⟨hg', he⟩) (own_emp s.mem)⟩)
    (fun _ _ _ _ _ _ _ _ _ ho => own_elim ho fun _ h => h)
    (fun _ _ _ _ _ _ _ _ ho => own_elim ho fun _ h => h.1)

/-- **`quot_ub_presence` by the program logic**: an input reaches UB at every oracle, from every
state where `quot` is not active and the memory is well formed, in every module containing `quot`
(`HasUB`). -/
theorem quot_ub_presence_wp (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some sdivMod.f0)
    (s₀ : St) (hna : g ∉ s₀.active) (hw : s₀.mem.Wf) (o : Orc) :
    HasUB {} mdl o .direct (.call ⟨.fn g, args (BitVec.intMin 32) (-1), [], {}⟩ [], s₀) :=
  hasUB_of_triple (P := fun s => g ∉ s.active ∧ s.mem.Wf) (quot_ub_triple mdl g hg [] s₀)
    ⟨hna, hw⟩ .direct o

/-- The same as the facade: `quot(INT_MIN, -1)` is not safe (`SafeCall`, at every alias table)
from any state where it is not active and the memory is well formed. -/
theorem quot_not_safe {T : AATable} (s₀ : St) (hna : 0 ∉ s₀.active) (hw : s₀.mem.Wf) :
    ¬ SafeCall sdivMod T (quotCall (BitVec.intMin 32) (-1)) s₀ :=
  SafeCall.not_of_not_strip (not_safeCallAt_of_triple (P := fun s => 0 ∉ s.active ∧ s.mem.Wf)
    (quot_ub_triple sdivMod 0 rfl [] s₀) ⟨hna, hw⟩)

/-! ### The native contracts apply at a concrete state

The body inside the call from the empty state (one frame pushed), the call from the empty state,
and the facade's failure there. -/

example (call : CallTarget → M Ret) :
    Applies (quot_ub_body (w := w) sdivMod 0 call) BenchProofs.B1.s₁ := by
  concrete_applies

example : Applies (quot_ub_local (w := w) sdivMod 0 rfl []) BenchProofs.B1.stEmpty := by
  concrete_applies

example : ¬ SafeCall sdivMod sdivMod.aa (quotCall (BitVec.intMin 32) (-1))
    BenchProofs.B1.stEmpty :=
  quot_not_safe _ List.not_mem_nil Mem.Wf.empty

end

end CaseStudies.F1.SdivMin
