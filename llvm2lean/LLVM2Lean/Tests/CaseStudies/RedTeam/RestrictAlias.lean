import LLVM2Lean.Frontend.LLDef
import LLVM2Lean.Tests.CaseStudies.Kit.Eval.Eval
import LLVM2Lean.IR.Concurrency.Safety
import LLVM2Lean.IR.Progress.Budget
import LLVM2Lean.Tests.Bench.B2.AddAll
import FVM.Core.Memory.ProgBare
import LLVM2Lean.IR.Progress.Noalias
import LLVM2Lean.IR.Own.Noalias
import FVM.Core.Trace.Step

/-!
# Red team, target 1: `restrict_alias` at `-O1` (family F2)

```c
__attribute__((noinline)) void accum(int *restrict dst, const int *restrict src) {
  *dst += *src;
  *dst += *src;
}
int main(void) { int x = 3; accum(&x, &x); return x; }
```

`bench/cases/f2/ll/restrict_alias.O1.ll` (clang 23.1.5 `-O1`), card `bench/cases/f2/restrict_alias.yaml`.
Functions: 0 `@accum`, 1 `@main`. `@accum`'s parameters are both `noalias`; `x` is modified through
`%dst` during the call and read through `%src`, which is not based on `%dst`: UB
(`LangRef c46feed:1511-1520`). `noalias` on definitions is checked
under `SemCfg.noaliasExact`, on by default (the safety claim `SafeCall`, and `SafeCallStrip`) and
off at `SemCfg.relaxed` (the named relaxation `SafeCallRelaxed`, `IR/Progress/Noalias.lean`; docs:
attributes and operand bundles, "noalias as a caller assumption").

**Which part of the facade carries the assumption.** `SafeCallAt cfg m c s₀`
(`IR/Progress/Violation.lean`) and `SafeCallWithinAt cfg b m c s₀` (`IR/Progress/Budget.lean`)
have no hypothesis about `noalias`: the assumption is the configuration argument, `cfg.noaliasExact =
false`, which `SemCfg.relaxed` sets (the configuration of `SafeCallRelaxed`; the default `{}` sets
it `true`). `ParamAttrs.rooted` (`IR/Sem/Frame.lean`) roots a `noalias` parameter only under
`cfg.noaliasExact`. Nothing in the relaxed statement is false for this program.
* At `SemCfg.relaxed` the run of `main` at the zero oracle returns (9 in the card's run), and a run
  that returns is safe at its oracle (`safeAt_of_okEnd`): the UB is not seen (`main_safeAt`),
  within a stack budget too (`main_safeAt_budget`).
* Under the exact check (the default `{}`, `SemCfg.exact`) the same run ends in UB
  ("noalias: a byte modified and accessed both through the parameter and not"), which refutes the
  safety claims `SafeCall` and `SafeCallWithin` at every alias table (`main_not_safeX`,
  `main_not_safeWithinX`, by `not_safeCallAt_of_ubWhy`: the kernel evaluates the run, its `alloca`
  included).
* The threaded facade `Module.SafeThreads` is false for the module whatever the configuration:
  its conjunct `noProgressDuties` excludes `mustprogress` (`restrict_not_safeThreads`). The module
  does not spawn, so its `noalias` parameters are no limit (`Module.noForeignLimits`); under
  `SemCfg.noaliasExact` they are judged by the step and on the graph (`NoXViol`), at
  `SemCfg.relaxed` not at all (docs: attributes and operand bundles, "noalias as a caller
  assumption").

**At every oracle, by the program logic** (`accum_alias_safe`): `SafeCallRelaxed` holds for the call
`accum(p, p)` of this module's `@accum`, from any state where `accum` is not active, the caller's
activations restrict no untagged access (`untaggedFree`, `IdsBelow`, as B2's `add_all_spec`), `p`
(untagged) points to a writable `int` and the memory is well-formed: the call that violates both
`noalias` parameters is safe. Its native contract (`acc_local`) owns the `int` by its value
(`ownReadsG`); both parameters' pointers, rooted at the entry, load it (`ltripleL_loadInt32At`),
and each access's effect check is the access policy's request (`ltripleL_checkInstEffect_pol`),
which the activations let pass with the state unchanged (`AccInv`); the call leaves `v + 2v`
there. `main`'s own proof (its `alloca`,
`llvm.lifetime.*`, the call from a `memory(none)` caller, the frame with an `alloca` at `ret`) is
not written.

**Under the exact check, at every oracle, by the program logic** (`accum_alias_unsafeX`): the
same call `accum(p, p)` from the same states is not `SafeCall`, at any alias table (nor
`SafeCallStrip`). Its native contract
(`acc_local_ub`) ends in UB at every oracle, owning the same `int`: entered at `SemCfg.exact`, both
parameters' shadows are `noalias` on `p`'s block, their ledgers empty; the load through `src` and
the load through `dst` pass the policy, each updating both ledgers (`ltripleL_checkLoad_polTo`, a
fact per stage, `AccX`); the policy refuses the store through `dst`, which finds the bytes read
through `dst` and through `src`, not based on `dst`, and modifies them (`dst`'s ledger,
`polRefuses_of_naRefuses`, `ltripleL_checkStore_refused`). The original call statement
(`acc_call_ub`) is read from it (`triple_of_ltripleL`). The module has `noalias` parameters
(`rMod_noNoaliasParams`), so `accum_alias_safe` does not transfer to the default configuration
(`SafeCallStrip.of_relaxed` does not apply); it stays, as the record of what the relaxed
configuration assumes.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.Concurrency FVM.Memory.Binding FVM.Memory.WeakModels FVM.Memory.Races CaseStudies.Kit.Eval

namespace CaseStudies.RedTeam.RestrictAlias

ll_def rMod "; ModuleID = 'src/restrict_alias.c'
source_filename = \"src/restrict_alias.c\"
target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"

; Function Attrs: mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable
define dso_local void @accum(ptr noalias nofree noundef captures(none) %dst, ptr noalias nofree noundef readonly captures(none) %src) local_unnamed_addr #0 {
entry:
  %0 = load i32, ptr %src, align 4, !tbaa !9
  %1 = load i32, ptr %dst, align 4, !tbaa !9
  %reass.add = shl i32 %0, 1
  %add1 = add i32 %1, %reass.add
  store i32 %add1, ptr %dst, align 4, !tbaa !9
  ret void
}

; Function Attrs: mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable
define dso_local i32 @main() local_unnamed_addr #1 {
entry:
  %x = alloca i32, align 4
  call void @llvm.lifetime.start.p0(ptr nonnull %x) #3
  store i32 3, ptr %x, align 4, !tbaa !9
  call void @accum(ptr noundef nonnull %x, ptr noundef nonnull %x)
  %0 = load i32, ptr %x, align 4, !tbaa !9
  call void @llvm.lifetime.end.p0(ptr nonnull %x) #3
  ret i32 %0
}

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.start.p0(ptr captures(none)) #2

; Function Attrs: mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite)
declare void @llvm.lifetime.end.p0(ptr captures(none)) #2

attributes #0 = { mustprogress nofree noinline norecurse nosync nounwind willreturn memory(argmem: readwrite) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #1 = { mustprogress nofree norecurse nosync nounwind willreturn memory(none) uwtable \"min-legal-vector-width\"=\"0\" \"no-trapping-math\"=\"true\" \"stack-protector-buffer-size\"=\"8\" \"target-cpu\"=\"x86-64\" \"target-features\"=\"+cmov,+cx8,+fxsr,+mmx,+sse,+sse2,+x87\" \"tune-cpu\"=\"generic\" }
attributes #2 = { mustprogress nocallback nofree nosync nounwind willreturn memory(argmem: readwrite) }
attributes #3 = { nounwind }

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
!9 = !{!6, !6, i64 0}
"

/-- `main`'s call. -/
abbrev mainCall : CallTarget := ⟨.fn 1, [], [], {}⟩

/-- A run that ended with a value (`ret`), not an outcome. -/
def okEnd : MEnd → Bool
  | (.ok _, _) => true
  | _ => false

/-- **The facade at one oracle**: the conjunct of `SafeCallAt` for `o`. `SafeCallAt cfg m c s₀` is
`∀ o, SafeAt cfg m c s₀ o`. -/
def SafeAt [Who] (cfg : SemCfg) (m : Module) (c : CallTarget) (s₀ : St) (o : Orc) : Prop :=
  ¬ HasUB cfg m o .direct (.call c [], s₀) ∧ ¬ HaltsBad cfg m o (.call c [], s₀)

theorem safeCallAt_iff_safeAt [Who] {cfg : SemCfg} {m : Module} {c : CallTarget} {s₀ : St} :
    SafeCallAt cfg m c s₀ ↔ ∀ o, SafeAt cfg m c s₀ o := Iff.rfl

/-- **A run of `driveCall` that returns a value is safe at that oracle**: the machine is
deterministic (`TStep.halts_unique`), so it has no UB end and no bad end, no `mustprogress`
violation, a function's or a loop's, nor one LLVM's `willreturn` inference adds (a halting run does
not diverge), and no `willreturn` violation (`noWillRetViol_of_halts`). -/
theorem safeAt_of_okEnd {cfg : SemCfg} {m : Module} {c : CallTarget} {s : St} {o : Orc}
    {fuel : Nat} (h : endP okEnd (driveCall cfg m c s o fuel) = true) :
    haveI : Who := Who.main; SafeAt cfg m c s o := by
  haveI : Who := Who.main
  obtain ⟨t, y, hy, hh⟩ := halts_of_endP h
  obtain ⟨r | r, s'⟩ := y
  · simp [okEnd] at hy
  have hleaves : ¬ MEnd.Leaves (.ok r, s') := fun h => h
  refine ⟨?_, fun ⟨t', e, s'', hh', _⟩ => by cases TStep.halts_unique _ hh hh'⟩
  rintro (⟨t', why, s'', hh'⟩ | hv | hl | hw | hi)
  · cases TStep.halts_unique _ hh hh'
  · obtain ⟨t', ht⟩ := TStep.ActSilentDiv.run_div hv.actSilentDiv
    rw [TStep.run_of_halts _ hh] at ht; cases ht
  · exact noLoopMPViol_of_halts hh hl
  · exact TStep.not_actNoReturn_of_halts hh hleaves hw
  · obtain ⟨t', ht⟩ := TStep.ActSilentDiv.run_div hi.mpViol.actSilentDiv
    rw [TStep.run_of_halts _ hh] at ht; cases ht

/-- The start state: what initialisation builds; nothing is active there. -/
theorem initState_active : (initState rMod).active = [] := by decide +kernel

/-! ## The verdicts on `main`, by evaluation in the kernel

`safeAt_of_okEnd` and `not_safeCallAt_of_ubWhy` turn one run of `main` at the zero oracle into a
theorem; `decide +kernel` evaluates the run (its `alloca` and stores included: memory is a
`Std.ExtTreeMap`, which the kernel reduces). -/

/-- **At `SemCfg.relaxed`, `main` is safe at the zero oracle**: its run returns (9). -/
theorem main_safeAt :
    haveI : Who := Who.main; SafeAt SemCfg.relaxed rMod mainCall (initState rMod) Orc.zero :=
  safeAt_of_okEnd (fuel := 1000) (by decide +kernel)

/-- **The same within a 64-byte stack budget.** -/
theorem main_safeAt_budget :
    haveI : Who := Who.main;
      SafeAt (SemCfg.relaxed.withBudget (some 64)) rMod mainCall (initState rMod) Orc.zero :=
  safeAt_of_okEnd (fuel := 1000) (by decide +kernel)

/-- **Under the exact check (the default), `main` is not safe** (`SafeCall`, at every alias
table): its run at the zero oracle ends in UB. -/
theorem main_not_safeX {T : AATable} :
    haveI : Who := Who.main; ¬ SafeCall rMod T mainCall (initState rMod) :=
  letI : Who := Who.main
  SafeCall.not_of_not_strip (not_safeCallAt_of_ubWhy (o := Orc.zero) (fuel := 1000)
    (why := "noalias: a byte modified and accessed both through the parameter and not")
    (by decide +kernel))

/-- **The same within a 64-byte stack budget**: the run under the budget ends in the same UB. -/
theorem main_not_safeWithinX {T : AATable} :
    haveI : Who := Who.main; ¬ SafeCallWithin 64 rMod T mainCall (initState rMod) :=
  letI : Who := Who.main
  SafeCallWithin.not_of_not_strip fun h => not_safeCallAt_of_ubWhy (o := Orc.zero) (fuel := 1000)
    (why := "noalias: a byte modified and accessed both through the parameter and not")
    (by decide +kernel) h.1

/-- The module has `noalias` parameters, which no conjunct excludes in a module that does not
spawn, and functions that owe progress. -/
theorem rMod_noForeignLimits : rMod.noForeignLimits = true := by decide +kernel
theorem rMod_noProgressDuties : rMod.noProgressDuties = false := by decide +kernel

/-- **The threaded facade is false for the module**, at every binding, configuration and entry:
`Module.noProgressDuties` excludes its `mustprogress` functions. -/
theorem restrict_not_safeThreads {O : Type} (sm : SplitModel ByteMode ByteLoc Byte O)
    (race : LlvmRule O) (obs : Event → Option O) (cfg : SemCfg) (f : FnId) (args : List Val)
    {T : AATable} : ¬ rMod.SafeThreads T sm race obs cfg f args :=
  fun h => by have h1 := h.2.2.1; rw [rMod_noProgressDuties] at h1; cases h1


/-! ## `accum(p, p)` at every oracle, by the program logic -/

set_option experimental.vcgen true

open Lean.Order Std.WP FVM.Memory LLVM2Lean.IR.MemInst LLVM2Lean.IR.Own MProp MemModel

/-- What `accum` writes: the `int` at `p`. -/
def accW (p : Ptr) : WSet := [(p.blk, p.off.toNat, 4)]

section
variable [Who]

abbrev accActs (s₀ : St) : List Act := (rMod.f0.attrs.meet {}).act s₀.mem.blocks.size :: s₀.acts

abbrev accArg (p : Ptr) (s₀ : St) (i : Nat) : Ptr :=
  { p.pruneRoots (accActs s₀) with
    tags := .arg s₀.nextAct i .none :: (p.pruneRoots (accActs s₀)).tags }

/-- **Inside the call of `accum` (function `g`) from `s₀` at the default configuration**, with `d`
and `q` the pointers the body received: the caller's blocks kept (`InCallG`), the reads and the
write through `d` (parameter 0) and the reads through `q` (parameter 1) passing the activations
with the state unchanged (`ArgPassR`). -/
structure AccInv (g : FnId) (s₀ : St) (d q : Ptr) (s : St) : Prop where
  inG : InCallG g s₀ s
  passR0 : ArgPassR 0 false d s
  passW0 : ArgPassR 0 true d s
  passR1 : ArgPassR 1 false q s

/-- The cut map of `accum`'s one block (label 0, `%entry`): the arguments, a fact on the state and
the owned memory. -/
def envA (d q : Ptr) : Label × Env → Prop → Prop
  | (0, ρ), K => ρ = #[.ptr (.val d), .ptr (.val q)] ∧ K
  | _, _ => False

end

section
variable {w : Who}
variable {g : FnId} {s₀ : St} {d q : Ptr} {s : St}

theorem AccInv.top (h : AccInv g s₀ d q s) : TopFrameEmpty s.mem := h.inG.frame

theorem AccInv.polR0 (h : AccInv g s₀ d q s) (n : Nat) : PolPass (AccInv g s₀ d q) s d n false :=
  polPass_of_passesPtr h n (h.passR0.passesPtr rfl rfl)

theorem AccInv.polW0 (h : AccInv g s₀ d q s) (n : Nat) : PolPass (AccInv g s₀ d q) s d n true :=
  polPass_of_passesPtr h n (h.passW0.passesPtr rfl rfl)

theorem AccInv.polR1 (h : AccInv g s₀ d q s) (n : Nat) : PolPass (AccInv g s₀ d q) s q n false :=
  polPass_of_passesPtr h n (h.passR1.passesPtr rfl rfl)

/-- An owned store keeps the invariant: it keeps the global part. -/
theorem AccInv.keep (g : FnId) (s₀ : St) (d q : Ptr) :
    ∀ s m, AccInv g s₀ d q s → glob m = glob (stL.get s) → AccInv g s₀ d q (stL.set m s) :=
  fun _ _ h hg =>
    have hb := congrArg Glob.blocks hg
    ⟨h.inG.of_glob hg, h.passR0.congr rfl (kind_of_globBlocks hb _),
      h.passW0.congr rfl (kind_of_globBlocks hb _), h.passR1.congr rfl (kind_of_globBlocks hb _)⟩

/-- `accum`'s arithmetic on the `int` it reads twice. -/
theorem acc_val (v : BitVec 32) :
    IBinOp.add.eval {} (PVal.val v) (IBinOp.shl.eval {} (PVal.val v) (PVal.val 1#32)) =
      .val (v + v <<< 1) := rfl

/-- **`accum`'s body at the default configuration, inside the call from `s₀`**, `d` and `q` the
pointers it received, both on the `int` at `p` (their roots aside), which is owned by its value
`v` with its write guards off a snapshot `m₀` whose blocks `s₀` keeps: it returns, `p` holds
`v + 2v`, and the caller gets its stack and blocks back (`KeptG s₀`); no UB. -/
theorem acc_body (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem)
    (hB₀ : (globOf s₀.mem).blocks = (globOf m₀).blocks) (p d q : Ptr) (hd : d.blk = p.blk)
    (hdo : d.off = p.off) (hq : q.blk = p.blk) (hqo : q.off = p.off) (hdm : p.MasksKept d)
    (hqm : p.MasksKept q) (v : BitVec 32) :
    LTriple stL (runBM (fnBody SemCfg.relaxed mdl (Module.call SemCfg.relaxed mdl) g rMod.f0)
        (0, #[.ptr (.val d), .ptr (.val q)]))
      (fun _ s _ r => AccInv g s₀ d q s ∧ ownReadsG m₀ 32 p Perm.full .write 4 [v] r)
      (fun v' _ s _ r => (v' = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 32 p Perm.full .write 4 [v + v <<< 1] r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hB : ∀ s, AccInv g s₀ d q s → (globOf s.mem).blocks = (globOf m₀).blocks :=
    fun _ h => h.inG.blocks.trans hB₀
  refine (LTriple.runBM_total_of (cutOf (envA d q) (AccInv g s₀ d q)
      (ownReadsG m₀ 32 p Perm.full .write 4 [v])) (fun _ => 0) _ (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutOf, envA, acc_val]
      specs [ltripleL_checkInstEffect_pol (Φ := AccInv g s₀ d q),
        ltripleL_loadInt32At (a := p) (π := Perm.full) (acc := .write) (AccInv g s₀ d q) hB [v] q
          hq hqo hqm,
        ltripleL_loadInt32At (a := p) (π := Perm.full) (acc := .write) (AccInv g s₀ d q) hB [v] d
          hd hdo hdm,
        ltripleL_storeInt32At (a := p) (AccInv g s₀ d q) hB (AccInv.keep g s₀ d q) [v] d hd hdo hdm,
        ltripleL_popFrame_keptG s₀ (AccInv g s₀ d q) (fun _ h => h.inG)]
      using AccInv.polR0, AccInv.polW0, AccInv.polR1, AccInv.top
  | _ + 1 => exact LTriple.of_cutOf_false fun _ h => h

end

section
variable {w : Who}

theorem acc_rootVals (p : Ptr) (hb : p.blk ≠ 0) (s₀ : St) :
    rootVals SemCfg.relaxed rMod.f0 {} [.ptr (.val p), .ptr (.val p)] s₀ =
      [.ptr (.val (accArg p s₀ 0)), .ptr (.val (accArg p s₀ 1))] := by
  root_simp [hb, accActs]

/-- **`accum(p, p)` at the default configuration, total correctness, over owned memory**: in every
module `mdl` that has `accum` as its function `g`, from a caller state `s₀` where `accum` is not
active and whose activations let a read and a write through `p` pass (`StG.CallerPasses`), with
the `int` at `p` owned by its value `v` with its write guards (`ownReadsG`, off a snapshot `m₀`
whose blocks `s₀` keeps), the call returns, `p` holds `v + 2v`, and the caller gets its stack and
blocks' records back (`KeptG`); no run has UB or diverges. Both `noalias` parameters on one
`int`: the default configuration checks neither. -/
theorem acc_local (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some rMod.f0) (p : Ptr)
    (v : BitVec 32) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call SemCfg.relaxed mdl ⟨.fn g, [.ptr (.val p), .ptr (.val p)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses p false ∧ s.CallerPasses p true) ∧
        (globOf s.mem).blocks = (globOf m₀).blocks) ∧ ownReadsG m₀ 32 p Perm.full .write 4 [v] r)
      (fun v' _ s _ r => (v' = .ret .unit ∧ KeptG s₀ s) ∧
        ownReadsG m₀ 32 p Perm.full .write 4 [v + v <<< 1] r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (accArg p s₀ 0)), .ptr (.val (accArg p s₀ 1))] ∧
        (AccInv g s₀ (accArg p s₀ 0) (accArg p s₀ 1) s ∧
          (globOf s₀.mem).blocks = (globOf m₀).blocks) ∧
        ownReadsG m₀ 32 p Perm.full .write 4 [v] r)
    ((ltripleL_enterFn SemCfg.relaxed mdl g [.ptr (.val p), .ptr (.val p)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (accArg p s₀ 0)), .ptr (.val (accArg p s₀ 1))] ∧
        AccInv g s₀ (accArg p s₀ 0) (accArg p s₀ 1) s ∧
          (globOf s₀.mem).blocks = (globOf m₀).blocks)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownReadsG m₀ 32 p Perm.full .write 4 [v])).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, ⟨hcr, hcw⟩, hB⟩ => ?_⟩
    subst hs
    have hR := (GuardsKept.of_blocks hB).room hA.1
    have hb : p.blk ≠ 0 := hR.1
    have hroot : rootsNeeded SemCfg.relaxed rMod.f0 {} [.ptr (.val p), .ptr (.val p)] = true := by
      root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hR.blk_isSome rfl rfl rfl rfl)) (.cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hR.blk_isSome rfl rfl rfl rfl)) (.nil _ _)), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [acc_rootVals p hb s]
    · have he := EnteredR.enter (f := g) s hroot
      have hm : (enterR SemCfg.relaxed g rMod.f0 {} [.ptr (.val p), .ptr (.val p)] s).2.mem.blocks =
          s.mem.blocks := by rw [enterR_mem]; rfl
      have hacts : ∀ c ∈ s.acts, c ∈ accActs s := fun c hc => List.mem_cons_of_mem _ hc
      exact ⟨⟨InCallG.enter he hm, ArgPassR.ofEntered he hcr hacts rfl rfl (by root_simp [hb]),
        ArgPassR.ofEntered he hcw hacts rfl rfl (by root_simp [hb]),
        ArgPassR.ofEntered he hcr hacts rfl rfl (by root_simp [hb])⟩, hB⟩
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    refine ltripleL_pure_of (fun _ _ _ _ hp => hp.1.2) fun hB₀ => ?_
    exact (acc_body mdl g s₀ m₀ hB₀ p (accArg p s₀ 0) (accArg p s₀ 1) rfl rfl rfl rfl
      (Ptr.masksKept_argRoot p _ _ _ _) (Ptr.masksKept_argRoot p _ _ _ _) v).pre
      fun _ _ _ _ ⟨⟨hI, _⟩, hr⟩ => ⟨hI, hr⟩

/-- **`accum(p, p)` at the default configuration, relative to its caller** (the original
statement, `Mem.Wf` added): from `acc_local` (`triple_of_writer32R`): the call writes only the
`int` at `p` and keeps the caller's stack (`St.WritesOnlyR`); no run has UB or diverges. The precondition adds
`NoArgFrag` of the array's stored bytes: an integer load of a fragment of a pointer based on a
parameter is refused while that parameter's `captures` keeps its address private. -/
theorem acc_rel (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some rMod.f0) (p : Ptr)
    (v : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.CallerPasses p false ∧ s.CallerPasses p true) ∧
      IntArrW s.mem 32 4 4 p [v] ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem p ([v].length * 4))⦄
      Module.call SemCfg.relaxed mdl ⟨.fn g, [.ptr (.val p), .ptr (.val p)], tys, {}⟩
    ⦃fun r _ s _ => r = .ret .unit ∧ St.WritesOnlyR (accW p) s₀ s; ET⦄ :=
  triple_of_writer32R s₀ (acc_local mdl g hg p v tys s₀.mem s₀)
    ⟨fun _ s _ ⟨hs, hna, hc, hW, hwf, hf⟩ => by
      subst hs; exact ⟨rfl, ⟨rfl, hna, hc, rfl⟩, hW, Nat.one_pos, hwf, hf⟩,
     fun _ _ _ _ hv hw _ => ⟨hv, hw⟩⟩

/-- **`SafeCallRelaxed` for `accum(p, p)`, at every oracle**: a call that violates both `noalias`
parameters of `@accum` (`LangRef c46feed:1511-1520`) is safe for the facade at the relaxed
configuration (`SemCfg.relaxed`), where `noalias` is an unchecked assumption.
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem accum_alias_safe (p : Ptr) (hp : p.tags = []) (v : BitVec 32) (tys : List Ty) (s₀ : St)
    (hna : 0 ∉ s₀.active) (hu : s₀.untaggedFree = true) (hids : s₀.IdsBelow)
    (hen : s₀.addrs.errno = none)
    (harr : IntArrW s₀.mem 32 4 4 p [v]) (hwf : s₀.mem.Wf)
    (hf : NoArgFrag (storedBytes s₀.mem p ([v].length * 4))) :
    SafeCallRelaxed rMod ⟨.fn 0, [.ptr (.val p), .ptr (.val p)], tys, {}⟩ s₀ := by
  apply safeCallAt_of_wp_total
  intro o
  have := (acc_rel (w := w) rMod 0 rfl p v tys s₀).le_wp o s₀ []
    ⟨rfl, hna, ⟨.of_untaggedFree hu hids hp false (StG.errnoAt_of_none hen),
      .of_untaggedFree hu hids hp true (StG.errnoAt_of_none hen)⟩, harr, hwf, hf⟩
  exact Memory.wp_mono (fun _ _ _ _ _ => trivial) (fun _ _ _ h => h.elim) this

end

/-! ## `accum(p, p)` under the exact `noalias` check: UB

(docs: attributes and operand bundles, "noalias")

Under `SemCfg.exact`, the default configuration, entering `accum` gives
each parameter a `noalias` shadow with a ledger, and every access the policy admits updates them.
Both shadows are on `p`'s block: the first load (through `src`) and the second (through `dst`)
pass, each recording its bytes in both ledgers, and the store through `dst` then finds them
accessed through `dst` and not, and modifies them: `dst`'s ledger refuses it, UB. The walk carries
the state facts per stage (`AccX`, its top activation `act0`, `act1`, `act2`). The module has
`noalias` parameters, so the transfer from the relaxed configuration does not apply to it
(`rMod_noNoaliasParams`, `SafeCallStrip.of_relaxed`). -/

/-- `rMod` has `noalias` parameters: its relaxed claims do not transfer to the default
configuration. -/
theorem rMod_noNoaliasParams : rMod.noNoaliasParams = false := by decide +kernel

section
variable [Who]

/-- The activation the exact entry into `accum(p, p)` pushes: both shadows `noalias`, on `p`'s
block, their ledgers empty. -/
abbrev act0 (p : Ptr) (s₀ : St) : Act :=
  rootAct SemCfg.exact rMod.f0 {} [.ptr (.val p), .ptr (.val p)] s₀

/-- After the load through `src` (parameter 1). -/
abbrev act1 (p : Ptr) (s₀ : St) : Act :=
  (act0 p s₀).naStep (accArg p s₀ 1).tags p.blk p.off.toNat (Ty.int 32).storeSize false

/-- After the load through `dst` (parameter 0). -/
abbrev act2 (p : Ptr) (s₀ : St) : Act :=
  (act1 p s₀).naStep (accArg p s₀ 0).tags p.blk p.off.toNat (Ty.int 32).storeSize false

/-- **The state inside the exact-mode call of `accum(p, p)`, at a stage**: the root flag set, the
top activation `a` above the caller's, whose activations restrict no untagged access, with fresh
ids, `p` untagged and not null, the blocks' metadata the caller's, `p`'s block alive, and the
global blocks a snapshot `m₀`'s. -/
structure AccX (s₀ : St) (m₀ : Mem) (p : Ptr) (a : Act) (s : St) : Prop where
  tagged : s.tagged = true
  acts : s.acts = a :: s₀.acts
  outer : s₀.untaggedFree = true
  ids : s₀.IdsBelow
  untagged : p.tags = []
  nonnull : p.blk ≠ 0
  meta_eq : ∀ b, s.mem.meta? b = s₀.mem.meta? b
  live : (s.mem.meta? p.blk).isSome = true
  blocks : (globOf s.mem).blocks = (globOf m₀).blocks
  /-- The caller's state has no `errno` object (`Addrs.errno`). -/
  errno₀ : s₀.addrs.errno = none
  /-- Nor has the call's: a block is never the object (`StG.errnoAt_of_none`). -/
  errno : s.addrs.errno = none

end

section
variable {w : Who}

/-- The ledgers of `accum(p, p)`'s two parameters, both on `p`'s block: the load through `src`
(based on `src`, not on `dst`), the load through `dst`, then the store through `dst`, which finds
the bytes accessed through `dst` and not, and modifies them. -/
theorem acc_ledgers (x : Nat) : ∃ L1d L1s L2d L2s : List (Nat × NoAliasBits),
    naAccess false true false x 4 [] = some L1d ∧ naAccess true false false x 4 [] = some L1s ∧
    naAccess true false false x 4 L1d = some L2d ∧
    naAccess false true false x 4 L1s = some L2s ∧
    naAccess true false true x 4 L2d = none := by
  obtain ⟨L1d, h1d, w1d⟩ := naAccess_within (B := .reads) NoAliasBits.reads_bad
    (r := false) (o := true) (w := false) rfl x 4 (na := []) rfl
  obtain ⟨L1s, h1s, w1s⟩ := naAccess_within (B := .reads) NoAliasBits.reads_bad
    (r := true) (o := false) (w := false) rfl x 4 (na := []) rfl
  obtain ⟨L2d, h2d, -⟩ := naAccess_within (B := .reads) NoAliasBits.reads_bad
    (r := true) (o := false) (w := false) rfl x 4 w1d
  obtain ⟨L2s, h2s, -⟩ := naAccess_within (B := .reads) NoAliasBits.reads_bad
    (r := false) (o := true) (w := false) rfl x 4 w1s
  refine ⟨L1d, L1s, L2d, L2s, h1d, h1s, h2d, h2s, naAccess_none_of_bad (i := 0) (by omega) ?_⟩
  rw [naLook_of_naAccess h2d (by omega), naLook_of_naAccess h1d (by omega)]
  rfl

/-- The outer activations let every access to `p`'s block without the body's roots pass. -/
theorem AccX.outer_passes {s₀ s : St} {m₀ : Mem} {p : Ptr} {a : Act} (h : AccX s₀ m₀ p a s)
    (i : Nat) (w : Bool) :
    (s.setActs s₀.acts).passesPtr { accArg p s₀ i with tags := [] } w = true := by
  have hq : (p.pruneRoots (accActs s₀)).tags = [] := by simp [Ptr.pruneRoots, h.untagged]
  have h₀ : s₀.passesPtr (p.pruneRoots (accActs s₀)) w = true :=
    St.passesPtr_of_passes (by rw [hq]; exact St.passes_nil_of_untaggedFree h.outer w)
      (StG.errnoAt_of_none h.errno₀)
  have e : (s.setActs s₀.acts).passesPtr { accArg p s₀ i with tags := [] } w =
      s₀.passesPtr (p.pruneRoots (accActs s₀)) w := by
    rw [St.passesPtr_of_blk_tags _ (q' := { accArg p s₀ i with tags := [] })
      (q := p.pruneRoots (accActs s₀)) rfl hq.symm]
    exact St.passesPtr_congr (s := s₀) (s' := s.setActs s₀.acts) rfl (by simp [h.meta_eq]) w
      (h.errno.trans h.errno₀.symm)
  rw [e]; exact h₀

/-- **A read through `accum`'s parameter `i` moves the stage on**: the top activation takes its
ledger step, the rest as it was. -/
theorem AccX.read {s₀ s : St} {m₀ : Mem} {p : Ptr} {a : Act} (h : AccX s₀ m₀ p a s) (i n : Nat) :
    AccX s₀ m₀ p (a.naStep (accArg p s₀ i).tags p.blk p.off.toNat n false)
      (s.accessAt (accArg p s₀ i) n false) := by
  have hpass :
      (s.setActs s₀.acts).passesPtr { accArg p s₀ i with tags := [] } false = true :=
    h.outer_passes i false
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.live
  have hacts : (s.accessAt (accArg p s₀ i) n false).acts =
      a.naStep (accArg p s₀ i).tags p.blk p.off.toNat n false :: s₀.acts := by
    rw [St.accessAt_rest h.acts (St.passesOnPtr_of_passesPtr hpass) n]
    simp [Ptr.pruneRoots, hk]
  exact ⟨by simpa using h.tagged, hacts, h.outer, h.ids, h.untagged, h.nonnull,
    by simpa using h.meta_eq, by simpa using h.live, by simpa using h.blocks, h.errno₀,
    by simpa using h.errno⟩

/-- **The load through `src` passes at the entry**, to the stage after it (`act1`): the entered
activation admits it (both ledgers empty), the outer ones let it pass. -/
theorem AccX.pol1 {s₀ s : St} {m₀ : Mem} {p : Ptr} (h : AccX s₀ m₀ p (act0 p s₀) s) :
    PolPass (AccX s₀ m₀ p (act1 p s₀)) s (accArg p s₀ 1) (Ty.int 32).storeSize false := by
  refine polPass_of_admitsPtr (St.accessFree_of_tagged h.tagged) ?_ (h.read 1 _)
  have hq : (p.pruneRoots (accActs s₀)).tags = [] := by simp [Ptr.pruneRoots, h.untagged]
  have h₀ : s₀.passesPtr (p.pruneRoots (accActs s₀)) false = true :=
    St.passesPtr_of_passes (by rw [hq]; exact St.passes_nil_of_untaggedFree h.outer false)
      (StG.errnoAt_of_none h.errno₀)
  obtain ⟨hid0, hne⟩ := h.ids.rootAct_ne SemCfg.exact rMod.f0 {} [.ptr (.val p), .ptr (.val p)]
  have hfresh : s₀.acts.all (·.id != (act0 p s₀).id) = true :=
    List.all_eq_true.mpr fun b hb => by simpa using hne b hb
  obtain ⟨L1d, L1s, L2d, L2s, h1d, h1s, h2d, h2s, h3⟩ := acc_ledgers p.off.toNat
  refine St.admitsPtr_top (i := 1) (keep := .none) h.acts (St.passesOnPtr_of_passesPtr h₀) hfresh
    (fun k => ?_) rfl (by rw [rootAct_id]) (by rw [h.meta_eq])
  have hn0 : s₀.nextAct ≠ 0 := by simpa using hid0
  root_simp [h.nonnull, Act.admitsAt, ParamShadow.admits, Act.basedOn, Act.right, Root.isArg,
    Root.ofAct, h.untagged, Ptr.pruneRoots, h1d, h1s, hn0]

/-- **The load through `dst` passes after the load through `src`**, to the stage after it
(`act2`). -/
theorem AccX.pol2 {s₀ s : St} {m₀ : Mem} {p : Ptr} (h : AccX s₀ m₀ p (act1 p s₀) s) :
    PolPass (AccX s₀ m₀ p (act2 p s₀)) s (accArg p s₀ 0) (Ty.int 32).storeSize false := by
  refine polPass_of_admitsPtr (St.accessFree_of_tagged h.tagged) ?_ (h.read 0 _)
  have hq : (p.pruneRoots (accActs s₀)).tags = [] := by simp [Ptr.pruneRoots, h.untagged]
  have h₀ : s₀.passesPtr (p.pruneRoots (accActs s₀)) false = true :=
    St.passesPtr_of_passes (by rw [hq]; exact St.passes_nil_of_untaggedFree h.outer false)
      (StG.errnoAt_of_none h.errno₀)
  obtain ⟨hid0, hne⟩ := h.ids.rootAct_ne SemCfg.exact rMod.f0 {} [.ptr (.val p), .ptr (.val p)]
  have hn0 : s₀.nextAct ≠ 0 := by simpa using hid0
  obtain ⟨L1d, L1s, L2d, L2s, h1d, h1s, h2d, h2s, h3⟩ := acc_ledgers p.off.toNat
  refine St.admitsPtr_top (i := 0) (keep := .none) h.acts (St.passesOnPtr_of_passesPtr h₀)
    (List.all_eq_true.mpr fun b hb => by simpa using hne b hb) (fun k => ?_) rfl
    (by simp) (by rw [h.meta_eq])
  root_simp [h.nonnull, Act.admitsAt, ParamShadow.admits, Act.basedOn, Act.right, Root.isArg,
    Root.ofAct, h.untagged, Ptr.pruneRoots, Act.naStep, ParamShadow.naStep, h1d, h1s, h2d, h2s,
    hn0]

/-- **The policy refuses the store through `dst` after both loads**: `dst`'s ledger finds the
bytes read through `dst` and through `src`, not based on `dst`, and the store modifies them
(`polRefuses_of_naRefuses`, `acc_ledgers`). -/
theorem AccX.refuse {s₀ s : St} {m₀ : Mem} {p : Ptr} (h : AccX s₀ m₀ p (act2 p s₀) s) :
    PolRefuses s (accArg p s₀ 0) (Ty.int 32).storeSize true := by
  obtain ⟨hid0, -⟩ := h.ids.rootAct_ne SemCfg.exact rMod.f0 {} [.ptr (.val p), .ptr (.val p)]
  have hn0 : s₀.nextAct ≠ 0 := by simpa using hid0
  obtain ⟨L1d, L1s, L2d, L2s, h1d, h1s, h2d, h2s, h3⟩ := acc_ledgers p.off.toNat
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h.live
  refine polRefuses_of_naRefuses (St.accessFree_of_tagged h.tagged) ?_ (k := k)
    (by simpa [Ptr.pruneRoots] using hk) _ _ (c := act2 p s₀) (by rw [h.acts]; exact
      List.mem_cons_self) ?_
  · rw [h.acts]; simp [Root.live, Ptr.pruneRoots, h.untagged]
  · root_simp [h.nonnull, ParamShadow.naRefuses, Root.isArg, h.untagged, Ptr.pruneRoots,
      Act.naStep, ParamShadow.naStep, h1d, h1s, h2d, h2s, h3, hn0]

/-- The outcome assertion of `accum(p, p)` under the exact check: UB, for some reason. -/
abbrev UBOut : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event :=
  fun e _ _ _ => ∃ why, e = .ub why

/-- **`accum`'s body under the exact `noalias` check, from `accum(p, p)`'s entry: UB** at every
oracle, owning the `int` at `p` by its value. The load through `src` and the load through `dst`
pass, each updating both ledgers (`AccX.pol1`, `AccX.pol2`); the policy refuses the store through
`dst` (`AccX.refuse`). -/
theorem acc_body_ub (mdl : Module) (g : FnId) (s₀ : St) (m₀ : Mem) (p : Ptr) (v : BitVec 32) :
    LTriple stL (runBM (fnBody SemCfg.exact mdl (Module.call SemCfg.exact mdl) g rMod.f0)
        (0, #[.ptr (.val (accArg p s₀ 0)), .ptr (.val (accArg p s₀ 1))]))
      (fun _ s _ r => AccX s₀ m₀ p (act0 p s₀) s ∧ ownReadsG m₀ 32 p Perm.full .write 4 [v] r)
      (fun _ _ _ _ _ => False) UBOut DivPost.total := by
  refine (LTriple.runBM_total_of (cutOf (envA (accArg p s₀ 0) (accArg p s₀ 1))
      (AccX s₀ m₀ p (act0 p s₀)) (ownReadsG m₀ 32 p Perm.full .write 4 [v])) (fun _ => 0) _
      (fun ⟨l, ρ⟩ => ?_) _).pre
    fun _ _ _ _ ⟨hi, hs⟩ => ⟨rfl, hi, hs⟩
  match l with
  | 0 =>
    llvm_lvcgen [cutOf, envA]
      specs [ltripleL_checkLoad_polTo (lvl := 1) (Ψ := AccX s₀ m₀ p (act1 p s₀)),
        ltripleL_loadInt32At (a := p) (π := Perm.full) (acc := .write)
          (AccX s₀ m₀ p (act1 p s₀)) (fun _ h => h.blocks) [v] (accArg p s₀ 1) rfl rfl
          (Ptr.masksKept_argRoot p _ _ _ _),
        ltripleL_checkLoad_polTo (lvl := 0) (Ψ := AccX s₀ m₀ p (act2 p s₀)),
        ltripleL_loadInt32At (a := p) (π := Perm.full) (acc := .write)
          (AccX s₀ m₀ p (act2 p s₀)) (fun _ h => h.blocks) [v] (accArg p s₀ 0) rfl rfl
          (Ptr.masksKept_argRoot p _ _ _ _),
        ltripleL_checkStore_refused]
      using AccX.pol1, AccX.pol2, AccX.refuse
  | _ + 1 => exact LTriple.of_cutOf_false fun _ h => h

/-- The arguments `accum`'s body receives from `accum(p, p)` under the exact check, as at `{}`
(`acc_rootVals`). -/
theorem acc_rootValsX (p : Ptr) (hb : p.blk ≠ 0) (s₀ : St) :
    rootVals SemCfg.exact rMod.f0 {} [.ptr (.val p), .ptr (.val p)] s₀ =
      [.ptr (.val (accArg p s₀ 0)), .ptr (.val (accArg p s₀ 1))] := by
  root_simp [hb, accActs]

/-- **`accum(p, p)` under the exact `noalias` check, over owned memory: UB at every oracle**, from
any caller state where `accum` is not active, whose activations restrict no untagged access and
whose ids are fresh, with `p` untagged and the `int` at `p` owned by its value with its write
guards (off a snapshot `m₀` whose blocks the caller keeps): entered at `SemCfg.exact`, the body
ends in UB (`acc_body_ub`). The caller's state has no `errno` object (`Addrs.errno`). -/
theorem acc_local_ub (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some rMod.f0) (p : Ptr)
    (v : BitVec 32) (tys : List Ty) (m₀ : Mem) (s₀ : St) :
    LTriple stL (Module.call SemCfg.exact mdl ⟨.fn g, [.ptr (.val p), .ptr (.val p)], tys, {}⟩)
      (fun _ s _ r => (s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧
        p.tags = [] ∧ s.addrs.errno = none) ∧ (globOf s.mem).blocks = (globOf m₀).blocks) ∧
        ownReadsG m₀ 32 p Perm.full .write 4 [v] r)
      (fun _ _ _ _ _ => False) UBOut DivPost.total := by
  refine ltripleL_pure_of (fun _ _ _ _ hp => hp.2.1) fun hA => ?_
  refine ltripleL_call_fn hg _ _ _ (Ψ := fun ρ _ s _ r =>
      ρ = #[.ptr (.val (accArg p s₀ 0)), .ptr (.val (accArg p s₀ 1))] ∧
        AccX s₀ m₀ p (act0 p s₀) s ∧ ownReadsG m₀ 32 p Perm.full .write 4 [v] r)
    ((ltripleL_enterFn SemCfg.exact mdl g [.ptr (.val p), .ptr (.val p)] {}
      (Ψ := fun ρ _ s _ => ρ = #[.ptr (.val (accArg p s₀ 0)), .ptr (.val (accArg p s₀ 1))] ∧
        AccX s₀ m₀ p (act0 p s₀) s)
      (EΦ := fun _ _ _ => False) (D := DivPost.total) ?_
        (ownReadsG m₀ 32 p Perm.full .write 4 [v])).conseq
      (fun _ _ _ _ h => h) (fun _ _ _ _ _ ⟨⟨hρ, hI⟩, hr⟩ => ⟨hρ, hI, hr⟩)
      (fun _ _ _ _ h => h.1.elim)) fun ρ => ?_
  · refine ⟨fun o s h ⟨hs, hna, ⟨hu, hids, hp, hen⟩, hB⟩ => ?_⟩
    subst hs
    have hR := (GuardsKept.of_blocks hB).room hA.1
    have hb : p.blk ≠ 0 := hR.1
    have hroot : rootsNeeded SemCfg.exact rMod.f0 {} [.ptr (.val p), .ptr (.val p)] = true := by
      root_simp [hb]
    refine (Spec.enterFnR hg rfl _ _).le_wp o s h
      ⟨NorecOK.of_not_mem hna, .cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hR.blk_isSome rfl rfl rfl rfl)) (.cons (ArgOK.forEntry_ptr rfl rfl
        (PtrArgOK.of_meta hR.blk_isSome rfl rfl rfl rfl)) (.nil _ _)), trivial, ?_, ?_⟩
    · rw [enterR_of_rooted s hroot]
      simp only [acc_rootValsX p hb s]
    · have he := EnteredR.enter (f := g) s hroot
      have hm : (enterR SemCfg.exact g rMod.f0 {} [.ptr (.val p), .ptr (.val p)] s).2.mem.blocks =
          s.mem.blocks := by rw [enterR_mem]; rfl
      refine ⟨he.tagged, he.acts, hu, hids, hp, hb, he.meta_eq, ?_, ?_, hen,
        he.inCall.errno.trans hen⟩
      · rw [he.meta_eq]; exact hR.blk_isSome
      · show (globOf _).blocks = _
        rw [← hB]; simp only [globOf, hm]
  · refine LTriple.pure_pre fun hρ => ?_
    subst hρ
    exact acc_body_ub mdl g s₀ m₀ p v

/-- **`accum(p, p)` under the exact `noalias` check, at the call: UB at every oracle** (the
original statement, `Mem.Wf` added), from any caller state where `accum` is not active, whose
activations restrict no untagged access and whose ids are fresh, with `p` untagged and pointing
to a writable `int` (`accum_alias_safe`'s states): from `acc_local_ub` (`triple_of_ltripleL`).
The caller's state has no `errno` object (`Addrs.errno`). -/
theorem acc_call_ub (mdl : Module) (g : FnId) (hg : mdl.funcs[g]? = some rMod.f0) (p : Ptr)
    (v : BitVec 32) (tys : List Ty) (s₀ : St) :
    ⦃fun _ s _ => s = s₀ ∧ g ∉ s.active ∧ (s.untaggedFree = true ∧ s.IdsBelow ∧ p.tags = [] ∧
        s.addrs.errno = none) ∧
      IntArrW s.mem 32 4 4 p [v] ∧ s.mem.Wf ∧ NoArgFrag (storedBytes s.mem p ([v].length * 4))⦄
      Module.call SemCfg.exact mdl ⟨.fn g, [.ptr (.val p), .ptr (.val p)], tys, {}⟩
    ⦃fun _ _ _ _ => False; ((fun e _ _ => ∃ why, e = .ub why), DivPost.total)⦄ :=
  triple_of_ltripleL (acc_local_ub mdl g hg p v tys s₀.mem s₀)
    (fun _ s _ ⟨hs, hna, hu, hW, hwf, hf⟩ => by
      subst hs
      exact ⟨hwf, own_mono (fun _ h => ⟨⟨rfl, hna, hu, rfl⟩, h⟩)
        (own_ownReadsG_of_intArrW hW Nat.one_pos hf)⟩)
    (fun _ _ _ _ _ _ _ _ _ ho => own_elim ho fun _ h => h.elim)
    (fun _ _ _ _ _ _ _ _ ho => own_elim ho fun _ h => h)

/-- **A triple whose normal postcondition is `False` and whose outcome postcondition is "UB, for some
reason" refutes the facade** from every state its precondition admits: at the zero oracle the run
halts in UB (`callBig_run_eq`, `TStep.halts_of_run`). `CaseStudies.Kit.Eval.not_safeCallAt_of_triple`
with the reason left open. -/
theorem not_safeCallAt_of_triple_ub {cfg : SemCfg} {m : Module} {c : CallTarget} {s₀ : St}
    {P : St → Prop} (h : Triple (Module.call cfg m c) (fun _ s _ => s = s₀ ∧ P s)
      (fun _ _ _ _ => False) ((fun e _ _ => ∃ why, e = .ub why), DivPost.total)) (hP : P s₀) :
    ¬ SafeCallAt cfg m c s₀ := by
  intro hs
  have hw : wp (callBig (sem cfg m) c) (fun _ _ _ _ => False)
      ((fun e _ _ => ∃ why, e = .ub why), DivPost.total) Orc.zero s₀ [] :=
    h.le_wp Orc.zero s₀ [] ⟨rfl, hP⟩
  rw [SemM.wp_eq, ← Module.call, llvm_callBig_run_eq] at hw
  revert hw
  cases hrun : (SemM.machineStep (sem cfg m) Orc.zero).run (.call c [], s₀) with
  | ret l p =>
    obtain ⟨r, s⟩ := p
    cases r with
    | ok a => intro hw; simp at hw
    | error e =>
      intro hw
      obtain ⟨why, rfl⟩ : ∃ why, e = .ub why := by simpa using hw
      exact (hs Orc.zero).1 (.inl ⟨l, why, s, TStep.halts_of_run _ _ _ _ hrun⟩)
  | div u => intro hw; simp at hw

/-- **`accum(p, p)` is not safe** (`SafeCall`, at every alias table), from every state
`accum_alias_safe` proves it safe from at the relaxed configuration: the exact `noalias` check of
the default configuration sees the violation (`LangRef c46feed:1511-1520`). The caller's state
has no `errno` object (`Addrs.errno`). -/
theorem accum_alias_unsafeX {T : AATable} (p : Ptr) (hp : p.tags = []) (v : BitVec 32) (tys : List Ty)
    (s₀ : St) (hna : 0 ∉ s₀.active) (hu : s₀.untaggedFree = true) (hids : s₀.IdsBelow)
    (hen : s₀.addrs.errno = none)
    (harr : IntArrW s₀.mem 32 4 4 p [v]) (hwf : s₀.mem.Wf)
    (hf : NoArgFrag (storedBytes s₀.mem p ([v].length * 4))) :
    ¬ SafeCall rMod T ⟨.fn 0, [.ptr (.val p), .ptr (.val p)], tys, {}⟩ s₀ :=
  SafeCall.not_of_not_strip
    (not_safeCallAt_of_triple_ub (acc_call_ub rMod 0 rfl p v tys s₀)
      ⟨hna, ⟨hu, hids, hp, hen⟩, harr, hwf, hf⟩)

end

end CaseStudies.RedTeam.RestrictAlias
