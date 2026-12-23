import LLVM2Lean
import LLVM2Lean.Kit.Eval.Tactic
import LLVM2Lean.Frontend.LLDef
import Equiv.Differences.MemKit
import Equiv.Corr.ExamplesF4
import Equiv.Whole.LibIOF4
import Equiv.Whole.LibIOPuts

namespace Equiv.Whole.LibIOF4Examples
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Differences.MemKit Equiv.Whole Equiv.Corr

ll_def putcharProg "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
declare i32 @putchar(i32)
define i32 @main() {
  %r = call i32 @putchar(i32 65)
  ret i32 0
}
"

def outOf : Exec.Halt Event MCfg MEnd × Unit → Option (List Event)
  | (.done out _, _) => some out.toList
  | _ => none

set_option maxRecDepth 100000

local instance : Who := Who.main

/-- The lemma's hypotheses on a real module: `putchar` is declaration 0 of `putcharProg`. -/
theorem putcharProg_call (s : St) (o : Orc) (h0 : ∀ n, o.env n = 0)
    (hK : s.acts.all (·.kindsFree) = true) (hos : s.os.started = false) :
    ∃ s', (Module.call {} putcharProg ⟨.decl 0, [.int 32 (.val 65)], [.int 32], {}⟩ : M Ret).run o s =
      .ret [Event.out 1 [65]] (.ok (.ret (.int 32 (.val 65))), s') ∧ s'.mem = s.mem :=
  LibIOF4.L.putchar_call putcharProg 0 (putcharProg.decls[0]!) 65 _ {} o s h0 rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hK (by decide +kernel)
    hos

/-- The `hos` premise is met at the initial state: `St.init`'s OS state is `FVM.OS.State.init`, whose
`started` defaults to `false` (fvm `Libraries/OS/State.lean:267,277`). -/
example : (FVM.OS.State.init ({} : PosixExt)).started = false := rfl

/-- Mutation of `hos` (rule 6): once the OS state has started, output goes where descriptor 1's
slot leads (`Libc.OutTo.ofState`, `Libc/Base.lean:207-215`). With an empty descriptor table it is
`closed`, so a write that succeeds emits no event: without `hos`, `writeOrFail_run`'s `out 1`
event would be false. -/
theorem writeOrFail_started_closed (o : Orc) (s : St)
    (hs : s.os = { FVM.OS.State.init ({} : PosixExt) with started := true })
    (h0 : o.env (HasTicks.tick s .env) = 0) :
    (Libc.writeOrFail #['A'] : M (Except Nat Nat)).run o s =
      .ret [] (.ok (.ok 0), HasTicks.bump s .env) := by
  have hm : Sys.mainOnly (inferInstance : Who) = true := rfl
  have hc : Libc.OutTo.ofState (HasTicks.bump s .env).os 1 = .closed := by
    show Libc.OutTo.ofState s.os 1 = _
    rw [hs]; rfl
  unfold Libc.writeOrFail
  rw [SemM.run_bind]
  show (FVM.T.ret [] (Except.ok (o.get .env (HasTicks.tick s .env)), HasTicks.bump s .env) >>= _) = _
  simp only [T.ret_bind, T.prepend_nil]
  rw [SemM.run_bind]
  unfold Libc.outTarget
  rw [if_pos hm, SemM.run_bind]
  show (T.ret [] (Except.ok (HasTicks.bump s .env).os, HasTicks.bump s .env) >>= _ >>= _) = _
  simp [hc, h0, Libc.write, Libc.emitTo]

def orcW (k : Nat) : Orc := ⟨fun _ => 0, fun n => if n = 1 then k else 0⟩

/-- Instance, `putchar`: the whole run at `Orc.zero` writes `A`. -/
theorem putchar_out_zero : outOf (Exec.run {} putcharProg (Exec.callSetup putcharProg 0 []) Orc.zero
    (fun _ _ _ => ()) 1000 ()) = some [Event.out 1 [65]] := by decide +kernel

/-- Instance, `puts` (`putscall.ll`'s text, `Corr` with Vellvm's program by
`ExamplesF4.corr_putsText`): the run at `Orc.zero` writes `hi\n`. -/
theorem puts_out_zero : outOf (Exec.run {} ExamplesF4.putsText
    (Exec.callSetup ExamplesF4.putsText 0 []) Orc.zero (fun _ _ _ => ()) 1000 ()) =
      some [Event.out 1 [104, 105, 10]] := by decide +kernel

/-- Mutation, `putchar`: at an oracle whose write answer is `1` (not `LibOk`), the write fails with
no byte written (`writeOrFail`'s EOF): the bytes are not Vellvm's `[65]`. -/
theorem putchar_out_fail : outOf (Exec.run {} putcharProg (Exec.callSetup putcharProg 0 []) (orcW 1)
    (fun _ _ _ => ()) 1000 ()) = some [Event.out 1 []] := by decide +kernel

/-- Mutation, `puts`: at an oracle whose write answer is `3`, only a prefix `h` is written. -/
theorem puts_out_prefix : outOf (Exec.run {} ExamplesF4.putsText
    (Exec.callSetup ExamplesF4.putsText 0 []) (orcW 3) (fun _ _ _ => ()) 1000 ()) =
      some [Event.out 1 [104]] := by decide +kernel

/-- Mutation, wrong bytes: the claim that `putchar(65)` writes a different character (`B`) is
refuted on the whole run. -/
theorem putchar_wrong_char : outOf (Exec.run {} putcharProg (Exec.callSetup putcharProg 0 [])
    Orc.zero (fun _ _ _ => ()) 1000 ()) ≠ some [Event.out 1 [66]] := by
  rw [putchar_out_zero]; decide

/-- Mutation, wrong bytes for `puts`: the run does not write `ho\n`. -/
theorem puts_wrong_char : outOf (Exec.run {} ExamplesF4.putsText
    (Exec.callSetup ExamplesF4.putsText 0 []) Orc.zero (fun _ _ _ => ()) 1000 ()) ≠
      some [Event.out 1 [104, 111, 10]] := by
  rw [puts_out_zero]; decide

theorem not_libOk_orcW (k : Nat) (hk : k ≠ 0) (m : Module) (file : String) :
    ¬ LibOk m file (orcW k) := fun h => hk (by simpa [orcW] using h.2 1)

/-- Instance, the `puts` loop's bytes (`Puts.puts_agree`): for `putsText`'s string `hi`, Vellvm's
output event of `puts` is the bytes `hi\n`, which `puts_out_zero` shows LLVM2Lean's run writes. -/
theorem puts_bytes_hi :
    Equiv.V.bytes ([104#8, 105#8].map (fun x : BitVec 8 => Equiv.Bridge.Int.ofBV 8 x) ++
      [Vellvm.Numeric.Integers.repr 8 10]) = [104, 105, 10] := by
  rw [LibIOF4.Puts.puts_bytes]; decide

/-- Mutation, wrong bytes for the loop: Vellvm's event for `hi` is not `ho\n`. -/
theorem puts_bytes_wrong :
    Equiv.V.bytes ([104#8, 105#8].map (fun x : BitVec 8 => Equiv.Bridge.Int.ofBV 8 x) ++
      [Vellvm.Numeric.Integers.repr 8 10]) ≠ [104, 111, 10] := by
  rw [puts_bytes_hi]; decide

end Equiv.Whole.LibIOF4Examples
