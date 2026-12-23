import LLVM2Lean
import LLVM2Lean.Frontend.LLDef
import Equiv.Sim.LRun

/-! # Symbolic `ObsL` of the corpus programs

Each program's observation is proved from the block-level run lemmas of `Equiv.Sim.LRun`
(not by `llvm_eval` or `decide`): initialisation is quiet, `Module.call` enters the function,
`runBM` steps one block at a time, and `ObsL_of_ret` reads the observation off the trace.
-/

namespace Equiv.Sim.L.Examples
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L

/-! ## `ret42` -/

ll_def ret42 "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  ret i32 42
}
"
set_option maxRecDepth 100000

/-- The state assertion that initialisation keeps: no exit handler, no active function. -/
def Init0 (s : St) : Prop := s.atexit.handlers = [] ∧ s.active = []

theorem init_quiet [Who] {m : Module} (hg : m.globals = #[]) (hk : m.kernels = []) (o : Orc) :
    ∃ s, (initModule m : M Unit).run o { mem := Mem.empty } = .ret [] (.ok (), s) ∧ Init0 s := by
  have h0 : Init0 ({ mem := Mem.empty } : St) := And.intro rfl rfl
  obtain ⟨_, s, h, hs⟩ := QT.initModule_of_globals (I := Init0) hg hk
    (fun s _ h => h) (fun s _ h => h) (fun s _ h => h) o { mem := Mem.empty } h0
  exact ⟨s, h, hs⟩

theorem call_ret42 [Who] (o : Orc) (s₁ : St) (ha : s₁.active = []) :
    ∃ s₂, (Module.call {} ret42 ⟨.fn 0, [], [], {}⟩).run o s₁ =
      .ret [] (.ok (.ret (.int 32 (.val 42))), s₂) ∧ s₂.atexit = s₁.atexit := by
  rw [run_call_fn (fn := ret42.f0) rfl rfl (by simp [ha]) (by simp [FrameRoom])]
  obtain ⟨m', hp⟩ : ∃ m', (enterSt {} 0 (ret42.f0.attrs.meet {}) s₁).mem.popFrame = .ok m' := by
    simp [enterSt, pushMem, Mem.popFrame]
  have hb := run_blockStep_ret (cfg := {}) (m := ret42) (call := Module.call {} ret42) (f := 0)
    (fn := ret42.f0) (ρ := #[]) (op := .const (.int 32 42#32)) (v := .int 32 (.val 42)) (o := o) (s := enterSt {} 0 (ret42.f0.attrs.meet {}) s₁)
    (s₁ := enterSt {} 0 (ret42.f0.attrs.meet {}) s₁) rfl (run_leaveU_ret rfl rfl rfl rfl rfl hp)
  refine ⟨_, run_runBM_ret (s' := ((StG.setMem (enterSt {} 0 (ret42.f0.attrs.meet {}) s₁) m').setActive
      (StG.setMem (enterSt {} 0 (ret42.f0.attrs.meet {}) s₁) m').active.tail).setActs
      (StG.setMem (enterSt {} 0 (ret42.f0.attrs.meet {}) s₁) m').acts.tail) ?_, ?_⟩
  · rw [fnBody_insts (b := ret42.f0.blocks[0]) rfl]
    exact hb
  · rfl

theorem obs_ret42 (o : Orc) :
    Equiv.ObsL (runAt {} ret42 0 [] o) = .fin {} (.ret (.int 32 (.val 42))) := by
  letI : Who := Who.main
  obtain ⟨s₁, hi, hh, ha⟩ := init_quiet (m := ret42) rfl rfl o
  obtain ⟨s₂, hc, hx⟩ := call_ret42 o s₁ ha
  exact ObsL_of_ret (runAt_of_call hi hc (by rw [hx]; exact hh)) rfl

ll_def loop10 "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @main() {
entry:
  br label %loop
loop:
  %i = phi i32 [ 0, %entry ], [ %i1, %loop ]
  %s = phi i32 [ 0, %entry ], [ %s1, %loop ]
  %s1 = add i32 %s, %i
  %i1 = add i32 %i, 1
  %c = icmp slt i32 %i1, 10
  br i1 %c, label %loop, label %exit
exit:
  ret i32 %s1
}
"
/-! ## `loop10`: a `phi` loop, the sum of `0..9` -/

/-- The entry block jumps to the loop with `i = s = 0`. -/
theorem loop10_entry [Who] (cfg : SemCfg) (call : CallTarget → M Ret) :
    fnBody cfg loop10 call 0 loop10.f0 (0, #[]) =
      jump 1 #[.int 32 (.val 0#32), .int 32 (.val 0#32)] := by
  rw [fnBody_insts (b := loop10.f0.blocks[0]) rfl]
  simp [instsB, termB, jumpB, Func.block?, Opd.evalList, Env.jump, liftM, monadLift, MonadLift.monadLift]

/-- **One iteration of the loop block**, symbolic in `i` and `s`: the two `add`s, the `icmp`, the
`br` (LLVM2Lean evaluates the target's `phi`s, its parameters, at the jump). -/
theorem loop10_loop [Who] (cfg : SemCfg) (call : CallTarget → M Ret) (i s : BitVec 32) :
    fnBody cfg loop10 call 0 loop10.f0 (1, #[.int 32 (.val i), .int 32 (.val s)]) =
      if (i + 1).slt 10#32 then jump 1 #[.int 32 (.val (i + 1)), .int 32 (.val (s + i))]
      else jump 2 #[.int 32 (.val i), .int 32 (.val s), .int 32 (.val (s + i)),
        .int 32 (.val (i + 1)), .int 1 (.val 0#1)] := by
  rw [fnBody_insts (b := loop10.f0.blocks[1]) rfl]
  simp [instsB, stepI, IR.execK, Inst.exec, icmpVal, termB, jumpB, Func.block?, Opd.evalList, Env.jump, liftM, monadLift, MonadLift.monadLift, IBinOp.run,
    IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, PVal.poisonIf,
    ICmpPred.evalBits, ICmpPred.bits, Val.asCond, PVal.getDefined]
  cases (i + 1#32).slt 10#32 <;> rfl

/-- The loop's counter and running sum after `k` iterations. -/
abbrev tri (k : Nat) : Nat := k * (k - 1) / 2

theorem loop10_facts : ∀ k, k < 9 →
    (BitVec.ofNat 32 k + 1).slt 10#32 = true ∧ BitVec.ofNat 32 k + 1 = BitVec.ofNat 32 (k + 1) ∧
      BitVec.ofNat 32 (tri k) + BitVec.ofNat 32 k = BitVec.ofNat 32 (tri (k + 1)) := by decide

/-- The loop from iteration `9 - n` to its exit, by induction on `n`. -/
theorem loop10_iter [Who] (cfg : SemCfg) (call : CallTarget → M Ret) (o : Orc) (s : St) :
    ∀ n, n ≤ 9 → (runBM (fnBody cfg loop10 call 0 loop10.f0)
      (1, #[.int 32 (.val (BitVec.ofNat 32 (9 - n))), .int 32 (.val (BitVec.ofNat 32 (tri (9 - n))))])).run o s =
    (runBM (fnBody cfg loop10 call 0 loop10.f0) (2, #[.int 32 (.val 9#32), .int 32 (.val 36#32),
      .int 32 (.val 45#32), .int 32 (.val 10#32), .int 1 (.val 0#1)])).run o s := by
  intro n
  induction n with
  | zero => intro _; rw [run_runBM_fnjump (loop10_loop cfg call _ _)]; rfl
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2, h3⟩ := loop10_facts (9 - (n + 1)) (by omega)
    rw [run_runBM_fnjump ((loop10_loop cfg call _ _).trans (by simp only [h1, ↓reduceIte]; rw [h2, h3]))]
    rw [show 9 - (n + 1) + 1 = 9 - n by omega]
    exact ih (by omega)

theorem call_loop10 [Who] (o : Orc) (s₁ : St) (ha : s₁.active = []) :
    ∃ s₂, (Module.call {} loop10 ⟨.fn 0, [], [], {}⟩).run o s₁ =
      .ret [] (.ok (.ret (.int 32 (.val 45))), s₂) ∧ s₂.atexit = s₁.atexit := by
  rw [run_call_fn (fn := loop10.f0) rfl rfl (by simp [ha]) (by simp [FrameRoom])]
  obtain ⟨m', hp⟩ : ∃ m', (enterSt {} 0 (loop10.f0.attrs.meet {}) s₁).mem.popFrame = .ok m' := by
    simp [enterSt, pushMem, Mem.popFrame]
  rw [run_runBM_fnjump (loop10_entry _ _)]
  rw [loop10_iter {} _ o _ 9 (Nat.le_refl 9)]
  have hb := run_blockStep_ret (cfg := {}) (m := loop10) (call := Module.call {} loop10) (f := 0)
    (fn := loop10.f0) (ρ := #[.int 32 (.val 9#32), .int 32 (.val 36#32),
      .int 32 (.val 45#32), .int 32 (.val 10#32), .int 1 (.val 0#1)]) (op := .loc 2)
    (v := .int 32 (.val 45#32)) (o := o) (s := enterSt {} 0 (loop10.f0.attrs.meet {}) s₁)
    (s₁ := enterSt {} 0 (loop10.f0.attrs.meet {}) s₁) rfl (run_leaveU_ret rfl rfl rfl rfl rfl hp)
  refine ⟨_, run_runBM_ret (s' := ((StG.setMem (enterSt {} 0 (loop10.f0.attrs.meet {}) s₁) m').setActive
      (StG.setMem (enterSt {} 0 (loop10.f0.attrs.meet {}) s₁) m').active.tail).setActs
      (StG.setMem (enterSt {} 0 (loop10.f0.attrs.meet {}) s₁) m').acts.tail) ?_, ?_⟩
  · rw [fnBody_insts (b := loop10.f0.blocks[2]) rfl]
    exact hb
  · rfl


/-- `ObsL` of `loop10`: it returns `45`. -/
theorem obs_loop10 (o : Orc) :
    Equiv.ObsL (runAt {} loop10 0 [] o) = .fin {} (.ret (.int 32 (.val 45))) := by
  letI : Who := Who.main
  obtain ⟨s₁, hi, hh, ha⟩ := init_quiet (m := loop10) rfl rfl o
  obtain ⟨s₂, hc, hx⟩ := call_loop10 o s₁ ha
  exact ObsL_of_ret (runAt_of_call hi hc (by rw [hx]; exact hh)) rfl

ll_def call1 "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i32 @f(i32 %x) {
entry:
  %y = mul i32 %x, 2
  ret i32 %y
}
define i32 @main() {
entry:
  %r = call i32 @f(i32 21)
  ret i32 %r
}
"
/-! ## `call1`: `@main` calls `@f(21)`, which returns `21 * 2` -/

/-- `@main`'s call instruction. -/
abbrev c1call : Call := match call1.f1.blocks[0]!.insts with | [Inst.call c] => c | _ => default

theorem c1_begin [Who] (o : Orc) (s : St) : (beginCall {} call1 call1.f1 #[] c1call : M _).run o s =
    .ret [] (.ok (.inl ⟨.fn 0, [.int 32 (.val 21#32)], [.int 32], {}⟩), s) := by
  rfl


theorem c1_f_body [Who] (cfg : SemCfg) (call : CallTarget → M Ret) :
    fnBody cfg call1 call 0 call1.f0 (0, #[.int 32 (.val 21#32)]) =
      termB cfg call1 call 0 call1.f0 #[.int 32 (.val 21#32), .int 32 (.val 42#32)] (.ret (some (.loc 1))) := by
  rw [fnBody_insts (b := call1.f0.blocks[0]) rfl]
  simp [instsB, stepI, IR.execK, Inst.exec, liftM, monadLift, MonadLift.monadLift, IBinOp.run,
    IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits, PVal.poisonIf]

/-- **The callee `@f`**, entered from `@main` (active `[1]`): it returns `42` and leaves the
active list, the exit handlers and the frame stack as it found them. -/
theorem call_f [Who] (o : Orc) (s₁ : St) (ha : s₁.active = [1]) :
    ∃ s₂, (Module.call {} call1 ⟨.fn 0, [.int 32 (.val 21#32)], [.int 32], {}⟩).run o s₁ =
      .ret [] (.ok (.ret (.int 32 (.val 42))), s₂) ∧ s₂.active = s₁.active ∧ s₂.atexit = s₁.atexit ∧
        s₂.mem.frames = s₁.mem.frames := by
  rw [run_call_fn (fn := call1.f0) rfl rfl (by simp [ha]) (by simp [FrameRoom])]
  obtain ⟨m', hp⟩ : ∃ m', (enterSt {} 0 (call1.f0.attrs.meet {}) s₁).mem.popFrame = .ok m' := by
    simp [enterSt, pushMem, Mem.popFrame]
  have hb := run_blockStep_ret (cfg := {}) (m := call1) (call := Module.call {} call1) (f := 0)
    (fn := call1.f0) (ρ := #[.int 32 (.val 21#32), .int 32 (.val 42#32)]) (op := .loc 1)
    (v := .int 32 (.val 42#32)) (o := o) (s := enterSt {} 0 (call1.f0.attrs.meet {}) s₁)
    (s₁ := enterSt {} 0 (call1.f0.attrs.meet {}) s₁) rfl (run_leaveU_ret rfl rfl rfl rfl rfl hp)
  refine ⟨_, run_runBM_ret (s' := ((StG.setMem (enterSt {} 0 (call1.f0.attrs.meet {}) s₁) m').setActive
      (StG.setMem (enterSt {} 0 (call1.f0.attrs.meet {}) s₁) m').active.tail).setActs
      (StG.setMem (enterSt {} 0 (call1.f0.attrs.meet {}) s₁) m').acts.tail) ?_, ?_⟩
  · rw [c1_f_body]
    exact hb
  · refine ⟨by simp [enterSt, ha], rfl, ?_⟩
    simp [enterSt, pushMem, Mem.pushFrame, Mem.popFrame] at hp ⊢
    rw [← hp]

/-- `@f`'s return attributes. -/
abbrev c1cra : ParamAttrs := {captures := { address := CaptureAddress.all, provenance := CaptureProvenance.all }}

theorem c1_retAttrs [Who] (o : Orc) (s : St) :
    (CallTarget.retAttrs call1 ⟨.fn 0, [.int 32 (.val 21#32)], [.int 32], {}⟩ : M _).run o s = .ret [] (.ok c1cra, s) := rfl

theorem c1_resume [Who] (o : Orc) (s : St) :
    (resumeI call1.f1 #[] c1call c1cra [.int 32 (.val 21#32)] (CalleeLate.of call1 [.int 32 (.val 21#32)] c1call.retAttrs.noalias (.fn 0)) false
      (c1call.copyCharge {}) (.ret (.int 32 (.val 42#32)))).run o s = .ret [] (.ok (.inl (.int 32 (.val 42#32))), s) := by
  rfl

/-- `@main`: the call step (`run_blockStep_call`) through `call_f`, then its `ret`. -/
theorem call_main [Who] (o : Orc) (s₁ : St) (ha : s₁.active = []) :
    ∃ s₂, (Module.call {} call1 ⟨.fn 1, [], [], {}⟩).run o s₁ =
      .ret [] (.ok (.ret (.int 32 (.val 42))), s₂) ∧ s₂.atexit = s₁.atexit := by
  rw [run_call_fn (fn := call1.f1) rfl rfl (by simp [ha]) (by simp [FrameRoom])]
  have hsa : (enterSt {} 1 (call1.f1.attrs.meet {}) s₁).active = [1] := by simp [enterSt, ha]
  obtain ⟨s₂, hc, hca, hcx, hcf⟩ := call_f o _ hsa
  obtain ⟨m', hp⟩ : ∃ m', s₂.mem.popFrame = .ok m' := by
    simp only [Mem.popFrame, hcf]; simp [enterSt, pushMem, Mem.pushFrame]
  have hstep := run_blockStep_call (cfg := {}) (m := call1) (call := Module.call {} call1) (f := 1)
    (fn := call1.f1) (lb := 0) (ρ := #[]) (k := fun v => instsB {} call1 (Module.call {} call1) 1 call1.f1 0
      call1.f1.blocks[0].term (#[].push v) []) (c := c1call) (o := o)
    (c1_begin o _) rfl (c1_retAttrs o _) hc (c1_resume o s₂)
  have hb := run_blockStep_ret (cfg := {}) (m := call1) (call := Module.call {} call1) (f := 1)
    (fn := call1.f1) (ρ := #[.int 32 (.val 42#32)]) (op := .loc 0)
    (v := .int 32 (.val 42#32)) (o := o) (s := s₂) (s₁ := s₂) rfl (run_leaveU_ret rfl rfl rfl rfl rfl hp)
  refine ⟨((s₂.setMem m').setActive (s₂.setMem m').active.tail).setActs (s₂.setMem m').acts.tail,
    run_runBM_ret ?_, ?_⟩
  · rw [fnBody_insts (b := call1.f1.blocks[0]) rfl]
    exact hstep.trans (by rw [T_prepend_nil]; exact hb)
  · simp only [StG.setActs, StG.setActive, StG.setMem]; simp [hcx, enterSt]

/-- `ObsL` of `call1`: it returns `42`. -/
theorem obs_call1 (o : Orc) :
    Equiv.ObsL (runAt {} call1 1 [] o) = .fin {} (.ret (.int 32 (.val 42))) := by
  letI : Who := Who.main
  obtain ⟨s₁, hi, hh, ha⟩ := init_quiet (m := call1) rfl rfl o
  obtain ⟨s₂, hc, hx⟩ := call_main o s₁ ha
  exact ObsL_of_ret (runAt_of_call hi hc (by rw [hx]; exact hh)) rfl

end Equiv.Sim.L.Examples
