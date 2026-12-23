import LLVM2Lean
import LLVM2Lean.Frontend.LLDef
import Equiv.Sim.LExamples
import Equiv.Sim.LCfg

/-! # Corpus examples and mutations of the CFG/call layer

Non-vacuity of `Equiv.Sim.LCfg` (rule 6): the corpus programs of `Equiv.Sim.LExamples` run
through the cfg-L lemmas, and `tests/ll/factrect.ll` (recursion, F1), here with `@main`'s call
marked `tail`, through `L.run_call_ret` at every depth (`NorecOK`) and
`L.blockStep_call_fn_tail`. Two mutations show the lemmas' hypotheses are needed: `noreturn` on
the callee (`L.leaveU_ret_F1`'s `hnr`) makes the return UB, and a missing block makes the jump
`illFormed` (`L.runBM_none`).
-/

namespace Equiv.Sim.L.CfgExamples
open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Sim.L.Examples
set_option maxRecDepth 100000

/-! ## `ret42`, `call1`, `loop10` -/

/-- `ret42` through the cfg-L lemmas: `L.run_call_ret`, `L.runBM_ret`, `L.leaveU_ret_F1`. -/
example [Who] (o : Orc) (s : St) (ha : activeOK ret42 s) :
    ∃ s₂, (Module.call {} ret42 ⟨.fn 0, [], [], {}⟩).run o s =
      .ret [] (.ok (.ret (.int 32 (.val 42))), s₂) ∧ s₂.active = s.active ∧ s₂.atexit = s.atexit := by
  obtain ⟨⟨fr, hfr⟩, hac, hxs, hat⟩ := enterSt_frame (cfg := {}) (f := 0) (ret42.f0.attrs.meet {}) s
  obtain ⟨s₂, hl, -, -, h2, -, h4⟩ := leaveU_ret_F1 (o := o) (ρ := #[]) (v := .int 32 (.val 42#32))
    (fn := ret42.f0) rfl rfl rfl rfl hfr hac hxs
  refine ⟨s₂, run_call_ret (fn := ret42.f0) rfl rfl (NorecOK.of_module rfl ha) (by simp [FrameRoom])
    (runBM_ret (b := ret42.f0.blocks[0]) rfl
      (run_blockStep_ret (cfg := {}) (m := ret42) (call := Module.call {} ret42) (f := 0) rfl hl)), h2, h4.trans hat⟩

/-- `call1` through the cfg-L lemmas: `@main`'s call by `L.blockStep_call_fn` (with
`L.resumeI_F1`), `@f` by `L.run_call_ret`. -/
example [Who] (o : Orc) (s : St) (ha : activeOK call1 s) :
    ∃ s₂, (Module.call {} call1 ⟨.fn 1, [], [], {}⟩).run o s =
      .ret [] (.ok (.ret (.int 32 (.val 42))), s₂) ∧ s₂.active = s.active ∧ s₂.atexit = s.atexit := by
  obtain ⟨⟨fr, hfr⟩, hac, hxs, hat⟩ := enterSt_frame (cfg := {}) (f := 1) (call1.f1.attrs.meet {}) s
  generalize hs₁ : enterSt {} 1 (call1.f1.attrs.meet {}) s = s₁ at hfr hac hxs hat
  have ha₁ : activeOK call1 s₁ := by
    intro g hg; rw [hac] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · decide
    · exact ha g hg
  obtain ⟨⟨fr', hfr'⟩, hac', hxs', hat'⟩ := enterSt_frame (cfg := {}) (f := 0) (call1.f0.attrs.meet {}) s₁
  obtain ⟨s₃, hl₃, -, h1₃, h2₃, h3₃, h4₃⟩ := leaveU_ret_F1 (o := o)
    (ρ := #[.int 32 (.val 21#32), .int 32 (.val 42#32)]) (v := .int 32 (.val 42#32))
    (fn := call1.f0) rfl rfl rfl rfl hfr' hac' hxs'
  have hc := run_call_ret (cfg := {}) (f := 0) (fn := call1.f0) (args := [.int 32 (.val 21#32)])
    (tys := [.int 32]) (o := o) rfl rfl (NorecOK.of_module rfl ha₁)
    (by simp [FrameRoom]) (runBM_ret (b := call1.f0.blocks[0]) rfl (by
      rw [← fnBody_of (b := call1.f0.blocks[0]) rfl, show [Val.int 32 (.val 21#32)].toArray =
        #[.int 32 (.val 21#32)] from rfl, c1_f_body]
      exact run_blockStep_ret rfl hl₃))
  obtain ⟨s₂, hl, -, -, h2, -, h4⟩ := leaveU_ret_F1 (o := o) (ρ := #[.int 32 (.val 42#32)])
    (v := .int 32 (.val 42#32)) (fn := call1.f1) rfl rfl rfl rfl (h1₃.trans hfr) (h2₃.trans hac)
    (h3₃.trans hxs)
  subst hs₁
  refine ⟨s₂, run_call_ret (fn := call1.f1) rfl rfl (NorecOK.of_module rfl ha) (by simp [FrameRoom])
    (runBM_ret (b := call1.f1.blocks[0]) rfl ?_), h2, h4.trans (h4₃.trans (hat'.trans hat))⟩
  rw [blockB, show call1.f1.blocks[0].insts = [.call c1call] from rfl, instsB]
  refine (blockStep_call_fn (c := c1call) rfl (c1_begin o _) rfl hc (c1_resume o s₃)).trans ?_
  rw [T_prepend_nil]
  exact run_blockStep_ret rfl hl

/-- `loop10` through the cfg-L lemmas: the entry block's jump by `L.runBM_jump`, then the loop
(`loop10_iter`), the exit block's return by `L.runBM_ret`; the whole call by `L.run_call_ret`. -/
example [Who] (o : Orc) (s : St) (ha : activeOK loop10 s) :
    ∃ s₂, (Module.call {} loop10 ⟨.fn 0, [], [], {}⟩).run o s =
      .ret [] (.ok (.ret (.int 32 (.val 45))), s₂) ∧ s₂.active = s.active ∧ s₂.atexit = s.atexit := by
  obtain ⟨⟨fr, hfr⟩, hac, hxs, hat⟩ := enterSt_frame (cfg := {}) (f := 0) (loop10.f0.attrs.meet {}) s
  obtain ⟨s₂, hl, -, -, h2, -, h4⟩ := leaveU_ret_F1 (o := o) (ρ := #[.int 32 (.val 9#32),
    .int 32 (.val 36#32), .int 32 (.val 45#32), .int 32 (.val 10#32), .int 1 (.val 0#1)])
    (v := .int 32 (.val 45#32)) (fn := loop10.f0) rfl rfl rfl rfl hfr hac hxs
  refine ⟨s₂, run_call_ret (fn := loop10.f0) rfl rfl (NorecOK.of_module rfl ha) (by simp [FrameRoom])
    ?_, h2, h4.trans hat⟩
  rw [runBM_jump (b := loop10.f0.blocks[0]) (j' := (1, #[.int 32 (.val 0#32), .int 32 (.val 0#32)]))
    rfl (by rw [← fnBody_of rfl, show ([] : List Val).toArray = #[] from rfl, loop10_entry,
      blockStep_jump]; rfl), T_prepend_nil]
  rw [loop10_iter {} _ o _ 9 (Nat.le_refl 9)]
  exact runBM_ret (b := loop10.f0.blocks[2]) rfl
    (run_blockStep_ret (cfg := {}) (m := loop10) (call := Module.call {} loop10) (f := 0) rfl hl)

/-! ## `factrect`: recursion, and a `tail` call

`tests/ll/factrect.ll` with `@main` at no argument (its arguments are unused) returning
`@factorial(5)`, and `@main`'s call marked `tail` to exercise `L.blockStep_call_fn_tail`. -/

ll_def factrect "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"
target triple = \"x86_64-unknown-linux-gnu\"
define i64 @factorial(i64 %n) {
  %cmp = icmp eq i64 %n, 0
  br i1 %cmp, label %ret1, label %recurse
ret1:
  ret i64 1
recurse:
  %1 = sub i64 %n, 1
  %2 = call i64 @factorial(i64 %1)
  %3 = mul i64 %n, %2
  ret i64 %3
}
define i64 @main() {
  %1 = tail call i64 @factorial(i64 5)
  ret i64 %1
}
"

/-- `n!` modulo `2^64`. -/
def factBV : Nat → BitVec 64
  | 0 => 1
  | k + 1 => BitVec.ofNat 64 (k + 1) * factBV k

theorem fr_entry [Who] (cfg : SemCfg) (call : CallTarget → M Ret) (n : BitVec 64) :
    fnBody cfg factrect call 0 factrect.f0 (0, #[.int 64 (.val n)]) =
      if n = 0#64 then jump 2 #[.int 64 (.val n), .int 1 (.val 1#1)]
      else jump 1 #[.int 64 (.val n), .int 1 (.val 0#1)] := by
  rw [fnBody_insts (b := factrect.f0.blocks[0]) rfl]
  simp [instsB, stepI, IR.execK, Inst.exec, icmpVal, termB, jumpB, Func.block?, Opd.evalList,
    Env.jump, liftM, monadLift, MonadLift.monadLift, ICmpPred.evalBits, ICmpPred.bits,
    Val.asCond, PVal.getDefined]
  by_cases h : n = 0#64
  · simp [h]
  · have h' : (n == 0#64) = false := by simpa using h
    simp [h, h']

/-- `@factorial`'s recursive call site. -/
abbrev frCall : Call := match factrect.f0.blocks[1]!.insts with | [_, Inst.call c, _] => c | _ => default

theorem fr_recurse_sub [Who] (cfg : SemCfg) (call : CallTarget → M Ret) (n : BitVec 64) :
    fnBody cfg factrect call 0 factrect.f0 (1, #[.int 64 (.val n), .int 1 (.val 0#1)]) =
      stepI cfg factrect call 0 factrect.f0 1 #[.int 64 (.val n), .int 1 (.val 0#1), .int 64 (.val (n - 1))]
        (fun v => instsB cfg factrect call 0 factrect.f0 1 factrect.f0.blocks[1].term
          (#[.int 64 (.val n), .int 1 (.val 0#1), .int 64 (.val (n - 1))].push v)
          (factrect.f0.blocks[1].insts.drop 2)) (.call frCall) := by
  rw [fnBody_insts (b := factrect.f0.blocks[1]) rfl]
  simp [instsB, stepI, IR.execK, Inst.exec, liftM, monadLift, MonadLift.monadLift, IBinOp.run,
    IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits,
    PVal.poisonIf]

/-- What a returning call of `@factorial` keeps of its caller's state. -/
def Kept (s s₂ : St) : Prop :=
  s₂.active = s.active ∧ s₂.acts = s.acts ∧ s₂.atexit = s.atexit ∧ s₂.mem.frames = s.mem.frames

theorem fr_begin [Who] (o : Orc) (s : St) (n : BitVec 64) :
    (beginCall {} factrect factrect.f0 #[.int 64 (.val n), .int 1 (.val 0#1), .int 64 (.val (n - 1))]
      frCall : M _).run o s =
    .ret [] (.ok (.inl ⟨.fn 0, [.int 64 (.val (n - 1))], [.int 64], {}⟩), s) := by
  rfl

theorem fr_resume [Who] (o : Orc) (s : St) (n v : BitVec 64) :
    (resumeI factrect.f0 #[.int 64 (.val n), .int 1 (.val 0#1), .int 64 (.val (n - 1))] frCall {}
      [.int 64 (.val (n - 1))] (CalleeLate.of factrect [.int 64 (.val (n - 1))] frCall.retAttrs.noalias (.fn 0)) false
      (frCall.copyCharge {}) (.ret (.int 64 (.val v)))).run o s =
    .ret [] (.ok (.inl (.int 64 (.val v))), s) := by
  rfl

theorem fr_mul [Who] (cfg : SemCfg) (call : CallTarget → M Ret) (n v : BitVec 64) :
    instsB cfg factrect call 0 factrect.f0 1 factrect.f0.blocks[1].term
          (#[.int 64 (.val n), .int 1 (.val 0#1), .int 64 (.val (n - 1))].push (.int 64 (.val v)))
          (factrect.f0.blocks[1].insts.drop 2) =
      termB cfg factrect call 0 factrect.f0 #[.int 64 (.val n), .int 1 (.val 0#1),
        .int 64 (.val (n - 1)), .int 64 (.val v), .int 64 (.val (n * v))] (.ret (some (.loc 4))) := by
  simp [instsB, stepI, IR.execK, Inst.exec, liftM, monadLift, MonadLift.monadLift, IBinOp.run,
    IBinOp.ubDec, IBinOp.isDiv, IBinOp.isSDiv, IBinOp.evalBits, IBinOp.poisonCond, IBinOp.bits,
    PVal.poisonIf]

theorem fr_ret1 [Who] (cfg : SemCfg) (call : CallTarget → M Ret) (n : BitVec 64) :
    fnBody cfg factrect call 0 factrect.f0 (2, #[.int 64 (.val n), .int 1 (.val 1#1)]) =
      termB cfg factrect call 0 factrect.f0 #[.int 64 (.val n), .int 1 (.val 1#1)]
        (.ret (some (.const (.int 64 1#64)))) := by
  rw [fnBody_insts (b := factrect.f0.blocks[2]) rfl]; rfl

/-- Leaving `@factorial` from a state whose frame, active function and activation are its own. -/
theorem fr_leave [Who] (o : Orc) {ρ : Env} {v : Val} {s s' : St}
    (hk : Kept (enterSt {} 0 (factrect.f0.attrs.meet {}) s) s') :
    ∃ s₂, (leaveU factrect.f0 ρ (.ret v)).run o s' = .ret [] (.ok (), s₂) ∧ Kept s s₂ := by
  obtain ⟨ha, hx, he, hf⟩ := hk
  obtain ⟨⟨fr, hfr⟩, hac, hxs, hat⟩ := enterSt_frame (cfg := {}) (f := 0) (factrect.f0.attrs.meet {}) s
  obtain ⟨s₂, h, -, h1, h2, h3, h4⟩ := leaveU_ret_F1 (o := o) (ρ := ρ) (v := v) (fn := factrect.f0)
    rfl rfl rfl rfl (hf.trans hfr) (ha.trans hac) (hx.trans hxs)
  exact ⟨s₂, h, h2, h3, h4.trans (he.trans hat), h1⟩

/-- **`@factorial(k)` returns `k!`** (mod `2^64`), at any depth: by induction on `k`, the recursive
call through `L.run_call_ret` (recursion allowed, `NorecOK.of_module`) and `L.blockStep_call_fn`. -/
theorem call_fact [Who] (o : Orc) : ∀ k : Nat, k < 2 ^ 64 → ∀ s : St, activeOK factrect s →
    ∃ s₂, (Module.call {} factrect ⟨.fn 0, [.int 64 (.val (BitVec.ofNat 64 k))], [.int 64], {}⟩).run o s =
      .ret [] (.ok (.ret (.int 64 (.val (factBV k)))), s₂) ∧ Kept s s₂ := by
  intro k
  induction k with
  | zero =>
    intro _ s ha
    obtain ⟨s₂, hl, hk⟩ := fr_leave o (ρ := #[.int 64 (.val 0#64), .int 1 (.val 1#1)])
      (v := .int 64 (.val 1#64)) (s := s) (s' := enterSt {} 0 (factrect.f0.attrs.meet {}) s)
      ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨s₂, run_call_ret (fn := factrect.f0) rfl rfl (NorecOK.of_module rfl ha) (by simp [FrameRoom]) ?_, hk⟩
    rw [run_runBM_fnjump ((fr_entry _ _ _).trans (by simp; rfl))]
    refine run_runBM_ret ?_
    rw [fr_ret1]
    exact run_blockStep_ret rfl hl
  | succ k ih =>
    intro hk s ha
    have hne : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
      intro h
      have := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt hk] at this
    have hsub : BitVec.ofNat 64 (k + 1) - 1 = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
      omega
    have ha' : activeOK factrect (enterSt {} 0 (factrect.f0.attrs.meet {}) s) := by
      intro g hg
      simp only [enterSt, StG.setMem, StG.setActs, StG.setActive] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · decide
      · exact ha g hg
    obtain ⟨s₃, hc, hk₃⟩ := ih (by omega) _ ha'
    obtain ⟨s₂, hl, hk₂⟩ := fr_leave o (ρ := #[.int 64 (.val (BitVec.ofNat 64 (k + 1))), .int 1 (.val 0#1),
        .int 64 (.val (BitVec.ofNat 64 (k + 1) - 1)), .int 64 (.val (factBV k)),
        .int 64 (.val (BitVec.ofNat 64 (k + 1) * factBV k))])
      (v := .int 64 (.val (BitVec.ofNat 64 (k + 1) * factBV k))) hk₃
    refine ⟨s₂, run_call_ret (fn := factrect.f0) rfl rfl (NorecOK.of_module rfl ha) (by simp [FrameRoom]) ?_, hk₂⟩
    rw [run_runBM_fnjump ((fr_entry _ _ _).trans (by simp [hne]; rfl))]
    refine run_runBM_ret ?_
    rw [fr_recurse_sub]
    have hc' := hc
    rw [← hsub] at hc'
    refine (blockStep_call_fn (s₂ := s₃) rfl (fr_begin o _ _) rfl hc' (fr_resume o s₃ _ _)).trans ?_
    rw [T_prepend_nil, fr_mul]
    exact run_blockStep_ret rfl hl

/-- `@main`'s `tail` call site. -/
abbrev mainCall : Call := match factrect.f1.blocks[0]!.insts with | [Inst.call c] => c | _ => default

theorem main_begin [Who] (o : Orc) (s : St) :
    (beginCall {} factrect factrect.f1 #[] mainCall : M _).run o s =
    .ret [] (.ok (.inl ⟨.fn 0, [.int 64 (.val 5#64)], [.int 64], {}⟩), s) := by
  rfl

theorem main_resume [Who] (o : Orc) (s : St) (v : BitVec 64) :
    (resumeI factrect.f1 #[] mainCall {} [.int 64 (.val 5#64)]
      (CalleeLate.of factrect [.int 64 (.val 5#64)] mainCall.retAttrs.noalias (.fn 0)) true
      (mainCall.copyCharge {}) (.ret (.int 64 (.val v)))).run o s =
    .ret [] (.ok (.inl (.int 64 (.val v))), s.setMem (s.hideMem false)) :=
  resumeI_F1_tail rfl rfl rfl rfl

theorem fact5 : factBV 5 = 120#64 := by decide

/-- **`@main`'s `tail call @factorial(5)` returns `120`**, through `L.blockStep_call_fn_tail`:
`@main`'s frame owns no block, so the hide and the reveal leave the memory as it is
(`St.hideMem_of_empty`). -/
theorem call_main [Who] (o : Orc) (s : St) (ha : s.active = []) :
    ∃ s₂, (Module.call {} factrect ⟨.fn 1, [], [], {}⟩).run o s =
      .ret [] (.ok (.ret (.int 64 (.val 120#64))), s₂) ∧ s₂.atexit = s.atexit := by
  obtain ⟨⟨fr, hfr⟩, hac, hxs, hat⟩ := enterSt_frame (cfg := {}) (f := 1) (factrect.f1.attrs.meet {}) s
  generalize hs₁ : enterSt {} 1 (factrect.f1.attrs.meet {}) s = s₁ at hfr hac hxs hat
  have hte : TopFrameEmpty s₁.mem := by subst hs₁; exact ⟨_, _, rfl, rfl⟩
  have hhide : s₁.setMem (s₁.hideMem true) = s₁ := by rw [St.hideMem_of_empty hte]; rfl
  have ha₁ : activeOK factrect s₁ := by
    intro g hg; subst hs₁; simp [enterSt, ha] at hg; subst hg; decide
  obtain ⟨(s₃ : St), hc, hk₃⟩ := call_fact o 5 (by decide) s₁ ha₁
  have hte₃ : TopFrameEmpty s₃.mem := by
    obtain ⟨fr, frs, hf, he⟩ := hte; exact ⟨fr, frs, hk₃.2.2.2.trans hf, he⟩
  have hrev : s₃.setMem (s₃.hideMem false) = s₃ := by rw [St.hideMem_of_empty hte₃]; rfl
  obtain ⟨s₂, hl, -, h1, h2, h3, h4⟩ := leaveU_ret_F1 (o := o) (ρ := #[.int 64 (.val 120#64)])
    (v := .int 64 (.val 120#64)) (fn := factrect.f1) rfl rfl rfl rfl
    (hk₃.2.2.2.trans hfr) (hk₃.1.trans hac) (hk₃.2.1.trans hxs)
  refine ⟨s₂, run_call_ret (fn := factrect.f1) rfl rfl (NorecOK.of_module rfl (by simp [activeOK, ha]))
    (by simp [FrameRoom]) ?_, h4.trans (hk₃.2.2.1.trans hat)⟩
  subst hs₁
  refine run_runBM_ret ?_
  rw [fnBody_insts (b := factrect.f1.blocks[0]) rfl,
    show factrect.f1.blocks[0].insts = [.call mainCall] from rfl, instsB]
  rw [fact5] at hc
  have hc' := hc; rw [← hhide] at hc'
  refine (blockStep_call_fn_tail (s₂ := s₃) rfl rfl (main_begin o _) rfl hc'
    ((main_resume o s₃ _).trans (by rw [hrev]))).trans ?_
  rw [T_prepend_nil]
  exact run_blockStep_ret rfl hl

/-- `ObsL` of `factrect`: it returns `120`. -/
theorem obs_factrect (o : Orc) :
    Equiv.ObsL (runAt {} factrect 1 [] o) = .fin {} (.ret (.int 64 (.val 120))) := by
  letI : Who := Who.main
  obtain ⟨s₁, hi, hh, ha⟩ := init_quiet (m := factrect) rfl rfl o
  obtain ⟨s₂, hc, hx⟩ := call_main o s₁ ha
  exact ObsL_of_ret (runAt_of_call hi hc (by rw [hx]; exact hh)) rfl

/-! ## Mutations -/

/-- **`noreturn` on `@factorial`**: `leaveU_ret_F1`'s `hnr` fails, and leaving it is UB. -/
theorem leave_noreturn [Who] (o : Orc) (ρ : Env) (v : Val) (s : St) :
    (leaveU { factrect.f0 with attrs := { factrect.f0.attrs with noreturn := true } } ρ (.ret v)).run o s =
      .ret [] (.error (.ub "return from a noreturn function"), s) := by
  rw [leaveU_ret_eq _ _ _ rfl]
  rfl

/-- **The value**: `obs_factrect` pins `5! = 120`; the observation is
not `.ret 121` (an off-by-one result), at any oracle. -/
theorem obs_factrect_not_121 (o : Orc) :
    Equiv.ObsL (runAt {} factrect 1 [] o) ≠ .fin {} (.ret (.int 64 (.val 121))) := by
  rw [obs_factrect o]
  intro h
  injection h with _ h
  injection h with h
  injection h with _ h
  injection h with h
  exact absurd h (by decide)

/-- **A missing block**: with `@factorial`'s `ret1` block dropped, the entry block's jump at
`n = 0` raises `illFormed` (a no-claim outcome, as Vellvm's `FailureE`). -/
def factrectNoBlk : Module :=
  { factrect with funcs := factrect.funcs.set! 0 { factrect.f0 with blocks := factrect.f0.blocks.pop } }

theorem noBlk_entry [Who] (o : Orc) (s : St) :
    (blockStep (fnBody {} factrectNoBlk (Module.call {} factrectNoBlk) 0 factrectNoBlk.funcs[0]!
      (0, #[.int 64 (.val 0#64)]))).run o s =
      .ret [] (.error (.illFormed "jump: no such block"), s) := by
  rfl

end Equiv.Sim.L.CfgExamples
