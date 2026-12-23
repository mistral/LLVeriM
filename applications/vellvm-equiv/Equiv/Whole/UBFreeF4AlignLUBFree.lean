import Equiv.Whole.UBFreeF4AlignLExamples
import Equiv.Sim.InstrF4Mem
import Equiv.Sim.InstrF3LoadGep
import Equiv.Ops.MemInvInitF4Quiet
import Equiv.Ops.MemInvInitF4Free
import Equiv.Ops.InitModuleNoOomF4
import Equiv.Whole.ExamplesRun
import Equiv.Sim.Term
import Equiv.Whole.RelF3
import Equiv.Differences.D0053

/-!
# The every-oracle `UBFreeL` halves of the `¬ AlignedRunL` witnesses

`UBFreeF4AlignLExamples` proves the `¬ AlignedRunL` halves of `sg_ubfree_not_alignedL_stmt`
(`align_structglobal.ll`, D-0053) and `d50_ubfree_not_alignedL_stmt` (`D-0050.ll`). Before this
module their `UBFreeL` halves were shown only at `Orc.zero` (`UBFreeF4Examples.sg_ret`,
`D0050.runL_d50`). This module proves them at every oracle (`ubfreeL_sg`, `ubfreeL_d50`), so both
statements are now theorems (`sg_ubfree_not_alignedL`, `d50_ubfree_not_alignedL`).
`D-0053.ll` itself is also covered (the `D0053.not_E1` program): `ubfreeL_d53` here,
`UBFreeF4AlignLExamples.not_alignedRunL_d53`, and `d53_ubfree_not_alignedL`.

Neither program calls a library function. The proof is symbolic in the oracle `o`, and `LibOk` is
not used.
* `initModule` returns (`InitModuleNoOomF4.initModule_ret_F4`). Its end state is quiet and
  access-free (`MemInvInitF4.initModule_quiet`, `initModule_accessFree`).
* `@main` runs one block (`sg_call`, `d50_call`, `d53_call`). Each of its steps either goes on or stops with an
  outcome that is not `.ub`:
  * `alloca {i8}` (`d50`): `Mem.alloca`'s errors at size `1 < 2^63` are `illFormed`/`oom`
    (`alloca_err_ne_ub`).
  * `store i8 5, align 1` into the fresh alive stack block: its write check passes.
  * `load` (`i64` of `@s`'s 8-byte, 8-aligned block; `i8` of the `alloca`; `i8` of `D-0053.ll`'s
    `@g`, a 1-byte block at alignment `Ty.globalAlign {i8} = 8`): the read check passes,
    so `loadU` returns or refuses with `unspecRead`/`addrRead` (`.unsupported`, `Mem.loadU_cases`).
  * the cast and `ret` return (`sg_tail`, `d50_tail`, `d53_tail`).
* On return, `runL` ends in `.ok (.ret v)` (`ExamplesRun.runL_of_call`). On an error, it is the
  call's (`Glue.runAt_of_call_err`), which is not `.ub`.

Standard axioms only.
-/

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L
open Equiv.Whole.UBFreeF4Examples (sgM)
open Equiv.Differences.D0050 (d50M)
open Equiv.Whole.GlobalAlignF4 (d53M)
open Equiv.Ops.MemInvInitF4 (initModule_run_inv heval_of GChain FChain IChain)
open Equiv.Sim.InstrF4Mem (blockStep_load4 blockStep_load4_err run_eval_global EvalsTo)

namespace Equiv.Whole.UBFreeF4AlignLUBFree

/-! ## `align_structglobal.ll` -/

/-- `align_structglobal.ll`'s `trunc` and `ret i32` after the `load`: the block returns. -/
theorem sg_tail [Who] (o : Orc) (s : St) (x : PVal 64) (m' : Mem) (hp : s.mem.popFrame = .ok m') :
    ∃ v, (blockStep (instsB {} sgM (Module.call {} sgM) 0 sgM.funcs[0] 0 (.ret (some (.loc 1)))
      #[.int 64 x] [.cast .trunc {} (.int 64) (.int 32) (.loc 0)])).run o s =
      .ret [] (.ok (.inr (.ret v)), ((s.setMem m').setActive (s.setMem m').active.tail).setActs
        (s.setMem m').acts.tail) := by
  simp only [instsB, stepI, IR.execK, Inst.exec, castVal]
  simp
  refine ⟨.int 32 (CastOp.trunc.eval {} 32 x), run_blockStep_ret ?_ (run_leaveU_ret rfl rfl rfl rfl rfl hp)⟩
  have : sgM.funcs[0].retAttrs = {} := by decide +kernel
  simp only [this]
  simp [Equiv.Sim.Term.checkAttrs_empty_int]

/-- **`@main` of `align_structglobal.ll` at any oracle**: it returns with no `atexit` handler, or
stops with an outcome that is not `.ub` (the `load`'s check passes; `loadU` refuses only
`.unsupported`). -/
theorem sg_call (o : Orc) (s₁ : St) (hrun : (letI : Who := Who.main; (IR.initModule sgM : M Unit)).run o St.init = .ret [] (.ok (), s₁))
    (hgl : s₁.addrs.globals[0]? = some ⟨1, 0, []⟩) (k : BlockMeta) (hk : s₁.mem.meta? 1 = some k)
    (hsz : k.size = 8) (hal : k.align = 8) (hlive : k.live = .alive) (hhid : k.hidden = false) :
    (∃ l v s₂, (haveI : Who := Who.main; (Module.call {} sgM ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.ok (.ret v), s₂) ∧ s₂.atexit.handlers = []) ∨
    (∃ l e s₂, (haveI : Who := Who.main; (Module.call {} sgM ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_of Equiv.Whole.UBFreeF4AlignLExamples.modF4_sg) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval_of Equiv.Whole.UBFreeF4AlignLExamples.modF4_sg) hrun
  rw [run_call_fn (fn := sgM.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 sgM.funcs[0] s₁ (by decide +kernel) hA
  generalize hs : enterSt {} 0 (sgM.funcs[0].attrs.meet {}) s₁ = s at hAs
  have hgs : s.addrs.globals[0]? = some ⟨1, 0, []⟩ := by rw [← hs]; exact hgl
  have hks : s.mem.meta? 1 = some k := by rw [← hs]; exact hk
  have hhs : s.atexit.handlers = [] := by rw [← hs]; exact hQ.2.1
  obtain ⟨m', hpop⟩ : ∃ m', s.mem.popFrame = .ok m' := by
    rw [← hs]; exact ⟨_, rfl⟩
  have hc : s.mem.check ⟨1, 0, []⟩ (Ty.int 64).storeSize (alignOr (.int 64) 8) .read = .ok k := by
    rw [Mem.check_eq_ok_iff]
    refine ⟨by decide, hks, (by rw [hlive]; decide), hhid, (by intro h; cases h), ?_, ?_, ?_,
      fun _ => Mem.reused_of_live_ne (by rw [hlive]; decide)⟩
    · rw [hsz]; decide
    · rw [hal]; decide
    · decide
  have hb : (blockStep (fnBody {} sgM (Module.call {} sgM) 0 sgM.funcs[0] (0, #[]))).run o s =
      (blockStep (instsB {} sgM (Module.call {} sgM) 0 sgM.funcs[0] 0 (.ret (some (.loc 1))) #[]
        [.load (.int 64) (.const (.global 0 0)) 8 false {} none {},
         .cast .trunc {} (.int 64) (.int 32) (.loc 0)])).run o s := by
    rw [fnBody_insts (b := sgM.funcs[0].blocks[0]) rfl]; rfl
  have hp : EvalsTo (#[] : Env) (.const (.global 0 0)) o s (.ptr (.val ⟨1, 0, []⟩)) := @run_eval_global _ #[] 0 ⟨1, 0, []⟩ o s hgs
  rcases Mem.loadU_cases s.mem (.int 64) (.val ⟨1, 0, []⟩) (alignOr (.int 64) 8) with hl | ⟨hl, -⟩
  · rw [Mem.load_eq (by decide) hc] at hl
    rcases Equiv.Sim.InstrF4Mem.intReadOK_or_barred s (.int 64) (.val ⟨1, 0, []⟩) (alignOr (.int 64) 8) with hR | hR
    · rw [blockStep_load4 _ _ _ _ _ _ _ _ _ _ _ _ _ o s hAs hp _ hR hl
        (Equiv.Sim.InstrF3.apply_empty _ trivial)] at hb
      obtain ⟨v, hv⟩ := sg_tail o s _ m' hpop
      left
      exact ⟨_, _, _, run_runBM_ret (hb.trans hv), hhs⟩
    · right
      rw [Equiv.Sim.InstrF4Mem.blockStep_load4_barred _ _ _ _ _ _ _ _ _ _ _ _ _ o s hAs hp _ rfl hR] at hb
      refine ⟨[], Mem.addrBarredRead, s, runBM_error (b := sgM.funcs[0].blocks[0]) rfl ?_, fun w h => by simp [Mem.addrBarredRead, capBreachOut] at h⟩
      rw [← hb, fnBody_insts (b := sgM.funcs[0].blocks[0]) rfl]; rfl
  · right
    have herr : ∀ e, (e = Mem.unspecRead ∨ e = Mem.addrRead) →
        s.mem.loadU (.int 64) (.val ⟨1, 0, []⟩) (alignOr (.int 64) 8) = .error e →
        ∃ l e s₂, (runBM (fnBody {} sgM (Module.call {} sgM) 0 sgM.funcs[0]) (0, #[])).run o s =
          .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w := by
      intro e he hl
      rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s hAs hp _ hl] at hb
      refine ⟨[], e, s, runBM_error (b := sgM.funcs[0].blocks[0]) rfl ?_, ?_⟩
      · rw [← hb, fnBody_insts (b := sgM.funcs[0].blocks[0]) rfl]; rfl
      · intro w h; subst h; rcases he with he | he <;> simp [Mem.unspecRead, Mem.addrRead] at he
    rcases hl with hl | hl
    · exact herr _ (.inl rfl) hl
    · exact herr _ (.inr rfl) hl

/-- After `initModule`, `@s` is block 1 at offset 0, alive, unhidden, of size 8 and alignment 8. -/
theorem sg_blk1 (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule sgM : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    sL.addrs.globals[0]? = some ⟨1, 0, []⟩ ∧ ∃ k, sL.mem.meta? 1 = some k ∧ k.size = 8 ∧ k.align = 8 ∧
      k.live = .alive ∧ k.hidden = false := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ := initModule_run_inv (heval_of Equiv.Whole.UBFreeF4AlignLExamples.modF4_sg) hrun
  have hlen : 0 < sgM.globals.toList.length := by decide +kernel
  obtain ⟨-, hsz, -, hi⟩ := hG.blocks
  obtain ⟨hp, x, e, hm⟩ := hi 0 hlen
  refine ⟨?_, ?_⟩
  · rw [← Array.getElem?_toList, hps, List.getElem?_eq_getElem hp, e]; rfl
  · have h1 : sL.mem.meta? 1 = mG.meta? 1 := by
      letI : Who := Who.main
      rw [hI.meta?]; exact (hF.meta?_old).2 1 (by rw [hsz]; simp [St.init, Mem.empty]; decide +kernel)
    rw [h1]
    refine ⟨_, hm, ?_, ?_, rfl, rfl⟩
    · exact (by decide +kernel : ∀ h : 0 < sgM.globals.toList.length, (sgM.globals.toList[0]'h).ty.allocSize = 8) hlen
    · exact (by decide +kernel : ∀ h : 0 < sgM.globals.toList.length, (sgM.globals.toList[0]'h).blockAlign = 8) hlen

theorem start_sg : Equiv.Whole.startL sgM "align_structglobal.ll" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := sgM.funcs[0]) (by decide +kernel) rfl rfl

/-- **`align_structglobal.ll` is UB-free at every oracle** (`UBFreeL`). -/
theorem ubfreeL_sg : Equiv.Whole.UBFreeF4.UBFreeL sgM "align_structglobal.ll" := by
  intro f args hst o _ evs why s hrun
  rw [start_sg] at hst
  cases hst
  rw [Equiv.Whole.Glue.runL_nil] at hrun
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4
    Equiv.Whole.UBFreeF4AlignLExamples.modF4_sg
    (by rw [Equiv.Whole.UBFreeF4AlignLExamples.lower_sg]; decide +kernel)
    (by rw [Equiv.Whole.UBFreeF4AlignLExamples.lower_sg]; decide +kernel) o
  obtain ⟨hgl, k, hk, hsz, hal, hlive, hhid⟩ := sg_blk1 o s₁ hi
  rcases sg_call o s₁ hi hgl k hk hsz hal hlive hhid with ⟨l, v, s₂, hc, hh⟩ | ⟨l, e, s₂, hc, he⟩
  · rw [← Equiv.Whole.Glue.runL_nil, Equiv.Whole.ExamplesRun.runL_of_call hi hc hh] at hrun
    cases hrun
  · rw [Equiv.Whole.Glue.runAt_of_call_err hi hc] at hrun
    cases hrun
    exact he why rfl

/-! ## `D-0050.ll` -/

/-- `Mem.alloca` below `2^63` bytes fails only with a non-UB outcome (`illFormed`, `oom`). -/
theorem alloca_err_ne_ub {m : Mem} {size align c : Nat} {d : Bool} {e : Outcome}
    (h : m.alloca size align d c = .error e) (hs : size < Mem.maxAlloc) : ∀ w, e ≠ .ub w := by
  intro w hw; subst hw
  unfold Mem.alloca at h
  split at h
  · cases h
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))] at h
    unfold Mem.alloc at h
    split at h <;> simp [bind, Except.bind, pure, Except.pure] at h

/-- The error counterpart of `InstrF3.blockStep_alloca1`: a failed `Mem.alloca` stops the block with its error. -/
theorem blockStep_alloca1_err [Who] (cfg : SemCfg) (m : Module) (call : CallTarget → M Ret) (f : FnId) (fn : Func)
    (lb : Label) (tm : Term) (ρ : Env) (rest : List Inst) (o : Orc) (s : St) (t : Ty) (a : Nat)
    (hb : cfg.budget = none) (hmax : t.allocSize < Mem.maxAlloc) (e : Outcome)
    (hal : (MemInst.charged s.mem (cfg.cost.alloca (allocaStatic lb (.const (.int 32 1))) t.allocSize)).alloca
      t.allocSize (alignOr t a) false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) = .error e) :
    ∃ s', (blockStep (instsB cfg m call f fn lb tm ρ (.alloca t 32 (.const (.int 32 1)) a false :: rest))).run o s =
      .ret [] (.error e, s') := by
  simp only [instsB, LLVM2Lean.IR.stepI, FVM.blockStep_lift_bind]
  have hcount : ((Opd.const (.int 32 1)).eval ρ : M Val).run o s = .ret [] (.ok (.int 32 (.val 1#32)), s) := by
    simp only [Opd.eval_const, Const.eval_int]; rfl
  have hch : s.mem.charge cfg.budget (cfg.cost.alloca (allocaStatic lb (.const (.int 32 1))) (BitVec.toNat (1#32) * t.allocSize)) =
      .ok (MemInst.charged s.mem (cfg.cost.alloca (allocaStatic lb (.const (.int 32 1))) t.allocSize)) := by
    rw [LLVMKit.MemOps.charge_ok (by intro b h; rw [hb] at h; cases h)]; simp
  refine ⟨(FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem
    (MemInst.charged s.mem (cfg.cost.alloca (allocaStatic lb (.const (.int 32 1))) t.allocSize)), FVM.SemM.run_bind_error ?_⟩
  rw [Equiv.Ops.allocaStep_run cfg ρ _ t 32 _ a 1#32 o s hcount (by simpa using hmax)]
  dsimp only
  rw [hch]
  simp only [BitVec.toNat_ofNat, Nat.one_mod, Nat.one_mul] at hal ⊢
  rw [hal]

/-- `D-0050.ll`'s `zext` and `ret i32` after the `load`: the block returns. -/
theorem d50_tail [Who] (o : Orc) (s : St) (q : Val) (x : PVal 8) (m' : Mem) (hp : s.mem.popFrame = .ok m') :
    ∃ v, (blockStep (instsB {} d50M (Module.call {} d50M) 0 d50M.funcs[0] 0 (.ret (some (.loc 3)))
      #[q, .unit, .int 8 x] [.cast .zext {} (.int 8) (.int 32) (.loc 2)])).run o s =
      .ret [] (.ok (.inr (.ret v)), ((s.setMem m').setActive (s.setMem m').active.tail).setActs
        (s.setMem m').acts.tail) := by
  simp only [instsB, stepI, IR.execK, Inst.exec, castVal]
  simp
  refine ⟨.int 32 (CastOp.zext.eval {} 32 x), run_blockStep_ret ?_ (run_leaveU_ret rfl rfl rfl rfl rfl hp)⟩
  have : d50M.funcs[0].retAttrs = {} := by decide +kernel
  simp only [this]
  simp [Equiv.Sim.Term.checkAttrs_empty_int]

/-- After `initModule`, the memory has the null block, so the next `alloca` is not block 0. -/
theorem d50_blocks (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule d50M : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    0 < s₁.mem.blocks.size := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ := initModule_run_inv (heval_of Equiv.Whole.UBFreeF4AlignLExamples.modF4_d50) hrun
  obtain ⟨-, hsz, -, -⟩ := hG.blocks
  have h1 := hF.meta?_old.1
  letI : Who := Who.main
  rw [hI.blocks_eq]
  have : St.init.mem.blocks.size = 1 := rfl
  omega

/-- **`@main` of `D-0050.ll` at any oracle**: it returns with no `atexit` handler, or stops with an
outcome that is not `.ub` (`alloca`: `illFormed`/`oom`; the `store`'s and `load`'s checks pass on
the fresh block; `loadU` refuses only `.unsupported`). -/
theorem d50_call (o : Orc) (s₁ : St) (hrun : (letI : Who := Who.main; (IR.initModule d50M : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    (∃ l v s₂, (haveI : Who := Who.main; (Module.call {} d50M ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.ok (.ret v), s₂) ∧ s₂.atexit.handlers = []) ∨
    (∃ l e s₂, (haveI : Who := Who.main; (Module.call {} d50M ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_of Equiv.Whole.UBFreeF4AlignLExamples.modF4_d50) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval_of Equiv.Whole.UBFreeF4AlignLExamples.modF4_d50) hrun
  have hsz0 := d50_blocks o s₁ hrun
  rw [run_call_fn (fn := d50M.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 d50M.funcs[0] s₁ (by decide +kernel) hA
  generalize hs : enterSt {} 0 (d50M.funcs[0].attrs.meet {}) s₁ = s at hAs
  have hhs : s.atexit.handlers = [] := by rw [← hs]; exact hQ.2.1
  have hbs : 0 < s.mem.blocks.size := by rw [← hs]; exact hsz0
  have hfr : s.mem.frames ≠ [] := by rw [← hs]; simp [enterSt, pushMem, Mem.pushFrame]
  have hb : (blockStep (fnBody {} d50M (Module.call {} d50M) 0 d50M.funcs[0] (0, #[]))).run o s =
      (blockStep (instsB {} d50M (Module.call {} d50M) 0 d50M.funcs[0] 0 (.ret (some (.loc 3))) #[]
        [.alloca (.struct false [.int 8]) 32 (.const (.int 32 1#32)) 8 false,
         .store (.int 8) (.const (.int 8 5#8)) (.loc 0) 1 false none {},
         .load (.int 8) (.loc 0) 8 false {} none {},
         .cast .zext {} (.int 8) (.int 32) (.loc 2)])).run o s := by
    rw [fnBody_insts (b := d50M.funcs[0].blocks[0]) rfl]; rfl
  have hfin : ∀ l e s', (blockStep (fnBody {} d50M (Module.call {} d50M) 0 d50M.funcs[0] (0, #[]))).run o s =
      .ret l (.error e, s') → (runBM (fnBody {} d50M (Module.call {} d50M) 0 d50M.funcs[0]) (0, #[])).run o s =
      .ret l (.error e, s') := by
    intro l e s' h
    refine runBM_error (b := d50M.funcs[0].blocks[0]) rfl ?_
    rw [← h, fnBody_insts (b := d50M.funcs[0].blocks[0]) rfl]; rfl
  have hb' : (blockStep (fnBody {} d50M (Module.call {} d50M) 0 d50M.funcs[0] (0, #[]))).run o s =
      (blockStep (instsB {} d50M (Module.call {} d50M) 0 d50M.funcs[0] 0 (.ret (some (.loc 3))) #[]
        [.alloca (.struct false [.int 8]) 32 (.const (.int 32 1)) 8 false,
         .store (.int 8) (.const (.int 8 5#8)) (.loc 0) 1 false none {},
         .load (.int 8) (.loc 0) 8 false {} none {},
         .cast .zext {} (.int 8) (.int 32) (.loc 2)])).run o s := hb
  clear hb
  cases hal : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.struct false [.int 8]).allocSize)).alloca (Ty.struct false [.int 8]).allocSize
      (alignOr (.struct false [.int 8]) 8) false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) with
  | error e =>
    obtain ⟨s', h⟩ := blockStep_alloca1_err {} d50M (Module.call {} d50M) 0 d50M.funcs[0] 0 _ #[] _ o s _ 8
      rfl (by decide) e hal
    right; exact ⟨_, _, _, hfin _ _ _ (hb'.trans h), alloca_err_ne_ub hal (by decide)⟩
  | ok r =>
    obtain ⟨q, m2⟩ := r
    rw [Equiv.Sim.InstrF3.blockStep_alloca1 {} d50M (Module.call {} d50M) 0 d50M.funcs[0] 0 _ #[] _ o s _ 8
      rfl (by decide) q m2 hal] at hb'
    obtain ⟨fr, frs, x, -, -, -, hq, hm2⟩ := Mem.alloca_eq_ok hal
    have hmcb : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.struct false [.int 8]).allocSize)).blocks = s.mem.blocks := rfl
    rw [hmcb] at hq hm2
    generalize hs2 : ((FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem
      (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.struct false [.int 8]).allocSize))).setMem m2 = s2 at hb'
    have hm2' : s2.mem = m2 := by rw [← hs2]; rfl
    have hA2 : s2.accessFree = true := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hAs
    have hh2 : s2.atexit.handlers = [] := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hhs
    obtain ⟨k, hk, hks, hka, hkl, hkh, hkk⟩ : ∃ k, s2.mem.meta? q.blk = some k ∧ k.size = 1 ∧ k.align = 8 ∧
        k.live = .alive ∧ k.hidden = false ∧ k.kind = .stack := by
      rw [hm2', hm2, hq]; simp [Mem.meta?]; decide
    have hq0 : q.blk ≠ 0 := by rw [hq]; exact Nat.pos_iff_ne_zero.mp hbs
    have hqo : q.off = 0 := by rw [hq]
    have hcw : s2.mem.check q (Ty.int 8).storeSize (alignOr (.int 8) 1) .write = .ok k := by
      rw [Mem.check_eq_ok_iff]
      refine ⟨hq0, hk, by rw [hkl]; decide, hkh, fun _ => ⟨hkl, by simp [BlockMeta.readOnly, hkk]⟩, ?_, ?_, ?_,
        fun h => by cases h⟩
      · rw [hqo, hks]; decide
      · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
      · rw [hqo]; exact .inl (by decide)
    have hst : s2.mem.store (.int 8) (.val q) (.int 8 (.val 5#8)) (alignOr (.int 8) 1) =
        .ok (s2.mem.writeBytes q.blk q.off.toNat (encode (.int 8) (.int 8 (.val 5#8)))) := by
      have hcw' : s2.mem.check q 1 (alignOr (.int 8) 1) .write = .ok k := hcw
      have h1 : (Ty.int 8).storable = true := by decide
      have h2 : (Ty.int 8).admits (Val.int 8 (PVal.val 5#8)) = true := by decide
      simp [Mem.store, Mem.deref, bind, Except.bind, pure, Except.pure, h1, h2, hcw']
    rw [Equiv.Sim.InstrF3.blockStep_store {} d50M (Module.call {} d50M) 0 d50M.funcs[0] 0 _ _ _ (.int 8) _ _ 1
      (.val q) (.int 8 (.val 5#8)) o s2 hA2 (by simp) (by simp) (.inr (.inl ⟨q, rfl⟩)) _ hst] at hb'
    generalize hs3 : s2.setMem (s2.mem.writeBytes q.blk q.off.toNat (encode (.int 8) (.int 8 (.val 5#8)))) = s3 at hb'
    have hA3 : s3.accessFree = true := by rw [← hs3]; simpa using hA2
    have hh3 : s3.atexit.handlers = [] := by rw [← hs3]; exact hh2
    have hk3 : s3.mem.meta? q.blk = s2.mem.meta? q.blk := by rw [← hs3]; rfl
    have hcr : s3.mem.check q (Ty.int 8).storeSize (alignOr (.int 8) 8) .read = .ok k := by
      rw [Mem.check_eq_ok_iff]
      refine ⟨hq0, hk3.trans hk, (by rw [hkl]; decide), hkh, (fun h => by cases h), ?_, ?_, ?_,
        fun _ => Mem.reused_of_live_ne (by rw [hkl]; decide)⟩
      · rw [hqo, hks]; decide
      · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
      · rw [hqo]; exact .inl (by decide)
    obtain ⟨m', hpop⟩ : ∃ m', s3.mem.popFrame = .ok m' := by
      have hfr3 : s3.mem.frames ≠ [] := by rw [← hs3]; simp [hm2', hm2]
      unfold Mem.popFrame
      split
      · contradiction
      · exact ⟨_, rfl⟩
    have hp : EvalsTo (((#[] : Env).push (.ptr (.val q))).push .unit) (.loc 0) o s3 (.ptr (.val q)) := EvalsTo.of_pure (by simp)
    rcases Mem.loadU_cases s3.mem (.int 8) (.val q) (alignOr (.int 8) 8) with hl | ⟨hl, -⟩
    · rw [Mem.load_eq (by decide) hcr] at hl
      rcases Equiv.Sim.InstrF4Mem.intReadOK_or_barred s3 (.int 8) (.val q) (alignOr (.int 8) 8) with hR | hR
      · rw [blockStep_load4 _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ hR hl
          (Equiv.Sim.InstrF3.apply_empty _ trivial)] at hb'
        obtain ⟨v, hv⟩ := d50_tail o s3 (.ptr (.val q)) _ m' hpop
        left
        exact ⟨_, _, _, run_runBM_ret (hb'.trans hv), hh3⟩
      · right
        rw [Equiv.Sim.InstrF4Mem.blockStep_load4_barred _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ rfl hR] at hb'
        exact ⟨_, _, _, hfin _ _ _ hb', fun w h => by simp [Mem.addrBarredRead, capBreachOut] at h⟩
    · right
      have herr : ∀ e, (e = Mem.unspecRead ∨ e = Mem.addrRead) →
          s3.mem.loadU (.int 8) (.val q) (alignOr (.int 8) 8) = .error e →
          ∃ l e s₂, (runBM (fnBody {} d50M (Module.call {} d50M) 0 d50M.funcs[0]) (0, #[])).run o s =
            .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w := by
        intro e he hl
        rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s3 hA3 hp _ hl] at hb'
        refine ⟨_, e, _, hfin _ _ _ hb', ?_⟩
        intro w h; subst h; rcases he with he | he <;> simp [Mem.unspecRead, Mem.addrRead] at he
      rcases hl with hl | hl
      · exact herr _ (.inl rfl) hl
      · exact herr _ (.inr rfl) hl

/-- **`D-0050.ll` is UB-free at every oracle** (`UBFreeL`). -/
theorem ubfreeL_d50 : Equiv.Whole.UBFreeF4.UBFreeL d50M "D-0050.ll" := by
  intro f args hst o _ evs why s hrun
  rw [Equiv.Differences.D0050.start_d50] at hst
  cases hst
  rw [Equiv.Whole.Glue.runL_nil] at hrun
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4
    Equiv.Whole.UBFreeF4AlignLExamples.modF4_d50
    (by rw [Equiv.Differences.Vellvm.D0050.lower_d50]; decide +kernel)
    (by rw [Equiv.Differences.Vellvm.D0050.lower_d50]; decide +kernel) o
  rcases d50_call o s₁ hi with ⟨l, v, s₂, hc, hh⟩ | ⟨l, e, s₂, hc, he⟩
  · rw [← Equiv.Whole.Glue.runL_nil, Equiv.Whole.ExamplesRun.runL_of_call hi hc hh] at hrun
    cases hrun
  · rw [Equiv.Whole.Glue.runAt_of_call_err hi hc] at hrun
    cases hrun
    exact he why rfl

/-- **`align_structglobal.ll` (D-0053)**: UB-free in LLVM2Lean at every `LibOk` oracle, yet not
`AlignedRunL` (`UBFreeF4AlignLExamples.not_alignedRunL_sg`). -/
theorem sg_ubfree_not_alignedL : Equiv.Whole.UBFreeF4Examples.sg_ubfree_not_alignedL_stmt :=
  ⟨ubfreeL_sg, Equiv.Whole.UBFreeF4AlignLExamples.not_alignedRunL_sg⟩

/-- **`D-0050.ll`**: UB-free in LLVM2Lean at every `LibOk` oracle, yet not `AlignedRunL`
(`UBFreeF4AlignLExamples.not_alignedRunL_d50`). -/
theorem d50_ubfree_not_alignedL : Equiv.Whole.UBFreeF4Examples.d50_ubfree_not_alignedL_stmt :=
  ⟨ubfreeL_d50, Equiv.Whole.UBFreeF4AlignLExamples.not_alignedRunL_d50⟩

/-! ## `D-0053.ll` -/

/-- `D-0053.ll`'s `zext` and `ret i32` after the `load`: the block returns. -/
theorem d53_tail [Who] (o : Orc) (s : St) (x : PVal 8) (m' : Mem) (hp : s.mem.popFrame = .ok m') :
    ∃ v, (blockStep (instsB {} d53M (Module.call {} d53M) 0 d53M.funcs[0] 0 (.ret (some (.loc 1)))
      #[.int 8 x] [.cast .zext {} (.int 8) (.int 32) (.loc 0)])).run o s =
      .ret [] (.ok (.inr (.ret v)), ((s.setMem m').setActive (s.setMem m').active.tail).setActs
        (s.setMem m').acts.tail) := by
  simp only [instsB, stepI, IR.execK, Inst.exec, castVal]
  simp
  refine ⟨.int 32 (CastOp.zext.eval {} 32 x), run_blockStep_ret ?_ (run_leaveU_ret rfl rfl rfl rfl rfl hp)⟩
  have : d53M.funcs[0].retAttrs = {} := by decide +kernel
  simp only [this]
  simp [Equiv.Sim.Term.checkAttrs_empty_int]

/-- **`@main` of `D-0053.ll` at any oracle**: it returns with no `atexit` handler, or stops with an
outcome that is not `.ub` (the `load`'s check passes on `@g`'s 8-aligned block; `loadU` refuses only
`.unsupported`). -/
theorem d53_call (o : Orc) (s₁ : St) (hrun : (letI : Who := Who.main; (IR.initModule d53M : M Unit)).run o St.init = .ret [] (.ok (), s₁))
    (hgl : s₁.addrs.globals[1]? = some ⟨2, 0, []⟩) (k : BlockMeta) (hk : s₁.mem.meta? 2 = some k)
    (hsz : k.size = 1) (hal : k.align = 8) (hlive : k.live = .alive) (hhid : k.hidden = false) :
    (∃ l v s₂, (haveI : Who := Who.main; (Module.call {} d53M ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.ok (.ret v), s₂) ∧ s₂.atexit.handlers = []) ∨
    (∃ l e s₂, (haveI : Who := Who.main; (Module.call {} d53M ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_of Equiv.Whole.GlobalAlignF4.modF4_d53) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval_of Equiv.Whole.GlobalAlignF4.modF4_d53) hrun
  rw [run_call_fn (fn := d53M.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 d53M.funcs[0] s₁ (by decide +kernel) hA
  generalize hs : enterSt {} 0 (d53M.funcs[0].attrs.meet {}) s₁ = s at hAs
  have hgs : s.addrs.globals[1]? = some ⟨2, 0, []⟩ := by rw [← hs]; exact hgl
  have hks : s.mem.meta? 2 = some k := by rw [← hs]; exact hk
  have hhs : s.atexit.handlers = [] := by rw [← hs]; exact hQ.2.1
  obtain ⟨m', hpop⟩ : ∃ m', s.mem.popFrame = .ok m' := by
    rw [← hs]; exact ⟨_, rfl⟩
  have hc : s.mem.check ⟨2, 0, []⟩ (Ty.int 8).storeSize (alignOr (.int 8) 8) .read = .ok k := by
    rw [Mem.check_eq_ok_iff]
    refine ⟨by decide, hks, (by rw [hlive]; decide), hhid, (by intro h; cases h), ?_, ?_, ?_,
      fun _ => Mem.reused_of_live_ne (by rw [hlive]; decide)⟩
    · rw [hsz]; decide
    · rw [hal]; decide
    · decide
  have hb : (blockStep (fnBody {} d53M (Module.call {} d53M) 0 d53M.funcs[0] (0, #[]))).run o s =
      (blockStep (instsB {} d53M (Module.call {} d53M) 0 d53M.funcs[0] 0 (.ret (some (.loc 1))) #[]
        [.load (.int 8) (.const (.global 1 0)) 8 false {} none {},
         .cast .zext {} (.int 8) (.int 32) (.loc 0)])).run o s := by
    rw [fnBody_insts (b := d53M.funcs[0].blocks[0]) rfl]; rfl
  have hp : EvalsTo (#[] : Env) (.const (.global 1 0)) o s (.ptr (.val ⟨2, 0, []⟩)) := @run_eval_global _ #[] 1 ⟨2, 0, []⟩ o s hgs
  rcases Mem.loadU_cases s.mem (.int 8) (.val ⟨2, 0, []⟩) (alignOr (.int 8) 8) with hl | ⟨hl, -⟩
  · rw [Mem.load_eq (by decide) hc] at hl
    rcases Equiv.Sim.InstrF4Mem.intReadOK_or_barred s (.int 8) (.val ⟨2, 0, []⟩) (alignOr (.int 8) 8) with hR | hR
    · rw [blockStep_load4 _ _ _ _ _ _ _ _ _ _ _ _ _ o s hAs hp _ hR hl
        (Equiv.Sim.InstrF3.apply_empty _ trivial)] at hb
      obtain ⟨v, hv⟩ := d53_tail o s _ m' hpop
      left
      exact ⟨_, _, _, run_runBM_ret (hb.trans hv), hhs⟩
    · right
      rw [Equiv.Sim.InstrF4Mem.blockStep_load4_barred _ _ _ _ _ _ _ _ _ _ _ _ _ o s hAs hp _ rfl hR] at hb
      refine ⟨[], Mem.addrBarredRead, s, runBM_error (b := d53M.funcs[0].blocks[0]) rfl ?_, fun w h => by simp [Mem.addrBarredRead, capBreachOut] at h⟩
      rw [← hb, fnBody_insts (b := d53M.funcs[0].blocks[0]) rfl]; rfl
  · right
    have herr : ∀ e, (e = Mem.unspecRead ∨ e = Mem.addrRead) →
        s.mem.loadU (.int 8) (.val ⟨2, 0, []⟩) (alignOr (.int 8) 8) = .error e →
        ∃ l e s₂, (runBM (fnBody {} d53M (Module.call {} d53M) 0 d53M.funcs[0]) (0, #[])).run o s =
          .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w := by
      intro e he hl
      rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s hAs hp _ hl] at hb
      refine ⟨[], e, s, runBM_error (b := d53M.funcs[0].blocks[0]) rfl ?_, ?_⟩
      · rw [← hb, fnBody_insts (b := d53M.funcs[0].blocks[0]) rfl]; rfl
      · intro w h; subst h; rcases he with he | he <;> simp [Mem.unspecRead, Mem.addrRead] at he
    rcases hl with hl | hl
    · exact herr _ (.inl rfl) hl
    · exact herr _ (.inr rfl) hl

/-- After `initModule`, `@g` (the second global) is block 2 at offset 0, alive, unhidden, of size 1 and
alignment 8 (`Ty.globalAlign {i8}`). -/
theorem d53_blk2 (o : Orc) (sL : St)
    (hrun : (letI : Who := Who.main; (IR.initModule d53M : M Unit)).run o St.init = .ret [] (.ok (), sL)) :
    sL.addrs.globals[1]? = some ⟨2, 0, []⟩ ∧ ∃ k, sL.mem.meta? 2 = some k ∧ k.size = 1 ∧ k.align = 8 ∧
      k.live = .alive ∧ k.hidden = false := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ := initModule_run_inv (heval_of Equiv.Whole.GlobalAlignF4.modF4_d53) hrun
  have hlen : 1 < d53M.globals.toList.length := by decide +kernel
  obtain ⟨-, hsz, -, hi⟩ := hG.blocks
  obtain ⟨hp, x, e, hm⟩ := hi 1 hlen
  refine ⟨?_, ?_⟩
  · rw [← Array.getElem?_toList, hps, List.getElem?_eq_getElem hp, e]; rfl
  · have h1 : sL.mem.meta? 2 = mG.meta? 2 := by
      letI : Who := Who.main
      rw [hI.meta?]; exact (hF.meta?_old).2 2 (by rw [hsz]; simp [St.init, Mem.empty]; decide +kernel)
    rw [h1]
    refine ⟨_, hm, ?_, ?_, rfl, rfl⟩
    · exact (by decide +kernel : ∀ h : 1 < d53M.globals.toList.length, (d53M.globals.toList[1]'h).ty.allocSize = 1) hlen
    · exact (by decide +kernel : ∀ h : 1 < d53M.globals.toList.length, (d53M.globals.toList[1]'h).blockAlign = 8) hlen

/-- **`D-0053.ll` is UB-free at every oracle** (`UBFreeL`). -/
theorem ubfreeL_d53 : Equiv.Whole.UBFreeF4.UBFreeL d53M "D-0053.ll" := by
  intro f args hst o _ evs why s hrun
  rw [Equiv.Differences.D0053.start_d53] at hst
  cases hst
  rw [Equiv.Whole.Glue.runL_nil] at hrun
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4
    Equiv.Whole.GlobalAlignF4.modF4_d53
    (by rw [Equiv.Whole.GlobalAlignF4.lower_d53]; decide +kernel)
    (by rw [Equiv.Whole.GlobalAlignF4.lower_d53]; decide +kernel) o
  obtain ⟨hgl, k, hk, hsz, hal, hlive, hhid⟩ := d53_blk2 o s₁ hi
  rcases d53_call o s₁ hi hgl k hk hsz hal hlive hhid with ⟨l, v, s₂, hc, hh⟩ | ⟨l, e, s₂, hc, he⟩
  · rw [← Equiv.Whole.Glue.runL_nil, Equiv.Whole.ExamplesRun.runL_of_call hi hc hh] at hrun
    cases hrun
  · rw [Equiv.Whole.Glue.runAt_of_call_err hi hc] at hrun
    cases hrun
    exact he why rfl


/-- **`D-0053.ll`** (the `D0053.not_E1` program): UB-free in LLVM2Lean at every `LibOk`
oracle, yet not `AlignedRunL` (`UBFreeF4AlignLExamples.not_alignedRunL_d53`). -/
theorem d53_ubfree_not_alignedL : Equiv.Whole.UBFreeF4Examples.d53_ubfree_not_alignedL_stmt :=
  ⟨ubfreeL_d53, Equiv.Whole.UBFreeF4AlignLExamples.not_alignedRunL_d53⟩

end Equiv.Whole.UBFreeF4AlignLUBFree
