import Equiv.Differences.E3AllOracleRest
import Equiv.Sim.InstrF6Mem
import Equiv.Whole.F6CorpusRun
import Equiv.Whole.F6Mutations

open LLVM2Lean FVM LLVM2Lean.IR Equiv Equiv.Whole Equiv.Sim.L
open Equiv.Ops.MemInvInitF4 (initModule_run_inv heval_of)
open Equiv.Sim.InstrF4Mem (blockStep_load4 blockStep_load4_err EvalsTo)
open Equiv.Whole.UBFreeF4AlignLUBFree (alloca_err_ne_ub blockStep_alloca1_err)
open Equiv.Bridge (PtrMap)

/-!
# `sir_store_wrap.ll` at every oracle (the StoreInRange witness)

`sir_store_wrap.ll` (rule-6 mutation of clause 2, `StoreInRange`;
D-0045-b without `llvm.memcpy`): `%x = alloca i32`, `store i32 42`, two `getelementptr i8 … -2^63`
giving `%w`, `%s = alloca ptr`, `store ptr %w, ptr %s`, `%q = load ptr, ptr %s`, `load i32, ptr %q`.

* **Vellvm** (`F6CorpusRun.obs_sir_store_wrap`): UB. Its addresses are unbounded, so `%w` is
  `&x - 2^64`, a pointer leaf outside `[0, 2^64)` (`F6Mutations.sir_store_wrap_reach_bad`), and the
  final load reads unallocated memory.
* **LLVM2Lean, every oracle** (`noUB`): the offset wraps back to `%x`'s (`D0045.gepM`), the
  pointer is stored and reloaded unchanged (`Mem.load_store_same`), and the final load reads `%x`.
  The run returns, or stops with an `alloca` error (`illFormed`/`oom`) or a load refusal
  (`.unsupported`), which is never `.ub`.
* **`not_E3`**: so E3 fails (`E3AllOracleRest.not_E3_of_noUB`), at every `ι`.

The proof follows `E3AllOracleRest.D0045.call` step by step, with the extra `alloca ptr`,
`store ptr` and `load ptr` (`InstrF6Mem.blockStep_load6`).
-/

namespace Equiv.Whole.GlueF6FullSW
open Equiv.Whole.F6Corpus (sir_store_wrapM sir_store_wrapP)

theorem tail [Who] (o : Orc) (s : St) (q0 q1 q2 q3 q4 : Val) (x : PVal 32) (m' : Mem)
    (hp : s.mem.popFrame = .ok m') :
    ∃ v, (blockStep (instsB {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0 sir_store_wrapM.funcs[0] 0
      (.ret (some (.loc 7))) #[q0, .unit, q1, q2, q3, .unit, q4, .int 32 x] [])).run o s =
      .ret [] (.ok (.inr (.ret v)), ((s.setMem m').setActive (s.setMem m').active.tail).setActs
        (s.setMem m').acts.tail) := by
  simp only [instsB]
  refine ⟨.int 32 x, run_blockStep_ret ?_ (run_leaveU_ret rfl rfl rfl rfl rfl hp)⟩
  have : sir_store_wrapM.funcs[0].retAttrs = {} := by decide +kernel
  simp only [this]
  simp [Equiv.Sim.Term.checkAttrs_empty_int]

theorem blocks (o : Orc) (s₁ : St)
    (hrun : (letI : Who := Who.main; (IR.initModule sir_store_wrapM : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    0 < s₁.mem.blocks.size := by
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ :=
    initModule_run_inv (heval_of Equiv.Whole.F6Mutations.modF4_sw) hrun
  obtain ⟨-, hsz, -, -⟩ := hG.blocks
  have h1 := hF.meta?_old.1
  letI : Who := Who.main
  rw [hI.blocks_eq]
  have : St.init.mem.blocks.size = 1 := rfl
  omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`@main` of `sir_store_wrap.ll` at any oracle**: it returns, or stops with an outcome that is
not `.ub`. As `E3AllOracleRest.D0045.call`, with the extra `alloca ptr`, `store ptr` and
`load ptr`: the wrapped pointer is `%x` itself (`gepM`), stored to and reloaded from `%s`
(`Mem.load_store_same`), so the final `load i32` reads `%x`. -/
theorem call (o : Orc) (s₁ : St) (hrun : (letI : Who := Who.main; (IR.initModule sir_store_wrapM : M Unit)).run o St.init = .ret [] (.ok (), s₁)) :
    (∃ l v s₂, (haveI : Who := Who.main; (Module.call {} sir_store_wrapM ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.ok (.ret v), s₂) ∧ s₂.atexit.handlers = []) ∨
    (∃ l e s₂, (haveI : Who := Who.main; (Module.call {} sir_store_wrapM ⟨.fn 0, [], [], {}⟩).run o s₁) =
        .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w) := by
  letI : Who := Who.main
  have hQ := Equiv.Ops.MemInvInitF4.initModule_quiet (heval_of Equiv.Whole.F6Mutations.modF4_sw) hrun
  have hA := Equiv.Ops.MemInvInitF4.initModule_accessFree (heval_of Equiv.Whole.F6Mutations.modF4_sw) hrun
  have hsz0 := blocks o s₁ hrun
  rw [run_call_fn (fn := sir_store_wrapM.funcs[0]) rfl rfl (by simp [hQ.1]) (by simp [FrameRoom])]
  have hAs := Equiv.Whole.RelF3.accessFree_enterSt_empty 0 sir_store_wrapM.funcs[0] s₁ (by decide +kernel) hA
  generalize hs : enterSt {} 0 (sir_store_wrapM.funcs[0].attrs.meet {}) s₁ = s at hAs
  have hhs : s.atexit.handlers = [] := by rw [← hs]; exact hQ.2.1
  have hbs : 0 < s.mem.blocks.size := by rw [← hs]; exact hsz0
  have hfin : ∀ l e s', (blockStep (fnBody {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0 sir_store_wrapM.funcs[0] (0, #[]))).run o s =
      .ret l (.error e, s') → (runBM (fnBody {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0 sir_store_wrapM.funcs[0]) (0, #[])).run o s =
      .ret l (.error e, s') := by
    intro l e s' h
    refine runBM_error (b := sir_store_wrapM.funcs[0].blocks[0]) rfl ?_
    rw [← h, fnBody_insts (b := sir_store_wrapM.funcs[0].blocks[0]) rfl]; rfl
  have hb' : (blockStep (fnBody {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0 sir_store_wrapM.funcs[0] (0, #[]))).run o s =
      (blockStep (instsB {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0 sir_store_wrapM.funcs[0] 0 (.ret (some (.loc 7))) #[]
        [.alloca (.int 32) 32 (.const (.int 32 1)) 4 false,
         .store (.int 32) (.const (.int 32 42#32)) (.loc 0) 4 false none {},
         .gep { inbounds := false, nusw := false, nuw := false } (.int 8) (.loc 0)
           [(64, .const (.int 64 0x8000000000000000#64))] 0,
         .gep { inbounds := false, nusw := false, nuw := false } (.int 8) (.loc 2)
           [(64, .const (.int 64 0x8000000000000000#64))] 0,
         .alloca (.ptr 0) 32 (.const (.int 32 1)) 8 false,
         .store (.ptr 0) (.loc 3) (.loc 4) 8 false none {},
         .load (.ptr 0) (.loc 4) 8 false {} none {},
         .load (.int 32) (.loc 6) 4 false {} none {}])).run o s := by
    rw [fnBody_insts (b := sir_store_wrapM.funcs[0].blocks[0]) rfl]; rfl
  cases hal : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).alloca (Ty.int 32).allocSize
      (alignOr (.int 32) 4) false (o.int (FVM.HasTicks.tick s FVM.ChoiceKind.int)) with
  | error e =>
    obtain ⟨s', h⟩ := blockStep_alloca1_err {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0 sir_store_wrapM.funcs[0] 0 _ #[] _ o s _ 4
      rfl (by decide +kernel) e hal
    right; exact ⟨_, _, _, hfin _ _ _ (hb'.trans h), alloca_err_ne_ub hal (by decide +kernel)⟩
  | ok r =>
    obtain ⟨q, m2⟩ := r
    rw [Equiv.Sim.InstrF3.blockStep_alloca1 {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0 sir_store_wrapM.funcs[0] 0 _ #[] _ o s _ 4
      rfl (by decide +kernel) q m2 hal] at hb'
    obtain ⟨fr, frs, x, -, -, -, hq, hm2⟩ := Mem.alloca_eq_ok hal
    have hmcb : (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.int 32).allocSize)).blocks = s.mem.blocks := rfl
    rw [hmcb] at hq hm2
    generalize hs2 : ((FVM.HasTicks.bump s FVM.ChoiceKind.int).setMem
      (MemInst.charged s.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.int 32).allocSize))).setMem m2 = s2 at hb'
    have hm2' : s2.mem = m2 := by rw [← hs2]; rfl
    have hA2 : s2.accessFree = true := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hAs
    have hh2 : s2.atexit.handlers = [] := by rw [← hs2]; simpa [FVM.HasTicks.bump] using hhs
    obtain ⟨k, hk, hks, hka, hkl, hkh, hkk⟩ : ∃ k, s2.mem.meta? q.blk = some k ∧ k.size = 4 ∧ k.align = 4 ∧
        k.live = .alive ∧ k.hidden = false ∧ k.kind = .stack := by
      rw [hm2', hm2, hq]; simp [Mem.meta?]; decide +kernel
    have hq0 : q.blk ≠ 0 := by rw [hq]; exact Nat.pos_iff_ne_zero.mp hbs
    have hqo : q.off = 0 := by rw [hq]
    -- the `store i32 42, ptr %x`
    have hcw : s2.mem.check q (Ty.int 32).storeSize (alignOr (.int 32) 4) .write = .ok k := by
      rw [Mem.check_eq_ok_iff]
      refine ⟨hq0, hk, by rw [hkl]; decide, hkh, fun _ => ⟨hkl, by simp [BlockMeta.readOnly, hkk]⟩, ?_, ?_, ?_,
        fun h => by cases h⟩
      · rw [hqo, hks]; decide
      · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
      · rw [hqo]; exact .inl (by decide)
    have hst : s2.mem.store (.int 32) (.val q) (.int 32 (.val 42#32)) (alignOr (.int 32) 4) =
        .ok (s2.mem.writeBytes q.blk q.off.toNat (encode (.int 32) (.int 32 (.val 42#32)))) := by
      have hcw' : s2.mem.check q 4 (alignOr (.int 32) 4) .write = .ok k := hcw
      have h1 : (Ty.int 32).storable = true := by decide
      have h2 : (Ty.int 32).admits (Val.int 32 (PVal.val 42#32)) = true := by decide
      simp [Mem.store, Mem.deref, bind, Except.bind, pure, Except.pure, h1, h2, hcw']
    rw [Equiv.Sim.InstrF3.blockStep_store {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0 sir_store_wrapM.funcs[0] 0 _ _ _ (.int 32) _ _ 4
      (.val q) (.int 32 (.val 42#32)) o s2 hA2 (by simp) (by simp) (.inr (.inl ⟨q, rfl⟩)) _ hst] at hb'
    generalize hs3 : s2.setMem (s2.mem.writeBytes q.blk q.off.toNat (encode (.int 32) (.int 32 (.val 42#32)))) = s3 at hb'
    have hA3 : s3.accessFree = true := by rw [← hs3]; simpa using hA2
    have hh3 : s3.atexit.handlers = [] := by rw [← hs3]; exact hh2
    have hk3 : s3.mem.meta? q.blk = some k := by rw [← hs3]; exact hk
    -- the two `getelementptr i8 … -2^63`: the offset wraps back to `0`, whatever `%x`'s address
    rw [Equiv.Sim.InstrF4Mem.blockStep_gep4 {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0 sir_store_wrapM.funcs[0] 0 _ _ _ _ _ _ _
      (.val q) [⟨64, .val 0x8000000000000000#64⟩] o s3 (EvalsTo.of_pure (by simp)) (by simp), Equiv.Differences.E3AllOracleRest.D0045.gepM] at hb'
    dsimp only at hb'
    rw [Equiv.Sim.InstrF4Mem.blockStep_gep4 {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0 sir_store_wrapM.funcs[0] 0 _ _ _ _ _ _ _
      _ [⟨64, .val 0x8000000000000000#64⟩] o s3 (EvalsTo.of_pure rfl) (by simp), Equiv.Differences.E3AllOracleRest.D0045.gepM] at hb'
    dsimp only at hb'
    have hw : { ({ q with off := BitVec.ofInt 64 ((q.off.toNat : Int) + -9223372036854775808) } : Ptr) with
        off := BitVec.ofInt 64 (((BitVec.ofInt 64 ((q.off.toNat : Int) + -9223372036854775808)).toNat : Int) +
          -9223372036854775808) } = q := by
      obtain ⟨b, off, t⟩ := q
      simp only at hqo; subst hqo
      simp only [Ptr.mk.injEq, and_true, true_and]; decide
    rw [hw] at hb'
    have hqlt : q.blk < s3.mem.blocks.size := by
      rcases Nat.lt_or_ge q.blk s3.mem.blocks.size with h | h
      · exact h
      · simp [Mem.meta?, Array.getElem?_eq_none h] at hk3
    -- the `alloca ptr` of `%s`
    cases hal2 : (MemInst.charged s3.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.ptr 0).allocSize)).alloca (Ty.ptr 0).allocSize
        (alignOr (.ptr 0) 8) false (o.int (FVM.HasTicks.tick s3 FVM.ChoiceKind.int)) with
    | error e =>
      obtain ⟨s', h⟩ := blockStep_alloca1_err {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0
        sir_store_wrapM.funcs[0] 0 _ _ _ o s3 _ 8 rfl (by decide +kernel) e hal2
      right; exact ⟨_, _, _, hfin _ _ _ (hb'.trans h), alloca_err_ne_ub hal2 (by decide +kernel)⟩
    | ok r2 =>
    obtain ⟨q2, m4⟩ := r2
    rw [Equiv.Sim.InstrF3.blockStep_alloca1 {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0
      sir_store_wrapM.funcs[0] 0 _ _ _ o s3 _ 8 rfl (by decide +kernel) q2 m4 hal2] at hb'
    obtain ⟨fr', frs', x', hf', -, -, hq2, hm4⟩ := Mem.alloca_eq_ok hal2
    have hmcb' : (MemInst.charged s3.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
      (Ty.ptr 0).allocSize)).blocks = s3.mem.blocks := rfl
    rw [hmcb'] at hq2 hm4
    generalize hs4 : ((FVM.HasTicks.bump s3 FVM.ChoiceKind.int).setMem
      (MemInst.charged s3.mem (({} : SemCfg).cost.alloca (allocaStatic 0 (.const (.int 32 1)))
        (Ty.ptr 0).allocSize))).setMem m4 = s4 at hb'
    have hm4' : s4.mem = m4 := by rw [← hs4]; rfl
    have hA4 : s4.accessFree = true := by rw [← hs4]; simpa [FVM.HasTicks.bump] using hA3
    have hh4 : s4.atexit.handlers = [] := by rw [← hs4]; simpa [FVM.HasTicks.bump] using hh3
    have hk4 : s4.mem.meta? q.blk = some k := by
      rw [hm4', hm4]
      show (s3.mem.blocks.push _)[q.blk]? = some k
      rw [Array.getElem?_push, ite_eq_right_of_eq_false _ _ (eq_false (Nat.ne_of_lt hqlt))]
      exact hk3
    obtain ⟨k2, hk2, hk2s, hk2a, hk2l, hk2h, hk2k⟩ : ∃ k2, s4.mem.meta? q2.blk = some k2 ∧ k2.size = 8 ∧
        k2.align = 8 ∧ k2.live = .alive ∧ k2.hidden = false ∧ k2.kind = .stack := by
      rw [hm4', hm4, hq2]; simp [Mem.meta?]; decide +kernel
    have hq20 : q2.blk ≠ 0 := by rw [hq2]; exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hqlt)
    have hq2o : q2.off = 0 := by rw [hq2]
    -- the `store ptr %w, ptr %s`: `%w` is `%x`
    have hcw2 : s4.mem.check q2 (Ty.ptr 0).storeSize (alignOr (.ptr 0) 8) .write = .ok k2 := by
      rw [Mem.check_eq_ok_iff]
      refine ⟨hq20, hk2, by rw [hk2l]; decide, hk2h, fun _ => ⟨hk2l, by simp [BlockMeta.readOnly, hk2k]⟩, ?_, ?_, ?_,
        fun h => by cases h⟩
      · rw [hq2o, hk2s]; decide
      · rw [hk2a]; exact ⟨by decide, .inl (by decide)⟩
      · rw [hq2o]; exact .inl (by decide)
    have hst2 : s4.mem.store (.ptr 0) (.val q2) (.ptr (.val q)) (alignOr (.ptr 0) 8) =
        .ok (s4.mem.writeBytes q2.blk q2.off.toNat (encode (.ptr 0) (.ptr (.val q)))) := by
      have hcw' : s4.mem.check q2 8 (alignOr (.ptr 0) 8) .write = .ok k2 := hcw2
      have h1 : (Ty.ptr 0).storable = true := by decide
      have h2 : (Ty.ptr 0).admits (Val.ptr (PPtr.val q)) = true := by simp [Ty.admits]
      simp [Mem.store, Mem.deref, bind, Except.bind, pure, Except.pure, h1, h2, hcw']
    rw [Equiv.Sim.InstrF3.blockStep_store {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0
      sir_store_wrapM.funcs[0] 0 _ _ _ (.ptr 0) _ _ 8
      (.val q2) (.ptr (.val q)) o s4 hA4 (by simp) (by simp) (.inr (.inl ⟨q2, rfl⟩)) _ hst2] at hb'
    generalize hs5 : s4.setMem (s4.mem.writeBytes q2.blk q2.off.toNat (encode (.ptr 0) (.ptr (.val q)))) = s5 at hb'
    have hA5 : s5.accessFree = true := by rw [← hs5]; simpa using hA4
    have hh5 : s5.atexit.handlers = [] := by rw [← hs5]; exact hh4
    have hk5 : s5.mem.meta? q.blk = some k := by rw [← hs5]; exact hk4
    have hst2' : s4.mem.store (.ptr 0) (.val q2) (.ptr (.val q)) (alignOr (.ptr 0) 8) = .ok s5.mem := by
      rw [hst2, ← hs5]; rfl
    -- the `load ptr, ptr %s`: `%x` back
    have hp2 : EvalsTo (((((((#[] : Env).push (.ptr (.val q))).push .unit).push
        (.ptr (.val { q with off := BitVec.ofInt 64 ((q.off.toNat : Int) + -9223372036854775808) }))).push
        (.ptr (.val q))).push (.ptr (.val q2))).push .unit) (.loc 4) o s5 (.ptr (.val q2)) :=
      EvalsTo.of_pure (by simp)
    have hR2 : IntReadOK s5 (.ptr 0) (.val q2) (alignOr (.ptr 0) 8) :=
      IntReadOK.of_unbarred fun _ _ _ _ => by simp [Fixed.loadAddrBarred, Fixed.leafAddrBarred, Ty.leaves]
    rcases Mem.loadU_cases s5.mem (.ptr 0) (.val q2) (alignOr (.ptr 0) 8) with hl2 | ⟨hl2, -⟩
    rotate_left
    · right
      have herr : ∀ e, (e = Mem.unspecRead ∨ e = Mem.addrRead) →
          s5.mem.loadU (.ptr 0) (.val q2) (alignOr (.ptr 0) 8) = .error e →
          ∃ l e s₂, (runBM (fnBody {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0 sir_store_wrapM.funcs[0]) (0, #[])).run o s =
            .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w := by
        intro e he hl
        rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s5 hA5 hp2 _ hl] at hb'
        refine ⟨_, e, _, hfin _ _ _ hb', ?_⟩
        intro w h; subst h; rcases he with he | he <;> simp [Mem.unspecRead, Mem.addrRead] at he
      rcases hl2 with hl2 | hl2
      · exact herr _ (.inl rfl) hl2
      · exact herr _ (.inr rfl) hl2
    rw [Mem.load_store_same hst2'] at hl2
    rw [Equiv.Sim.InstrF6Mem.blockStep_load6 _ _ _ _ _ _ _ _ _ _ _ _ _ o s5 hA5 hp2 _ hR2 hl2
      (Equiv.Sim.InstrF6Mem.run_apply_empty_ptr o s5 (.val q) (.inl (by simp [Mem.addrOf, hk5])))] at hb'
    -- the `load i32, ptr %q`: `%x`'s 42
    obtain ⟨m', hpop⟩ : ∃ m', s5.mem.popFrame = .ok m' := by
      have hfr5 : s5.mem.frames ≠ [] := by rw [← hs5]; simp [hm4', hm4]
      unfold Mem.popFrame
      split
      · contradiction
      · exact ⟨_, rfl⟩
    have hcr : s5.mem.check q (Ty.int 32).storeSize (alignOr (.int 32) 4) .read = .ok k := by
      rw [Mem.check_eq_ok_iff]
      refine ⟨hq0, hk5, (by rw [hkl]; decide), hkh, (fun h => by cases h), ?_, ?_, ?_,
        fun _ => Mem.reused_of_live_ne (by rw [hkl]; decide)⟩
      · rw [hqo, hks]; decide
      · rw [hka]; exact ⟨by decide, .inl (by decide)⟩
      · rw [hqo]; exact .inl (by decide)
    have hp : EvalsTo ((((((((#[] : Env).push (.ptr (.val q))).push .unit).push
        (.ptr (.val { q with off := BitVec.ofInt 64 ((q.off.toNat : Int) + -9223372036854775808) }))).push
        (.ptr (.val q))).push (.ptr (.val q2))).push .unit).push (.ptr (.val q))) (.loc 6) o s5 (.ptr (.val q)) :=
      EvalsTo.of_pure (by simp)
    rcases Mem.loadU_cases s5.mem (.int 32) (.val q) (alignOr (.int 32) 4) with hl | ⟨hl, -⟩
    · rw [Mem.load_eq (by decide) hcr] at hl
      rcases Equiv.Sim.InstrF4Mem.intReadOK_or_barred s5 (.int 32) (.val q) (alignOr (.int 32) 4) with hR | hR
      · rw [blockStep_load4 _ _ _ _ _ _ _ _ _ _ _ _ _ o s5 hA5 hp _ hR hl
          (Equiv.Sim.InstrF3.apply_empty _ trivial)] at hb'
        obtain ⟨v, hv⟩ := tail o s5 (.ptr (.val q)) _ _ _ _ _ m' hpop
        left
        exact ⟨_, _, _, run_runBM_ret (hb'.trans hv), hh5⟩
      · right
        rw [Equiv.Sim.InstrF4Mem.blockStep_load4_barred _ _ _ _ _ _ _ _ _ _ _ _ _ o s5 hA5 hp _ rfl hR] at hb'
        exact ⟨_, _, _, hfin _ _ _ hb', fun w h => by simp [Mem.addrBarredRead, capBreachOut] at h⟩
    · right
      have herr : ∀ e, (e = Mem.unspecRead ∨ e = Mem.addrRead) →
          s5.mem.loadU (.int 32) (.val q) (alignOr (.int 32) 4) = .error e →
          ∃ l e s₂, (runBM (fnBody {} sir_store_wrapM (Module.call {} sir_store_wrapM) 0 sir_store_wrapM.funcs[0]) (0, #[])).run o s =
            .ret l (.error e, s₂) ∧ ∀ w, e ≠ .ub w := by
        intro e he hl
        rw [blockStep_load4_err _ _ _ _ _ _ _ _ _ _ _ _ _ o s5 hA5 hp _ hl] at hb'
        refine ⟨_, e, _, hfin _ _ _ hb', ?_⟩
        intro w h; subst h; rcases he with he | he <;> simp [Mem.unspecRead, Mem.addrRead] at he
      rcases hl with hl | hl
      · exact herr _ (.inl rfl) hl
      · exact herr _ (.inr rfl) hl

/-- **`sir_store_wrap.ll`, LLVM2Lean, every oracle**: the run is never UB. -/
theorem noUB (o : Orc) :
    ∃ l r s, runL sir_store_wrapM 0 (pure []) o = .ret l (r, s) ∧ ∀ w, r ≠ .error (.ub w) := by
  obtain ⟨s₁, hi⟩ := Equiv.Ops.InitModuleNoOomF4.initModule_ret_F4
    Equiv.Whole.F6Mutations.modF4_sw
    (by rw [Equiv.Whole.F6Corpus.lower_sir_store_wrap]; decide +kernel)
    (by rw [Equiv.Whole.F6Corpus.lower_sir_store_wrap]; decide +kernel) o
  rcases call o s₁ hi with ⟨l, v, s₂, hc, hh⟩ | ⟨l, e, s₂, hc, he⟩
  · exact ⟨_, _, _, Equiv.Whole.ExamplesRun.runL_of_call hi hc hh, fun w h => by cases h⟩
  · refine ⟨_, _, _, (Equiv.Whole.Glue.runL_nil _ _ _).trans (Equiv.Whole.Glue.runAt_of_call_err hi hc), ?_⟩
    intro w h; cases h; exact he w rfl

/-- **E3 fails on `sir_store_wrap.ll`**: Vellvm is UB, and no oracle makes LLVM2Lean's run UB. -/
theorem not_E3 (ι : PtrMap) : ¬ E3 ι sir_store_wrapP sir_store_wrapM "sir_store_wrap.ll" :=
  Equiv.Differences.E3AllOracleRest.not_E3_of_noUB Equiv.Whole.F6Corpus.start_sir_store_wrap
    Equiv.Whole.F6Corpus.obs_sir_store_wrap noUB

end Equiv.Whole.GlueF6FullSW
